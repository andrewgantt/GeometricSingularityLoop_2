#!/usr/bin/env zsh
set -o pipefail

if [[ -n "${1:-}" ]]; then
  COMMIT_MSG="$1"
elif [[ -f "/tmp/next_commit_msg.txt" ]]; then
  COMMIT_MSG="$(cat /tmp/next_commit_msg.txt)"
else
  COMMIT_MSG="chore: verified build, sorry-free & axiom-audited auto-push"
fi

if [[ -n "${2:-}" ]]; then
  NEXT_TARGET="$2"
elif [[ -f "/tmp/next_target.txt" ]]; then
  NEXT_TARGET="$(cat /tmp/next_target.txt)"
else
  NEXT_TARGET=""
fi
BRANCH="$(git rev-parse --abbrev-ref HEAD)"
BUILD_LOG="$(mktemp)"
AXIOM_LOG="$(mktemp)"
STATUS_LOG="$(mktemp)"

cleanup() {
  rm -f "$BUILD_LOG" "$AXIOM_LOG" "$STATUS_LOG"
}
trap cleanup EXIT

echo "=== [1/5] Checking for 'sorry' and 'admit' Placeholders ==="
SORRY_HITS=$(grep -rnE --include="*.lean" '^[[:space:]]*[^-].*\b(sorry|admit)\b|^\b(sorry|admit)\b' . \
  --exclude-dir=".lake" --exclude-dir=".git" || true)
SORRY_COUNT=$(echo "$SORRY_HITS" | sed '/^$/d' | wc -l | tr -d ' ')
echo "Sorry/Admit Hits: $SORRY_COUNT"

echo ""
echo "=== [2/5] Running Lake Build Verification ==="
lake build 2>&1 | tee "$BUILD_LOG"
BUILD_EXIT=${pipestatus[1]}

ERRORS=$(grep -E "error:" "$BUILD_LOG" || true)
WARNINGS=$(grep -E "warning:" "$BUILD_LOG" || true)
ERR_COUNT=$(echo "$ERRORS" | sed '/^$/d' | wc -l | tr -d ' ')
WARN_COUNT=$(echo "$WARNINGS" | sed '/^$/d' | wc -l | tr -d ' ')

echo ""
echo "=== [3/5] Running Axiom Audit ==="
# Runs #print axioms on Main.lean if present, or scans all top-level theorems in the project
AXIOM_EXIT=0
NON_STANDARD_AXIOMS=""
if [[ -f "Main.lean" ]] && grep -q "#print axioms" "Main.lean"; then
  lake env lean "Main.lean" > "$AXIOM_LOG" 2>&1
  AXIOM_EXIT=$?
else
  # Auto-audit all theorem/lemma declarations across .lean files (excluding .lake)
  TMP_AUDIT="$(mktemp --suffix=.lean 2>/dev/null || echo ".tmp_axiom_audit.lean")"
  {
    find . -name "*.lean" -not -path "./.lake/*" -not -name "Main.lean" -not -name ".tmp_axiom_audit.lean" | sort | while read -r f; do
      MOD=$(echo "$f" | sed 's|^\./||; s|\.lean$||; s|/|.|g')
      echo "import $MOD"
    done
    grep -rnEh --include="*.lean" '^[[:space:]]*(theorem|lemma)[[:space:]]+[A-Za-z0-9_.]+' . \
      --exclude-dir=".lake" --exclude-dir=".git" \
      | sed -E 's/^[[:space:]]*(theorem|lemma)[[:space:]]+([A-Za-z0-9_.]+).*/#print axioms \2/'
  } > "$TMP_AUDIT"
  lake env lean "$TMP_AUDIT" > "$AXIOM_LOG" 2>&1
  AXIOM_EXIT=$?
  rm -f "$TMP_AUDIT"
fi

# Parse all (including multi-line wrapped) `depends on axioms: [...]` entries
if grep -q "depends on axioms:" "$AXIOM_LOG"; then
  NON_STANDARD_AXIOMS=$(python3 - "$AXIOM_LOG" <<'PYEOF'
import pathlib, re, sys
allowed = {"propext", "Classical.choice", "Quot.sound"}
txt = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8", errors="ignore")
bad = set()
for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", txt, re.S):
    for ax in m.group(1).replace("\n", " ").split(","):
        ax = ax.strip()
        if ax and ax not in allowed:
            bad.add(ax)
for ax in sorted(bad):
    print(ax)
PYEOF
  )
fi
BAD_AXIOM_COUNT=$(echo "$NON_STANDARD_AXIOMS" | sed '/^$/d' | wc -l | tr -d ' ')

echo ""
echo "=========================================================="
echo "[DIAGNOSTIC TRACKER]"
echo "  Build Errors     : $ERR_COUNT (exit $BUILD_EXIT)"
echo "  Build Warnings   : $WARN_COUNT"
echo "  Sorry/Admit Hits : $SORRY_COUNT"
echo "  Axiom Audit Exit : $AXIOM_EXIT"
echo "  Flagged Axioms   : $BAD_AXIOM_COUNT"
echo "=========================================================="

if [[ "$ERR_COUNT" -gt 0 ]]; then
  echo "--- BUILD ERRORS ---"
  echo "$ERRORS"
fi
if [[ "$WARN_COUNT" -gt 0 ]]; then
  echo "--- BUILD WARNINGS ---"
  echo "$WARNINGS"
fi
if [[ "$SORRY_COUNT" -gt 0 ]]; then
  echo "--- SORRY / ADMIT LOCATIONS ---"
  echo "$SORRY_HITS"
fi
if [[ "$BAD_AXIOM_COUNT" -gt 0 ]]; then
  echo "--- NON-STANDARD AXIOMS DETECTED ---"
  echo "$NON_STANDARD_AXIOMS"
fi

# Gatekeeper: abort if build failed, errors > 0, sorry > 0, axiom audit failed, or non-standard axioms > 0
if [[ "$BUILD_EXIT" -ne 0 || "$ERR_COUNT" -gt 0 || "$SORRY_COUNT" -gt 0 || "$AXIOM_EXIT" -ne 0 || "$BAD_AXIOM_COUNT" -gt 0 ]]; then
  echo ""
  echo "=== [ABORTED] Verification failed. Remote push blocked. ==="
  {
    echo "BATCH SOLVE TRIGGERED: Fix all verification failures below:"
    echo "- Build Errors: $ERR_COUNT | Warnings: $WARN_COUNT | Sorry Hits: $SORRY_COUNT | Axiom Exit: $AXIOM_EXIT | Flagged Axioms: $BAD_AXIOM_COUNT"
    echo ""
    if [[ "$ERR_COUNT" -gt 0 || "$WARN_COUNT" -gt 0 ]]; then
      echo "=== BUILD ERRORS & WARNINGS ==="
      grep -A 4 -E "error:|warning:" "$BUILD_LOG" || cat "$BUILD_LOG"
      echo ""
    fi
    if [[ "$SORRY_COUNT" -gt 0 ]]; then
      echo "=== SORRY / ADMIT HITS ==="
      echo "$SORRY_HITS"
      echo ""
    fi
    if [[ "$AXIOM_EXIT" -ne 0 || "$BAD_AXIOM_COUNT" -gt 0 ]]; then
      echo "=== AXIOM AUDIT / FLAGGED AXIOMS ==="
      if [[ "$BAD_AXIOM_COUNT" -gt 0 ]]; then
        echo "$NON_STANDARD_AXIOMS"
        grep -B 1 -E "$(echo "$NON_STANDARD_AXIOMS" | paste -sd'|' -)" "$AXIOM_LOG" || true
      else
        tail -n 40 "$AXIOM_LOG"
      fi
      echo ""
    fi
  } | pbcopy
  echo "Full diagnostic payload copied to clipboard for batch-solve."
  exit 1
fi

echo ""
echo "=== [4/5] All Gates Passed (0 errors, 0 sorry, standard axioms only). Updating PROOF_STATUS.md, Staging & Committing ==="
if [[ -z "$(git status --porcelain)" && -f "PROOF_STATUS.md" ]]; then
  MSG="VERIFIED CLEAN: 0 errors, 0 sorry, standard axioms only. No uncommitted changes to push. Batch solve skipped."
  echo "$MSG" | pbcopy
  echo "$MSG"
  exit 0
fi

BUILD_SUMMARY_LINE=$(grep -E "Build completed successfully" "$BUILD_LOG" | tail -n 1 || true)
[[ -z "$BUILD_SUMMARY_LINE" ]] && BUILD_SUMMARY_LINE="Build completed successfully (0 errors, $WARN_COUNT warnings)"
if [[ -n "$NEXT_TARGET" ]]; then
  python3 scripts/update_proof_status.py --skip-build --build-summary "$BUILD_SUMMARY_LINE" --next-target "$NEXT_TARGET" 2>&1 | tee "$STATUS_LOG"
else
  python3 scripts/update_proof_status.py --skip-build --build-summary "$BUILD_SUMMARY_LINE" 2>&1 | tee "$STATUS_LOG"
fi
STATUS_EXIT=${pipestatus[1]}

if [[ "$STATUS_EXIT" -ne 0 ]]; then
  echo ""
  echo "=== [ABORTED] PROOF_STATUS.md update failed. Remote push blocked. ==="
  {
    echo "BATCH SOLVE TRIGGERED: PROOF_STATUS.md update failed:"
    echo ""
    cat "$STATUS_LOG"
  } | pbcopy
  echo "Full diagnostic payload copied to clipboard for batch-solve."
  exit 1
fi

git add -A
git commit -m "$COMMIT_MSG"

echo ""
echo "=== [5/5] Pushing Verified Commit to origin/$BRANCH ==="
git push origin "$BRANCH"
PUSH_EXIT=$?

if [[ "$PUSH_EXIT" -eq 0 ]]; then
  SUCCESS_MSG="VERIFIED PUSH SUCCEEDED: Committed & pushed to origin/$BRANCH with updated PROOF_STATUS.md (0 errors, 0 sorry, standard axioms only, $WARN_COUNT warnings). Batch solve skipped."
  echo "$SUCCESS_MSG" | pbcopy
  echo "$SUCCESS_MSG"
else
  FAIL_MSG="PUSH FAILED: Verification passed, but git push to origin/$BRANCH failed (exit $PUSH_EXIT)."
  echo "$FAIL_MSG" | pbcopy
  echo "$FAIL_MSG"
fi

exit $PUSH_EXIT
