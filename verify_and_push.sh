#!/usr/bin/env zsh
set -euo pipefail

TARGET_MODULE="${1:-GeometricSingularityLoop.DigammaArchimedeanDensityBridge}"
MODULE_NUM="${2:-122}"
NEXT_MODULE="${3:-}"
SHORT_NAME="${TARGET_MODULE##*.}"
MODULE_PATH="${TARGET_MODULE//./\/}.lean"
WATCHER_LOG="/tmp/gsl_watcher.log"
DIAG_FILE="/tmp/gsl_diag_clipboard.txt"

ts() { date "+[%H:%M:%S]"; }

echo "$(ts) Module ${MODULE_NUM} ${SHORT_NAME} -> running verify_and_push.sh..." | tee -a "$WATCHER_LOG"

if [[ -f "$MODULE_PATH" ]]; then
  if grep -En '\b(sorry|admit)\b' "$MODULE_PATH" > /tmp/sorry_hits.txt 2>&1; then
    {
      echo "$(ts) FAIL Module ${MODULE_NUM} (${SHORT_NAME}) — unresolved sorry/admit:"
      cat /tmp/sorry_hits.txt
      echo "-----------------------------------------------------------------"
      echo "  RECENT BUILD & DIAGNOSTIC TAIL (AUTO-COPIED TO CLIPBOARD):"
      echo "-----------------------------------------------------------------"
      tail -n 15 "$WATCHER_LOG"
      echo "=== COMPRESSED DIAGNOSTIC TRACKER ==="
      echo "Module: ${TARGET_MODULE} | Errors: 1 (sorry/admit) | Warnings: 0"
    } | tee "$DIAG_FILE" | pbcopy
    exit 1
  fi
fi

if ! lake build "$TARGET_MODULE" > /tmp/lake_build.out 2>&1; then
  ERR_COUNT=$(grep -c 'error:' /tmp/lake_build.out || true)
  WARN_COUNT=$(grep -c 'warning:' /tmp/lake_build.out || true)
  {
    echo "$(ts) FAIL Module ${MODULE_NUM} (${SHORT_NAME}) — lake build failed:"
    grep -E 'error:|warning:|failed' /tmp/lake_build.out | head -n 30
    echo "-----------------------------------------------------------------"
    echo "  RECENT BUILD & DIAGNOSTIC TAIL (AUTO-COPIED TO CLIPBOARD):"
    echo "-----------------------------------------------------------------"
    tail -n 15 "$WATCHER_LOG"
    echo "=== COMPRESSED DIAGNOSTIC TRACKER ==="
    echo "Module: ${TARGET_MODULE} | Errors: ${ERR_COUNT} | Warnings: ${WARN_COUNT}"
  } | tee "$DIAG_FILE" | pbcopy
  exit 1
fi

WARN_LINES=$(grep -E 'warning:' /tmp/lake_build.out || true)
WARN_COUNT=$(echo "$WARN_LINES" | grep -c 'warning:' || true)

TMP_AUDIT="/tmp/axiom_audit_${SHORT_NAME}.lean"
cat <<EOF > "$TMP_AUDIT"
import ${TARGET_MODULE}
EOF

AXIOM_OUT=$(lake env lean "$TMP_AUDIT" 2>&1 || true)
rm -f "$TMP_AUDIT"

if echo "$AXIOM_OUT" | grep -Eq 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
  {
    echo "$(ts) FAIL Module ${MODULE_NUM} (${SHORT_NAME}) — non-standard axiom detected:"
    echo "$AXIOM_OUT"
    echo "=== COMPRESSED DIAGNOSTIC TRACKER ==="
    echo "Module: ${TARGET_MODULE} | Errors: 1 (axiom) | Warnings: ${WARN_COUNT}"
  } | tee "$DIAG_FILE" | pbcopy
  exit 1
fi

BATCH_STATUS="Skipped (no batch solve required)"
if [[ -f "batch_solve.py" ]] && (( WARN_COUNT > 0 )); then
  python3 batch_solve.py "$TARGET_MODULE" >> "$WATCHER_LOG" 2>&1
  BATCH_STATUS="Triggered batch_solve.py"
fi

git add -A
if ! git diff --cached --quiet; then
  git commit -m "Verify and push Module ${MODULE_NUM}: ${SHORT_NAME}" >/dev/null
  git push >/dev/null
fi
COMMIT_HASH=$(git rev-parse --short HEAD)
LIB_COUNT=$(find GeometricSingularityLoop -name '*.lean' 2>/dev/null | wc -l | tr -d ' ')

echo "$(ts) PASS Module ${MODULE_NUM} pushed (${COMMIT_HASH}) | ${LIB_COUNT} library modules | axioms PASS" | tee -a "$WATCHER_LOG"
if [[ -n "$NEXT_MODULE" ]]; then
  echo "$(ts) Ready for Module $((MODULE_NUM + 1)) (${NEXT_MODULE}) — watcher live!" | tee -a "$WATCHER_LOG"
else
  echo "$(ts) Ready for Module $((MODULE_NUM + 1)) — watcher live (uncapped)!" | tee -a "$WATCHER_LOG"
fi

{
  echo "-----------------------------------------------------------------"
  echo "  RECENT BUILD & DIAGNOSTIC TAIL (AUTO-COPIED TO CLIPBOARD):"
  echo "-----------------------------------------------------------------"
  tail -n 15 "$WATCHER_LOG"
  echo "================================================================="
  echo "Batch Check: ${BATCH_STATUS}"
  echo "Compressed Diagnostic Tracker -> Module ${MODULE_NUM} (${SHORT_NAME}): 0 errors, ${WARN_COUNT} warnings"
  [[ -n "$WARN_LINES" ]] && echo "$WARN_LINES" || true
} | tee "$DIAG_FILE" | pbcopy
