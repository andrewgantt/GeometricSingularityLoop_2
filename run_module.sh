#!/usr/bin/env zsh
set -euo pipefail

MODULE_NUM="${1:?Usage: ./run_module.sh <num> <ModuleName> [NextModuleName] [NextGoal]}"
SHORT_NAME="${2:?Missing ModuleName}"
NEXT_MODULE="${3:-}"
NEXT_GOAL="${4:-}"
TARGET_MODULE="GeometricSingularityLoop.${SHORT_NAME}"
DIAG_FILE="/tmp/gsl_diag_clipboard.txt"
BUILD_LOG="/tmp/lake_batch_build.out"

run_build_audit() {
  lake build "$TARGET_MODULE" > "$BUILD_LOG" 2>&1
}

echo "=== [1/4] Building ${TARGET_MODULE} (Module ${MODULE_NUM}) ==="
BATCH_ACTION="Skipped (clean build)"

if ! run_build_audit; then
  ERR_COUNT=$(grep -c "error:" "$BUILD_LOG" || true)
  WARN_COUNT=$(grep -c "warning:" "$BUILD_LOG" || true)
  echo "Detected ${ERR_COUNT} error(s), ${WARN_COUNT} warning(s). Running batch_solve.py..."
  python3 batch_solve.py "$TARGET_MODULE" "$BUILD_LOG" || true
  BATCH_ACTION="Triggered batch_solve.py (${ERR_COUNT} initial errors)"

  if ! run_build_audit; then
    ERR_COUNT=$(grep -c "error:" "$BUILD_LOG" || true)
    WARN_COUNT=$(grep -c "warning:" "$BUILD_LOG" || true)
    {
      echo "BATCH_SOLVE_RECOVERY_REQUIRED: ${TARGET_MODULE} (Module ${MODULE_NUM})"
      echo "Remaining Errors: ${ERR_COUNT} | Warnings: ${WARN_COUNT}"
      echo "=== COMPRESSED DIAGNOSTIC TRACKER ==="
      grep -E "error:|warning:|failed" "$BUILD_LOG" | head -n 40
    } | tee "$DIAG_FILE" | pbcopy
    echo "ACTION REQUIRED: Antigravity must immediately rewrite full ${SHORT_NAME}.lean and re-run ./run_module.sh."
    exit 1
  fi
fi

echo "=== [2/4] Updating Workspace & Proof Status ==="
lake build
if [[ -f "scripts/update_proof_status.py" ]]; then
  if [[ -n "$NEXT_MODULE" ]]; then
    TARGET_DESC="Module $((MODULE_NUM + 1)) (${NEXT_MODULE})${NEXT_GOAL:+: ${NEXT_GOAL}}"
    python3 scripts/update_proof_status.py --skip-build --next-target "$TARGET_DESC"
  else
    python3 scripts/update_proof_status.py --skip-build
  fi
fi

echo "=== [3/4] Running Axiom Audit, Git Push & Clipboard Telemetry ==="
./verify_and_push.sh "$TARGET_MODULE" "$MODULE_NUM" "$NEXT_MODULE"

echo "=== [4/4] Next Autonomous Trigger ==="
if [[ -n "$NEXT_MODULE" ]]; then
  echo "AUTONOMOUS_NEXT_CUE: Immediately generate Module $((MODULE_NUM + 1)) (${NEXT_MODULE}) — Goal: ${NEXT_GOAL:-Continue roadmap} — and execute ./run_module.sh $((MODULE_NUM + 1)) ${NEXT_MODULE} <Module$((MODULE_NUM + 2))Name> \"<Goal>\" without stopping."
else
  echo "AUTONOMOUS_NEXT_CUE: Determine Module $((MODULE_NUM + 1)) from proof status/roadmap and execute ./run_module.sh immediately without stopping."
fi
