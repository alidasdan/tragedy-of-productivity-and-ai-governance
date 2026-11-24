#!/usr/bin/env bash
# =============================================================================
#  verify.sh -- run every Dafny check for the theoretical results of
#  the paper.
#
#  Usage:   ./verify.sh            normal run
#           ./verify.sh --strict   also check every assertion in isolation
#
#  Override the tool location if yours differs:
#           DAFNY=/path/to/dafny ./verify.sh
#
#  Exit status is 0 only if every proof file verifies with 0 errors and no
#  time-out AND every negative control is rejected.
# =============================================================================
set -uo pipefail
cd "$(dirname "$0")"

# Directory that holds the .dfy files, relative to this script.
SRC=src

# Dafny: $DAFNY if set, else "dafny" on the PATH, else ~/dafny/dafny.
if [ -z "${DAFNY:-}" ]; then
  if command -v dafny >/dev/null 2>&1; then DAFNY=dafny
  elif [ -x "$HOME/dafny/dafny" ]; then DAFNY="$HOME/dafny/dafny"
  else DAFNY=dafny
  fi
fi
STRICT=0
[ "${1:-}" = "--strict" ] && STRICT=1

FILES="Games Theorem7cd Repeated PublicMonitoring PerfectMonitoring HarsherPunishment \
ProductivityAlgebra ProductivityModel ProductivityExample ProductivityCorollary Measures \
Witnesses"

LOGS="$PWD/logs"
mkdir -p "$LOGS"
cd "$SRC"

pass=0; fail=0; total=0
ok()  { printf '  PASS  %s\n' "$1"; pass=$((pass+1)); }
bad() { printf '  FAIL  %s\n' "$1"; fail=$((fail+1)); }

if ! command -v "$DAFNY" >/dev/null 2>&1; then
  echo "dafny not found ('$DAFNY') -- put it on the PATH or set DAFNY=/path/to/dafny"; exit 2
fi
echo "Dafny: $("$DAFNY" --version)"
echo
echo "1. Proofs"
# A file passes only if Dafny exits with status 0 and reports 0 errors, no
# time-out and no warning.
for f in $FILES; do
  "$DAFNY" verify "$f.dfy" > "$LOGS/$f.log" 2>&1; rc=$?
  line=$(grep "Dafny program verifier finished" "$LOGS/$f.log" | tail -1)
  n=$(grep -oE '[0-9]+ verified' <<<"$line" | grep -oE '[0-9]+')
  if [ "$rc" -eq 0 ] && grep -q ", 0 errors" <<<"$line" && ! grep -q "time out" <<<"$line" \
     && ! grep -q "Warning" "$LOGS/$f.log"; then
    ok "$f.dfy -- $n verified, 0 errors"; total=$((total + n))
  else
    bad "$f.dfy -- exit $rc; ${line:-no result}"; grep -E "Error|Warning" "$LOGS/$f.log" | head -5
  fi
done
echo "  checks verified in total: $total"

if [ "$STRICT" -eq 1 ]; then
  echo
  echo "2. Strict mode (each assertion checked in isolation)"
  for f in $FILES; do
    "$DAFNY" verify --isolate-assertions "$f.dfy" > "$LOGS/$f.strict.log" 2>&1; rc=$?
    line=$(grep "Dafny program verifier finished" "$LOGS/$f.strict.log" | tail -1)
    if [ "$rc" -eq 0 ] && grep -q ", 0 errors" <<<"$line" && ! grep -q "time out" <<<"$line" \
       && ! grep -q "Warning" "$LOGS/$f.strict.log"; then
      ok "$f.dfy -- $(grep -oE '[0-9]+ verified' <<<"$line") (isolated), 0 errors"
    else
      bad "$f.dfy (isolated) -- exit $rc; ${line:-no result}"
      grep -E "Error|Warning" "$LOGS/$f.strict.log" | head -5
    fi
  done
fi

echo
echo "3. Negative controls (every one must be REJECTED with an explicit error)"
# A control counts as rejected only if Dafny reports, for that lemma, that its
# postcondition could not be proved (or an assertion in its body does not
# hold), and reports no other kind of error: a failed precondition or an
# ill-formed expression would mean the control is badly written, not that the
# statement is refuted.  A time-out is inconclusive.  Either case fails the
# check.  The log of each control is kept in logs/.
ncs=$(grep -oE '^lemma (NC[0-9]+_[A-Za-z0-9_]+)' NegativeControls.dfy | awk '{print $2}')
ntot=0; nrej=0; leaked=""; unclear=""
for L in $ncs; do
  ntot=$((ntot+1))
  log="$LOGS/$L.log"
  "$DAFNY" verify --verification-time-limit 120 --filter-symbol "$L" NegativeControls.dfy > "$log" 2>&1; rc=$?
  line=$(grep "Dafny program verifier finished" "$log" | tail -1)
  good=$(grep -cE "^NegativeControls\.dfy\([0-9]+,[0-9]+\): Error: (a postcondition could not be proved|assertion might not hold)" "$log")
  other=$(grep -E "Error" "$log" | grep -vcE "^NegativeControls\.dfy\([0-9]+,[0-9]+\): Error: (a postcondition could not be proved|assertion might not hold)")
  if grep -q "time out" "$log"; then
    unclear="$unclear $L(time-out)"
  elif [ "$rc" -eq 4 ] && [ "$good" -ge 1 ] && [ "$other" -eq 0 ]; then
    nrej=$((nrej+1))
  elif [ "$rc" -eq 0 ] && grep -qE ", 0 errors" <<<"$line" \
       && ! grep -qE "finished with 0 verified" <<<"$line"; then
    leaked="$leaked $L"
  else
    unclear="$unclear $L(exit-$rc)"
  fi
done
if [ "$ntot" -gt 0 ] && [ "$nrej" -eq "$ntot" ]; then
  ok "negative controls: all $ntot rejected (postcondition not provable; no other error; no time-out)"
else
  bad "negative controls: $nrej of $ntot rejected; VERIFIED (must not):${leaked:- none}; inconclusive:${unclear:- none}"
fi

echo
printf '%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
