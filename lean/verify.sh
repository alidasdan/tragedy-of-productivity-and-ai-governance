#!/usr/bin/env bash
# =============================================================================
#  verify.sh -- build the Lean 4 formalization of the theoretical results of
#  the paper and check which axioms the proofs depend on.
#
#  Usage:   ./verify.sh           build (reusing earlier build results), then check
#           ./verify.sh --clean   delete the build results first and rebuild
#                                 everything from the sources
#
#  Override the tool location if yours differs:
#           LAKE=/path/to/lake ./verify.sh
#
#  Exit status is 0 only if
#    1. the library builds with no error and no warning (Lean warns about any
#       proof that contains `sorry`);
#    2. every theorem listed with `#print axioms` in the root file depends on
#       no axiom other than Lean's three standard ones;
#    3. no source file declares an axiom; and
#    4. the axiom check of step 2 flags a planted `sorry` and a planted axiom.
#  The output of each step is kept in logs/.
# =============================================================================
set -uo pipefail
cd "$(dirname "$0")"

# The library: its root file is $LIB.lean and its modules are in $LIB/.
LIB=Tragedy
# The only axioms a proof may depend on (Lean's standard logical foundations).
STANDARD="propext Classical.choice Quot.sound"

# Lake: $LAKE if set, else "lake" on the PATH, else ~/.elan/bin/lake.
if [ -z "${LAKE:-}" ]; then
  if command -v lake >/dev/null 2>&1; then LAKE=lake
  elif [ -x "$HOME/.elan/bin/lake" ]; then LAKE="$HOME/.elan/bin/lake"
  else LAKE=lake
  fi
fi
CLEAN=0
case "${1:-}" in
  "") ;;
  --clean) CLEAN=1 ;;
  *) echo "usage: ./verify.sh [--clean]"; exit 2 ;;
esac

LOGS=logs
mkdir -p "$LOGS"

pass=0; fail=0
ok()  { printf '  PASS  %s\n' "$1"; pass=$((pass+1)); }
bad() { printf '  FAIL  %s\n' "$1"; fail=$((fail+1)); }

# The reports of `#print axioms` in a log, on one line each even if Lean
# wrapped them.  A report is either
#   'Name' depends on axioms: [a, b, c]     or
#   'Name' does not depend on any axioms
flatten()  { tr '\n' ' ' < "$1" | tr -s ' '; }
# Number of reports in a log.
reports()  { flatten "$1" | grep -oE "depends on axioms:|does not depend on any axioms" | wc -l | tr -d ' '; }
# Every axiom named in a log, one per line, without repetition.
axioms()   { flatten "$1" | grep -oE "depends on axioms: \[[^]]*\]" \
               | sed -E 's/^[^[]*\[//; s/\]$//' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | sort -u; }
# The axioms named in a log that are not standard ones.
nonstandard() {
  local a s found
  for a in $(axioms "$1"); do
    found=0
    for s in $STANDARD; do [ "$a" = "$s" ] && found=1; done
    [ "$found" -eq 0 ] && echo "$a"
  done
  return 0
}

if ! command -v "$LAKE" >/dev/null 2>&1; then
  echo "lake not found ('$LAKE') -- install elan (https://github.com/leanprover/elan) or set LAKE=/path/to/lake"
  exit 2
fi
echo "Lean: $("$LAKE" env lean --version 2>&1 | head -1)"
echo "Lake: $("$LAKE" --version 2>&1 | head -1)"

echo
echo "1. Build"
# Passes only if Lake exits with status 0, reports a successful build, and
# prints no error and no warning.
if [ "$CLEAN" -eq 1 ]; then
  "$LAKE" clean > "$LOGS/clean.log" 2>&1 || { bad "lake clean -- see $LOGS/clean.log"; }
fi
"$LAKE" build > "$LOGS/build.log" 2>&1; rc=$?
nwarn=$(grep -cE "^warning:" "$LOGS/build.log")
nerr=$(grep -cE "^error:" "$LOGS/build.log")
if [ "$rc" -eq 0 ] && grep -q "Build completed successfully" "$LOGS/build.log" \
   && [ "$nwarn" -eq 0 ] && [ "$nerr" -eq 0 ]; then
  ok "$(grep "Build completed successfully" "$LOGS/build.log" | tail -1 | sed 's/\.$//'), 0 errors, 0 warnings"
else
  bad "lake build -- exit $rc; $nerr errors, $nwarn warnings; see $LOGS/build.log"
  grep -E "^(error|warning):" "$LOGS/build.log" | head -5
fi

echo
echo "2. Axioms that the listed theorems depend on"
# The root file ends with one `#print axioms` command per theorem.  It is
# checked again here, on its own, so that the report does not depend on what
# an earlier build left behind.  Passes only if Lean exits with status 0 and
# prints no error or warning, there is one report per command, and no report
# names an axiom other than the standard ones (`sorryAx`, which stands for
# `sorry`, is not one of them).
ncmd=$(grep -cE '^#print axioms ' "$LIB.lean")
"$LAKE" env lean "$LIB.lean" > "$LOGS/axioms.log" 2>&1; rc=$?
nrep=$(reports "$LOGS/axioms.log")
extra=$(nonstandard "$LOGS/axioms.log" | tr '\n' ' ' | sed 's/ $//')
if [ "$rc" -eq 0 ] && [ "$ncmd" -gt 0 ] && [ "$nrep" -eq "$ncmd" ] && [ -z "$extra" ] \
   && ! grep -qE "(^|: )(error|warning):" "$LOGS/axioms.log"; then
  ok "$nrep of $ncmd theorems: only standard axioms ($(axioms "$LOGS/axioms.log" | tr '\n' ' ' | sed 's/ $//; s/ /, /g'))"
else
  bad "exit $rc; $nrep reports for $ncmd commands; other axioms: ${extra:-none}; see $LOGS/axioms.log"
fi

echo
echo "3. Axiom declarations in the sources"
# Step 2 covers the listed theorems; this covers every file: none may declare
# an axiom at all.
decl=$(grep -nE '^[[:space:]]*((private|protected|noncomputable|unsafe)[[:space:]]+)*axiom[[:space:]]' \
         "$LIB.lean" "$LIB"/*.lean)
nfiles=$(ls "$LIB.lean" "$LIB"/*.lean | wc -l | tr -d ' ')
if [ -z "$decl" ]; then
  ok "$nfiles source files: no axiom declared"
else
  bad "axiom declared:"; echo "$decl" | head -5
fi

echo
echo "4. Control (the check of step 2 must flag a planted sorry and a planted axiom)"
# A file with one proof by `sorry` and one proof from a false axiom goes
# through the same check.  If the check did not name both, step 2 would prove
# nothing.
tmp=$(mktemp -d "${TMPDIR:-/tmp}/lean-control.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Control.lean" <<'EOF'
theorem planted_sorry : (1 : Nat) = 2 := sorry
axiom planted_axiom : (1 : Nat) = 2
theorem uses_planted_axiom : (1 : Nat) = 2 := planted_axiom
#print axioms planted_sorry
#print axioms uses_planted_axiom
EOF
"$LAKE" env lean "$tmp/Control.lean" > "$LOGS/control.log" 2>&1
flagged=$(nonstandard "$LOGS/control.log" | tr '\n' ' ')
if grep -qw "sorryAx" <<<"$flagged" && grep -qw "planted_axiom" <<<"$flagged"; then
  ok "flagged: $(sed 's/ $//; s/ /, /g' <<<"$flagged")"
else
  bad "the check flagged only: ${flagged:-nothing}; see $LOGS/control.log"
fi

echo
printf '%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" -eq 0 ]
