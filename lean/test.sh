#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
cd "$base/$1"
source "$base/env.sh"
sha256sum --check --quiet inputs.sha256
cat > Positive.lean <<'LEAN'
import Release
open Placement
example : JoinClaim := join_claim
example : TreeClaim := tree_claim
example : EveryRun := every_run
example : (Row.union ⟨0,some 0,none⟩ ⟨1,some 1,none⟩).many = some 1 := by decide
example : field none ≠ field (some 0) := by decide
example : parse 2 0 [false,true,false,true] = 2 := by decide
LEAN
lean -j1 -DwarningAsError=true Positive.lean
sed '6s/ = some 1/ = none/' Positive.lean > Negative.lean
if lean -j1 Negative.lean > negative.log 2>&1; then exit 1; else test "$?" = 1; fi
test "$(grep -c 'error:' negative.log)" = 1
grep -q '^Negative.lean:6:.*error:.*decide' negative.log
grep -q false negative.log
echo 'PASS contracts, boundaries, rejection of false union entry'
