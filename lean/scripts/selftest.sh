#!/usr/bin/env bash
# Test the environment and the audit itself: valid fixtures must pass and each forbidden one fail.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v lake >/dev/null || export PATH="$HOME/.elan/bin:$PATH"
work=$(mktemp -d)
trap 'pkill -P $$ || true; rm -rf "$work"' EXIT
mkdir "$work/Fixture"

[ "$(lake env lean --version | sed -E 's/.*version ([0-9.]+).*/\1/')" = 4.36.0 ]
[ "$(git -C .lake/packages/mathlib describe --tags --exact-match)" = v4.36.0 ]

fixture() { cat > "$work/Fixture/$1.lean"; }
fixture Good <<'L'
theorem Fixture.good (p : Prop) : p ∨ ¬p := Classical.em p
L
fixture Sorry <<'L'
theorem Fixture.bad : 1 = 2 := sorry
L
fixture Axiom <<'L'
axiom Fixture.unused : 1 = 2
L
fixture Native <<'L'
theorem Fixture.bad : 2 ^ 10 = 1024 := by native_decide
L
fixture Private <<'L'
module
private theorem Fixture.hidden : 1 = 2 := sorry
public theorem Fixture.bad : 1 = 2 := Fixture.hidden
L
fixture Indirect <<'L'
import Fixture.Sorry
theorem Fixture.indirect : 1 = 2 := Fixture.bad
L
fixture Kernel <<'L'
import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl {
  name := `Fixture.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
L

run() { LEAN_PATH="$path:$work" "$@"; }
path=$(lake env printenv LEAN_PATH)
lean=$(lake env which lean)
LEAN_PATH="$path" "$lean" scripts/tests/Smoke.lean & smoke=$!
audit() { run "$lean" --run scripts/Audit.lean Fixture "Fixture.$1"; }
replay() { run "$lean" --run scripts/Replay.lean "Fixture.$1"; }

compile() {
  (cd "$work" && LEAN_PATH="$path:$work" "$lean" -R "$work" "Fixture/$1.lean" \
    -o "Fixture/$1.olean" -i "Fixture/$1.ilean") >"$work/$1.build" 2>&1 ||
    { cat "$work/$1.build"; echo "Fixture $1 does not compile" >&2; return 1; }
}
expect_success() { # FIXTURE
  { audit "$1" && replay "$1"; } >"$work/$1.log" 2>&1 ||
    { cat "$work/$1.log"; echo "$1 was rejected" >&2; return 1; }
  echo "ok: accepted $1"
}
expect_failure() { # FIXTURE PATTERN COMMAND...
  local name=$1 pattern=$2; shift 2
  if "$@" >"$work/$name.log" 2>&1; then echo "$name was accepted" >&2; return 1; fi
  grep -q -- "$pattern" "$work/$name.log" ||
    { cat "$work/$name.log"; echo "$name: wrong error" >&2; return 1; }
  echo "ok: rejected $name"
}
# Run the jobs started since the last call to completion; fail if one of them failed.
jobs=()
finish() {
  local failed=0 job
  for job in "${jobs[@]}"; do wait "$job" || failed=1; done
  jobs=()
  [ $failed -eq 0 ]
}

for name in Good Sorry Axiom Native Private Kernel; do compile $name & jobs+=($!); done
finish
compile Indirect
expect_success Good & jobs+=($!)
expect_failure Sorry 'Fixture.bad: unexpected axioms \[sorryAx\]' audit Sorry & jobs+=($!)
expect_failure Axiom 'Fixture.unused: unexpected axioms \[Fixture.unused\]' audit Axiom & jobs+=($!)
expect_failure Native 'Fixture.bad: unexpected axioms' audit Native & jobs+=($!)
finish
expect_failure Private 'Fixture.bad: unexpected axioms \[sorryAx\]' audit Private & jobs+=($!)
expect_failure Indirect 'Fixture.indirect: unexpected axioms \[sorryAx\]' audit Indirect & jobs+=($!)
expect_failure Kernel 'Kernel replay of Fixture.Kernel failed' replay Kernel & jobs+=($!)
finish
wait $smoke
echo "ok: mathlib smoke test"
