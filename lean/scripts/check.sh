#!/usr/bin/env bash
# Build modules of the library, audit their axioms and replay their proofs in the kernel.
#   scripts/check.sh [--list] LinearFiber.Foo...   check the given modules
#   scripts/check.sh [--list] --all                check the whole library
# --list prints the axioms of each public theorem.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
command -v lake >/dev/null || export PATH="$HOME/.elan/bin:$PATH"

usage() { sed -n '2,5s/^# \{0,1\}//p' "$0" >&2; exit 2; }
list=() all=false modules=()
for arg in "$@"; do
  case "$arg" in
    --list) list=(--list) ;;
    --all) all=true ;;
    LinearFiber|LinearFiber.*) modules+=("$arg") ;;
    *) usage ;;
  esac
done

if $all; then
  [ ${#modules[@]} -eq 0 ] || usage
  modules=(LinearFiber)
  missing=0
  if [ -d LinearFiber ]; then
    while IFS= read -r file; do
      module=${file%.lean}
      module=${module//\//.}
      modules+=("$module")
      if ! grep -qE "^(public )?import ${module//./\\.}[[:space:]]*$" LinearFiber.lean; then
        echo "LinearFiber.lean does not import $module" >&2
        missing=1
      fi
    done < <(find LinearFiber -name '*.lean' | sort)
  fi
  [ $missing -eq 0 ] || exit 1
fi
[ ${#modules[@]} -gt 0 ] || usage

lake build "${modules[@]}"
lake env lean --run scripts/Audit.lean ${list[@]+"${list[@]}"} LinearFiber "${modules[@]}"
# One process per module, at most four at a time.
printf '%s\n' "${modules[@]}" | sort -u | xargs -P 4 -n 1 lake env lean --run scripts/Replay.lean
