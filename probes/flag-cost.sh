#!/usr/bin/env bash
# File: probes/flag-cost.sh
#
# What a pragma flag (such as --call-by-name) costs where the library
# computes, in one of two modes, as follows:
#
#   probes/flag-cost.sh FLAG MODULE...
#     For each module, given by its dotted name, two copies in a temporary
#     tree, renamed so that they do not clash with the library's own, one of
#     them with FLAG added to its pragma.  Each copy is checked from a
#     removed interface, alternating, RUNS times (default 2), after one
#     untimed check of the copy without the flag that builds its imports.
#
#   probes/flag-cost.sh FLAG --library
#     Two copies of src/, one with FLAG added to the pragma of every module,
#     and `make check` in each from an empty build, alternating, RUNS times,
#     with --profile=modules.
#
# The flag goes in the pragma, never on the command line: there it makes
# Agda check the standard library again, which fails in the Nix store.
# Every check is pinned to core CORE (default 2) and runs under a heap cap
# (8 GB for a module; the Makefile's for the library) and a timeout of
# TIMEOUT seconds (default 600 for a module, 3600 for the library).  Run it
# from the root of a checkout, inside `nix develop`, after `make check`.
# The logs stay in LOGDIR (default: a new temporary directory, printed at
# the end); the copies are removed.

set -u

flag=${1:?usage: probes/flag-cost.sh FLAG (MODULE... | --library)}
shift
[ $# -gt 0 ] || { echo "usage: probes/flag-cost.sh FLAG (MODULE... | --library)" >&2; exit 2; }
[ -f agda-algebras.agda-lib ] || { echo "run from the root of a checkout" >&2; exit 2; }

root=$(pwd)
core=${CORE:-2}
runs=${RUNS:-2}
agda=${AGDA:-$root/.agda/bin/agda}
logdir=${LOGDIR:-$(mktemp -d)}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$logdir"

# The power state (1 is mains power), the time, and the load, for the record.
stamp() {
  echo "power=$(cat /sys/class/power_supply/AC*/online 2>/dev/null) date=$(date -Is) load=$(cut -d' ' -f1-3 /proc/loadavg)"
}

# Add the flag to the first OPTIONS pragma of each file given.
add_flag() {
  sed -i -E "0,/^\{-# OPTIONS (.*) #-\}/s//{-# OPTIONS \1 $flag #-}/" "$@"
}

# One timed run: LOG, then the command, from the current directory.
timed() {
  local log=$1; shift
  stamp > "$log"
  /usr/bin/time -f 'time %U s user, %e s wall, %M KB peak' "$@" >> "$log" 2>&1
  echo "exit=$?" >> "$log"
  echo "$(basename "$log" .log): $(grep -E '^time|^exit' "$log" | tr '\n' ' ')"
}

# A copy of src/ under DIR, with its own library registry and agda wrapper,
# so that its modules resolve to the copy and not to this checkout.
make_tree() {
  local dir=$1
  mkdir -p "$dir/.agda/bin"
  cp -r src Makefile agda-algebras.agda-lib "$dir/"
  rm -f "$dir/src/Everything.agda" "$dir/src/EverythingLegacy.agda"
  { grep -v 'agda-algebras.agda-lib$' .agda/libraries; echo "$dir/agda-algebras.agda-lib"; } \
    > "$dir/.agda/libraries"
  sed "s|$root/.agda/libraries|$dir/.agda/libraries|" .agda/bin/agda > "$dir/.agda/bin/agda"
  chmod +x "$dir/.agda/bin/agda"
}

echo "start $(stamp) flag=$flag core=$core runs=$runs"

if [ "$1" = "--library" ]; then
  timeout_s=${TIMEOUT:-3600}
  make_tree "$work/without"
  make_tree "$work/with"
  mapfile -t files < <(find "$work/with/src" \( -name '*.lagda.md' -o -name '*.agda' \))
  add_flag "${files[@]}"
  echo "flag added to $(grep -l -E "^\{-# OPTIONS .* $flag #-\}" "${files[@]}" | wc -l) of ${#files[@]} files"
  for r in $(seq 1 "$runs"); do
    for v in without with; do
      rm -rf "$work/$v/_build"
      ( cd "$work/$v" && timed "$logdir/library-$v-$r.log" \
          timeout "$timeout_s" taskset -c "$core" \
          make check AGDA="$work/$v/.agda/bin/agda" AGDA_OPTS=--profile=modules )
    done
  done
else
  timeout_s=${TIMEOUT:-600}
  mkdir -p "$work/src/Without" "$work/src/With"
  names=()
  for m in "$@"; do
    rel=src/${m//.//}
    if [ -f "$rel.lagda.md" ]; then ext=.lagda.md; elif [ -f "$rel.agda" ]; then ext=.agda; else
      echo "no module $m under src/" >&2; exit 2; fi
    short=${m//./_}
    for v in Without With; do
      sed "s|^module $m where|module $v.$short where|" "$rel$ext" > "$work/src/$v/$short$ext"
    done
    add_flag "$work/src/With/$short$ext"
    names+=("$short$ext")
  done
  # The command that checks copy V of module N, after removing its interface.
  copy_cmd=(timeout "$timeout_s" taskset -c "$core" "$agda" +RTS -M8G -RTS -i "$work/src")
  for n in "${names[@]}"; do
    ( cd "$work" && "${copy_cmd[@]}" "$work/src/Without/$n" > "$logdir/warm-${n%%.*}.log" 2>&1 )
  done
  echo "warm $(stamp)"
  for r in $(seq 1 "$runs"); do
    for n in "${names[@]}"; do
      for v in Without With; do
        find "$work" -path "*/$v/${n%%.*}.agdai" -delete
        ( cd "$work" && timed "$logdir/${n%%.*}-$v-$r.log" "${copy_cmd[@]}" "$work/src/$v/$n" )
      done
    done
  done
fi

echo "end $(stamp)"
echo "logs: $logdir"
