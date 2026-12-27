# Only use dependencies named by the revision lock.
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export TMPDIR="$PWD/tmp"
export LEAN_PATH="$PWD/build"
DEPS=${DEPS:-"$(dirname "${BASH_SOURCE[0]}")/.lake/packages"}
while read -r name revision; do
  test "$name" != Lean || continue
  test "$(git -C "$DEPS/$name" rev-parse HEAD)" = "$revision" || exit 3
  if test "$name" = Cli && ! test -d "$DEPS/$name/.lake/build/lib/lean"; then continue; fi
  test -d "$DEPS/$name/.lake/build/lib/lean" || exit 4
  export LEAN_PATH="$LEAN_PATH:$DEPS/$name/.lake/build/lib/lean"
done < "$(dirname "${BASH_SOURCE[0]}")/versions.txt"
