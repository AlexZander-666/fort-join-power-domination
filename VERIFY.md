# Reproducing the results

The input is a valid decomposition with an explicit bijection to vertex labels. The proof also treats the join of two arbitrary nonempty factors. Graph recognition is outside the problem.

## Formal check

Use Lean 4.33.1 with elan, Git, Python 3.10 or later, GNU time and Bash. From the lean directory prepare the dependencies pinned by lake-manifest.json. For a new checkout, run `lake exe cache get` with network access. A prepared package directory can instead be specified by its absolute path in DEPS. Its nine Git checkouts and prebuilt artifacts are trusted upstream inputs. Their revisions are checked. Cli is a tool dependency and its compiled library may be absent. The checker does not rebuild Mathlib or certify the provenance of its binaries.

Run `python3 -IB -Werror verify.py` in lean. The first line reports a fresh directory name. Supply that name to `bash test.sh` in the same directory. The script compiles the project modules in order with one thread, checks all explicitly named declarations, and replays each project module with leanchecker against its imports. The negative example must fail at exactly the altered entry. For interactive use, run `lake build` with dependencies under .lake/packages. Import Release to access the complete development.

## Numerical checks

From examples run the following commands with Python 3.12 and the standard library.

```sh
python3 -IB -Werror first_check.py
python3 -IB -Werror controls.py
python3 -IB -Werror solver_check.py
python3 -IB -Werror join_check.py
python3 -IB solver.py < example.json
python3 -IB solver.py < spider.json
python3 -IB join_solver.py < join.json
```

The tree is encoded in postfix order. A vertex pushes a leaf. A binary operation pops two subtrees. A spider takes two equally long name lists in matching order and a flag for whether to pop a head. Every name must be distinct. The failure budget is a binary string. The join interface enumerates placements in arbitrary input factors, which can take exponential time. The Python code illustrates the mathematics. The proven cost model does not cover Python object allocation or interpreter performance.
