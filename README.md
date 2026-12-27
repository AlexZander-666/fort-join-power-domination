# Fault-tolerant power domination on joins and P4-sparse graphs

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Version 1.0.0 · [Paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof map](COVERAGE.md) · [Reproduction](VERIFY.md)

If a graph is built by joining two parts, which sensor placements still work after up to k failures? A table keeps the placement size and two minimum sensor counts for the same placement. On the complete join the test reduces to three inequalities. On a supplied P₄-sparse decomposition the same information, together with the size and universal-vertex flag of a spider head, gives an explicit algorithm for binary k. It returns a minimum set of original vertex labels or reports infeasibility.

The algorithm uses O(L + N¹⁸ log² N) bit time and O(N³ log N) working bits for N = n+2 and L input bits. These are conservative worst-case bounds in a charged random-access model. The general join formula permits expensive initial factor tables. The tree result assumes a valid input decomposition. See [Digrazia, Lucci and Tolomei, Section 6](https://arxiv.org/abs/2612.39908v1) for the context.

## Fixed proof and verification records

[Statements at S](https://github.com/AlexZander-666/fort-join-power-domination/blob/edcc87e79df49f1aaba4ac195ca3b6cbd9a98951/lean/Contract.lean) · [Proofs at S](https://github.com/AlexZander-666/fort-join-power-domination/blob/edcc87e79df49f1aaba4ac195ca3b6cbd9a98951/lean/Release.lean) · [Verification at V](https://github.com/AlexZander-666/fort-join-power-domination/blob/ba275226fe7c65b5d7d1cfcc65409e4d2f1ef82f/evidence/run.json) · [Types and axioms](https://github.com/AlexZander-666/fort-join-power-domination/blob/ba275226fe7c65b5d7d1cfcc65409e4d2f1ef82f/evidence/audit.log) · [Kernel replay](https://github.com/AlexZander-666/fort-join-power-domination/blob/ba275226fe7c65b5d7d1cfcc65409e4d2f1ef82f/evidence/kernel.log)

### factor-formula

`Placement.join_claim` proves `Placement.JoinClaim`. For any two nonempty finite simple factors and their exact single-placement profile tables, every size d and budget k admit a robust placement of size d on the complete join exactly when some pair of records has total d and satisfies the three strict inequalities of goodPair.

### tree-algorithm

`Placement.tree_claim` proves `Placement.TreeClaim`. For every supplied valid nonempty decomposition, adjacency-preserving and reflecting relabeling onto a finite simple graph, and binary budget string, a metered execution attains an optimal placement in the original labels or certifies infeasibility within the stated bit charges.

### execution-bounds

`Placement.every_run` proves `Placement.EveryRun`. Every execution in the specified abstract word model for this tree, labeling and input is correct and has time charge at most L + (1 + 77 N^18) W^2 and space charge at most 14 N^3 W, with N = n + 2 and W = floor(log2 N) + 1.

## Authorship and license

Xiaojuan Luo is the corresponding author. Bowen Zuo provided the ideas, decisions and methods. AI assisted with coding and related work. The [software license](LICENSE) is Apache-2.0. The [paper and source](paper/README.md) are licensed under CC BY 4.0. The verification concerns the mathematical model. It does not certify the Python runtime.
