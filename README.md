# Fault-tolerant power domination on joins and P4-sparse graphs

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

Version 1.0.1 · [Paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Proof map](COVERAGE.md) · [Reproduction](VERIFY.md) · [Version history](CHANGELOG.md)

If a graph is built by joining two parts, which sensor placements still work after up to k failures? A table keeps the placement size and two minimum sensor counts for the same placement. On the complete join the test reduces to three inequalities. On a supplied P₄-sparse decomposition the same information, together with the size and universal-vertex flag of a spider head, gives an explicit algorithm for binary k. It returns a minimum set of original vertex labels or reports infeasibility.

The algorithm uses O(L + N¹⁸ log² N) bit time and O(N³ log N) working bits for N = n+2 and L input bits. These are conservative worst-case bounds in a charged random-access model. The general join formula permits expensive initial factor tables. The tree result assumes a valid input decomposition. See [Digrazia, Lucci and Tolomei, Section 6](https://arxiv.org/abs/2612.39908v1) for the context.

## Relation to Stone’s results

[Stone’s join formula, Eq. (2)](https://github.com/blakestone-x/math/blob/bd6238bac4c51a06fd8c91b0a1a0931a888b1f1d/Graph-Theory/Digrazia-Lucci-Tolomei-All-Budget-Fault-Tolerant-Power-Domination-20261226/manuscript.md) gives the same feasible sizes as Theorem 3. For fixed counts on the two sides, a placement meeting the restricted demand bounds the minimum size needed on that side. Conversely, one can add vertices to a minimum placement until it reaches the prescribed count without decreasing any neighborhood intersection. Apply this on both sides and retain the total demand of k + 1. Section 4 also gives an algorithm for a variable budget and recovers an optimal placement from a supplied decomposition.

[Stone’s later note](https://github.com/blakestone-x/math/blob/0c699770c3dc93bfdd73b24be15e05737e8ad7e9/Graph-Theory/Digrazia-Lucci-Tolomei-AllBudgetPowerDomination-OutputLinearProfileDP-20261229/manuscript.tex) gives an O(nQ) bound in word operations for profiles through demand Q and recovery at a chosen feasible demand. Its [Lean supplement](https://github.com/blakestone-x/math/blob/0c699770c3dc93bfdd73b24be15e05737e8ad7e9/Graph-Theory/Digrazia-Lucci-Tolomei-AllBudgetPowerDomination-OutputLinearProfileDP-20261229/lean/README.md) treats numerical join conditions, selection and scan pointers. Our Lean statements connect graph propagation to the records, recover original vertex labels and bound the bit charges of every execution in the specified model. The two bounds use different cost measures.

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
