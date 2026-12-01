# A counterexample to two-value pruning

In a 93-input sorting network, the two largest values can meet at most 15 distinct comparators, for every placement of those values. Some placements meet exactly 15. Van Voorhis's tree minimum at 93 is 32,832, so equation (12) of the 1972 chapter would require a placement that meets at least 16. This particular network disproves the universal lower bound. [Original chapter](https://doi.org/10.1007/978-1-4684-2001-2_12)

The [paper](paper.pdf) gives a 13-input construction, three tournament joins, the final comparison tree, and a certificate covering every 93-leaf binary tree. The [LaTeX source](paper/main.tex) is self-contained.

## Check the proof

The project uses Lean 4.36.0 and its standard library. From the repository root, run

```sh
lake build
lake env lean Audit.lean
python examples/verify.py
```

The Python program independently constructs the comparator list, replays all 8,556 ordered input pairs, and computes the tree minimum by exact height. The Lean proof uses an explicit 183-gate selector and an additional 4,095-gate sorting suffix.

| Claim | Lean declaration |
|---|---|
| Negation of the original universal bound | [`Pruning.not_vanVoorhisBound`](Pruning/Counterexample.lean) |
| The explicit network sorts, has budget 15, and attains that budget | [`sorter93_correct`, `sorter93_budget`, `sorter93_attains`](Pruning/Counterexample.lean) |
| Tree lower bound and attaining tree | [`tree93_weight_ge`, `tree93_weight_attained`](Pruning/TreeBound.lean) |
| Physical comparator count from two tracked input positions | [`pairRun_correct`](Pruning/PairRun.lean) |
| Sorting arbitrary linearly ordered keys, including ties | [`sorts_linear_order`](Pruning/OrderTransfer.lean) |

The [verification report](AUDIT.md) describes the independent checks. The [MIT license](LICENSE) covers the code and build documentation. Copyright in the manuscript and PDF remains with the author. No arXiv submission has been made for this release.
