# Verification of the 93-input counterexample

An independent reviewer cloned proof commit `9f3bda72b2cd9dac1ea5b2f8a3bd1311ce0f0f68` into a clean directory and built all 34 Lake jobs with Lean 4.36.0. The checkout had no compiled library at the start. The proof uses Lean's standard library and the kernel's decision procedure. The Python program is an independent reconstruction of the network and is not an input to the Lean build.

## Mathematical checks

The proof quantifies over every permutation of 93 input ranks. Each comparator contributes one unit when it meets at least one of the two largest ranks. A comparison between the two ranks contributes one unit. The project proves that the ordered positions and costs computed by the finite checker agree with the ordinary run on the values.

The explicit selector sends the two largest values to wires 92 and 91 and has worst cost 15. The sorting suffix compares only wires 0 through 90. Its correctness proof covers every input permutation and establishes equality of the costs before and after completion. A decreasing permutation attains the bound. A separate theorem transports rank sorting to arbitrary linearly ordered keys, including equal keys.

The other side of the inequality ranges over every full binary tree with 93 leaves. The lower bound uses simultaneous structural induction on height and weight and a finite table of split inequalities checked in the kernel. An explicit tree has weight 32,832. These definitions of the tree minimum and network cost are independent.

## Independent replay

The reviewer exported the comparator endpoints from the compiled Lean network and compared them with the Python reconstruction. All 4,278 ordered endpoint pairs matched, including the 4,095 comparisons in the sorting suffix. Of the 8,556 ordered input pairs, 176 meet 14 comparators and 8,380 meet 15. A second tree calculation retained every feasible exact height and found the same minimum.

The formalization was divided between contributors. Each core module received review by an agent who had not written that module, including the sorting completion and rank transfer. The clean checkout passed the following commands.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker Pruning.Counterexample
python examples/verify.py
```

The transitive axioms of `Pruning.not_vanVoorhisBound` are `propext`, `Classical.choice`, and `Quot.sound`. The tree lower bound uses `propext` and `Quot.sound`. Its attaining witness is axiom-free. All ten declarations in the audit use subsets of the three standard axioms. The conclusion gives an upper bound of 15 for the optimum over all 93-input sorters. Determining that optimum exactly is a separate question.
