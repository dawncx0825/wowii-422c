# Written on the Wall II, Conjecture 422c is false

A Lean 4 / Mathlib proof that Graffiti.pc conjecture 422c from *Written on the Wall II* fails,
using Zixuan He's 162-vertex counterexample (doi:10.5281/zenodo.24670208).

- `Challenge.lean`: the statement, copied from google-deepmind/formal-conjectures
  (`WrittenOnTheWallII/GraphConjecture422c.lean`), with `sorry`.
- `Solution.lean`: the same statement, proved.
- `WOWII422c/Proof.lean`: the graph and the proof.

The graph: two copies of K₉ joined completely to each other, with eight pendant vertices on every
clique vertex. Every degree exceeds 81 = n/2, so `A = ∅`; the maximum degree is 97, so the
right-hand side is `0 + 2 * (97 / 3) = 64`; and the independent domination number is 65.

Build with `lake exe cache get && lake build`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
