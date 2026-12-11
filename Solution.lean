/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOWII422c.Proof

/-! # Proved solution

The statement of `Challenge.lean`, proved from the explicit 162-vertex graph in
`WOWII422c/Proof.lean`. -/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture422c

open SimpleGraph

open scoped Classical in
/--
WOWII Conjecture 422c claims that for a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[A]) + 2 \left\lfloor \frac{\Delta(G[V - A])}{3} \right\rfloor,$$
where $i(G)$ is the independent domination number, $\alpha(H)$ is the independence number of
$H$, $A$ is the set of vertices of degree at most $n/2$, and $\Delta(H)$ is the maximum degree
of $H$ ($0$ when $H$ has no vertices). This statement says that the conjecture is false.
-/
theorem conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) :=
  WOWII422c.not_conjecture422c

end WrittenOnTheWallII.GraphConjecture422c
