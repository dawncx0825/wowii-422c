/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A counterexample to Written on the Wall II, Conjecture 422c

E. DeLaVina, *Written on the Wall II, Conjectures of Graffiti.pc*, Conjecture 422c. Zixuan He
refuted it: doi:10.5281/zenodo.24670208. The statement and the definitions it uses are copied from
google-deepmind/formal-conjectures (`WrittenOnTheWallII/GraphConjecture422c.lean`).
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent-dominating set: an independent dominating set with `n` vertices. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: the least size of an independent dominating set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph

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
  sorry

end WrittenOnTheWallII.GraphConjecture422c
