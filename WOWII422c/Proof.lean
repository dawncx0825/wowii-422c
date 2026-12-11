/-
Copyright (c) 2026 An Xiru. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOWII422c.Defs


/-!
# A counterexample to WOWII Conjecture 422c

The graph: two copies (`s : Bool`) of `K₉` (clique vertices `(s, i, none)`), each clique
vertex `(s, i, none)` carrying eight pendant vertices `(s, i, some j)`, and every vertex of one
copy joined to every vertex of the other copy. It has `162` vertices, every degree is `> 81`
(so `A = ∅`), the maximum degree is `97`, and the independent domination number is `65 > 64`.
-/

@[expose] public section

namespace WOWII422c

open SimpleGraph Finset

abbrev V := Bool × Fin 9 × Option (Fin 8)

/-- Adjacency inside one copy: clique edges and pendant edges. -/
def sameAdj (a b : Fin 9 × Option (Fin 8)) : Prop :=
  (a.2 = none ∧ b.2 = none ∧ a.1 ≠ b.1) ∨
  (a.2 = none ∧ b.2 ≠ none ∧ a.1 = b.1) ∨
  (a.2 ≠ none ∧ b.2 = none ∧ a.1 = b.1)

def G : SimpleGraph V where
  Adj x y := x.1 ≠ y.1 ∨ (x.1 = y.1 ∧ sameAdj x.2 y.2)
  symm := ⟨by
    rintro ⟨s, i, a⟩ ⟨t, j, b⟩ h
    simp only [sameAdj] at *
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (Ne.symm h)
    · refine Or.inr ⟨h1.symm, ?_⟩
      rcases h2 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
      · exact Or.inl ⟨h4, h3, Ne.symm h5⟩
      · exact Or.inr (Or.inr ⟨h4, h3, h5.symm⟩)
      · exact Or.inr (Or.inl ⟨h4, h3, h5.symm⟩)⟩
  loopless := ⟨by
    rintro ⟨s, i, a⟩ h
    simp only [sameAdj] at h
    rcases h with h | ⟨-, h⟩
    · exact h rfl
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp_all⟩

instance : DecidableRel G.Adj := fun x y => by
  unfold G sameAdj; infer_instance

lemma adj_iff {x y : V} : G.Adj x y ↔ x.1 ≠ y.1 ∨ (x.1 = y.1 ∧ sameAdj x.2 y.2) := Iff.rfl

lemma adj_of_ne {x y : V} (h : x.1 ≠ y.1) : G.Adj x y := Or.inl h

lemma connected : G.Connected := by
  have : Nonempty V := ⟨(true, 0, none)⟩
  refine Connected.mk fun x y => ?_
  by_cases h : x.1 = y.1
  · -- go through a vertex of the other copy
    let z : V := (!x.1, 0, none)
    have hxz : G.Adj x z := adj_of_ne (by simp [z])
    have hzy : G.Adj z y := adj_of_ne (by simp [z, h])
    exact (hxz.reachable).trans hzy.reachable
  · exact (adj_of_ne h).reachable

/-- The other copy, as a finset. -/
def other (s : Bool) : Finset V := univ.filter fun y => y.1 = !s

lemma card_other (s : Bool) : (other s).card = 81 := by
  cases s <;> decide

lemma other_subset (x : V) : other x.1 ⊆ G.neighborFinset x := by
  intro y hy
  simp only [other, mem_filter, mem_univ, true_and] at hy
  rw [mem_neighborFinset]
  exact adj_of_ne (by rw [hy]; cases x.1 <;> simp)

/-- A vertex of the same copy adjacent to `x`. -/
def buddy (x : V) : V :=
  match x.2.2 with
  | none => (x.1, x.2.1 + 1, none)
  | some _ => (x.1, x.2.1, none)

lemma buddy_adj (x : V) : G.Adj x (buddy x) := by
  obtain ⟨s, i, a⟩ := x
  cases a with
  | none =>
    refine Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
    simp only [buddy]
    intro h
    have : (1 : Fin 9) = 0 := by
      have := congrArg (fun t => t - i) h
      simpa using this.symm
    exact absurd this (by decide)
  | some j =>
    exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)⟩

lemma degree_gt (x : V) : 81 < G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : insert (buddy x) (other x.1) ⊆ G.neighborFinset x := by
    refine insert_subset ?_ (other_subset x)
    rw [mem_neighborFinset]; exact buddy_adj x
  have hnot : buddy x ∉ other x.1 := by
    obtain ⟨s, i, a⟩ := x
    cases a <;> simp [other, buddy]
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_other] at this
  omega

/-- Every neighbour of `x` lies in the other copy or in a 16-element set. -/
def localNbrs (x : V) : Finset V :=
  match x.2.2 with
  | none => (univ.filter fun y : V => y.1 = x.1 ∧ y.2.2 = none ∧ y.2.1 ≠ x.2.1) ∪
            (univ.filter fun y : V => y.1 = x.1 ∧ y.2.2 ≠ none ∧ y.2.1 = x.2.1)
  | some _ => {(x.1, x.2.1, none)}

lemma card_localNbrs (x : V) : (localNbrs x).card ≤ 16 := by
  obtain ⟨s, i, a⟩ := x
  cases a with
  | some j => simp [localNbrs]
  | none =>
    simp only [localNbrs]
    refine (card_union_le _ _).trans ?_
    revert s i; decide

lemma neighborFinset_subset (x : V) : G.neighborFinset x ⊆ other x.1 ∪ localNbrs x := by
  intro y hy
  rw [mem_neighborFinset] at hy
  rw [mem_union]
  rcases hy with h | ⟨h1, h2⟩
  · left
    simp only [other, mem_filter, mem_univ, true_and]
    cases hx : x.1 <;> cases hy : y.1 <;> simp_all
  · right
    obtain ⟨s, i, a⟩ := x
    obtain ⟨t, k, b⟩ := y
    simp only at h1; subst h1
    simp only [sameAdj] at h2
    cases a with
    | none =>
      simp only [localNbrs, mem_union, mem_filter, mem_univ, true_and]
      rcases h2 with ⟨-, h4, h5⟩ | ⟨-, h4, h5⟩ | ⟨h3, -, -⟩
      · left; exact ⟨h4, fun e => h5 e.symm⟩
      · right; exact ⟨h4, h5.symm⟩
      · exact absurd rfl h3
    | some j =>
      simp only [localNbrs, mem_singleton]
      rcases h2 with ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨-, h4, h5⟩
      · simp at h3
      · simp at h3
      · simp_all

lemma degree_le (x : V) : G.degree x ≤ 97 := by
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card (neighborFinset_subset x)).trans ?_
  refine (card_union_le _ _).trans ?_
  rw [card_other]
  have := card_localNbrs x
  omega

/- Independent domination -/

/-- The pendant vertices of the clique vertex `(s, i, none)`. -/
def leaves (s : Bool) (i : Fin 9) : Finset V :=
  univ.filter fun y => y.1 = s ∧ y.2.1 = i ∧ y.2.2 ≠ none

lemma card_leaves (s : Bool) (i : Fin 9) : (leaves s i).card = 8 := by
  revert s i; decide

/-- The block of `(s, i)`: the clique vertex and its leaves. -/
def block (s : Bool) (i : Fin 9) : Finset V :=
  univ.filter fun y => y.1 = s ∧ y.2.1 = i

lemma card_T (s : Bool) (i₀ : Fin 9) :
    (univ.filter fun y : V => y.1 = s ∧ y.2.1 ≠ i₀ ∧ y.2.2 ≠ none).card = 64 := by
  revert s i₀; decide

lemma card_72 (s : Bool) : (univ.filter fun y : V => y.1 = s ∧ y.2.2 ≠ none).card = 72 := by
  revert s; decide

lemma lower_bound (D : Finset V) (hI : G.IsIndepSet (D : Set V))
    (hD : G.IsDominating (D : Set V)) : 65 ≤ D.card := by
  -- pick a vertex of `D` to fix the copy `s`
  have hne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rcases hD (true, 0, none) with h' | ⟨w, hw, -⟩ <;> simp_all
  obtain ⟨x₀, hx₀⟩ := hne
  set s := x₀.1 with hs
  -- every vertex of D lies in copy s
  have hcopy : ∀ y ∈ D, y.1 = s := by
    intro y hy
    by_contra h
    have hadj : G.Adj x₀ y := adj_of_ne (fun e => h (by rw [hs, e]))
    by_cases hxy : x₀ = y
    · exact h (by rw [hs, hxy])
    · exact hI (by exact_mod_cast hx₀) (by exact_mod_cast hy) hxy hadj
  -- for each i: clique vertex in D, or all leaves in D
  have hblock : ∀ i : Fin 9, (s, i, none) ∈ D ∨ leaves s i ⊆ D := by
    intro i
    by_cases hc : (s, i, none) ∈ D
    · exact Or.inl hc
    · right
      intro y hy
      simp only [leaves, mem_filter, mem_univ, true_and] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      rcases hD y with h | ⟨w, hw, hyw⟩
      · exact_mod_cast h
      · exfalso
        have hw' : w ∈ D := by exact_mod_cast hw
        have hws := hcopy w hw'
        obtain ⟨t, k, b⟩ := y
        obtain ⟨t', k', b'⟩ := w
        simp only at hy1 hy2 hy3 hws
        subst hy1 hy2 hws
        rcases hyw with h | ⟨-, h⟩
        · exact h rfl
        · simp only [sameAdj] at h
          rcases h with ⟨h3, -, -⟩ | ⟨h3, -, -⟩ | ⟨-, h4, h5⟩
          · exact hy3 h3
          · exact hy3 h3
          · subst h4; subst h5; exact hc hw'
  -- at most one clique vertex of copy s is in D
  have hone : ∀ i j : Fin 9, (s, i, none) ∈ D → (s, j, none) ∈ D → i = j := by
    intro i j hi hj
    by_contra hij
    have : ((s, i, none) : V) ≠ (s, j, none) := by simp [hij]
    exact hI (by exact_mod_cast hi) (by exact_mod_cast hj) this
      (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, hij⟩⟩)
  -- counting
  by_cases hall : ∃ i, (s, i, none) ∈ D
  · obtain ⟨i₀, hi₀⟩ := hall
    -- D contains (s,i₀,none) and the leaves of every other clique vertex
    let T : Finset V := insert (s, i₀, none)
      (univ.filter fun y : V => y.1 = s ∧ y.2.1 ≠ i₀ ∧ y.2.2 ≠ none)
    have hT : T ⊆ D := by
      refine insert_subset hi₀ ?_
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      rcases hblock y.2.1 with h | h
      · exact absurd (hone _ _ hi₀ h) (Ne.symm hy2)
      · exact h (by simp [leaves, hy1, hy3])
    have hcard : T.card = 65 := by
      simp only [T]
      rw [card_insert_of_notMem (by simp), card_T]
    exact hcard ▸ card_le_card hT
  · push Not at hall
    have hT : (univ.filter fun y : V => y.1 = s ∧ y.2.2 ≠ none) ⊆ D := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      rcases hblock y.2.1 with h | h
      · exact absurd h (hall _)
      · exact h (by simp [leaves, hy.1, hy.2])
    have hcard := card_72 s
    have := card_le_card hT
    omega

/-- An independent dominating set of size 65. -/
def D₀ : Finset V := univ.filter fun y => y.1 = true ∧ (y.2 = (0, none) ∨ (y.2.1 ≠ 0 ∧ y.2.2 ≠ none))

lemma D₀_indep : G.IsIndepSet (D₀ : Set V) := by
  intro x hx y hy hxy hadj
  simp only [D₀, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
  obtain ⟨s, i, a⟩ := x
  obtain ⟨t, k, b⟩ := y
  simp only [Prod.mk.injEq] at hx hy hxy
  obtain ⟨hs, hx⟩ := hx
  obtain ⟨ht, hy⟩ := hy
  subst hs ht
  rcases hadj with h | ⟨-, h⟩
  · exact h rfl
  · simp only [sameAdj] at h
    rcases h with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;>
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> simp_all

lemma D₀_dom : G.IsDominating (D₀ : Set V) := by
  rintro ⟨s, i, a⟩
  cases s with
  | false =>
    right
    exact ⟨(true, 0, none), by simp [D₀], adj_of_ne (by simp)⟩
  | true =>
    by_cases hi : i = 0
    · subst hi
      cases a with
      | none => left; simp [D₀]
      | some j =>
        right
        exact ⟨(true, 0, none), by simp [D₀],
          Or.inr ⟨rfl, Or.inr (Or.inr ⟨by simp, rfl, rfl⟩)⟩⟩
    · cases a with
      | none =>
        right
        refine ⟨(true, i, some 0), by simp [D₀, hi], Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, by simp, rfl⟩)⟩⟩
      | some j => left; simp [D₀, hi]

lemma D₀_card : D₀.card = 65 := by decide

lemma indepDominationNumber_eq : G.indepDominationNumber = 65 := by
  unfold indepDominationNumber
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨D₀, D₀_indep, D₀_dom, D₀_card⟩
  · refine le_csInf ⟨65, ?_⟩ ?_
    · exact ⟨D₀, D₀_indep, D₀_dom, D₀_card⟩
    rintro n ⟨D, hI, hD, rfl⟩
    exact lower_bound D hI hD


open scoped Classical in
/-- WOWII Conjecture 422c is false. -/
theorem not_conjecture422c :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card α →
      let A := Finset.univ.filter fun v => 2 * G.degree v ≤ Fintype.card α
      G.indepDominationNumber ≤
        (G.induce (↑A : Set α)).indepNum + 2 * ((G.induce (↑Aᶜ : Set α)).maxDegree / 3) := by
  intro h
  have key := h V WOWII422c.G connected (by simp)
  simp only at key
  rw [indepDominationNumber_eq] at key
  have hA : (Finset.univ.filter fun v : V => 2 * WOWII422c.G.degree v ≤ Fintype.card V) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _
    have := degree_gt v
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_option]
    omega
  rw [hA] at key
  have h1 : (WOWII422c.G.induce (↑(∅ : Finset V) : Set V)).indepNum = 0 := by
    obtain ⟨t, ht⟩ := (WOWII422c.G.induce (↑(∅ : Finset V) : Set V)).exists_isNIndepSet_indepNum
    rw [← ht.card_eq, Finset.card_eq_zero]
    ext x
    exact absurd x.2 (by simp)
  have h2 : (WOWII422c.G.induce (↑(∅ᶜ : Finset V) : Set V)).maxDegree ≤ 97 := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    have e := SimpleGraph.degree_induce_of_neighborSet_subset (G := WOWII422c.G)
      (s := ((↑(∅ᶜ : Finset V)) : Set V)) (v := v) (by intro w _; simp)
    exact (le_of_eq (by convert e)).trans (degree_le v.1)
  rw [h1] at key
  omega

end WOWII422c
