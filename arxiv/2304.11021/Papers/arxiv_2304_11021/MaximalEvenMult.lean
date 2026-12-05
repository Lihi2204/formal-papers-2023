module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Robert
   Lewis, James Tuite, "Mutually avoiding Eulerian circuits", arXiv:2304.11021,
   https://arxiv.org/abs/2304.11021. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11021.MaximalBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Maximal Multipartite `2 (mod 4)` Graphs (`thm:max2mod4`, Proof 1) for arXiv:2304.11021

This module formalizes Proof 1 of Theorem `thm:max2mod4` from Section 2 (`sec:maximal`) of
G. Erskine, T. Griggs, R. Lewis, and J. Tuite, *Mutually avoiding Eulerian circuits*
(`arXiv:2304.11021`, lines 345–366):

- Structural properties of `multipartite4And6Cycle k` ($K_{4,\dots,4,6} + C_6$ of order
  `4 * k + 2`): vertex count, `(4 * k - 2)`-regularity, connectivity, Eulerianity, and edge count
  `8 * k ^ 2 - 2`.
- Explicit avoiding Eulerian circuits at vertices `0` and `4` for `n = 10` (`k = 2`).
- For `k ≥ 3`, the 4-cycle removal and `(x + 1, z + 2)` shift construction at both orbit
  representatives `a₀` and `z₀`, with graph automorphisms covering all remaining vertices.

## Main declarations

- `Papers.arxiv_2304_11021.card_multipartite46Vertex`
- `Papers.arxiv_2304_11021.multipartite4And6Cycle_isRegularOfDegree`
- `Papers.arxiv_2304_11021.multipartite4And6Cycle_connected`
- `Papers.arxiv_2304_11021.multipartite4And6Cycle_isEulerianGraph`
- `Papers.arxiv_2304_11021.multipartite4And6Cycle_edgeFinset_card`
- `Papers.arxiv_2304_11021.thm_max2mod4_proof1`

## Source correspondence

`Eulerian.tex` (`arXiv:2304.11021`, Section 2, lines 345–366):
- `\label{thm:max2mod4}` (Proof 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11021

open SimpleGraph

/-! ### Theorem `thm:max2mod4`, Proof 1: `multipartite4And6Cycle k` ($K_{4,\dots,4,6} + C_6$) -/

section ThmMax2Mod4Proof1

private lemma isAvoidingPair_copy_even {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u u' : V} {C₁ C₂ : G.Walk u u} (h : G.IsAvoidingPair C₁ C₂) (hu : u = u') :
    G.IsAvoidingPair (C₁.copy hu hu) (C₂.copy hu hu) := by
  subst hu; exact h

/-- `multipartite4And6Cycle k` has `4 * k + 2` vertices when `1 ≤ k`. -/
theorem card_multipartite46Vertex {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Multipartite46Vertex k) = 4 * k + 2 := by
  change Fintype.card (Fin (k - 1) × Fin 4 ⊕ Fin 6) = 4 * k + 2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- `multipartite4And6Cycle k` is `(4 * k - 2)`-regular for `2 ≤ k`. -/
theorem multipartite4And6Cycle_isRegularOfDegree {k : ℕ} (hk : 2 ≤ k) :
    (multipartite4And6Cycle k).IsRegularOfDegree (4 * k - 2) := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  rcases v with ⟨i, a⟩ | c
  · have hnb : (multipartite4And6Cycle k).neighborFinset (.inl (i, a)) =
        (({i}ᶜ ×ˢ Finset.univ : Finset (Fin (k - 1) × Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext w
      rcases w with ⟨j, b⟩ | d
      · simp [mem_neighborFinset, ne_comm]
      · simp [mem_neighborFinset]
    have hdisj : Disjoint
        (({i}ᶜ ×ˢ Finset.univ : Finset (Fin (k - 1) × Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset (Fin 6)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      nomatch h
    rw [hnb, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_product, Finset.card_compl, Finset.card_singleton, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  · have hnb : (multipartite4And6Cycle k).neighborFinset (.inr c) =
        ((Finset.univ : Finset (Fin (k - 1) × Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
          (((cycleGraph 6).neighborFinset c).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext w
      rcases w with ⟨j, b⟩ | d
      · simp [mem_neighborFinset]
      · simp [mem_neighborFinset]
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin (k - 1) × Fin 4)).map ⟨Sum.inl, Sum.inl_injective⟩)
        (((cycleGraph 6).neighborFinset c).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      nomatch h
    have hcdeg : ((cycleGraph 6).neighborFinset c).card = 2 := by
      rw [card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le (n := 3) (v := c)
    rw [hnb, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcdeg]
    omega

/-- `multipartite4And6Cycle k` is connected for `2 ≤ k`. -/
theorem multipartite4And6Cycle_connected {k : ℕ} (hk : 2 ≤ k) :
    (multipartite4And6Cycle k).Connected := by
  let p₀ : Fin (k - 1) := ⟨0, by omega⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨.inr 0⟩ }
  suffices h0 : ∀ w : Multipartite46Vertex k,
      (multipartite4And6Cycle k).Reachable (.inr 0) w from
    (h0 u).symm.trans (h0 v)
  have ha0 : (multipartite4And6Cycle k).Adj (.inr 0) (.inl (p₀, 0)) := trivial
  intro w
  rcases w with ⟨j, b⟩ | d
  · exact (show (multipartite4And6Cycle k).Adj (.inr 0) (.inl (j, b)) by trivial).reachable
  · exact ha0.reachable.trans
      (show (multipartite4And6Cycle k).Adj (.inl (p₀, 0)) (.inr d) by trivial).reachable

/-- `multipartite4And6Cycle k` is an Eulerian graph for `2 ≤ k`. -/
theorem multipartite4And6Cycle_isEulerianGraph {k : ℕ} (hk : 2 ≤ k) :
    (multipartite4And6Cycle k).IsEulerianGraph := by
  rw [isEulerianGraph_iff]
  refine ⟨multipartite4And6Cycle_connected hk, fun v ↦ ?_⟩
  rw [multipartite4And6Cycle_isRegularOfDegree hk v]
  exact ⟨2 * k - 1, by omega⟩

/-- Edge count of `multipartite4And6Cycle k` for `2 ≤ k`. -/
theorem multipartite4And6Cycle_edgeFinset_card {k : ℕ} (hk : 2 ≤ k) :
    (multipartite4And6Cycle k).edgeFinset.card = 8 * k ^ 2 - 2 := by
  have hsum := (multipartite4And6Cycle k).sum_degrees_eq_twice_card_edges
  have hreg := multipartite4And6Cycle_isRegularOfDegree hk
  simp_rw [hreg _] at hsum
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, card_multipartite46Vertex (by omega)] at hsum
  have hmul : (4 * k + 2) * (4 * k - 2) = 2 * (8 * k ^ 2 - 2) := by
    zify [show 2 ≤ 4 * k by omega, show 2 ≤ 8 * k ^ 2 by nlinarith]
    ring
  rw [hmul] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum.symm

private lemma multipartite4And6Cycle_doubly_of_orbit_reps {k : ℕ} (hk : 2 ≤ k)
    (h_inl : ∃ C₁ C₂ : (multipartite4And6Cycle k).Walk (.inl (⟨0, by omega⟩, 0))
        (.inl (⟨0, by omega⟩, 0)), (multipartite4And6Cycle k).IsAvoidingPair C₁ C₂)
    (h_inr : ∃ C₁ C₂ : (multipartite4And6Cycle k).Walk (.inr 0) (.inr 0),
        (multipartite4And6Cycle k).IsAvoidingPair C₁ C₂) :
    (multipartite4And6Cycle k).IsDoublyEulerian := by
  refine ⟨multipartite4And6Cycle_isEulerianGraph hk, fun v ↦ ?_⟩
  rcases v with ⟨i, a⟩ | c
  · obtain ⟨C₁, C₂, h1, h2, hav⟩ := h_inl
    let p₀ : Fin (k - 1) := ⟨0, by omega⟩
    let φ : multipartite4And6Cycle k ≃g multipartite4And6Cycle k :=
      { toFun := Sum.map (fun q ↦ (Equiv.swap p₀ i q.1, q.2 + a)) id
        invFun := Sum.map (fun q ↦ (Equiv.swap p₀ i q.1, q.2 - a)) id
        left_inv := fun w ↦ by
          rcases w with ⟨q1, q2⟩ | d <;> simp [Equiv.swap_apply_self]
        right_inv := fun w ↦ by
          rcases w with ⟨q1, q2⟩ | d <;> simp [Equiv.swap_apply_self]
        map_rel_iff' := by
          intro u w
          rcases u with ⟨u1, u2⟩ | u <;> rcases w with ⟨w1, w2⟩ | w <;>
            simp [(Equiv.swap p₀ i).injective.ne_iff] }
    have hφ : φ (.inl (p₀, 0)) = .inl (i, a) := by
      simp [φ, Equiv.swap_apply_left]
    refine ⟨(C₁.map φ.toHom).copy hφ hφ, (C₂.map φ.toHom).copy hφ hφ, ?_⟩
    exact isAvoidingPair_copy_even ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ
  · obtain ⟨C₁, C₂, h1, h2, hav⟩ := h_inr
    let φ : multipartite4And6Cycle k ≃g multipartite4And6Cycle k :=
      { toFun := Sum.map id (fun x ↦ x + c)
        invFun := Sum.map id (fun x ↦ x - c)
        left_inv := fun w ↦ by rcases w with ⟨q1, q2⟩ | d <;> simp
        right_inv := fun w ↦ by rcases w with ⟨q1, q2⟩ | d <;> simp
        map_rel_iff' := by
          intro u w
          rcases u with ⟨u1, u2⟩ | u <;> rcases w with ⟨w1, w2⟩ | w
          · simp
          · simp
          · simp
          · simp [cycleGraph_adj] }
    have hφ : φ (.inr 0) = .inr c := by simp [φ]
    refine ⟨(C₁.map φ.toHom).copy hφ hφ, (C₂.map φ.toHom).copy hφ hφ, ?_⟩
    exact isAvoidingPair_copy_even ⟨h1.map_iso φ, h2.map_iso φ, hav.map_iso φ⟩ hφ

private def toM46_10 (x : Fin 10) : Multipartite46Vertex 2 :=
  if h : x.1 < 4 then .inl (0, ⟨x.1, h⟩) else .inr ⟨x.1 - 4, by omega⟩

private def m46N10_v0_C₁ : List (Multipartite46Vertex 2) :=
  ([4,1,5,2,6,3,7,0,8,1,9,2,4,5,6,7,8,9,4,3,5,0,6,1,7,2,8,3,9,0] : List (Fin 10)).map toM46_10

private def m46N10_v0_C₂ : List (Multipartite46Vertex 2) :=
  ([6,2,7,0,8,1,9,3,4,2,5,3,6,7,8,9,4,5,6,1,7,3,8,2,9,0,4,1,5,0] : List (Fin 10)).map toM46_10

private def m46N10_v4_C₁ : List (Multipartite46Vertex 2) :=
  ([1,5,2,6,3,7,0,8,1,9,2,4,5,6,7,8,9,4,3,5,0,6,1,7,2,8,3,9,0,4] : List (Fin 10)).map toM46_10

private def m46N10_v4_C₂ : List (Multipartite46Vertex 2) :=
  ([2,7,1,8,0,9,3,4,0,5,3,6,7,8,9,4,5,6,0,7,3,8,2,9,1,6,2,5,1,4] : List (Fin 10)).map toM46_10

private def eqM46_2Bool : Multipartite46Vertex 2 → Multipartite46Vertex 2 → Bool
  | .inl (i, a), .inl (j, b) => (i == j) && (a == b)
  | .inr c, .inr d => c == d
  | _, _ => false

private def adjM46_2Bool : Multipartite46Vertex 2 → Multipartite46Vertex 2 → Bool
  | .inl _, .inl _ => false
  | .inl _, .inr _ => true
  | .inr _, .inl _ => true
  | .inr c, .inr d => (c - d == 1) || (d - c == 1)

private def avoidM46_2Bool : Multipartite46Vertex 2 → Multipartite46Vertex 2 → Bool
  | .inl (_, a), .inl (_, b) => a != b
  | .inr c, .inr d => (c != d) && (c - d != 1) && (d - c != 1)
  | _, _ => false

private lemma thm_max2mod4_proof1_n10 : (multipartite4And6Cycle 2).IsDoublyEulerian := by
  have hadj_of : ∀ u v : Multipartite46Vertex 2, adjM46_2Bool u v = true →
      (multipartite4And6Cycle 2).Adj u v := fun u v h ↦ by
    rcases u with ⟨i, a⟩ | c <;> rcases v with ⟨j, b⟩ | d
    · simp [adjM46_2Bool] at h
    · trivial
    · trivial
    · simp only [adjM46_2Bool, Bool.or_eq_true, beq_iff_eq] at h
      exact h
  have heqb : ∀ x : Multipartite46Vertex 2, eqM46_2Bool x x = true := fun x ↦ by
    rcases x with ⟨i, a⟩ | c <;> simp [eqM46_2Bool]
  have hav_of : ∀ u v : Multipartite46Vertex 2, avoidM46_2Bool u v = true →
      u ≠ v ∧ ¬ (multipartite4And6Cycle 2).Adj u v := fun u v h ↦ by
    rcases u with ⟨i, a⟩ | c <;> rcases v with ⟨j, b⟩ | d
    · simp only [avoidM46_2Bool, bne_iff_ne, ne_eq] at h
      exact ⟨fun heq ↦ h (by cases heq; rfl), fun hadj ↦ hadj (Fin.ext (by omega))⟩
    · simp [avoidM46_2Bool] at h
    · simp [avoidM46_2Bool] at h
    · simp only [avoidM46_2Bool, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨fun heq ↦ h.1.1 (by cases heq; rfl), fun hadj ↦ by
        rcases hadj with hd | hd
        · exact h.1.2 hd
        · exact h.2 hd⟩
  have hcard : (multipartite4And6Cycle 2).edgeFinset.card = 30 :=
    multipartite4And6Cycle_edgeFinset_card (k := 2) (by omega)
  have ha1 := adjChain_to_hadj _ hadj_of (.inl (0, 0)) m46N10_v0_C₁ (by decide)
  have ha2 := adjChain_to_hadj _ hadj_of (.inl (0, 0)) m46N10_v0_C₂ (by decide)
  have heul_a1 := isEulerian_walkFromList_of_checks eqM46_2Bool heqb (.inl (0, 0)) m46N10_v0_C₁
    ha1 rfl (show m46N10_v0_C₁.length = (multipartite4And6Cycle 2).edgeFinset.card by
      rw [hcard]; rfl) (by decide)
  have heul_a2 := isEulerian_walkFromList_of_checks eqM46_2Bool heqb (.inl (0, 0)) m46N10_v0_C₂
    ha2 rfl (show m46N10_v0_C₂.length = (multipartite4And6Cycle 2).edgeFinset.card by
      rw [hcard]; rfl) (by decide)
  have hav_a := areAvoidingWalks_walkFromList_of_checks avoidM46_2Bool hav_of (.inl (0, 0))
    m46N10_v0_C₁ m46N10_v0_C₂ ha1 ha2 rfl rfl (by decide)
  have hz1 := adjChain_to_hadj _ hadj_of (.inr 0) m46N10_v4_C₁ (by decide)
  have hz2 := adjChain_to_hadj _ hadj_of (.inr 0) m46N10_v4_C₂ (by decide)
  have heul_z1 := isEulerian_walkFromList_of_checks eqM46_2Bool heqb (.inr 0) m46N10_v4_C₁
    hz1 rfl (show m46N10_v4_C₁.length = (multipartite4And6Cycle 2).edgeFinset.card by
      rw [hcard]; rfl) (by decide)
  have heul_z2 := isEulerian_walkFromList_of_checks eqM46_2Bool heqb (.inr 0) m46N10_v4_C₂
    hz2 rfl (show m46N10_v4_C₂.length = (multipartite4And6Cycle 2).edgeFinset.card by
      rw [hcard]; rfl) (by decide)
  have hav_z := areAvoidingWalks_walkFromList_of_checks avoidM46_2Bool hav_of (.inr 0)
    m46N10_v4_C₁ m46N10_v4_C₂ hz1 hz2 rfl rfl (by decide)
  exact multipartite4And6Cycle_doubly_of_orbit_reps (k := 2) (by omega)
    ⟨_, _, heul_a1, heul_a2, hav_a⟩ ⟨_, _, heul_z1, heul_z2, hav_z⟩

private lemma even_card_filter_fourCycle_m46 {α : Type*} [DecidableEq α] (a₀ a₃ b₀ b₁ : α)
    (ha03 : a₀ ≠ a₃) (hb01 : b₀ ≠ b₁)
    (ha0b0 : a₀ ≠ b₀) (ha0b1 : a₀ ≠ b₁) (ha3b0 : a₃ ≠ b₀) (ha3b1 : a₃ ≠ b₁) (v : α) :
    Even (({s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)} : Finset (Sym2 α)).filter
      (v ∈ ·)).card := by
  have mem_iff_or : ∀ x y : α, v ∈ s(x, y) ↔ v = x ∨ v = y := fun _ _ ↦ Sym2.mem_iff
  rcases eq_or_ne v a₀ with hv | h1
  · subst hv
    have hm1 : v ∈ s(v, b₀) := Sym2.mem_mk_left _ _
    have hm2 : v ∈ s(v, b₁) := Sym2.mem_mk_left _ _
    have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03, ha0b0⟩)
    have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03, ha0b1⟩)
    simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (Finset.notMem_empty _),
      Finset.card_empty]
    · exact even_two
    · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact hb01 h; exact ha0b1 h]
  · rcases eq_or_ne v a₃ with hv | h2
    · subst hv
      have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03.symm, ha3b0⟩)
      have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha03.symm, ha3b1⟩)
      have hm3 : v ∈ s(v, b₀) := Sym2.mem_mk_left _ _
      have hm4 : v ∈ s(v, b₁) := Sym2.mem_mk_left _ _
      simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
      rw [Finset.card_pair]
      · exact even_two
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hb01 h; exact ha3b1 h]
    · rcases eq_or_ne v b₀ with hv | h3
      · subst hv
        have hm1 : v ∈ s(a₀, v) := Sym2.mem_mk_right _ _
        have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha0b0.symm, hb01⟩)
        have hm3 : v ∈ s(a₃, v) := Sym2.mem_mk_right _ _
        have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha3b0.symm, hb01⟩)
        simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (Finset.notMem_empty _),
          Finset.card_empty]
        · exact even_two
        · simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Sym2.eq_iff]
          rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact ha03 h; exact ha0b0 h]
      · rcases eq_or_ne v b₁ with hv | h4
        · subst hv
          have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha0b1.symm, hb01.symm⟩)
          have hm2 : v ∈ s(a₀, v) := Sym2.mem_mk_right _ _
          have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨ha3b1.symm, hb01.symm⟩)
          have hm4 : v ∈ s(a₃, v) := Sym2.mem_mk_right _ _
          simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte]
          rw [Finset.card_pair]
          · exact even_two
          · intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ha03 h; exact ha0b1 h]
        · have hm1 : v ∉ s(a₀, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h1, h3⟩)
          have hm2 : v ∉ s(a₀, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h1, h4⟩)
          have hm3 : v ∉ s(a₃, b₀) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h2, h3⟩)
          have hm4 : v ∉ s(a₃, b₁) := mt (mem_iff_or _ _).mp (not_or.mpr ⟨h2, h4⟩)
          simp only [Finset.filter_insert, Finset.filter_singleton, hm1, hm2, hm3, hm4, ↓reduceIte,
            Finset.card_empty]
          exact Even.zero

private lemma m46_four_cycle_swap_pair {k : ℕ} (hk : 3 ≤ k)
    (u₀ u₁ u₃ v₀ v₁ v₂ : Multipartite46Vertex k)
    (hu01 : u₀ ≠ u₁) (hu03 : u₀ ≠ u₃) (hu13 : u₁ ≠ u₃) (hv01 : v₀ ≠ v₁) (hv12 : v₁ ≠ v₂)
    (h_disj_uv : ∀ x ∈ ({u₀, u₁, u₃} : Finset _), ∀ y ∈ ({v₀, v₁, v₂} : Finset _), x ≠ y)
    (hG_uv : ∀ x ∈ ({u₀, u₁, u₃} : Finset _), ∀ y ∈ ({v₀, v₁, v₂} : Finset _),
      (multipartite4And6Cycle k).Adj x y)
    (hu31_nadj : ¬ (multipartite4And6Cycle k).Adj u₃ u₁)
    (hH_conn : ((multipartite4And6Cycle k).deleteEdges
      {s(u₀, v₀), s(u₀, v₁), s(u₃, v₀), s(u₃, v₁)}).Connected)
    (σ : multipartite4And6Cycle k ≃g multipartite4And6Cycle k)
    (hσ_u0 : σ u₀ = u₁) (hσ_v0 : σ v₀ = v₁) (hσ_u3 : σ u₃ = u₀) (hσ_v1 : σ v₁ = v₂)
    (hσ_avoid : ∀ w : Multipartite46Vertex k, w ≠ σ w ∧ ¬ (multipartite4And6Cycle k).Adj w (σ w)) :
    ∃ C₁ C₂ : (multipartite4And6Cycle k).Walk u₀ u₀,
      (multipartite4And6Cycle k).IsAvoidingPair C₁ C₂ := by
  classical
  let G := multipartite4And6Cycle k
  let D : Set (Sym2 (Multipartite46Vertex k)) := {s(u₀, v₀), s(u₀, v₁), s(u₃, v₀), s(u₃, v₁)}
  let H := G.deleteEdges D
  have hD_card : ∀ e ∈ D, e ∈ G.edgeFinset := by
    intro e he
    simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hG_uv _ (by simp) _ (by simp)))
  have hH_even : ∀ w : Multipartite46Vertex k, Even (H.degree w) := by
    intro w
    let Dfin : Finset (Sym2 (Multipartite46Vertex k)) :=
      {s(u₀, v₀), s(u₀, v₁), s(u₃, v₀), s(u₃, v₁)}
    have hD_sub : Dfin ⊆ G.edgeFinset := fun e he ↦ hD_card e (by simpa [Dfin, D] using he)
    have hmemD : ∀ e, e ∈ Dfin ↔ e ∈ D := fun e ↦ by simp [Dfin, D]
    have hH_inc : H.incidenceFinset w = G.incidenceFinset w \ Dfin.filter (w ∈ ·) := by
      ext e
      simp only [incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset,
        H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, hmemD]
      tauto
    have hsub_inc : Dfin.filter (w ∈ ·) ⊆ G.incidenceFinset w := fun e he ↦ by
      rw [Finset.mem_filter] at he
      rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
      exact ⟨mem_edgeFinset.mp (hD_sub he.1), he.2⟩
    have hdeg_split : H.degree w + (Dfin.filter (w ∈ ·)).card = G.degree w := by
      rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hH_inc,
        Finset.card_sdiff_of_subset hsub_inc]
      have := Finset.card_le_card hsub_inc
      omega
    have hG_even : Even (G.degree w) := by
      convert (multipartite4And6Cycle_isEulerianGraph (by omega)).even_degree w
    have hu0v0 : u₀ ≠ v₀ := h_disj_uv _ (by simp) _ (by simp)
    have hu0v1 : u₀ ≠ v₁ := h_disj_uv _ (by simp) _ (by simp)
    have hu3v0 : u₃ ≠ v₀ := h_disj_uv _ (by simp) _ (by simp)
    have hu3v1 : u₃ ≠ v₁ := h_disj_uv _ (by simp) _ (by simp)
    have hD_even : Even (Dfin.filter (w ∈ ·)).card :=
      even_card_filter_fourCycle_m46 u₀ u₃ v₀ v₁ hu03 hv01 hu0v0 hu0v1 hu3v0 hu3v1 w
    obtain ⟨g, hg⟩ := hG_even
    obtain ⟨d, hd⟩ := hD_even
    exact ⟨g - d, by omega⟩
  have hv1_not_iso : ¬ H.IsIsolated v₁ := by
    intro hiso
    have hnotin : s(u₁, v₁) ∉ D := by
      intro hmem
      simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
        (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      · exact hu01 h.symm
      · exact h_disj_uv _ (by simp) _ (by simp) h
      · exact hu01 h.symm
      · exact h_disj_uv _ (by simp) _ (by simp) h
      · exact hu13 h
      · exact h_disj_uv _ (by simp) _ (by simp) h
      · exact hu13 h
      · exact h_disj_uv _ (by simp) _ (by simp) h
    have hadj : H.Adj v₁ u₁ := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨(hG_uv _ (by simp) _ (by simp)).symm, by rw [Sym2.eq_swap]; exact hnotin⟩
    exact hiso u₁ hadj
  obtain ⟨E, hE⟩ := (exists_closed_isEulerian_iff (u := v₁)).mpr
    ⟨hH_conn.isActiveConnected, fun w ↦ by convert hH_even w, .inr hv1_not_iso⟩
  let E_G : G.Walk v₁ v₁ := E.map (Hom.ofLE (G.deleteEdges_le D))
  have hE_G_len : E_G.length = E.length := Walk.length_map _ _
  have h01_G : G.Adj u₀ v₀ := hG_uv _ (by simp) _ (by simp)
  have h12_G : G.Adj v₀ u₃ := (hG_uv _ (by simp) _ (by simp)).symm
  have h23_G : G.Adj u₃ v₁ := hG_uv _ (by simp) _ (by simp)
  have h_end_G : G.Adj v₁ u₀ := (hG_uv _ (by simp) _ (by simp)).symm
  let C₁ : G.Walk u₀ u₀ :=
    Walk.cons h01_G (Walk.cons h12_G (Walk.cons h23_G (E_G.append (Walk.cons h_end_G Walk.nil))))
  let σE : G.Walk v₂ v₂ := (E_G.map σ.toHom).copy hσ_v1 hσ_v1
  have hσE_len : σE.length = E.length := by simp [σE, hE_G_len]
  have g01 : G.Adj u₀ v₁ := hG_uv _ (by simp) _ (by simp)
  have g12 : G.Adj v₁ u₁ := (hG_uv _ (by simp) _ (by simp)).symm
  have g23 : G.Adj u₁ v₂ := hG_uv _ (by simp) _ (by simp)
  have g_end : G.Adj v₂ u₀ := (hG_uv _ (by simp) _ (by simp)).symm
  let C₂ : G.Walk u₀ u₀ :=
    Walk.cons g01 (Walk.cons g12 (Walk.cons g23 (σE.append (Walk.cons g_end Walk.nil))))
  have hC1_edges : C₁.edges =
      [s(u₀, v₀), s(v₀, u₃), s(u₃, v₁)] ++ E_G.edges ++ [s(v₁, u₀)] := by
    simp [C₁]
  have hE_G_edges_sub : ∀ e ∈ E_G.edges, e ∈ G.edgeFinset ∧ e ∉ D := by
    intro e he
    rw [Walk.edges_map, List.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have he₀_H : e₀ ∈ H.edgeSet := E.edges_subset_edgeSet he₀
    have he₀_map : Sym2.map (Hom.ofLE (G.deleteEdges_le D)) e₀ = e₀ := by
      induction e₀ using Sym2.ind with | _ x y => simp
    rw [he₀_map]
    simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he₀_H
    exact ⟨mem_edgeFinset.mpr he₀_H.1, he₀_H.2⟩
  have hC1_eul : C₁.IsEulerian := by
    have hE_G_nd : E_G.edges.Nodup := by
      rw [Walk.edges_map]
      exact hE.isTrail.edges_nodup.map (Sym2.map.injective fun _ _ h ↦ h)
    have hu0v0 : u₀ ≠ v₀ := h_disj_uv _ (by simp) _ (by simp)
    have hu0v1 : u₀ ≠ v₁ := h_disj_uv _ (by simp) _ (by simp)
    have hu3v0 : u₃ ≠ v₀ := h_disj_uv _ (by simp) _ (by simp)
    have hu3v1 : u₃ ≠ v₁ := h_disj_uv _ (by simp) _ (by simp)
    have hnd1 : ([s(u₀, v₀), s(v₀, u₃), s(u₃, v₁)] : List _).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu0v0 h; exact hu03 h]
      · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu03 h; exact hu0v1 h]
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu3v0.symm h; exact hv01 h]
    have hnd_all : C₁.edges.Nodup := by
      rw [hC1_edges]
      have hdisj1 : List.Disjoint [s(u₀, v₀), s(v₀, u₃), s(u₃, v₁)] E_G.edges := by
        intro e he1 he2
        apply (hE_G_edges_sub e he2).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl
        · simp [D]
        · rw [Sym2.eq_swap]; simp [D]
        · rw [Sym2.eq_swap]; simp [D]
      have hlast : s(v₁, u₀) ∉ [s(u₀, v₀), s(v₀, u₃), s(u₃, v₁)] ++ E_G.edges := by
        intro hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (h | h | h) | h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hu0v1 h.symm; exact hv01 h.symm]
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hv01 h.symm; exact hu3v1.symm h]
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hu3v1.symm h; exact hu03 h]
        · exact (hE_G_edges_sub _ h).2 (by rw [Sym2.eq_swap]; simp [D])
      rw [List.nodup_append, List.nodup_append]
      exact ⟨⟨hnd1, hE_G_nd, fun e he1 x he2 h ↦ hdisj1 he1 (h ▸ he2)⟩, List.nodup_singleton _,
        fun e he1 x he2 h ↦ by
          rw [List.mem_singleton] at he2
          rw [h, he2] at he1
          exact hlast he1⟩
    have hcov : ∀ e ∈ G.edgeSet, e ∈ C₁.edges := by
      intro e he
      rw [hC1_edges]
      by_cases heD : e ∈ D
      · simp only [D, Set.mem_insert_iff, Set.mem_singleton_iff] at heD
        rcases heD with rfl | rfl | rfl | rfl <;> simp
      · have heH : e ∈ H.edgeSet := by
          simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
          exact ⟨he, heD⟩
        have heE : e ∈ E.edges := hE.mem_edges_iff.mpr heH
        have heEG : e ∈ E_G.edges := by
          rw [Walk.edges_map, List.mem_map]
          refine ⟨e, heE, ?_⟩
          induction e using Sym2.ind with | _ x y => simp
        simp [heEG]
    exact (⟨hnd_all⟩ : C₁.IsTrail).isEulerian_of_forall_mem hcov
  have hC2_eul : C₂.IsEulerian := by
    let P : G.Walk u₁ u₁ := (C₁.map σ.toHom).copy hσ_u0 hσ_u0
    have hP_eul : P.IsEulerian := by
      suffices hcopy : ∀ {u} (w : G.Walk u u) (hu : u = u₁),
          w.IsEulerian → (w.copy hu hu).IsEulerian
        from hcopy _ hσ_u0 (hC1_eul.map_iso σ)
      intro _ w hu hw; subst hu; exact hw
    have hP_edges : P.edges =
        [s(u₁, v₁), s(v₁, u₀), s(u₀, v₂)] ++ σE.edges ++ [s(v₂, u₁)] := by
      have hPe : P.edges = C₁.edges.map (Sym2.map σ.toHom) := by simp [P, Walk.edges_map]
      have hσE_e : E_G.edges.map (Sym2.map σ.toHom) = σE.edges := by
        simp [σE, Walk.edges_map]
      have hu0' : σ.toHom u₀ = u₁ := hσ_u0
      have hv0' : σ.toHom v₀ = v₁ := hσ_v0
      have hu3' : σ.toHom u₃ = u₀ := hσ_u3
      have hv1' : σ.toHom v₁ = v₂ := hσ_v1
      rw [hPe, hC1_edges]
      simp only [List.map_append, List.map_cons, List.map_nil, Sym2.map_mk,
        hσE_e, hu0', hv0', hu3', hv1']
    have hC2_edges : C₂.edges =
        [s(u₀, v₁), s(v₁, u₁), s(u₁, v₂)] ++ σE.edges ++ [s(v₂, u₀)] := by
      simp [C₂]
    have hsub_P : P.edges ⊆ C₂.edges := by
      intro e he
      rw [hP_edges] at he
      rw [hC2_edges]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      rcases he with ((rfl | rfl | rfl) | he) | rfl
      · left; left; right; left; exact Sym2.eq_swap
      · left; left; left; exact Sym2.eq_swap
      · right; exact Sym2.eq_swap
      · left; right; exact he
      · left; left; right; right; exact Sym2.eq_swap
    have hlen_eq : C₂.edges.length = G.edgeFinset.card := by
      have hlenP : P.edges.length = G.edgeFinset.card := by
        rw [Walk.length_edges, hP_eul.length_eq_card_edgeFinset]
      rw [hC2_edges]
      rw [hP_edges] at hlenP
      simpa using hlenP
    have hsub_G : G.edgeFinset ⊆ C₂.edges.toFinset := fun e he ↦
      List.mem_toFinset.mpr (hsub_P (hP_eul.mem_edges_iff.mpr (mem_edgeFinset.mp he)))
    have hnd : C₂.edges.Nodup := by
      have hcard_le : C₂.edges.length ≤ C₂.edges.dedup.length := by
        rw [hlen_eq]
        refine (Finset.card_le_card hsub_G).trans ?_
        rw [← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
      have hdedup := (List.dedup_sublist C₂.edges).eq_of_length (le_antisymm
        ((List.dedup_sublist C₂.edges).length_le) hcard_le)
      rw [← hdedup]
      exact List.nodup_dedup _
    exact (⟨hnd⟩ : C₂.IsTrail).isEulerian_of_forall_mem fun e he ↦
      List.mem_toFinset.mp (hsub_G (mem_edgeFinset.mpr he))
  have hlen1 : C₁.length = E.length + 4 := by simp [C₁, hE_G_len]
  have hlen2 : C₂.length = E.length + 4 := by simp [C₂, hσE_len]
  have hav : G.AreAvoidingWalks C₁ C₂ := by
    refine ⟨hlen1.trans hlen2.symm, fun i hi1 hilt ↦ ?_⟩
    rw [hlen1] at hilt
    rcases eq_or_ne i 1 with rfl | hi_1
    · simp only [C₁, C₂, Walk.getVert_cons_succ, Walk.getVert_zero]
      exact ⟨hv01, fun h ↦ (hσ_avoid v₀).2 (hσ_v0 ▸ h)⟩
    rcases eq_or_ne i 2 with rfl | hi_2
    · simp only [C₁, C₂, Walk.getVert_cons_succ, Walk.getVert_zero]
      exact ⟨hu13.symm, hu31_nadj⟩
    rcases eq_or_ne i 3 with rfl | hi_3
    · simp only [C₁, C₂, Walk.getVert_cons_succ, Walk.getVert_zero]
      exact ⟨hv12, fun h ↦ (hσ_avoid v₁).2 (hσ_v1 ▸ h)⟩
    let j := i - 3
    have hj_le : j ≤ E_G.length := by rw [hE_G_len]; omega
    have hj_le' : j ≤ σE.length := by rw [hσE_len]; omega
    have h1v : C₁.getVert i = E_G.getVert j := by
      rw [show i = j + 3 by dsimp [j]; omega]
      simp only [C₁, Walk.getVert_cons_succ, Walk.getVert_append', hj_le, ↓reduceIte]
    have h2v : C₂.getVert i = σE.getVert j := by
      rw [show i = j + 3 by dsimp [j]; omega]
      simp only [C₂, Walk.getVert_cons_succ, Walk.getVert_append', hj_le', ↓reduceIte]
    have hσ_v : σE.getVert j = σ (E_G.getVert j) := by
      simp [σE, Walk.getVert_map]
    rw [h1v, h2v, hσ_v]
    exact hσ_avoid (E_G.getVert j)
  exact ⟨C₁, C₂, hC1_eul, hC2_eul, hav⟩

/-- **Theorem `thm:max2mod4`, Proof 1** (`arXiv:2304.11021`, lines 350–366):
for all `k ≥ 2`, `multipartite4And6Cycle k` ($K_{4,\dots,4,6} + C_6$ on `4k + 2` vertices) is
doubly Eulerian. -/
theorem thm_max2mod4_proof1 {k : ℕ} (hk : 2 ≤ k) :
    (multipartite4And6Cycle k).IsDoublyEulerian := by
  by_cases hk2 : k = 2
  · subst hk2; exact thm_max2mod4_proof1_n10
  have hk3 : 3 ≤ k := by omega
  let G := multipartite4And6Cycle k
  let p₀ : Fin (k - 1) := ⟨0, by omega⟩
  let p₁ : Fin (k - 1) := ⟨1, by omega⟩
  have hp01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  let a₀ : Multipartite46Vertex k := .inl (p₀, 0)
  let a₁ : Multipartite46Vertex k := .inl (p₀, 1)
  let a₂ : Multipartite46Vertex k := .inl (p₀, 2)
  let a₃ : Multipartite46Vertex k := .inl (p₀, 3)
  let b₀ : Multipartite46Vertex k := .inl (p₁, 0)
  let b₁ : Multipartite46Vertex k := .inl (p₁, 1)
  let b₂ : Multipartite46Vertex k := .inl (p₁, 2)
  let z₀ : Multipartite46Vertex k := .inr 0
  let z₂ : Multipartite46Vertex k := .inr 2
  let z₄ : Multipartite46Vertex k := .inr 4
  let σ : G ≃g G :=
    { toFun := Sum.map (fun q ↦ (q.1, q.2 + 1)) (fun c ↦ c + 2)
      invFun := Sum.map (fun q ↦ (q.1, q.2 - 1)) (fun c ↦ c - 2)
      left_inv := fun w ↦ by rcases w with ⟨q1, q2⟩ | c <;> simp
      right_inv := fun w ↦ by rcases w with ⟨q1, q2⟩ | c <;> simp
      map_rel_iff' := by
        intro u v
        rcases u with ⟨u1, u2⟩ | u <;> rcases v with ⟨v1, v2⟩ | v
        · simp [G]
        · simp [G]
        · simp [G]
        · simp [G, cycleGraph_adj] }
  have hσ_avoid : ∀ w : Multipartite46Vertex k, w ≠ σ w ∧ ¬ G.Adj w (σ w) := fun w ↦ by
    rcases w with ⟨q1, q2⟩ | c
    · refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
      · have hq : q2 = q2 + 1 := by simpa [σ] using congrArg Prod.snd (Sum.inl.inj h)
        fin_cases q2 <;> simp at hq
      · simp [G, σ] at hadj
    · refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
      · have hc : c = c + 2 := by simpa [σ] using Sum.inr.inj h
        fin_cases c <;> simp at hc
      · change (cycleGraph 6).Adj c (c + 2) at hadj
        fin_cases c <;> exact absurd hadj (by decide)
  have hconn1 : (G.deleteEdges {s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)}).Connected := by
    let D₁ : Set (Sym2 (Multipartite46Vertex k)) := {s(a₀, b₀), s(a₀, b₁), s(a₃, b₀), s(a₃, b₁)}
    have hz0_notin : ∀ w, s(z₀, w) ∉ D₁ := by
      intro w hw
      simp only [D₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hw
      rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
        (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;> nomatch h
    have ha1_notin : ∀ w, s(a₁, w) ∉ D₁ := by
      intro w hw
      simp only [D₁, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hw
      rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
        (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
        simp [a₁, a₀, a₃, b₀, b₁, hp01] at h
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨z₀⟩ }
    suffices hreach : ∀ w, (G.deleteEdges D₁).Reachable z₀ w from
      (hreach u).symm.trans (hreach v)
    have hz0_a1 : (G.deleteEdges D₁).Adj z₀ a₁ := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨trivial, hz0_notin a₁⟩
    intro w
    rcases w with ⟨j, b⟩ | c
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨trivial, hz0_notin _⟩).reachable
    · exact hz0_a1.reachable.trans
        ((SimpleGraph.deleteEdges_adj.mpr ⟨trivial, ha1_notin _⟩).reachable)
  have hconn2 : (G.deleteEdges {s(z₀, a₀), s(z₀, a₁), s(z₄, a₀), s(z₄, a₁)}).Connected := by
    let D₂ : Set (Sym2 (Multipartite46Vertex k)) := {s(z₀, a₀), s(z₀, a₁), s(z₄, a₀), s(z₄, a₁)}
    have hb0_notin : ∀ w, s(b₀, w) ∉ D₂ := by
      intro w hw
      simp only [D₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hw
      rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
        (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
        simp [b₀, z₀, z₄, a₀, a₁, hp01.symm] at h
    have ha2_notin : ∀ w, s(a₂, w) ∉ D₂ := by
      intro w hw
      simp only [D₂, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hw
      rcases hw with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
        (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) <;>
        simp [a₂, z₀, z₄, a₀, a₁] at h
    refine { preconnected := fun u v ↦ ?_, nonempty := ⟨b₀⟩ }
    suffices hreach : ∀ w, (G.deleteEdges D₂).Reachable b₀ w from
      (hreach u).symm.trans (hreach v)
    have hb0_a2 : (G.deleteEdges D₂).Adj b₀ a₂ := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨by simp [G, b₀, a₂, hp01.symm], hb0_notin a₂⟩
    intro w
    rcases w with ⟨j, b⟩ | c
    · by_cases hj : j = p₁
      · exact hb0_a2.reachable.trans ((SimpleGraph.deleteEdges_adj.mpr
          ⟨by simp [G, a₂, hj, hp01], ha2_notin _⟩).reachable)
      · exact (SimpleGraph.deleteEdges_adj.mpr
          ⟨by simp [G, b₀, Ne.symm hj], hb0_notin _⟩).reachable
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨trivial, hb0_notin _⟩).reachable
  have ha_pair : ∃ C₁ C₂ : G.Walk a₀ a₀, G.IsAvoidingPair C₁ C₂ := by
    refine m46_four_cycle_swap_pair hk3 a₀ a₁ a₃ b₀ b₁ b₂
      (by simp [a₀, a₁]) (by simp [a₀, a₃]) (by simp [a₁, a₃])
      (by simp [b₀, b₁]) (by simp [b₁, b₂]) ?_ ?_ (by simp [a₃, a₁])
      hconn1 σ ?_ ?_ ?_ ?_ hσ_avoid
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact fun h ↦ hp01 (congrArg Prod.fst (Sum.inl.inj h))
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [a₀, a₁, a₃, b₀, b₁, b₂, hp01]
    · simp [σ, a₀, a₁]
    · simp [σ, b₀, b₁]
    · simp [σ, a₃, a₀]
    · simp [σ, b₁, b₂]
  have hz_pair : ∃ C₁ C₂ : G.Walk z₀ z₀, G.IsAvoidingPair C₁ C₂ := by
    refine m46_four_cycle_swap_pair hk3 z₀ z₂ z₄ a₀ a₁ a₂
      (by simp [z₀, z₂]) (by simp [z₀, z₄]) (by simp [z₂, z₄])
      (by simp [a₀, a₁]) (by simp [a₁, a₂]) ?_ ?_
        (by dsimp [G, z₄, z₂]; simp only [Fin.isValue, multipartite4And6Cycle_adj_inr_inr]; decide)
      hconn2 σ ?_ ?_ ?_ ?_ hσ_avoid
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact fun h ↦ by nomatch h
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact trivial
    · simp [σ, z₀, z₂]
    · simp [σ, a₀, a₁]
    · simp [σ, z₄, z₀]
    · simp [σ, a₁, a₂]
  exact multipartite4And6Cycle_doubly_of_orbit_reps hk ha_pair hz_pair

end ThmMax2Mod4Proof1

end Papers.arxiv_2304_11021
