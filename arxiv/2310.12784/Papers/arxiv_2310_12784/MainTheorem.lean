module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhuang Xiong, "The nullity of the net Laplacian matrix of a signed graph", arXiv:2310.12784 (v1),
https://arxiv.org/abs/2310.12784v1. Original paper copyright (c) 2023 Zhuang Xiong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2310_12784.CactusDecomp
public import Papers.arxiv_2310_12784.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Main Theorem: Nullity Bounds, Extremal Graphs, and Signed Cactus Characterizations

Formalization of the main theorem and final corollary of Zhuang Xiong,
*The nullity of the net Laplacian matrix of a signed graph*
(`Nullity_N_Signed_graph.tex`, `arXiv:2310.12784v1`), placed
inside `Papers.arxiv_2310_12784`.

## Main declarations

- **General connected bounds**:
  - `netLapNullity_bounds_of_connected`:
    `1 ≤ η(Γ) ≤ min (β(Γ) + 1) (|V| - 1)` for every connected signed graph on `|V| ≥ 2` vertices.
- **Extremal characterization**:
  - `netLapNullity_eq_card_sub_one_iff`:
    `η(Γ) = |V| - 1 ↔ Even |V| ∧ (Γ ≃ₛ K_{|V|/2} ▽⁻ K_{|V|/2} ∨ Γ ≃ₛ -(K_{|V|/2} ▽⁻ K_{|V|/2}))`.
- **Signed cactus characterizations**:
  - `netLapNullity_eq_one_iff_of_isCactus`: `η(Γ) = 1 ↔ ∀ C, m⁺(C) ≠ m⁻(C)`.
  - `netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus`:
    `η(Γ) = β(Γ) + 1 ↔ ∀ C, m⁺(C) = m⁻(C)`.
- **Edge deletion in signed cactus graphs**:
  - `netLapNullity_deleteEdges_of_isCactus_eq_sub_one`,
    `netLapNullity_deleteEdges_of_isCactus_eq_one`.
- **Non-vacuity and sharpness witnesses**:
  - `netLapNullity_bounds_completeHalfNegJoin_two`,
    `balancedCycleFour`, `balancedCycleFour_def`,
    `toSimpleGraph_balancedCycleFour`, `isCactus_balancedCycleFour`,
    `balancedCycleFour_cycle_balanced`, `netLapNullity_balancedCycleFour`,
    `netLapNullity_deleteEdges_balancedCycleFour`, `isCactus_allPos_cycleGraph_three`,
    `allPos_cycleGraph_three_cycle_unbalanced`, `netLapNullity_allPos_cycleGraph_three`,
    `netLapNullity_deleteEdges_allPos_cycleGraph_three`.

## Source correspondence

Corresponds to the main theorem and final corollary of `Nullity_N_Signed_graph.tex`
(`arXiv:2310.12784v1`):
- `\label{tho:nullupp}` (i): `netLapNullity_bounds_of_connected`.
- `\label{tho:nullupp}` (ii): `netLapNullity_eq_card_sub_one_iff`.
- `\label{tho:nullupp}` (iii): `netLapNullity_eq_one_iff_of_isCactus`.
- `\label{tho:nullupp}` (iv): `netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus`.
- Unlabelled final corollary (lines 331–338):
  `netLapNullity_deleteEdges_of_isCactus_eq_sub_one`,
  `netLapNullity_deleteEdges_of_isCactus_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SignedSimpleGraph

namespace Papers.arxiv_2310_12784

/-! ### 1. General Nullity Bounds for Connected Signed Graphs -/

section Bounds

private noncomputable def deleteEdgesIso {V : Type*} (Γ : SignedSimpleGraph V) (e : Sym2 V) :
    (Γ.deleteEdges {e}).toSimpleGraph ≃g Γ.toSimpleGraph.deleteEdges {e} where
  toEquiv := Equiv.refl V
  map_rel_iff' := by rw [SignedSimpleGraph.toSimpleGraph_deleteEdges]; exact Iff.rfl

private lemma netLapNullity_le_cyclomaticNumber_add_one {V : Type*} [Fintype V] :
    ∀ (k : ℕ) (Γ : SignedSimpleGraph V) [Fintype Γ.toSimpleGraph.edgeSet],
      Γ.toSimpleGraph.Connected → Γ.toSimpleGraph.cyclomaticNumber = k →
      Γ.netLapNullity ≤ k + 1
  | 0, Γ, inst, hConn, hcyc => by
    have hAcyc : Γ.toSimpleGraph.IsAcyclic :=
      SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mp hcyc
    have hTree : Γ.toSimpleGraph.IsTree := ⟨hConn, hAcyc⟩
    rw [netLapNullity_eq_one_of_isTree hTree]
  | k + 1, Γ, inst, hConn, hcyc => by
    classical
    have hnotAcyc : ¬Γ.toSimpleGraph.IsAcyclic := by
      intro hAcyc
      have h0 : Γ.toSimpleGraph.cyclomaticNumber = 0 :=
        SimpleGraph.cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hAcyc
      omega
    obtain ⟨u, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnotAcyc
    have henil : c.edges ≠ [] := by simp [hc.not_nil]
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges henil
    have heG : e ∈ Γ.toSimpleGraph.edgeSet := c.edges_subset_edgeSet he
    have hnb : ¬Γ.toSimpleGraph.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he
    have hConnDel : (Γ.deleteEdges {e}).toSimpleGraph.Connected := by
      rw [SignedSimpleGraph.toSimpleGraph_deleteEdges]
      exact hConn.preconnected.connected_deleteEdges_of_not_isBridge hnb
    have hcycDel : (Γ.deleteEdges {e}).toSimpleGraph.cyclomaticNumber = k := by
      have hiso := (deleteEdgesIso Γ e).cyclomaticNumber_eq
      have hdel := SimpleGraph.cyclomaticNumber_deleteEdges_singleton_of_not_isBridge heG hnb
      omega
    have hIH := netLapNullity_le_cyclomaticNumber_add_one k (Γ.deleteEdges {e}) hConnDel hcycDel
    have hstep := netLapNullity_deleteEdges_singleton_le Γ e
    omega

/-- **Nullity bounds for connected signed graphs**: for any connected finite signed graph `Γ` on
at least `2` vertices, `1 ≤ η(Γ) ≤ min (β(Γ) + 1) (|V| - 1)`. -/
theorem netLapNullity_bounds_of_connected {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    [Fintype Γ.toSimpleGraph.edgeSet] (hConn : Γ.toSimpleGraph.Connected)
    (hn : 2 ≤ Fintype.card V) :
    1 ≤ Γ.netLapNullity ∧
      Γ.netLapNullity ≤ min (Γ.toSimpleGraph.cyclomaticNumber + 1) (Fintype.card V - 1) := by
  let _ : Nonempty V := hConn.nonempty
  refine ⟨one_le_netLapNullity_of_nonempty Γ, le_min ?_ ?_⟩
  · exact netLapNullity_le_cyclomaticNumber_add_one Γ.toSimpleGraph.cyclomaticNumber Γ hConn rfl
  · exact Γ.netLapNullity_le_card_sub_one_of_connected hConn hn

end Bounds

/-! ### 2. Characterization of Connected Signed Graphs with Nullity `|V| - 1` -/

section ExtremalRankOne

private lemma exists_rank_one_factor_of_netLapNullity {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (hConn : Γ.toSimpleGraph.Connected) (hn : 2 ≤ Fintype.card V)
    (hnull : Γ.netLapNullity = Fintype.card V - 1) :
    ∃ (c : ℝ) (u : V → ℝ),
      c ≠ 0 ∧ (∀ i, u i ≠ 0) ∧ (∑ j : V, u j = 0) ∧
        (∀ i j, Γ.netLapMatrix ℝ i j = c * u i * u j) := by
  have hrn := Γ.netLapRank_add_netLapNullity
  have hrank : (Γ.netLapMatrix ℝ).rank = 1 := by rw [← Γ.netLapRank_eq_rank]; omega
  obtain ⟨A, B, hAB⟩ := (Γ.netLapMatrix ℝ).exists_eq_mul_fin_rank
  let k₀ : Fin (Γ.netLapMatrix ℝ).rank := ⟨0, by omega⟩
  let u : V → ℝ := fun i ↦ A i k₀
  let v : V → ℝ := fun j ↦ B k₀ j
  have hL : ∀ i j : V, Γ.netLapMatrix ℝ i j = u i * v j := fun i j ↦ by
    have hLij := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single k₀
      (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk)
      (fun h ↦ absurd (Finset.mem_univ k₀) h)] at hLij
    exact hLij
  have hadj : ∀ x : V, ∃ y : V, Γ.toSimpleGraph.Adj x y := fun x ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z, hzx⟩ := exists_ne x
    obtain ⟨p⟩ := hConn x z
    exact ⟨p.snd, p.adj_snd (p.not_nil_of_ne hzx.symm)⟩
  have hu_ne : ∀ i : V, u i ≠ 0 := fun i hu0 ↦ by
    obtain ⟨j, hij⟩ := hadj i
    have hLij := hL i j
    rw [hu0, zero_mul, SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hij.ne, neg_eq_zero,
      Int.cast_eq_zero] at hLij
    exact Γ.adjSign_ne_zero_iff.mpr hij hLij
  have hv_ne : ∀ j : V, v j ≠ 0 := fun j hv0 ↦ by
    obtain ⟨i, hji⟩ := hadj j
    have hij : Γ.toSimpleGraph.Adj i j := hji.symm
    have hLij := hL i j
    rw [hv0, mul_zero, SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hij.ne, neg_eq_zero,
      Int.cast_eq_zero] at hLij
    exact Γ.adjSign_ne_zero_iff.mpr hij hLij
  obtain ⟨i₀⟩ := hConn.nonempty
  let c : ℝ := v i₀ / u i₀
  have hc_ne : c ≠ 0 := div_ne_zero (hv_ne i₀) (hu_ne i₀)
  have hv_eq : ∀ j : V, v j = c * u j := fun j ↦ by
    have hsymm : Γ.netLapMatrix ℝ i₀ j = Γ.netLapMatrix ℝ j i₀ :=
      ((Γ.isSymm_netLapMatrix ℝ).apply i₀ j).symm
    rw [hL i₀ j, hL j i₀] at hsymm
    refine mul_left_cancel₀ (hu_ne i₀) ?_
    calc u i₀ * v j = u j * v i₀ := hsymm
      _ = u i₀ * (c * u j) := by
          dsimp [c]
          rw [mul_comm (v i₀ / u i₀) (u j), mul_left_comm, mul_div_cancel₀ _ (hu_ne i₀), mul_comm]
  have hLcu : ∀ i j : V, Γ.netLapMatrix ℝ i j = c * u i * u j := fun i j ↦ by
    rw [hL i j, hv_eq j]; ring
  have hsum_row := Γ.sum_row_netLapMatrix_eq_zero ℝ i₀
  have hsum_eq : ∑ j : V, Γ.netLapMatrix ℝ i₀ j = (c * u i₀) * ∑ j : V, u j := by
    simp_rw [hLcu i₀, Finset.mul_sum]
  rw [hsum_eq, mul_eq_zero] at hsum_row
  have hsum_u : ∑ j : V, u j = 0 := hsum_row.resolve_left (mul_ne_zero hc_ne (hu_ne i₀))
  exact ⟨c, u, hc_ne, hu_ne, hsum_u, hLcu⟩

private lemma abs_u_const_of_rank_one_factor {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (hn : 2 ≤ Fintype.card V) {c : ℝ} {u : V → ℝ}
    (hc : c ≠ 0) (hu : ∀ i, u i ≠ 0) (hsum : ∑ j : V, u j = 0)
    (hL : ∀ i j, Γ.netLapMatrix ℝ i j = c * u i * u j) :
    ∀ x y : V, |u x| = |u y| := by
  have hLsq : ∀ i j : V, i ≠ j → (Γ.netLapMatrix ℝ i j) ^ 2 = 1 := fun i j hij ↦ by
    have hne0 : Γ.netLapMatrix ℝ i j ≠ 0 := by
      rw [hL i j]
      exact mul_ne_zero (mul_ne_zero hc (hu i)) (hu j)
    rw [SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hij] at hne0 ⊢
    have hadj : s(i, j) ∈ Γ.toSimpleGraph.edgeSet := by
      rw [SimpleGraph.mem_edgeSet, ← Γ.adjSign_ne_zero_iff]
      intro h0
      apply hne0
      rw [Γ.adjSign_def] at h0 ⊢
      simp [h0]
    have hsq := congrArg (Int.cast (R := ℝ)) (Γ.edgeSign_sq_eq_one hadj)
    push_cast at hsq
    rw [← Γ.adjSign_def] at hsq
    simpa [neg_sq] using hsq
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  · by_cases h2 : Fintype.card V = 2
    · have huniv : Finset.univ = ({x, y} : Finset V) := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hxy, Finset.card_univ, h2]
      rw [huniv, Finset.sum_pair hxy] at hsum
      have hux : u x = -u y := eq_neg_of_add_eq_zero_left hsum
      rw [hux, abs_neg]
    · have hcard3 : ({x, y} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_pair hxy, Finset.card_univ]
        omega
      obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard3
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hz
      have h1 := hLsq x z (Ne.symm hz.1)
      have h2' := hLsq y z (Ne.symm hz.2)
      rw [hL x z] at h1
      rw [hL y z] at h2'
      have hcz : (c * u z) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hc (hu z))
      have hsq_eq : (u x) ^ 2 = (u y) ^ 2 := by
        apply mul_left_cancel₀ hcz
        calc (c * u z) ^ 2 * (u x) ^ 2 = (c * u x * u z) ^ 2 := by ring
          _ = 1 := h1
          _ = (c * u y * u z) ^ 2 := h2'.symm
          _ = (c * u z) ^ 2 * (u y) ^ 2 := by ring
      rw [← sq_abs (u x), ← sq_abs (u y)] at hsq_eq
      exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq_eq

private lemma exists_equiv_sum_fin_of_sign_sum_zero {V : Type*} [Fintype V]
    (s : V → ℝ) (hs_pm : ∀ i : V, s i = 1 ∨ s i = -1) (hsum_s : ∑ i : V, s i = 0) :
    ∃ m : ℕ, 2 * m = Fintype.card V ∧ ∃ ψ : V ≃ Fin m ⊕ Fin m,
      (∀ x y : V, ((∃ i j, ψ x = .inl i ∧ ψ y = .inl j ∧ i ≠ j) ∨
        (∃ i j, ψ x = .inr i ∧ ψ y = .inr j ∧ i ≠ j)) ↔ x ≠ y ∧ s x = s y) ∧
      (∀ x y : V, (((ψ x).isLeft ∧ (ψ y).isRight) ∨ ((ψ x).isRight ∧ (ψ y).isLeft)) ↔
        x ≠ y ∧ s x ≠ s y) := by
  classical
  let S₁ : Finset V := Finset.univ.filter fun i ↦ s i = 1
  let S₂ : Finset V := Finset.univ.filter fun i ↦ s i = -1
  have hS₂_eq : S₂ = Finset.univ.filter fun i ↦ s i ≠ 1 := by
    ext i
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs_pm i with h | h
    · simp [h]; norm_num
    · simp [h]; norm_num
  have hcard_sum : S₁.card + S₂.card = Fintype.card V := by
    rw [hS₂_eq]
    simpa [S₁, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (p := fun i ↦ s i = 1)
  have hsum_split : (S₁.card : ℝ) - (S₂.card : ℝ) = 0 := by
    have h1 : ∑ i ∈ S₁, s i = (S₁.card : ℝ) := by
      calc ∑ i ∈ S₁, s i = ∑ _i ∈ S₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = (S₁.card : ℝ) := by simp
    have h2 : ∑ i ∈ S₂, s i = -(S₂.card : ℝ) := by
      calc ∑ i ∈ S₂, s i = ∑ _i ∈ S₂, (-1 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        _ = -(S₂.card : ℝ) := by simp
    have htot : ∑ i ∈ S₁, s i + ∑ i ∈ S₂, s i = ∑ i : V, s i := by
      rw [hS₂_eq]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ s i = 1) s
    rw [h1, h2, hsum_s] at htot
    linarith
  have hcard_eq : S₁.card = S₂.card := by exact_mod_cast sub_eq_zero.mp hsum_split
  let m : ℕ := S₁.card
  have hcard_compl : Fintype.card {i : V // i ∉ S₁} = m := by
    have heq : Finset.univ.filter (fun i : V ↦ i ∉ S₁) = S₂ := by
      rw [hS₂_eq]
      ext i
      simp [S₁]
    rw [Fintype.card_subtype, heq, ← hcard_eq]
  have hcard_S₁ : Fintype.card S₁ = m := Fintype.card_coe S₁
  let e₁ : S₁ ≃ Fin m := Fintype.equivFinOfCardEq hcard_S₁
  let e₂ : {i : V // i ∉ S₁} ≃ Fin m := Fintype.equivFinOfCardEq hcard_compl
  let ψ : V ≃ Fin m ⊕ Fin m :=
    { toFun := fun i ↦ if hi : i ∈ S₁ then .inl (e₁ ⟨i, hi⟩) else .inr (e₂ ⟨i, hi⟩)
      invFun := fun
        | .inl k => (e₁.symm k).1
        | .inr k => (e₂.symm k).1
      left_inv := fun i ↦ by by_cases hi : i ∈ S₁ <;> simp [hi]
      right_inv := fun
        | .inl k => by simp [(e₁.symm k).2]
        | .inr k => by simp [(e₂.symm k).2] }
  have hs_not : ∀ {x : V}, x ∉ S₁ → s x = -1 := fun hx ↦
    (hs_pm _).resolve_left (fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨m, by dsimp [m]; omega, ψ, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · have hsx : s x = 1 := (Finset.mem_filter.mp hx).2
      have hsy : s y = 1 := (Finset.mem_filter.mp hy).2
      simp only [ψ, hx, hy, ↓reduceDIte, Equiv.coe_fn_mk, hsx, hsy, and_true]
      refine ⟨?_, fun hne ↦ Or.inl ⟨e₁ ⟨x, hx⟩, e₁ ⟨y, hy⟩, rfl, rfl,
        fun h ↦ hne (congrArg Subtype.val (e₁.injective h))⟩⟩
      rintro (⟨i, j, hxi, hyj, hij⟩ | ⟨i, j, hxi, _⟩)
      · intro hxy; subst hxy; exact hij (Sum.inl.inj (hxi.symm.trans hyj))
      · exact absurd hxi (by simp)
    · have hsx : s x = 1 := (Finset.mem_filter.mp hx).2
      have hsy : s y = -1 := hs_not hy
      simp only [ψ, hx, hy, ↓reduceDIte, Equiv.coe_fn_mk, hsx, hsy]
      refine ⟨?_, fun ⟨_, h⟩ ↦ by norm_num at h⟩
      rintro (⟨i, j, _, hyj, _⟩ | ⟨i, j, hxi, _⟩) <;> simp at *
    · have hsx : s x = -1 := hs_not hx
      have hsy : s y = 1 := (Finset.mem_filter.mp hy).2
      simp only [ψ, hx, hy, ↓reduceDIte, Equiv.coe_fn_mk, hsx, hsy]
      refine ⟨?_, fun ⟨_, h⟩ ↦ by norm_num at h⟩
      rintro (⟨i, j, hxi, _⟩ | ⟨i, j, _, hyj, _⟩) <;> simp at *
    · have hsx : s x = -1 := hs_not hx
      have hsy : s y = -1 := hs_not hy
      simp only [ψ, hx, hy, ↓reduceDIte, Equiv.coe_fn_mk, hsx, hsy, and_true]
      refine ⟨?_, fun hne ↦ Or.inr ⟨e₂ ⟨x, hx⟩, e₂ ⟨y, hy⟩, rfl, rfl,
        fun h ↦ hne (congrArg Subtype.val (e₂.injective h))⟩⟩
      rintro (⟨i, j, hxi, _⟩ | ⟨i, j, hxi, hyj, hij⟩)
      · exact absurd hxi (by simp)
      · intro hxy; subst hxy; exact hij (Sum.inr.inj (hxi.symm.trans hyj))
  · by_cases hx : x ∈ S₁ <;> by_cases hy : y ∈ S₁
    · have hsx : s x = 1 := (Finset.mem_filter.mp hx).2
      have hsy : s y = 1 := (Finset.mem_filter.mp hy).2
      simp [ψ, hx, hy, hsx, hsy]
    · have hsx : s x = 1 := (Finset.mem_filter.mp hx).2
      have hsy : s y = -1 := hs_not hy
      have hne : x ≠ y := fun h ↦ hy (h ▸ hx)
      simp [ψ, hx, hy, hsx, hsy, hne]; norm_num
    · have hsx : s x = -1 := hs_not hx
      have hsy : s y = 1 := (Finset.mem_filter.mp hy).2
      have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
      simp [ψ, hx, hy, hsx, hsy, hne]; norm_num
    · have hsx : s x = -1 := hs_not hx
      have hsy : s y = -1 := hs_not hy
      simp [ψ, hx, hy, hsx, hsy]

private def isoCompleteHalfNegJoinOfAdjSignEq {V : Type*} {m : ℕ} (Γ : SignedSimpleGraph V)
    (s : V → ℝ) (ψ : V ≃ Fin m ⊕ Fin m) (hs_pm : ∀ i, s i = 1 ∨ s i = -1)
    (hψ_same : ∀ x y : V, ((∃ i j, ψ x = .inl i ∧ ψ y = .inl j ∧ i ≠ j) ∨
      (∃ i j, ψ x = .inr i ∧ ψ y = .inr j ∧ i ≠ j)) ↔ x ≠ y ∧ s x = s y)
    (hψ_opp : ∀ x y : V, (((ψ x).isLeft ∧ (ψ y).isRight) ∨
      ((ψ x).isRight ∧ (ψ y).isLeft)) ↔ x ≠ y ∧ s x ≠ s y)
    (hadj : ∀ x y : V, x ≠ y → (Γ.adjSign x y : ℝ) = s x * s y) :
    Γ ≃ₛ SignedSimpleGraph.completeHalfNegJoin m :=
  have hs_mul_one : ∀ x y : V, s x * s y = 1 ↔ s x = s y := fun x y ↦ by
    rcases hs_pm x with hx | hx <;> rcases hs_pm y with hy | hy <;> simp [hx, hy]
    norm_num
  have hs_mul_neg_one : ∀ x y : V, s x * s y = -1 ↔ s x ≠ s y := fun x y ↦ by
    rcases hs_pm x with hx | hx <;> rcases hs_pm y with hy | hy <;> simp [hx, hy]
    all_goals norm_num
  have hψ_coe : ∀ z : V, ψ.toFun z = ψ z := fun _ ↦ rfl
  { toEquiv := ψ
    map_pos_iff' := fun {x y} ↦ by
      rw [SignedSimpleGraph.completeHalfNegJoin_pos_adj]
      simp_rw [hψ_coe]
      rw [hψ_same]
      constructor
      · rintro ⟨hxy, heq⟩
        rw [← Γ.adjSign_eq_one_iff]
        have hr := hadj x y hxy
        rw [(hs_mul_one x y).mpr heq] at hr
        exact_mod_cast hr
      · intro hp
        refine ⟨hp.ne, (hs_mul_one x y).mp ?_⟩
        have hr := hadj x y hp.ne
        rw [Γ.adjSign_eq_one_iff.mpr hp] at hr
        push_cast at hr
        exact hr.symm
    map_neg_iff' := fun {x y} ↦ by
      rw [SignedSimpleGraph.completeHalfNegJoin_neg_adj]
      simp_rw [hψ_coe]
      rw [hψ_opp]
      constructor
      · rintro ⟨hxy, hne⟩
        rw [← Γ.adjSign_eq_neg_one_iff]
        have hr := hadj x y hxy
        rw [(hs_mul_neg_one x y).mpr hne] at hr
        have hm1 : (Γ.adjSign x y : ℝ) = (-1 : ℤ) := by
          push_cast; exact hr
        exact_mod_cast hm1
      · intro hn'
        refine ⟨hn'.ne, (hs_mul_neg_one x y).mp ?_⟩
        have hr := hadj x y hn'.ne
        rw [Γ.adjSign_eq_neg_one_iff.mpr hn'] at hr
        push_cast at hr
        exact hr.symm }

private lemma iso_completeHalfNegJoin_of_rank_one_factor {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SignedSimpleGraph V) (hn : 2 ≤ Fintype.card V) (i₀ : V) {c : ℝ} {u : V → ℝ}
    (hc : c ≠ 0) (hu : ∀ i, u i ≠ 0) (hsum : ∑ j : V, u j = 0)
    (hL : ∀ i j, Γ.netLapMatrix ℝ i j = c * u i * u j)
    (habs : ∀ x y : V, |u x| = |u y|) :
    Even (Fintype.card V) ∧
      (Nonempty (Γ ≃ₛ SignedSimpleGraph.completeHalfNegJoin (Fintype.card V / 2)) ∨
        Nonempty (Γ ≃ₛ -SignedSimpleGraph.completeHalfNegJoin (Fintype.card V / 2))) := by
  let a : ℝ := |u i₀|
  have ha_pos : 0 < a := abs_pos.mpr (hu i₀)
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let s : V → ℝ := fun i ↦ u i / a
  have hs_pm : ∀ i : V, s i = 1 ∨ s i = -1 := fun i ↦ by
    have hsq : (s i) ^ 2 = 1 := by
      have hsq_u : (u i) ^ 2 = a ^ 2 := by rw [← sq_abs (u i), habs i i₀]
      dsimp [s]
      rw [div_pow, hsq_u, div_self (pow_ne_zero 2 ha_ne)]
    exact sq_eq_one_iff.mp hsq
  have hsum_s : ∑ i : V, s i = 0 := by
    dsimp [s]
    rw [← Finset.sum_div, hsum, zero_div]
  obtain ⟨m, hm_two, ψ, hψ_same, hψ_opp⟩ := exists_equiv_sum_fin_of_sign_sum_zero s hs_pm hsum_s
  have hEven : Even (Fintype.card V) := ⟨m, by omega⟩
  have hm_div : Fintype.card V / 2 = m := by omega
  rw [hm_div]
  let ε : ℝ := c * a ^ 2
  have hL_s : ∀ i j : V, Γ.netLapMatrix ℝ i j = ε * (s i * s j) := fun i j ↦ by
    have hui : u i = a * s i := by dsimp [s]; rw [mul_div_cancel₀ _ ha_ne]
    have huj : u j = a * s j := by dsimp [s]; rw [mul_div_cancel₀ _ ha_ne]
    rw [hL i j, hui, huj]
    dsimp [ε]
    ring
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne V
  have hε_pm : ε = 1 ∨ ε = -1 := by
    have hLxy := hL_s x₀ y₀
    have hmem : s(x₀, y₀) ∈ Γ.toSimpleGraph.edgeSet := by
      rw [SimpleGraph.mem_edgeSet, ← Γ.adjSign_ne_zero_iff]
      intro h0
      have hzero : Γ.netLapMatrix ℝ x₀ y₀ = 0 := by
        rw [SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hxy₀, h0, Int.cast_zero, neg_zero]
      rw [hzero] at hLxy
      have hsx0 : s x₀ ≠ 0 := by rcases hs_pm x₀ with h | h <;> simp [h]
      have hsy0 : s y₀ ≠ 0 := by rcases hs_pm y₀ with h | h <;> simp [h]
      have hε0 : ε = 0 := (mul_eq_zero.mp hLxy.symm).resolve_right (mul_ne_zero hsx0 hsy0)
      exact hc ((mul_eq_zero.mp hε0).resolve_right (pow_ne_zero 2 ha_ne))
    have hsq1 : (Γ.netLapMatrix ℝ x₀ y₀) ^ 2 = 1 := by
      rw [SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hxy₀]
      have hsq := congrArg (Int.cast (R := ℝ)) (Γ.edgeSign_sq_eq_one hmem)
      push_cast at hsq
      rw [← Γ.adjSign_def] at hsq
      simpa [neg_sq] using hsq
    have hsx_sq : (s x₀) ^ 2 = 1 := by rcases hs_pm x₀ with h | h <;> simp [h]
    have hsy_sq : (s y₀) ^ 2 = 1 := by rcases hs_pm y₀ with h | h <;> simp [h]
    have hε_sq : ε ^ 2 = 1 := by
      calc ε ^ 2 = ε ^ 2 * ((s x₀) ^ 2 * (s y₀) ^ 2) := by rw [hsx_sq, hsy_sq, mul_one, mul_one]
        _ = (ε * (s x₀ * s y₀)) ^ 2 := by ring
        _ = (Γ.netLapMatrix ℝ x₀ y₀) ^ 2 := by rw [← hL_s]
        _ = 1 := hsq1
    exact sq_eq_one_iff.mp hε_sq
  have hadj_real : ∀ x y : V, x ≠ y → (Γ.adjSign x y : ℝ) = (-ε) * (s x * s y) := fun x y hxy ↦ by
    have hLxy := hL_s x y
    rw [SignedSimpleGraph.netLapMatrix_apply_of_ne Γ ℝ hxy] at hLxy
    linarith
  refine ⟨hEven, ?_⟩
  rcases hε_pm with hε1 | hεm1
  · have eNeg : (-Γ) ≃ₛ SignedSimpleGraph.completeHalfNegJoin m :=
      isoCompleteHalfNegJoinOfAdjSignEq (-Γ) s ψ hs_pm hψ_same hψ_opp fun x y hxy ↦ by
        rw [SignedSimpleGraph.adjSign_neg, Int.cast_neg, hadj_real x y hxy, hε1]
        ring
    exact Or.inr ⟨eNeg.neg⟩
  · exact Or.inl ⟨isoCompleteHalfNegJoinOfAdjSignEq Γ s ψ hs_pm hψ_same hψ_opp fun x y hxy ↦ by
      rw [hadj_real x y hxy, hεm1]
      ring⟩

/-- **Extremal nullity characterization**: a connected finite signed graph `Γ` on `|V| ≥ 2`
vertices satisfies `η(Γ) = |V| - 1` if and only if `|V|` is even and `Γ` is isomorphic to
`K_{|V|/2} ▽⁻ K_{|V|/2}` or `-(K_{|V|/2} ▽⁻ K_{|V|/2})`. -/
theorem netLapNullity_eq_card_sub_one_iff {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    (hConn : Γ.toSimpleGraph.Connected) (hn : 2 ≤ Fintype.card V) :
    Γ.netLapNullity = Fintype.card V - 1 ↔
      Even (Fintype.card V) ∧
        (Nonempty (Γ ≃ₛ SignedSimpleGraph.completeHalfNegJoin (Fintype.card V / 2)) ∨
          Nonempty (Γ ≃ₛ -SignedSimpleGraph.completeHalfNegJoin (Fintype.card V / 2))) := by
  constructor
  · intro hnull
    classical
    obtain ⟨c, u, hc, hu, hsum, hL⟩ :=
      exists_rank_one_factor_of_netLapNullity Γ hConn hn hnull
    have habs := abs_u_const_of_rank_one_factor Γ hn hc hu hsum hL
    obtain ⟨i₀⟩ := hConn.nonempty
    exact iso_completeHalfNegJoin_of_rank_one_factor Γ hn i₀ hc hu hsum hL habs
  · rintro ⟨⟨m, hm_eq⟩, hIso⟩
    have hm_pos : 1 ≤ Fintype.card V / 2 := by omega
    have hdiv : 2 * (Fintype.card V / 2) = Fintype.card V := by omega
    rcases hIso with h1 | h2
    · obtain ⟨e⟩ := h1
      rw [e.netLapNullity_eq, SignedSimpleGraph.netLapNullity_completeHalfNegJoin hm_pos, hdiv]
    · obtain ⟨e⟩ := h2
      rw [e.netLapNullity_eq, SignedSimpleGraph.netLapNullity_neg_completeHalfNegJoin hm_pos, hdiv]

end ExtremalRankOne

/-! ### 3. Signed Cactus Graphs with Nullity `1` or `β(Γ) + 1` -/

section CactusCharacterization

private def toSimpleGraphInduceIso {V : Type*} (Γ : SignedSimpleGraph V) (S : Set V) :
    (Γ.induce S).toSimpleGraph ≃g Γ.toSimpleGraph.induce S where
  toEquiv := Equiv.refl S
  map_rel_iff' := by simp [SignedSimpleGraph.toSimpleGraph_induce]

private lemma cactus_nullity_iff_aux.{u} :
    ∀ (N : ℕ) {V : Type u} [Fintype V] (Γ : SignedSimpleGraph V)
      [Fintype Γ.toSimpleGraph.edgeSet],
      Fintype.card V = N → Γ.toSimpleGraph.IsCactus → 2 ≤ Fintype.card V →
      (Γ.netLapNullity = 1 ↔
        ∀ C : Γ.toSimpleGraph.SimpleCycle, Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges) ∧
      (Γ.netLapNullity = Γ.toSimpleGraph.cyclomaticNumber + 1 ↔
        ∀ C : Γ.toSimpleGraph.SimpleCycle, Γ.posEdgeCount C.edges = Γ.negEdgeCount C.edges) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro V _ Γ _ hcard hCac hn
    classical
    by_cases hCut : ∃ v, Γ.toSimpleGraph.IsCutVertex v
    · obtain ⟨B, w, hB, hwB, hwCut, huniq⟩ :=
        exists_leaf_isBlock_of_exists_isCutVertex hCac.1 hCut
      let V₁ : Set V := Bᶜ ∪ {w}
      let V₂ : Set V := B
      let Γ₁ := Γ.induce V₁
      let Γ₂ := Γ.induce V₂
      have hDecomp : Γ.IsCoalescenceDecomp w V₁ V₂ :=
        isCoalescenceDecomp_compl_union_singleton_of_leaf_isBlock hB hwB huniq
      have hConn₁ : (Γ.toSimpleGraph.induce V₁).Connected :=
        connected_induce_compl_union_singleton_of_leaf_isBlock hCac.1 hB hwB huniq
      have hConn₂ : (Γ.toSimpleGraph.induce V₂).Connected := hB.connected
      have hCac12 := isCactus_induce_of_sep hDecomp.1 hDecomp.2.1 hDecomp.2.2
        hConn₁ hConn₂ hCac
      have hCac₁ : Γ₁.toSimpleGraph.IsCactus := by
        simpa [Γ₁, SignedSimpleGraph.toSimpleGraph_induce] using hCac12.1
      have hCac₂ : Γ₂.toSimpleGraph.IsCactus := by
        simpa [Γ₂, SignedSimpleGraph.toSimpleGraph_induce] using hCac12.2
      have hn₁ : 2 ≤ Fintype.card V₁ :=
        two_le_card_compl_union_singleton_of_isCutVertex hB hwB hwCut
      have hn₂ : 2 ≤ Fintype.card V₂ :=
        two_le_card_isBlock_of_isCutVertex hB hwB hwCut
      have hlt₁ : Fintype.card V₁ < N :=
        hcard ▸ card_compl_union_singleton_lt_of_isCutVertex hB hwB hwCut
      have hlt₂ : Fintype.card V₂ < N :=
        hcard ▸ card_isBlock_lt_of_isCutVertex hB hwB hwCut
      obtain ⟨ih₁_one, ih₁_top⟩ := ih (Fintype.card V₁) hlt₁ Γ₁ rfl hCac₁ hn₁
      obtain ⟨ih₂_one, ih₂_top⟩ := ih (Fintype.card V₂) hlt₂ Γ₂ rfl hCac₂ hn₂
      have hnull_eq : Γ.netLapNullity = Γ₁.netLapNullity + Γ₂.netLapNullity - 1 :=
        netLapNullity_coalescenceDecomp Γ hDecomp
      have hcyc_eq :
          Γ.toSimpleGraph.cyclomaticNumber =
            Γ₁.toSimpleGraph.cyclomaticNumber + Γ₂.toSimpleGraph.cyclomaticNumber := by
        have hsep := cyclomaticNumber_eq_add_of_sep hDecomp.1 hDecomp.2.1 hDecomp.2.2
          hConn₁ hConn₂
        rw [(toSimpleGraphInduceIso Γ V₁).cyclomaticNumber_eq,
          (toSimpleGraphInduceIso Γ V₂).cyclomaticNumber_eq]
        exact hsep
      have hb₁ := netLapNullity_bounds_of_connected Γ₁ hCac₁.1 hn₁
      have hb₂ := netLapNullity_bounds_of_connected Γ₂ hCac₂.1 hn₂
      have hle₁ : Γ₁.netLapNullity ≤ Γ₁.toSimpleGraph.cyclomaticNumber + 1 :=
        hb₁.2.trans (min_le_left _ _)
      have hle₂ : Γ₂.netLapNullity ≤ Γ₂.toSimpleGraph.cyclomaticNumber + 1 :=
        hb₂.2.trans (min_le_left _ _)
      have hsep_ne := forall_simpleCycle_iff_sep hDecomp (· ≠ ·)
      have hsep_eq := forall_simpleCycle_iff_sep hDecomp (· = ·)
      refine ⟨?_, ?_⟩
      · have hsplit : Γ.netLapNullity = 1 ↔ Γ₁.netLapNullity = 1 ∧ Γ₂.netLapNullity = 1 := by
          omega
        rw [hsplit, ih₁_one, ih₂_one, hsep_ne]
      · have hsplit :
            Γ.netLapNullity = Γ.toSimpleGraph.cyclomaticNumber + 1 ↔
              Γ₁.netLapNullity = Γ₁.toSimpleGraph.cyclomaticNumber + 1 ∧
                Γ₂.netLapNullity = Γ₂.toSimpleGraph.cyclomaticNumber + 1 := by
          omega
        rw [hsplit, ih₁_top, ih₂_top, hsep_eq]
    · have hcut : ∀ v, ¬Γ.toSimpleGraph.IsCutVertex v := fun v hv ↦ hCut ⟨v, hv⟩
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hUniv : Γ.toSimpleGraph.IsBlock Set.univ :=
        SimpleGraph.isBlock_univ_of_forall_not_isCutVertex hCac.1 hcut
      rcases hCac.isEdgeBlock_or_isCycleBlock_of_nontrivial hUniv with hEdge | hCyc
      · have hTree : Γ.toSimpleGraph.IsTree :=
          Γ.toSimpleGraph.induceUnivIso.isTree_iff.mp (isTree_induce_of_isEdgeBlock hEdge)
        have hnull1 : Γ.netLapNullity = 1 := netLapNullity_eq_one_of_isTree hTree
        have hcyc0 : Γ.toSimpleGraph.cyclomaticNumber = 0 := hTree.cyclomaticNumber_eq_zero
        have hnoCyc : ∀ C : Γ.toSimpleGraph.SimpleCycle, False := fun C ↦ by
          obtain ⟨u, c, hc, _⟩ := C.exists_ofWalk_eq
          exact hTree.isAcyclic c hc
        refine ⟨?_, ?_⟩
        · constructor
          · intro _ C; exact (hnoCyc C).elim
          · intro _; exact hnull1
        · constructor
          · intro _ C; exact (hnoCyc C).elim
          · intro _; rw [hnull1, hcyc0]
      · have hU : Γ.toSimpleGraph.IsUnicyclic :=
          (isCycleBlock_univ_iff_isUnicyclic hcut).mp hCyc
        obtain ⟨C₀, -, huniq⟩ := hU.existsUnique_simpleCycle
        have hC_eq : ∀ C : Γ.toSimpleGraph.SimpleCycle, C = C₀ := fun C ↦
          (huniq C trivial).trans (huniq C₀ trivial).symm
        have hnull_U := netLapNullity_of_isUnicyclic Γ hU C₀
        have hcyc1 : Γ.toSimpleGraph.cyclomaticNumber = 1 := by
          convert hU.cyclomaticNumber_eq_one
        refine ⟨?_, ?_⟩
        · have hiff : (∀ C : Γ.toSimpleGraph.SimpleCycle,
              Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges) ↔
              Γ.posEdgeCount C₀.edges ≠ Γ.negEdgeCount C₀.edges :=
            ⟨fun h ↦ h C₀, fun h C ↦ hC_eq C ▸ h⟩
          rw [hiff, hnull_U]
          by_cases hne : Γ.posEdgeCount C₀.edges = Γ.negEdgeCount C₀.edges <;> simp [hne]
        · have hiff : (∀ C : Γ.toSimpleGraph.SimpleCycle,
              Γ.posEdgeCount C.edges = Γ.negEdgeCount C.edges) ↔
              Γ.posEdgeCount C₀.edges = Γ.negEdgeCount C₀.edges :=
            ⟨fun h ↦ h C₀, fun h C ↦ hC_eq C ▸ h⟩
          rw [hiff, hnull_U, hcyc1]
          by_cases hne : Γ.posEdgeCount C₀.edges = Γ.negEdgeCount C₀.edges <;> simp [hne]

/-- **Signed cactus nullity-one characterization**: a finite signed cactus graph `Γ` on `|V| ≥ 2`
vertices has net Laplacian nullity `1` if and only if every simple cycle `C` of `Γ` satisfies
`m⁺(C) ≠ m⁻(C)`. -/
theorem netLapNullity_eq_one_iff_of_isCactus {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    (hCac : Γ.toSimpleGraph.IsCactus) (hn : 2 ≤ Fintype.card V) :
    Γ.netLapNullity = 1 ↔
      ∀ C : Γ.toSimpleGraph.SimpleCycle, Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges := by
  classical
  exact (cactus_nullity_iff_aux (Fintype.card V) Γ rfl hCac hn).1

/-- **Signed cactus maximal-nullity characterization**: a finite signed cactus graph `Γ` on
`|V| ≥ 2` vertices has net Laplacian nullity `β(Γ) + 1` if and only if every simple cycle `C` of
`Γ` satisfies `m⁺(C) = m⁻(C)`. -/
theorem netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) [Fintype Γ.toSimpleGraph.edgeSet] (hCac : Γ.toSimpleGraph.IsCactus)
    (hn : 2 ≤ Fintype.card V) :
    Γ.netLapNullity = Γ.toSimpleGraph.cyclomaticNumber + 1 ↔
      ∀ C : Γ.toSimpleGraph.SimpleCycle, Γ.posEdgeCount C.edges = Γ.negEdgeCount C.edges :=
  (cactus_nullity_iff_aux (Fintype.card V) Γ rfl hCac hn).2

end CactusCharacterization

/-! ### 4. Deleting a Cycle Edge from a Signed Cactus Graph -/

section CycleEdgeDeletion

private lemma two_le_card_of_exists_simpleCycle {V : Type*} [Fintype V] (Γ : SignedSimpleGraph V)
    {e : Sym2 V} (he : ∃ C : Γ.toSimpleGraph.SimpleCycle, e ∈ C.edges) :
    2 ≤ Fintype.card V := by
  obtain ⟨C, -⟩ := he
  have h3 := C.three_le_length
  have hle := C.length_le_card
  omega

/-- Deleting an edge `e` lying on a cycle of a balanced signed cactus graph (`m⁺(C) = m⁻(C)` for
every cycle `C`) decreases the net Laplacian nullity by `1`: `η(Γ - e) = η(Γ) - 1`. -/
theorem netLapNullity_deleteEdges_of_isCactus_eq_sub_one {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (hCac : Γ.toSimpleGraph.IsCactus)
    (he : ∃ C : Γ.toSimpleGraph.SimpleCycle, e ∈ C.edges)
    (hbal : ∀ C : Γ.toSimpleGraph.SimpleCycle, Γ.posEdgeCount C.edges = Γ.negEdgeCount C.edges) :
    (Γ.deleteEdges {e}).netLapNullity = Γ.netLapNullity - 1 := by
  classical
  have hn : 2 ≤ Fintype.card V := two_le_card_of_exists_simpleCycle Γ he
  obtain ⟨C, heC⟩ := he
  have hΓ : Γ.netLapNullity = Γ.toSimpleGraph.cyclomaticNumber + 1 :=
    (netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus Γ hCac hn).mpr hbal
  have hCacDel : (Γ.deleteEdges {e}).toSimpleGraph.IsCactus :=
    toSimpleGraph_deleteEdges_isCactus_of_mem_cycle hCac heC
  have hbalDel := forall_simpleCycle_deleteEdges (Γ := Γ) {e} (· = ·) hbal
  have hDel : (Γ.deleteEdges {e}).netLapNullity =
      (Γ.deleteEdges {e}).toSimpleGraph.cyclomaticNumber + 1 :=
    (netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus
      (Γ.deleteEdges {e}) hCacDel hn).mpr hbalDel
  have heG : e ∈ Γ.toSimpleGraph.edgeSet := C.edges_subset_edgeSet heC
  have hnb : ¬Γ.toSimpleGraph.IsBridge e := by
    obtain ⟨_, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at heC
    exact fun hbr ↦ hbr.notMem_edges_of_isCycle hc heC
  have hcycDel :
      (Γ.deleteEdges {e}).toSimpleGraph.cyclomaticNumber + 1 =
        Γ.toSimpleGraph.cyclomaticNumber := by
    rw [(deleteEdgesIso Γ e).cyclomaticNumber_eq]
    exact SimpleGraph.cyclomaticNumber_deleteEdges_singleton_of_not_isBridge heG hnb
  omega

/-- Deleting an edge `e` lying on a cycle of an unbalanced signed cactus graph (`m⁺(C) ≠ m⁻(C)`
for every cycle `C`) preserves the net Laplacian nullity `1`: `η(Γ - e) = 1 ∧ η(Γ) = 1`. -/
theorem netLapNullity_deleteEdges_of_isCactus_eq_one {V : Type*} [Fintype V]
    (Γ : SignedSimpleGraph V) {e : Sym2 V} (hCac : Γ.toSimpleGraph.IsCactus)
    (he : ∃ C : Γ.toSimpleGraph.SimpleCycle, e ∈ C.edges)
    (hunbal : ∀ C : Γ.toSimpleGraph.SimpleCycle,
      Γ.posEdgeCount C.edges ≠ Γ.negEdgeCount C.edges) :
    (Γ.deleteEdges {e}).netLapNullity = 1 ∧ Γ.netLapNullity = 1 := by
  have hn : 2 ≤ Fintype.card V := two_le_card_of_exists_simpleCycle Γ he
  obtain ⟨C, heC⟩ := he
  have hΓ : Γ.netLapNullity = 1 :=
    (netLapNullity_eq_one_iff_of_isCactus Γ hCac hn).mpr hunbal
  have hCacDel : (Γ.deleteEdges {e}).toSimpleGraph.IsCactus :=
    toSimpleGraph_deleteEdges_isCactus_of_mem_cycle hCac heC
  have hunbalDel := forall_simpleCycle_deleteEdges (Γ := Γ) {e} (· ≠ ·) hunbal
  have hDel : (Γ.deleteEdges {e}).netLapNullity = 1 :=
    (netLapNullity_eq_one_iff_of_isCactus (Γ.deleteEdges {e}) hCacDel hn).mpr hunbalDel
  exact ⟨hDel, hΓ⟩

end CycleEdgeDeletion

/-! ### 5. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Witness for the extremal `|V| - 1` bound: `completeHalfNegJoin 2` (`|V| = 4`) is connected,
has cyclomatic number `3`, satisfies `1 ≤ η ≤ min (β + 1) (|V| - 1)`, and achieves
`η = |V| - 1 = 3` alongside the even-order structural characterization. -/
theorem netLapNullity_bounds_completeHalfNegJoin_two :
    (SignedSimpleGraph.completeHalfNegJoin 2).toSimpleGraph.Connected ∧
      (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).cyclomaticNumber = 3 ∧
      (1 ≤ (SignedSimpleGraph.completeHalfNegJoin 2).netLapNullity ∧
        (SignedSimpleGraph.completeHalfNegJoin 2).netLapNullity ≤
          min ((⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).cyclomaticNumber + 1)
            (Fintype.card (Fin 2 ⊕ Fin 2) - 1)) ∧
      (SignedSimpleGraph.completeHalfNegJoin 2).netLapNullity =
        Fintype.card (Fin 2 ⊕ Fin 2) - 1 ∧
      Even (Fintype.card (Fin 2 ⊕ Fin 2)) ∧
      Nonempty (SignedSimpleGraph.completeHalfNegJoin 2 ≃ₛ
        SignedSimpleGraph.completeHalfNegJoin (Fintype.card (Fin 2 ⊕ Fin 2) / 2)) := by
  classical
  have hConn : (SignedSimpleGraph.completeHalfNegJoin 2).toSimpleGraph.Connected := by
    rw [SignedSimpleGraph.toSimpleGraph_completeHalfNegJoin]
    exact SimpleGraph.connected_top
  have htopIso : (SignedSimpleGraph.completeHalfNegJoin 2).toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        rw [SignedSimpleGraph.toSimpleGraph_completeHalfNegJoin]; exact Iff.rfl }
  have hcyc : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).cyclomaticNumber = 3 := by
    rw [SimpleGraph.Connected.cyclomaticNumber_eq SimpleGraph.connected_top,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_sum, Fintype.card_fin]
    decide
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  have hb := netLapNullity_bounds_of_connected (SignedSimpleGraph.completeHalfNegJoin 2)
    hConn (by omega)
  rw [htopIso.cyclomaticNumber_eq] at hb
  have hnull : (SignedSimpleGraph.completeHalfNegJoin 2).netLapNullity =
      Fintype.card (Fin 2 ⊕ Fin 2) - 1 := by
    rw [SignedSimpleGraph.netLapNullity_completeHalfNegJoin_two, hcard]
  have hchar := (netLapNullity_eq_card_sub_one_iff (SignedSimpleGraph.completeHalfNegJoin 2)
    hConn (by omega)).mp hnull
  have h2 : Fintype.card (Fin 2 ⊕ Fin 2) / 2 = 2 := by decide
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2 ⊕ Fin 2) / 2) := finCongr h2.symm
  let φ : SignedSimpleGraph.completeHalfNegJoin 2 ≃ₛ
      SignedSimpleGraph.completeHalfNegJoin (Fintype.card (Fin 2 ⊕ Fin 2) / 2) :=
    { toEquiv := Equiv.sumCongr e e
      map_pos_iff' := by
        rintro (i | i) (j | j) <;>
          simp [Equiv.sumCongr_apply, SignedSimpleGraph.completeHalfNegJoin_pos_adj,
            e.injective.eq_iff]
      map_neg_iff' := by
        rintro (i | i) (j | j) <;>
          simp [Equiv.sumCongr_apply, SignedSimpleGraph.completeHalfNegJoin_neg_adj] }
  exact ⟨hConn, hcyc, hb, hnull, hchar.1, ⟨φ⟩⟩

/-- Balanced signed `4`-cycle `C₄` with positive edges `s(0, 1), s(1, 2)` and negative edges
`s(2, 3), s(3, 0)`. -/
def balancedCycleFour : SignedSimpleGraph (Fin 4) :=
  SignedSimpleGraph.ofSign (SimpleGraph.cycleGraph 4)
    (fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else -1)

theorem balancedCycleFour_def :
    balancedCycleFour =
      SignedSimpleGraph.ofSign (SimpleGraph.cycleGraph 4)
        (fun e ↦ if e = s(0, 1) ∨ e = s(1, 2) then 1 else -1) :=
  rfl

/-- The underlying simple graph of `balancedCycleFour` is `SimpleGraph.cycleGraph 4`. -/
theorem toSimpleGraph_balancedCycleFour :
    balancedCycleFour.toSimpleGraph = SimpleGraph.cycleGraph 4 := by
  rw [balancedCycleFour_def]
  exact SignedSimpleGraph.ofSign_toSimpleGraph_of_mem fun e _ ↦ by split_ifs <;> simp

/-- `balancedCycleFour` is a signed cactus graph. -/
theorem isCactus_balancedCycleFour : balancedCycleFour.toSimpleGraph.IsCactus := by
  rw [toSimpleGraph_balancedCycleFour]
  exact SimpleGraph.isCactus_cycleGraph_four

private def cycleFourWalk : (SimpleGraph.cycleGraph 4).Walk 0 0 :=
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  SimpleGraph.Walk.cons h01
    (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h23
        (SimpleGraph.Walk.cons h30 SimpleGraph.Walk.nil)))

private lemma cycleFourWalk_isCycle : cycleFourWalk.IsCycle := by
  refine (SimpleGraph.Walk.isCycle_def cycleFourWalk).mpr ⟨⟨by decide⟩, ?_, by decide⟩
  simp [cycleFourWalk]

private def simpleCycleCast {V : Type*} {G H : SimpleGraph V} (h : G = H)
    (C : H.SimpleCycle) : G.SimpleCycle :=
  ⟨C.edges, h ▸ C.2⟩

private lemma unique_simpleCycle_edges_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : G = H) [DecidableRel H.Adj] (hU : H.IsUnicyclic)
    (C₀ : H.SimpleCycle) (C : G.SimpleCycle) : C.edges = C₀.edges := by
  subst h
  obtain ⟨_, _, huniq⟩ := hU.existsUnique_simpleCycle
  exact congrArg SimpleGraph.SimpleCycle.edges ((huniq C trivial).trans (huniq C₀ trivial).symm)

/-- Every simple cycle of `balancedCycleFour` has equal numbers (`2` and `2`) of positive and
negative edges, and `s(0, 1)` lies on a simple cycle. -/
theorem balancedCycleFour_cycle_balanced :
    (∀ C : balancedCycleFour.toSimpleGraph.SimpleCycle,
        balancedCycleFour.posEdgeCount C.edges = balancedCycleFour.negEdgeCount C.edges) ∧
      ∃ C : balancedCycleFour.toSimpleGraph.SimpleCycle, s(0, 1) ∈ C.edges := by
  classical
  let C₀ : (SimpleGraph.cycleGraph 4).SimpleCycle :=
    SimpleGraph.SimpleCycle.ofWalk cycleFourWalk cycleFourWalk_isCycle
  have hC₀_edges : C₀.edges = {s(0, 1), s(1, 2), s(2, 3), s(3, 0)} := by
    ext e
    simp [C₀, cycleFourWalk]
  have hU : (SimpleGraph.cycleGraph 4).IsUnicyclic := isUnicyclic_cycleGraph (by omega)
  let C₀' : balancedCycleFour.toSimpleGraph.SimpleCycle :=
    simpleCycleCast toSimpleGraph_balancedCycleFour C₀
  have hC_edges : ∀ C : balancedCycleFour.toSimpleGraph.SimpleCycle, C.edges = C₀.edges :=
    unique_simpleCycle_edges_of_eq toSimpleGraph_balancedCycleFour hU C₀
  have hpos01 : s(0, 1) ∈ balancedCycleFour.pos.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_pos_adj]
    exact ⟨by decide, by simp⟩
  have hpos12 : s(1, 2) ∈ balancedCycleFour.pos.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_pos_adj]
    exact ⟨by decide, by simp⟩
  have hpos23 : s(2, 3) ∉ balancedCycleFour.pos.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_pos_adj]
    decide
  have hpos30 : s(3, 0) ∉ balancedCycleFour.pos.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_pos_adj]
    decide
  have hneg01 : s(0, 1) ∉ balancedCycleFour.neg.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_neg_adj]
    decide
  have hneg12 : s(1, 2) ∉ balancedCycleFour.neg.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_neg_adj]
    decide
  have hneg23 : s(2, 3) ∈ balancedCycleFour.neg.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_neg_adj]
    exact ⟨by decide, by decide⟩
  have hneg30 : s(3, 0) ∈ balancedCycleFour.neg.edgeSet := by
    rw [balancedCycleFour_def, SimpleGraph.mem_edgeSet, SignedSimpleGraph.ofSign_neg_adj]
    exact ⟨by decide, by decide⟩
  have hpos_cnt : balancedCycleFour.posEdgeCount C₀.edges = 2 := by
    rw [SignedSimpleGraph.posEdgeCount_def, hC₀_edges]
    simp [Finset.filter_insert, Finset.filter_singleton, hpos01, hpos12, hpos23, hpos30]
  have hneg_cnt : balancedCycleFour.negEdgeCount C₀.edges = 2 := by
    rw [SignedSimpleGraph.negEdgeCount_def, hC₀_edges]
    simp [Finset.filter_insert, Finset.filter_singleton, hneg01, hneg12, hneg23, hneg30]
  refine ⟨fun C ↦ ?_, C₀', ?_⟩
  · rw [hC_edges C, hpos_cnt, hneg_cnt]
  · change s(0, 1) ∈ C₀.edges
    rw [hC₀_edges]
    simp

/-- Sharpness witness for the `β(Γ) + 1` bound: `balancedCycleFour` (`|V| = 4`, `β = 1`) has
`η = 2 = β + 1 < |V| - 1 = 3`. -/
theorem netLapNullity_balancedCycleFour :
    balancedCycleFour.netLapNullity = 2 ∧
      balancedCycleFour.netLapNullity = (SimpleGraph.cycleGraph 4).cyclomaticNumber + 1 ∧
      1 ≤ balancedCycleFour.netLapNullity ∧
      balancedCycleFour.netLapNullity ≤
        min ((SimpleGraph.cycleGraph 4).cyclomaticNumber + 1) (Fintype.card (Fin 4) - 1) := by
  classical
  have hCac := isCactus_balancedCycleFour
  let eIso : balancedCycleFour.toSimpleGraph ≃g SimpleGraph.cycleGraph 4 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [toSimpleGraph_balancedCycleFour]; exact Iff.rfl }
  have hcyc1 : (SimpleGraph.cycleGraph 4).cyclomaticNumber = 1 :=
    (isUnicyclic_cycleGraph (by omega)).cyclomaticNumber_eq_one
  have hnull : balancedCycleFour.netLapNullity =
      balancedCycleFour.toSimpleGraph.cyclomaticNumber + 1 :=
    (netLapNullity_eq_cyclomaticNumber_add_one_iff_of_isCactus balancedCycleFour hCac
      (by decide)).mpr balancedCycleFour_cycle_balanced.1
  rw [eIso.cyclomaticNumber_eq] at hnull
  have hb := netLapNullity_bounds_of_connected balancedCycleFour hCac.1 (by decide)
  rw [eIso.cyclomaticNumber_eq] at hb
  exact ⟨by omega, hnull, hb.1, hb.2⟩

/-- Deleting a cycle edge from `balancedCycleFour` reduces its net Laplacian nullity from `2` to
`1`. -/
theorem netLapNullity_deleteEdges_balancedCycleFour :
    (balancedCycleFour.deleteEdges {s(0, 1)}).netLapNullity = 1 := by
  have hdel := netLapNullity_deleteEdges_of_isCactus_eq_sub_one balancedCycleFour
    isCactus_balancedCycleFour balancedCycleFour_cycle_balanced.2
    balancedCycleFour_cycle_balanced.1
  have h2 := netLapNullity_balancedCycleFour.1
  omega

/-- The all-positive signed triangle `allPos (SimpleGraph.cycleGraph 3)` is a signed cactus
graph. -/
theorem isCactus_allPos_cycleGraph_three :
    (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).toSimpleGraph.IsCactus := by
  rw [SignedSimpleGraph.toSimpleGraph_allPos]
  exact SimpleGraph.isCactus_cycleGraph_three

private def cycleThreeWalk : (SimpleGraph.cycleGraph 3).Walk 0 0 :=
  have h01 : (SimpleGraph.cycleGraph 3).Adj 0 1 := by decide
  have h12 : (SimpleGraph.cycleGraph 3).Adj 1 2 := by decide
  have h20 : (SimpleGraph.cycleGraph 3).Adj 2 0 := by decide
  SimpleGraph.Walk.cons h01
    (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))

private lemma cycleThreeWalk_isCycle : cycleThreeWalk.IsCycle := by
  refine (SimpleGraph.Walk.isCycle_def cycleThreeWalk).mpr ⟨⟨by decide⟩, ?_, by decide⟩
  simp [cycleThreeWalk]

/-- Every simple cycle of `allPos (SimpleGraph.cycleGraph 3)` is unbalanced (`m⁺(C) ≠ m⁻(C)`),
and `s(0, 1)` lies on a simple cycle. -/
theorem allPos_cycleGraph_three_cycle_unbalanced :
    (∀ C : (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).toSimpleGraph.SimpleCycle,
        (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).posEdgeCount C.edges ≠
          (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).negEdgeCount C.edges) ∧
      ∃ C : (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).toSimpleGraph.SimpleCycle,
        s(0, 1) ∈ C.edges := by
  classical
  refine ⟨fun C ↦ ?_, ?_⟩
  · have hsub : (C.edges : Set (Sym2 (Fin 3))) ⊆
        (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).toSimpleGraph.edgeSet := fun _ he ↦
      C.edges_subset_edgeSet he
    have hsum := (SignedSimpleGraph.allPos
      (SimpleGraph.cycleGraph 3)).posEdgeCount_add_negEdgeCount_eq_card hsub
    have hneg0 : (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).negEdgeCount C.edges =
        0 := by
      rw [SignedSimpleGraph.negEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      rw [SignedSimpleGraph.neg_allPos_field, SimpleGraph.edgeSet_bot]
      simp
    have h3 : 3 ≤ C.edges.card := by
      simpa [SimpleGraph.SimpleCycle.length_def] using C.three_le_length
    omega
  · let C₀ := simpleCycleCast (SignedSimpleGraph.toSimpleGraph_allPos (SimpleGraph.cycleGraph 3))
      (SimpleGraph.SimpleCycle.ofWalk cycleThreeWalk cycleThreeWalk_isCycle)
    refine ⟨C₀, ?_⟩
    change s(0, 1) ∈ (SimpleGraph.SimpleCycle.ofWalk cycleThreeWalk cycleThreeWalk_isCycle).edges
    simp [cycleThreeWalk]

/-- Sharpness witness for the lower bound `1`: `allPos (SimpleGraph.cycleGraph 3)` (`|V| = 3`,
`β = 1`) has `η = 1` and satisfies `1 ≤ η ≤ min (β + 1) (|V| - 1)`. -/
theorem netLapNullity_allPos_cycleGraph_three :
    (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).netLapNullity = 1 ∧
      1 ≤ (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).netLapNullity ∧
      (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).netLapNullity ≤
        min ((SimpleGraph.cycleGraph 3).cyclomaticNumber + 1) (Fintype.card (Fin 3) - 1) := by
  classical
  have hCac := isCactus_allPos_cycleGraph_three
  let eIso : (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).toSimpleGraph ≃g
      SimpleGraph.cycleGraph 3 :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rw [SignedSimpleGraph.toSimpleGraph_allPos]; exact Iff.rfl }
  have hnull : (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).netLapNullity = 1 :=
    (netLapNullity_eq_one_iff_of_isCactus (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3))
      hCac (by decide)).mpr allPos_cycleGraph_three_cycle_unbalanced.1
  have hb := netLapNullity_bounds_of_connected
    (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)) hCac.1 (by decide)
  rw [eIso.cyclomaticNumber_eq] at hb
  exact ⟨hnull, hb.1, hb.2⟩

/-- Deleting a cycle edge from `allPos (SimpleGraph.cycleGraph 3)` preserves net Laplacian nullity
`1`. -/
theorem netLapNullity_deleteEdges_allPos_cycleGraph_three :
    ((SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)).deleteEdges {s(0, 1)}).netLapNullity =
      1 :=
  (netLapNullity_deleteEdges_of_isCactus_eq_one
    (SignedSimpleGraph.allPos (SimpleGraph.cycleGraph 3)) isCactus_allPos_cycleGraph_three
    allPos_cycleGraph_three_cycle_unbalanced.2 allPos_cycleGraph_three_cycle_unbalanced.1).1

end Witnesses

end Papers.arxiv_2310_12784
