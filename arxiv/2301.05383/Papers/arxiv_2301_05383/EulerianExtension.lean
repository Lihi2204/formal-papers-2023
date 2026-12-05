module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Edge Constrained Eulerian Extensions",
arXiv:2301.05383 (v1), https://arxiv.org/abs/2301.05383.
Original paper copyright (c) 2023 Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_05383.Defs

import Papers.arxiv_2301_05383.OddReduction

/-!
# Sufficient Conditions for Edge-Constrained Eulerian Extendability

This module formalizes the main edge-constrained Eulerian extension theorem from Ghurumuruhan
Ganesan, *"Edge Constrained Eulerian Extensions"* (`arXiv:2301.05383v1`, Section 2):

1. **Sharp degree-threshold theorem (`β < 1 / 2`)**:
   `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_of_lt_half` proves that for
   every `α > 0` and `0 < β < 1 / 2`, there exists an explicit vertex threshold `N ≥ 1` above
   which every connected `n`-vertex simple graph `G` satisfying `(G.maxDegree : ℝ) ≤ β * n` and
   `#G.edgeFinset ≤ m - n` is `m`-Eulerian extendable for every integer `m` in the range
   `2 * n ≤ m` and `(m : ℝ) ≤ α * n ^ (3 / 2)`.
2. **Main theorem of the paper (`β + 40 * α ^ 2 < 1 / 2`)**:
   `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable` (for arbitrary finite vertex
   types `V` of cardinality `n`) and
   `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_fin` (specialized to
   `SimpleGraph (Fin n)`).
3. **Concrete joint-satisfiability witness**:
   `Papers.«arxiv-2301.05383».exists_pathGraph_three_mul_isEulerianExtendable` instantiates the
   main theorem at `α = 1 / 20` and `β = 1 / 4` on `pathGraph n` with target edge count
   `m = 3 * n`, verifying all hypotheses simultaneously for sufficiently large `n`.

## Proof architecture

The proof combines the odd-degree non-edge matching reduction from
`Papers.«arxiv-2301.05383».OddReduction` (`Papers.«arxiv-2301.05383».exists_odd_reduction`,
leaving an even-sized odd-degree clique `C` of size `2 * z` with
`z * (2 * z - 1) ≤ #G.edgeFinset`) with an iterative minimum-added-degree edge-disjoint trail
augmentation across `z'` endpoint pairs of prescribed edge lengths summing to
`m - #G₀.edgeFinset`.

## Main declarations

- `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_of_lt_half`
- `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable`
- `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_fin`
- `Papers.«arxiv-2301.05383».exists_pathGraph_three_mul_isEulerianExtendable`

## Source correspondence

- Theorem 1 (`\label{thm_comp}`, with edge-range condition `\label{m_range2}` and degree/sparsity
  condition `\label{m_cond2}`): `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable`,
  `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_fin`, and the sharpened
  `β < 1 / 2` form
  `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_of_lt_half`.
- Proof of Theorem 1 (odd-degree matching reduction `\label{del_not}`, clique bound
  `\label{z_bound}`, prescribed walk-length partition `\label{w_def}`, and iterative edge-disjoint
  walk construction): `Papers.«arxiv-2301.05383».OddReduction` together with private Stage B
  trail-augmentation lemmas culminating in
  `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_of_lt_half`.
-/

public section

namespace Papers.arxiv_2301_05383

open Finset SimpleGraph

section StageBTrailAugmentation

private lemma exists_low_degree_nonneighbor {V : Type*} [Fintype V]
    {G₀ F : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel F.Adj]
    {C : Finset V} {n z' Δ M : ℕ} {α ε : ℝ} (hε : 0 < ε)
    (hn_card : Fintype.card V = n) (hn1 : 1 ≤ n) (hdisj : Disjoint G₀ F) (hC_card : #C = 2 * z')
    (hG₀_deg : ∀ w : V, G₀.degree w ≤ Δ + 1) (hΔ : (Δ : ℝ) ≤ (1 / 2 - ε) * (n : ℝ))
    (hbudget : 2 * (z' : ℝ) + (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) + 4 ≤ ε * (n : ℝ))
    (hF_edges : #F.edgeFinset < M) (hM_bound : (M : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n))
    {x v_target : V} (hF_vt : F.degree v_target = 0)
    (hF_x : F.degree x ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ + 1) :
    ∃ y : V, y ∉ C ∧ y ≠ x ∧ ¬ G₀.Adj x y ∧ ¬ F.Adj x y ∧
      ¬ G₀.Adj y v_target ∧ ¬ F.Adj y v_target ∧
      F.degree y ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ := by
  classical
  let D₀ : ℕ := ⌊(2 * α / ε) * Real.sqrt n⌋₊
  let H : SimpleGraph V := G₀ ⊔ F
  let A : Finset V := Finset.univ.filter fun y : V ↦
    y ∉ C ∧ y ≠ x ∧ ¬ H.Adj x y ∧ ¬ H.Adj v_target y
  have hsub_compl : Finset.univ \ A ⊆
      ((C ∪ {x}) ∪ H.neighborFinset x) ∪ H.neighborFinset v_target := fun y hy ↦ by
    simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      Finset.mem_union, Finset.mem_singleton, mem_neighborFinset] at hy ⊢
    grind
  have hcompl_card : #(Finset.univ \ A) ≤ 2 * Δ + 2 * z' + D₀ + 4 := by
    have h1 := Finset.card_le_card hsub_compl
    have h2 : #(((C ∪ {x}) ∪ H.neighborFinset x) ∪ H.neighborFinset v_target) ≤
        #C + #{x} + #(H.neighborFinset x) + #(H.neighborFinset v_target) := by
      calc #(((C ∪ {x}) ∪ H.neighborFinset x) ∪ H.neighborFinset v_target)
          ≤ #(C ∪ {x} ∪ H.neighborFinset x) + #(H.neighborFinset v_target) :=
            Finset.card_union_le ..
        _ ≤ #(C ∪ {x}) + #(H.neighborFinset x) + #(H.neighborFinset v_target) :=
            Nat.add_le_add_right (Finset.card_union_le ..) _
        _ ≤ #C + #{x} + #(H.neighborFinset x) + #(H.neighborFinset v_target) :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le ..) _) _
    rw [hC_card, Finset.card_singleton, card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree, degree_sup_of_disjoint hdisj x,
      degree_sup_of_disjoint hdisj v_target, hF_vt] at h2
    have hxG := hG₀_deg x
    have hvG := hG₀_deg v_target
    have hxF : F.degree x ≤ D₀ + 1 := hF_x
    omega
  have hsum_A : #A + #(Finset.univ \ A) = n := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A),
      Finset.card_univ, hn_card]
  have hA_real : ε * (n : ℝ) ≤ (#A : ℝ) := by
    have hsum_r : (#A : ℝ) + (#(Finset.univ \ A) : ℝ) = (n : ℝ) := by exact_mod_cast hsum_A
    have hcompl_r : (#(Finset.univ \ A) : ℝ) ≤ 2 * (Δ : ℝ) + 2 * (z' : ℝ) + (D₀ : ℝ) + 4 := by
      exact_mod_cast hcompl_card
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hA_nonempty : A.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hε hn_pos) hA_real
    exact_mod_cast this
  obtain ⟨y, hyA, hy_min⟩ := Finset.exists_min_image A (fun z ↦ F.degree z) hA_nonempty
  have hdeg_sum : #A * F.degree y < 2 * M := by
    have h1 : #A * F.degree y ≤ ∑ z ∈ A, F.degree z := by
      calc #A * F.degree y
          = ∑ _ ∈ A, F.degree y := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ A, F.degree z := Finset.sum_le_sum fun z hz ↦ hy_min z hz
    have h2 : ∑ z ∈ A, F.degree z ≤ 2 * #F.edgeFinset := by
      rw [← F.sum_degrees_eq_twice_card_edges]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega
  have hy_le : F.degree y ≤ D₀ := by
    refine Nat.le_floor ?_
    have hlt_r : (#A : ℝ) * (F.degree y : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hdeg_sum
    have hprod_le : (ε * (n : ℝ)) * (F.degree y : ℝ) ≤ (#A : ℝ) * (F.degree y : ℝ) :=
      mul_le_mul_of_nonneg_right hA_real (Nat.cast_nonneg _)
    have hlt2 : ε * (F.degree y : ℝ) * (n : ℝ) < (2 * α * Real.sqrt n) * (n : ℝ) := by
      nlinarith
    have hlt3 : ε * (F.degree y : ℝ) < 2 * α * Real.sqrt n :=
      (mul_lt_mul_iff_left₀ hn_pos).mp hlt2
    rw [div_mul_eq_mul_div, le_div_iff₀' hε]
    exact le_of_lt hlt3
  simp only [A, H, Finset.mem_filter, Finset.mem_univ, true_and, sup_adj] at hyA
  obtain ⟨hyC, hyx, hnxy, hnvty⟩ := hyA
  push Not at hnxy hnvty
  exact ⟨y, hyC, hyx, hnxy.1, hnxy.2, fun h ↦ hnvty.1 h.symm, fun h ↦ hnvty.2 h.symm, hy_le⟩

private lemma exists_trail_augmentation {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    {C U S : Finset V} {n z' Δ M : ℕ} {α ε : ℝ} (hε : 0 < ε)
    (hn_card : Fintype.card V = n) (hn1 : 1 ≤ n) (hC_card : #C = 2 * z')
    (hG₀_deg : ∀ w : V, G₀.degree w ≤ Δ + 1) (hΔ : (Δ : ℝ) ≤ (1 / 2 - ε) * (n : ℝ))
    (hbudget : 2 * (z' : ℝ) + (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) + 4 ≤ ε * (n : ℝ))
    (hM_bound : (M : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n))
    (hU_sub : U ⊆ C) {v_target : V} (hv_U : v_target ∈ U) :
    ∀ {L : ℕ}, 2 ≤ L →
      ∀ (x : V) (F : SimpleGraph V) [DecidableRel F.Adj],
        x ∉ U → Disjoint G₀ F → #F.edgeFinset + L ≤ M → (∀ c ∈ U, F.degree c = 0) →
        F.degree x ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ + 1 →
        (∀ z : V, z ∉ C → F.degree z ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ + 2) →
        (∀ z : V, Odd (F.degree z) ↔ z ∈ symmDiff S {x}) →
        ∃ (F' : SimpleGraph V) (_ : DecidableRel F'.Adj),
          Disjoint G₀ F' ∧ #F'.edgeFinset = #F.edgeFinset + L ∧
          (∀ c ∈ U.erase v_target, F'.degree c = 0) ∧
          (∀ z : V, z ∉ C → F'.degree z ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ + 2) ∧
          (∀ z : V, Odd (F'.degree z) ↔ z ∈ symmDiff S {v_target}) := by
  let D₀ : ℕ := ⌊(2 * α / ε) * Real.sqrt n⌋₊
  have hv_C : v_target ∈ C := hU_sub hv_U
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    intro x F _ hx_not_U hdisj hF_edges hU_deg0 hF_x hF_out hF_odd
    have hx_ne_vt : x ≠ v_target := fun h ↦ hx_not_U (h ▸ hv_U)
    obtain ⟨y, hy_not_C, hy_ne_x, hnG_xy, hnF_xy, hnG_yvt, hnF_yvt, hy_deg⟩ :=
      exists_low_degree_nonneighbor hε hn_card hn1 hdisj hC_card hG₀_deg hΔ hbudget
        (by omega) hM_bound (hU_deg0 v_target hv_U) hF_x
    have hx_ne_y : x ≠ y := hy_ne_x.symm
    have hy_ne_vt : y ≠ v_target := fun h ↦ hy_not_C (h ▸ hv_C)
    let F₁ : SimpleGraph V := F ⊔ edge x y
    have hdisj_Fe₁ : Disjoint F (edge x y) := F.disjoint_edge.mpr hnF_xy
    have hnF₁_yvt : ¬ F₁.Adj y v_target := by
      rw [sup_adj, edge_adj]
      rintro (hF | ⟨⟨rfl, -⟩ | ⟨-, rfl⟩, -⟩)
      exacts [hnF_yvt hF, hy_ne_x rfl, hx_ne_vt rfl]
    have hdisj_F₁e₂ : Disjoint (F ⊔ edge x y) (edge y v_target) :=
      (F ⊔ edge x y).disjoint_edge.mpr hnF₁_yvt
    refine ⟨(F ⊔ edge x y) ⊔ edge y v_target, inferInstance,
      disjoint_sup_right.mpr ⟨disjoint_sup_right.mpr ⟨hdisj, G₀.disjoint_edge.mpr hnG_xy⟩,
        G₀.disjoint_edge.mpr hnG_yvt⟩,
      by rw [card_edgeFinset_sup_edge_eq hnF₁_yvt hy_ne_vt,
          card_edgeFinset_sup_edge_eq hnF_xy hx_ne_y],
      fun c hc ↦ ?_, fun z hz_not_C ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨hc_ne_vt, hc_U⟩ := Finset.mem_erase.mp hc
      have hc_ne_x : c ≠ x := fun h ↦ hx_not_U (h ▸ hc_U)
      have hc_ne_y : c ≠ y := fun h ↦ hy_not_C (h ▸ hU_sub hc_U)
      rw [degree_sup_of_disjoint hdisj_F₁e₂, degree_sup_of_disjoint hdisj_Fe₁,
        degree_edge_of_ne hx_ne_y, degree_edge_of_ne hy_ne_vt]
      simp [hc_ne_x, hc_ne_y, hc_ne_vt, hU_deg0 c hc_U]
    · have hz_ne_vt : z ≠ v_target := fun h ↦ hz_not_C (h ▸ hv_C)
      rw [degree_sup_of_disjoint hdisj_F₁e₂, degree_sup_of_disjoint hdisj_Fe₁,
        degree_edge_of_ne hx_ne_y, degree_edge_of_ne hy_ne_vt]
      by_cases hzy : z = y
      · subst hzy
        simp only [hy_ne_x, or_true, ↓reduceIte, true_or]
        omega
      · by_cases hzx : z = x
        · subst hzx
          simp only [true_or, ↓reduceIte, hx_ne_y, hz_ne_vt, or_self]
          omega
        · have := hF_out z hz_not_C
          simp only [hzx, hzy, hz_ne_vt, or_self, ↓reduceIte]
          omega
    · have hodd₁ : ∀ w : V, Odd ((F ⊔ edge x y).degree w) ↔ w ∈ symmDiff S {y} := fun w ↦ by
        rw [odd_degree_sup_edge_iff hF_odd hx_ne_y hnF_xy w, symmDiff_singleton_pair S hx_ne_y]
      rw [odd_degree_sup_edge_iff hodd₁ hy_ne_vt hnF₁_yvt z, symmDiff_singleton_pair S hy_ne_vt]
  | succ L' hL' ih =>
    intro x F _ hx_not_U hdisj hF_edges hU_deg0 hF_x hF_out hF_odd
    obtain ⟨y, hy_not_C, hy_ne_x, hnG_xy, hnF_xy, -, -, hy_deg⟩ :=
      exists_low_degree_nonneighbor hε hn_card hn1 hdisj hC_card hG₀_deg hΔ hbudget
        (by omega) hM_bound (hU_deg0 v_target hv_U) hF_x
    have hx_ne_y : x ≠ y := hy_ne_x.symm
    have hy_not_U : y ∉ U := fun h ↦ hy_not_C (hU_sub h)
    have hdisj_Fe₁ : Disjoint F (edge x y) := F.disjoint_edge.mpr hnF_xy
    obtain ⟨F', instF', hdisj', hcard', hU', hout', hodd'⟩ :=
      ih y (F ⊔ edge x y) hy_not_U
        (disjoint_sup_right.mpr ⟨hdisj, G₀.disjoint_edge.mpr hnG_xy⟩)
        (by rw [card_edgeFinset_sup_edge_eq hnF_xy hx_ne_y]; omega)
        (fun c hc ↦ by
          have hc_ne_x : c ≠ x := fun h ↦ hx_not_U (h ▸ hc)
          have hc_ne_y : c ≠ y := fun h ↦ hy_not_C (h ▸ hU_sub hc)
          rw [degree_sup_of_disjoint hdisj_Fe₁, degree_edge_of_ne hx_ne_y]
          simp [hc_ne_x, hc_ne_y, hU_deg0 c hc])
        (by
          rw [degree_sup_of_disjoint hdisj_Fe₁, degree_edge_of_ne hx_ne_y]
          simp only [or_true, ↓reduceIte]
          omega)
        (fun z hz_not_C ↦ by
          rw [degree_sup_of_disjoint hdisj_Fe₁, degree_edge_of_ne hx_ne_y]
          by_cases hzx : z = x
          · subst hzx; simp only [true_or, ↓reduceIte]; omega
          · by_cases hzy : z = y
            · subst hzy; simp only [or_true, ↓reduceIte]; omega
            · have := hF_out z hz_not_C; simp only [hzx, hzy, or_self, ↓reduceIte]; omega)
        (fun z ↦ by
          rw [odd_degree_sup_edge_iff hF_odd hx_ne_y hnF_xy z,
            symmDiff_singleton_pair S hx_ne_y])
    rw [card_edgeFinset_sup_edge_eq hnF_xy hx_ne_y] at hcard'
    exact ⟨F', instF', hdisj', by omega, hU', hout', hodd'⟩

private lemma exists_all_trails_augmentation {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj]
    {n z' Δ M : ℕ} {α ε : ℝ} (hε : 0 < ε)
    (hn_card : Fintype.card V = n) (hn1 : 1 ≤ n)
    (hG₀_deg : ∀ w : V, G₀.degree w ≤ Δ + 1) (hΔ : (Δ : ℝ) ≤ (1 / 2 - ε) * (n : ℝ))
    (hbudget : 2 * (z' : ℝ) + (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) + 4 ≤ ε * (n : ℝ))
    (hM_bound : (M : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n))
    {u v : Fin z' → V} (hu_inj : ∀ i j, u i = u j → i = j)
    (hv_inj : ∀ i j, v i = v j → i = j) (huv_ne : ∀ i j, u i ≠ v j)
    {w : Fin z' → ℕ} (hw_ge : ∀ i : Fin z', 2 ≤ w i) (hw_sum : ∑ i : Fin z', w i = M) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      Disjoint G₀ F ∧ #F.edgeFinset = M ∧
      (∀ z : V, Odd (F.degree z) ↔ z ∈ Finset.univ.image u ∪ Finset.univ.image v) := by
  let C : Finset V := Finset.univ.image u ∪ Finset.univ.image v
  have hC_card : #C = 2 * z' := by
    have hdisj_uv : Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx₂
      exact huv_ne i j hj.symm
    rw [Finset.card_union_of_disjoint hdisj_uv, Finset.card_image_of_injective _ hu_inj,
      Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    omega
  let Vis : ℕ → Finset V := fun k ↦
    (Finset.univ.filter fun i : Fin z' ↦ i.1 < k).biUnion fun i ↦ ({u i, v i} : Finset V)
  let Unvis : ℕ → Finset V := fun k ↦
    (Finset.univ.filter fun i : Fin z' ↦ k ≤ i.1).biUnion fun i ↦ ({u i, v i} : Finset V)
  let EdgeSum : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin z' ↦ i.1 < k), w i
  have hUnvis_sub : ∀ k, Unvis k ⊆ C := fun k z hz ↦ by
    simp only [Unvis, C, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image] at hz ⊢
    rcases hz with ⟨i, -, rfl | rfl⟩; exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
  have hloop : ∀ k ≤ z',
      ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
        Disjoint G₀ F ∧ #F.edgeFinset = EdgeSum k ∧ (∀ c ∈ Unvis k, F.degree c = 0) ∧
        (∀ z : V, z ∉ C → F.degree z ≤ ⌊(2 * α / ε) * Real.sqrt n⌋₊ + 2) ∧
        (∀ z : V, Odd (F.degree z) ↔ z ∈ Vis k) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨⊥, inferInstance, disjoint_bot_right, by simp [EdgeSum], fun _ _ ↦ by simp,
        fun _ _ ↦ by simp, fun _ ↦ by simp [Vis]⟩
    | succ k ih =>
      intro hk
      obtain ⟨F, instF, hdisj, hcardF, hUnvis_deg, hout, hodd⟩ := ih (Nat.le_of_succ_le hk)
      let _ : DecidableRel F.Adj := instF
      let i₀ : Fin z' := ⟨k, hk⟩
      have hu_unvis : u i₀ ∈ Unvis k := by
        simp only [Unvis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]; exact ⟨i₀, le_rfl, .inl rfl⟩
      let U : Finset V := (Unvis k).erase (u i₀)
      have hv_U : v i₀ ∈ U := by
        refine Finset.mem_erase.mpr ⟨(huv_ne i₀ i₀).symm, ?_⟩
        simp only [Unvis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]; exact ⟨i₀, le_rfl, .inr rfl⟩
      have hU_erase : U.erase (v i₀) = Unvis (k + 1) := by
        ext z
        simp only [U, Unvis, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hne_v, hne_u, j, hjk, hjz⟩ ↦ ⟨j, ?_, hjz⟩, fun ⟨j, hjk1, hjz⟩ ↦ ?_⟩
        · by_contra! hlt
          have hji : j = i₀ := Fin.ext (by dsimp [i₀]; omega)
          subst hji; rcases hjz with rfl | rfl; exacts [hne_u rfl, hne_v rfl]
        · refine ⟨?_, ?_, j, by omega, hjz⟩
          · rintro rfl; rcases hjz with h | h
            exacts [huv_ne j i₀ h.symm,
              by have := congrArg Fin.val (hv_inj i₀ j h); dsimp [i₀] at this; omega]
          · rintro rfl; rcases hjz with h | h
            exacts [by have := congrArg Fin.val (hu_inj i₀ j h); dsimp [i₀] at this; omega,
              huv_ne i₀ j h]
      have hfilt_step : (Finset.univ.filter fun i : Fin z' ↦ i.1 < k + 1) =
          insert i₀ (Finset.univ.filter fun i : Fin z' ↦ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun h ↦ by by_cases hik : i.1 = k; exacts [.inl (Fin.ext hik), .inr (by omega)],
          fun h ↦ by
            rcases h with rfl | h <;> [exact Nat.lt_succ_self k; exact Nat.lt_succ_of_lt h]⟩
      have hEdge_step : EdgeSum k + w i₀ = EdgeSum (k + 1) := by
        have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin z' ↦ i.1 < k) := by simp [i₀]
        simp only [EdgeSum, hfilt_step, Finset.sum_insert hnot, add_comm]
      have hEdge_le_M : EdgeSum (k + 1) ≤ M := by
        rw [← hw_sum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      let S : Finset V := insert (u i₀) (Vis k)
      have hu_not_Vis : u i₀ ∉ Vis k := by
        simp only [Vis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨j, hjk, h | h⟩
        exacts [by have := congrArg Fin.val (hu_inj i₀ j h); dsimp [i₀] at this; omega,
          huv_ne i₀ j h]
      have hv_not_Vis : v i₀ ∉ Vis k := by
        simp only [Vis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨j, hjk, h | h⟩
        exacts [huv_ne j i₀ h.symm,
          by have := congrArg Fin.val (hv_inj i₀ j h); dsimp [i₀] at this; omega]
      have hVis_step : Vis (k + 1) = insert (v i₀) (insert (u i₀) (Vis k)) := by
        simp only [Vis, hfilt_step, Finset.biUnion_insert]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; grind
      have hsymm_u : symmDiff S {u i₀} = Vis k := by
        ext z; simp only [S, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]; grind
      have hsymm_v : symmDiff S {v i₀} = Vis (k + 1) := by
        have hne_vu : v i₀ ≠ u i₀ := (huv_ne i₀ i₀).symm
        rw [hVis_step]; ext z
        simp only [S, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]; grind
      obtain ⟨F', instF', hdisj', hcard', hU', hout', hodd'⟩ :=
        exists_trail_augmentation hε hn_card hn1 hC_card hG₀_deg hΔ hbudget hM_bound
          ((Finset.erase_subset _ _).trans (hUnvis_sub k)) hv_U (hw_ge i₀) (u i₀) F
          (Finset.notMem_erase _ _) hdisj (by omega)
          (fun c hc ↦ hUnvis_deg c (Finset.mem_of_mem_erase hc))
          (by rw [hUnvis_deg (u i₀) hu_unvis]; exact Nat.zero_le _) hout
          (fun z ↦ by rw [hsymm_u]; exact hodd z)
      refine ⟨F', instF', hdisj', by omega, ?_, hout', fun z ↦ by rw [← hsymm_v]; exact hodd' z⟩
      rwa [← hU_erase]
  obtain ⟨F, instF, hdisj, hcardF, -, -, hodd⟩ := hloop z' le_rfl
  have hEdge_all : EdgeSum z' = M := by
    rw [← hw_sum]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext i; simp
  have hVis_all : Vis z' = Finset.univ.image u ∪ Finset.univ.image v := by
    ext z
    simp only [Vis, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨i, _, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with rfl | rfl; exacts [.inl ⟨i, rfl⟩, .inr ⟨i, rfl⟩]
    · rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩; exacts [⟨i, i.2, .inl rfl⟩, ⟨i, i.2, .inr rfl⟩]
  refine ⟨F, instF, hdisj, ?_, fun z ↦ ?_⟩
  · rw [← hEdge_all]; exact hcardF
  · rw [← hVis_all]; exact hodd z

end StageBTrailAugmentation

section MainTheorems

private lemma threshold_numerical_bounds {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {n z' b m : ℕ},
      N ≤ n →
      b ≤ m →
      (m : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n) →
      (z' = 1 ∨ z' * (2 * z' - 1) ≤ b) →
      81 ≤ n ∧
      4 * z' ≤ n ∧
      2 * (z' : ℝ) + (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) + 4 ≤ ε * (n : ℝ) := by
  let c : ℝ := min (1 / 4) (ε / 6)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_quarter : c ≤ 1 / 4 := min_le_left _ _
  have hc_eps : c ≤ ε / 6 := min_le_right _ _
  let R : ℝ :=
    max 81 (max (1 / c) (max ((α / c ^ 2) ^ 2) (max ((6 * α / ε ^ 2) ^ 2) (12 / ε))))
  let N : ℕ := ⌈R⌉₊
  have h81_R : (81 : ℝ) ≤ R := le_max_left _ _
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := le_trans (by norm_num) (le_trans h81_R (Nat.le_ceil R))
    exact_mod_cast this
  refine ⟨N, hN1, fun {n z' b m} hNn hbm hm hz' ↦ ?_⟩
  have hRn : R ≤ (n : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast hNn)
  have h81_n : 81 ≤ n := by
    have : (81 : ℝ) ≤ (n : ℝ) := le_trans h81_R hRn
    exact_mod_cast this
  have h1c_n : 1 / c ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hRn
  have hαc_n : (α / c ^ 2) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hRn
  have h6α_n : (6 * α / ε ^ 2) ^ 2 ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hRn
  have h12ε_n : 12 / ε ≤ (n : ℝ) :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hRn
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hz'_le_cn : (z' : ℝ) ≤ c * (n : ℝ) := by
    rcases hz' with rfl | hz'_sq
    · simpa [mul_comm] using (div_le_iff₀ hc).mp h1c_n
    · by_cases hz'0 : z' = 0
      · subst hz'0; simp only [Nat.cast_zero]; positivity
      · have hz'1 : 1 ≤ z' := Nat.pos_of_ne_zero hz'0
        have hsq_nat : z' * z' ≤ m := by
          have : z' * z' ≤ z' * (2 * z' - 1) := Nat.mul_le_mul_left z' (by omega)
          omega
        have hsq_r : (z' : ℝ) ^ 2 ≤ α * ((n : ℝ) * Real.sqrt n) := by
          have hcast : ((z' * z' : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsq_nat
          push_cast at hcast
          nlinarith
        have hα_sqrt : α ≤ Real.sqrt n * c ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hc)).mp (Real.le_sqrt_of_sq_le hαc_n)
        have hprod : α * ((n : ℝ) * Real.sqrt n) ≤ (c * (n : ℝ)) ^ 2 := by
          calc α * ((n : ℝ) * Real.sqrt n)
              ≤ (Real.sqrt n * c ^ 2) * ((n : ℝ) * Real.sqrt n) :=
                mul_le_mul_of_nonneg_right hα_sqrt (by positivity)
            _ = c ^ 2 * (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
            _ = (c * (n : ℝ)) ^ 2 := by rw [Real.mul_self_sqrt hn_nonneg]; ring
        have hcn_nonneg : 0 ≤ c * (n : ℝ) := by positivity
        nlinarith
  have h4z' : 4 * z' ≤ n := by
    have : (4 : ℝ) * (z' : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hD₀_le : (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) ≤ (ε / 3) * (n : ℝ) := by
    have hfloor : (⌊(2 * α / ε) * Real.sqrt n⌋₊ : ℝ) ≤ (2 * α / ε) * Real.sqrt n :=
      Nat.floor_le (by positivity)
    have h6α_sqrt : 6 * α ≤ Real.sqrt n * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp (Real.le_sqrt_of_sq_le h6α_n)
    have hstep : (2 * α / ε) * Real.sqrt n ≤ (ε / 3) * (n : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hε]
      calc 2 * α * Real.sqrt n
          = (1 / 3) * (6 * α) * Real.sqrt n := by ring
        _ ≤ (1 / 3) * (Real.sqrt n * ε ^ 2) * Real.sqrt n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h6α_sqrt (by norm_num)) (Real.sqrt_nonneg _)
        _ = (ε / 3) * (Real.sqrt n * Real.sqrt n) * ε := by ring
        _ = (ε / 3) * (n : ℝ) * ε := by rw [Real.mul_self_sqrt hn_nonneg]
    exact le_trans hfloor hstep
  have h4_le : (4 : ℝ) ≤ (ε / 3) * (n : ℝ) := by
    have := (div_le_iff₀ hε).mp h12ε_n
    linarith
  exact ⟨h81_n, h4z', by nlinarith⟩

universe u in
/-- For every `α > 0` and `β ∈ (0, 1 / 2)`, there exists a vertex threshold `N ≥ 1` such that for
all `n ≥ N` and every integer `m` satisfying `2 * n ≤ m` and `(m : ℝ) ≤ α * n ^ (3 / 2)`, every
connected simple graph `G` on an `n`-element vertex type `V` with `(G.maxDegree : ℝ) ≤ β * n` and
`#G.edgeFinset ≤ m - n` is `m`-Eulerian extendable. -/
theorem exists_threshold_isEulerianExtendable_of_lt_half
    {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Set.Ioo 0 (1 / 2)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {n m : ℕ},
      N ≤ n → Fintype.card V = n →
      2 * n ≤ m → (m : ℝ) ≤ α * (n : ℝ) ^ ((3 : ℝ) / 2) →
      G.Connected → (G.maxDegree : ℝ) ≤ β * (n : ℝ) →
      #G.edgeFinset ≤ m - n → IsEulerianExtendable G m := by
  let ε : ℝ := 1 / 2 - β
  have hε : 0 < ε := by dsimp only [ε]; linarith [hβ.2]
  obtain ⟨N, hN1, hN_spec⟩ := threshold_numerical_bounds hα hε
  refine ⟨N, hN1, fun {V} _ G _ {n m} hNn hn_card hm_low hm_high hG hΔ hb ↦ ?_⟩
  classical
  have hm_sqrt : (m : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n) := by
    rwa [← rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg n)]
  have hnm : n ≤ m := by omega
  have hb_le_m : #G.edgeFinset ≤ m := by omega
  have h81_pre : 81 ≤ n := (hN_spec hNn hb_le_m hm_sqrt (.inl rfl)).1
  have hΔ_lt : G.maxDegree < n - 1 := by
    have hβ_half : β < 1 / 2 := hβ.2
    have h81_r : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h81_pre
    have hlt_r : (G.maxDegree : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    exact_mod_cast hlt_r
  obtain ⟨G₀, instG₀, z', u, v, hz'1, hG_le_G₀, hG₀_deg, hG₀_edges_le, hn_half_le_M,
    hz'_bound, hu_inj, hv_inj, huv_ne, hG₀_odd⟩ :=
    exists_odd_reduction G hn_card h81_pre hΔ_lt hnm hb
  let _ : DecidableRel G₀.Adj := instG₀
  obtain ⟨h81, h4z', hbudget⟩ := hN_spec hNn hb_le_m hm_sqrt hz'_bound
  let M : ℕ := m - #G₀.edgeFinset
  have hM_bound : (M : ℝ) ≤ α * ((n : ℝ) * Real.sqrt n) :=
    le_trans (by exact_mod_cast Nat.sub_le m #G₀.edgeFinset) hm_sqrt
  have h2z'_le_M : 2 * z' ≤ M := by dsimp only [M]; omega
  have hq_ge : 2 ≤ M / z' := (Nat.le_div_iff_mul_le hz'1).mpr h2z'_le_M
  let w : Fin z' → ℕ := fun i ↦ if i.1 < M % z' then M / z' + 1 else M / z'
  have hw_ge : ∀ i : Fin z', 2 ≤ w i := fun i ↦ by
    dsimp only [w]; split_ifs <;> omega
  have hw_sum : ∑ i : Fin z', w i = M := sum_quot_rem_partition hz'1
  have hΔ_eps : (G.maxDegree : ℝ) ≤ (1 / 2 - ε) * (n : ℝ) := by simpa [ε] using hΔ
  obtain ⟨F, instF, hdisj, hF_edges, hF_odd⟩ :=
    exists_all_trails_augmentation hε hn_card (by omega) hG₀_deg hΔ_eps hbudget hM_bound
      hu_inj hv_inj huv_ne hw_ge hw_sum
  let _ : DecidableRel F.Adj := instF
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine (isEulerianExtendable_iff_exists_even_degree_of_connected hG).mpr
    ⟨G₀ ⊔ F, inferInstance, hG_le_G₀.trans le_sup_left, ?_, fun z ↦ ?_⟩
  · rw [card_edgeFinset_sup_of_disjoint hdisj, hF_edges]
    omega
  · rw [degree_sup_of_disjoint hdisj]
    by_cases hz : z ∈ Finset.univ.image u ∪ Finset.univ.image v
    · exact ((hG₀_odd z).mpr hz).add_odd ((hF_odd z).mpr hz)
    · exact (Nat.not_odd_iff_even.mp (mt (hG₀_odd z).mp hz)).add
        (Nat.not_odd_iff_even.mp (mt (hF_odd z).mp hz))

universe u in
/-- For every `α, β ∈ (0, 1)` satisfying `β + 40 * α ^ 2 < 1 / 2`, there exists a vertex threshold
`N ≥ 1` such that for all `n ≥ N` and every integer `m` satisfying `2 * n ≤ m` and
`(m : ℝ) ≤ α * n ^ (3 / 2)`, every connected simple graph `G` on an `n`-element vertex type `V`
with `(G.maxDegree : ℝ) ≤ β * n` and `#G.edgeFinset ≤ m - n` is `m`-Eulerian extendable. -/
theorem exists_threshold_isEulerianExtendable
    {α β : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hαβ : β + 40 * α ^ 2 < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {n m : ℕ},
      N ≤ n → Fintype.card V = n →
      2 * n ≤ m → (m : ℝ) ≤ α * (n : ℝ) ^ ((3 : ℝ) / 2) →
      G.Connected → (G.maxDegree : ℝ) ≤ β * (n : ℝ) →
      #G.edgeFinset ≤ m - n → IsEulerianExtendable G m := by
  have hα_pos : 0 < α := hα.1
  have hα2 : 0 < 40 * α ^ 2 := by positivity
  have hβ_half : β < 1 / 2 := lt_trans (lt_add_of_pos_right β hα2) hαβ
  exact exists_threshold_isEulerianExtendable_of_lt_half hα_pos ⟨hβ.1, hβ_half⟩

/-- Specialization of `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable` to simple
graphs on `Fin n`: for every `α, β ∈ (0, 1)` satisfying `β + 40 * α ^ 2 < 1 / 2`, there exists
`N ≥ 1` such that every connected graph `G : SimpleGraph (Fin n)` (`n ≥ N`) with
`(G.maxDegree : ℝ) ≤ β * n` and `#G.edgeFinset ≤ m - n` is `m`-Eulerian extendable whenever
`2 * n ≤ m` and `(m : ℝ) ≤ α * n ^ (3 / 2)`. -/
theorem exists_threshold_isEulerianExtendable_fin
    {α β : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hαβ : β + 40 * α ^ 2 < 1 / 2) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ ⦃n m : ℕ⦄, N ≤ n →
      2 * n ≤ m → (m : ℝ) ≤ α * (n : ℝ) ^ ((3 : ℝ) / 2) →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → (G.maxDegree : ℝ) ≤ β * (n : ℝ) →
        #G.edgeFinset ≤ m - n → IsEulerianExtendable G m := by
  obtain ⟨N, hN1, hN⟩ := exists_threshold_isEulerianExtendable.{0} hα hβ hαβ
  exact ⟨N, hN1, fun {n m} hNn hm_low hm_high G _ hG hΔ hb ↦
    hN G hNn (Fintype.card_fin n) hm_low hm_high hG hΔ hb⟩

/-- Concrete non-vacuity and joint-satisfiability witness at `α = 1 / 20` and `β = 1 / 4`
(`1 / 4 + 40 * (1 / 20) ^ 2 = 7 / 20 < 1 / 2`): there exists `N₀ ≥ 3600` such that for every
`n ≥ N₀`, the `n`-vertex path graph `pathGraph n` with target edge count `m = 3 * n` satisfies all
hypotheses of `Papers.«arxiv-2301.05383».exists_threshold_isEulerianExtendable_fin` simultaneously
and is `(3 * n)`-Eulerian extendable. -/
theorem exists_pathGraph_three_mul_isEulerianExtendable :
    ∃ N₀ : ℕ, 3600 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      2 * n ≤ 3 * n ∧
      ((3 * n : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) ∧
      (pathGraph n).Connected ∧
      ((pathGraph n).maxDegree : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ∧
      #(pathGraph n).edgeFinset ≤ 3 * n - n ∧
      IsEulerianExtendable (pathGraph n) (3 * n) := by
  obtain ⟨N, -, hN⟩ := exists_threshold_isEulerianExtendable_fin
    (α := 1 / 20) (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max N 3600, le_max_right N 3600, fun {n} hn ↦ ?_⟩
  have hNn : N ≤ n := le_trans (le_max_left N 3600) hn
  have h3600 : 3600 ≤ n := le_trans (le_max_right N 3600) hn
  have hm_low : 2 * n ≤ 3 * n := by omega
  have hm_high : ((3 * n : ℕ) : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg n), Nat.cast_mul, Nat.cast_ofNat]
    have h60 : (60 : ℝ) ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (3600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3600
      linarith
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  have hk : n - 3 + 3 = n := Nat.sub_add_cancel (by omega)
  have hcyc_deg : ∀ v : Fin n, (cycleGraph n).degree v = 2 := by
    rw [← hk]
    exact fun v ↦ cycleGraph_degree_three_le
  have hmax_le_two : (pathGraph n).maxDegree ≤ 2 :=
    le_trans (maxDegree_mono pathGraph_le_cycleGraph)
      (maxDegree_le_of_forall_degree_le _ 2 fun v ↦ le_of_eq (hcyc_deg v))
  have hΔ : ((pathGraph n).maxDegree : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
    have hdeg_r : ((pathGraph n).maxDegree : ℝ) ≤ 2 := by exact_mod_cast hmax_le_two
    have hn_r : (3600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3600
    linarith
  have hb : #(pathGraph n).edgeFinset ≤ 3 * n - n := by
    have hle_cyc : #(pathGraph n).edgeFinset ≤ #(cycleGraph n).edgeFinset :=
      Finset.card_le_card (edgeFinset_mono pathGraph_le_cycleGraph)
    have hcyc_edges : 2 * #(cycleGraph n).edgeFinset = 2 * n := by
      rw [← (cycleGraph n).sum_degrees_eq_twice_card_edges]
      simp only [hcyc_deg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_comm]
    omega
  exact ⟨hm_low, hm_high, hconn, hΔ, hb, hN hNn hm_low hm_high (pathGraph n) hconn hΔ hb⟩

end MainTheorems

end Papers.arxiv_2301_05383
