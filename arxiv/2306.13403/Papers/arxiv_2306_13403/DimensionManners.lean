module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance
public import PaperLib.Combinatorics.Additive.PFRConjecture

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2306_13403.ModTwoLatticeReduction
import Papers.arxiv_2306_13403.NearUniformCoupling
import Papers.arxiv_2306_13403.RandomVariablesToSets
import Papers.arxiv_2306_13403.SmallEntropicDoubling

/-!
# Dimension and Manners' Theorem

This module formalizes Theorem 7.3 and Theorem 1.8 of Green–Manners–Tao, *Sumsets and entropy
revisited* (`arXiv:2306.13403`), giving an entropic proof of Manners' bound on the real affine
dimension of subsets of `ℤ^D` with small doubling.

## Main declarations

- `Papers.arxiv_2306_13403.exists_subsets_card_and_realAffineDim_le`: bipartite
  dimension-reduction theorem (Theorem 7.3) producing nonempty `A' ⊆ A`, `B' ⊆ B` with
  `log (#A / #A') + log (#B / #B') ≤ C₁ * k * (1 + k)` and
  `realAffineDim A', realAffineDim B' ≤ C₁ * k`.
- `Papers.arxiv_2306_13403.exists_subset_realAffineDim_le_of_addConst_le`: Manners' theorem
  (Theorem 1.8) for finite `A ⊆ ℤ^D` with `σ[A] ≤ K` (`K ≥ 1`), giving nonempty `A' ⊆ A`
  with `exp(-C * (log K) ^ 2) * #A ≤ #A'` and `realAffineDim A' ≤ C * log K`.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Theorem 7.3: `exists_subsets_card_and_realAffineDim_le`.
- Theorem 1.8: `exists_subset_realAffineDim_le_of_addConst_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section MannersTheorems

private lemma f_quadratic_step {C₁ a b : ℝ} (hC₁ : 0 ≤ C₁) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    C₁ * b * (1 + b) ≤ C₁ * a * (1 + a) - C₁ * (a - b) * (1 + a) := by
  have hmul : C₁ * b * (1 + b) ≤ C₁ * b * (1 + a) := by
    have hcb : 0 ≤ C₁ * b := mul_nonneg hC₁ hb0
    exact mul_le_mul_of_nonneg_left (by linarith) hcb
  linarith

private lemma log_div_add_log_div_add {α : Type*} {A₁ A₂ A₃ : Finset α}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) :
    Real.log ((#A₃ : ℝ) / (#A₁ : ℝ)) =
      Real.log ((#A₂ : ℝ) / (#A₁ : ℝ)) + Real.log ((#A₃ : ℝ) / (#A₂ : ℝ)) := by
  have hp₁ : (0 : ℝ) < #A₁ := Nat.cast_pos.mpr h₁.card_pos
  have hp₂ : (0 : ℝ) < #A₂ := Nat.cast_pos.mpr h₂.card_pos
  have hp₃ : (0 : ℝ) < #A₃ := Nat.cast_pos.mpr h₃.card_pos
  rw [Real.log_div hp₃.ne' hp₁.ne', Real.log_div hp₂.ne' hp₁.ne', Real.log_div hp₃.ne' hp₂.ne']
  ring


private lemma manners_small_mod2_step {D' : ℕ}
    {A₁ B₁ : Finset (Fin D' → ℤ)} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hspan : Submodule.span ℤ ((((A₁ - A₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)) ∪
      ((B₁ - B₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)))) = ⊤)
    (hε_le : entropicRuzsaDist ((PMF.uniformFinset A₁ hA₁).map phiModTwo)
      ((PMF.uniformFinset B₁ hB₁).map phiModTwo) ≤ min (1 / 480) prop13Const) :
    let k := entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁)
    (D' : ℝ) ≤ 100 * k ∨
      ∃ (Ax By : Finset (Fin D' → ℤ)) (hx : Ax.Nonempty) (hy : By.Nonempty),
        Ax ⊆ A₁ ∧ By ⊆ B₁ ∧ #Ax + #By < #A₁ + #B₁ ∧
        let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
        k' ≤ k ∧ Real.log ((#A₁ : ℝ) / (#Ax : ℝ)) + Real.log ((#B₁ : ℝ) / (#By : ℝ)) ≤
          8 * (k - k') := by
  classical
  intro k
  let φ : (Fin D' → ℤ) →+ (Fin D' → ZMod 2) := phiModTwo
  let uA₁ := PMF.uniformFinset A₁ hA₁
  let uB₁ := PMF.uniformFinset B₁ hB₁
  have huA₁_fin : uA₁.support.Finite := PMF.finite_support_uniformFinset A₁ hA₁
  have huB₁_fin : uB₁.support.Finite := PMF.finite_support_uniformFinset B₁ hB₁
  let qA := uA₁.map φ
  let qB := uB₁.map φ
  have hqA_fin : qA.support.Finite := by rw [PMF.support_map]; exact huA₁_fin.image φ
  have hqB_fin : qB.support.Finite := by rw [PMF.support_map]; exact huB₁_fin.image φ
  let ε := entropicRuzsaDist qA qB
  have hε_480 : ε ≤ 1 / 480 := hε_le.trans (min_le_left _ _)
  have hε_prop : ε ≤ prop13Const := hε_le.trans (min_le_right _ _)
  obtain ⟨H, H_fin, hH, hHne, hqA_H, hqB_H⟩ :=
    exists_subgroup_entropicRuzsaDist_le_twelve_mul hqA_fin hqB_fin hε_prop
  by_cases hH_top : H = ⊤
  · left
    have hH_univ : H_fin = Finset.univ := by
      ext w
      rw [← Finset.mem_coe, ← hH, SetLike.mem_coe, hH_top]
      simp
    have hH_card : #H_fin = 2 ^ D' := by
      rw [hH_univ, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
    have hlog2D : (D' : ℝ) * Real.log 2 ≤ 34 * k := by
      have h1 : Real.log #H_fin ≤
          pmfEntropy qA + 2 * entropicRuzsaDist qA (PMF.uniformFinset H_fin hHne) := by
        have heq := entropicRuzsaDist_uniformOfSubgroup hqA_fin H H_fin hH hHne
        have hq_nn : 0 ≤ pmfEntropy (qA.map (QuotientAddGroup.mk' H)) := pmfEntropy_nonneg _
        linarith
      have h2 : pmfEntropy qA ≤ 10 * k := (pmfEntropy_map_phiModTwo_le huA₁_fin huB₁_fin).1
      have h3 : Real.log #H_fin = (D' : ℝ) * Real.log 2 := by
        rw [hH_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h4 : ε ≤ k := entropicRuzsaDist_map_addMonoidHom_le φ huA₁_fin huB₁_fin
      linarith
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hD'34 : (D' : ℝ) * (69 / 100 : ℝ) ≤ 34 * k := by
      have hnn : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
      nlinarith
    linarith
  · right
    let πH := QuotientAddGroup.mk' H
    let ψ : (Fin D' → ℤ) →+ ((Fin D' → ZMod 2) ⧸ H) := πH.comp φ
    have hψ_nontriv : ∃ v : Fin D' → ℤ, ψ v ≠ 0 := by
      have hne_top : ∃ w : Fin D' → ZMod 2, w ∉ H := by
        by_contra hall
        push Not at hall
        exact hH_top (eq_top_iff.mpr fun w _ ↦ hall w)
      obtain ⟨w, hw⟩ := hne_top
      obtain ⟨v, rfl⟩ := phiModTwo_surjective D' w
      refine ⟨v, fun h0 ↦ hw ?_⟩
      change πH (φ v) = 0 at h0
      exact (QuotientAddGroup.eq_zero_iff (φ v)).1 h0
    have hqA_ψ : uA₁.map ψ = qA.map πH := by dsimp only [ψ, qA]; rw [PMF.map_comp]; rfl
    have hqB_ψ : uB₁.map ψ = qB.map πH := by dsimp only [ψ, qB]; rw [PMF.map_comp]; rfl
    have hqA_ψ_ent : pmfEntropy (uA₁.map ψ) ≤ 24 * ε := by
      rw [hqA_ψ]
      have h1 := pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hqA_fin H H_fin hH hHne
      linarith
    have hqB_ψ_ent : pmfEntropy (uB₁.map ψ) ≤ 24 * ε := by
      rw [hqB_ψ]
      have h1 := pmfEntropy_quotient_le_two_mul_entropicRuzsaDist_subgroup hqB_fin H H_fin hH hHne
      linarith
    have h_exp_ge : 1 - (1 / 20 : ℝ) ≤ Real.exp (-(24 * ε)) := by
      have hexp1 : 1 - (1 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      have hexp2 : Real.exp (-(1 / 20 : ℝ)) ≤ Real.exp (-(24 * ε)) :=
        Real.exp_le_exp.mpr (by linarith)
      exact hexp1.trans hexp2
    have hψA_fin : (uA₁.map ψ).support.Finite := by rw [PMF.support_map]; exact huA₁_fin.image ψ
    have hψB_fin : (uB₁.map ψ).support.Finite := by rw [PMF.support_map]; exact huB₁_fin.image ψ
    have hψA_le : pmfEntropy (uA₁.map ψ) ≤ 4 * entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := by
      obtain ⟨x₀, _, hx₀⟩ := exists_exp_neg_pmfEntropy_le hψA_fin
      have hx₀' : 1 - (1 / 20 : ℝ) ≤ ((uA₁.map ψ) x₀).toReal := by
        have hexp_le : Real.exp (-(24 * ε)) ≤ Real.exp (-pmfEntropy (uA₁.map ψ)) :=
          Real.exp_le_exp.mpr (by linarith)
        exact h_exp_ge.trans (hexp_le.trans hx₀)
      have hatom := pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom hψA_fin hx₀'
      have htri := entropicRuzsaDist_triangle hψA_fin hψB_fin hψA_fin
      have hcomm : entropicRuzsaDist (uB₁.map ψ) (uA₁.map ψ) =
          entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := entropicRuzsaDist_comm _ _
      linarith
    have hψB_le : pmfEntropy (uB₁.map ψ) ≤ 4 * entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := by
      obtain ⟨y₀, _, hy₀⟩ := exists_exp_neg_pmfEntropy_le hψB_fin
      have hy₀' : 1 - (1 / 20 : ℝ) ≤ ((uB₁.map ψ) y₀).toReal := by
        have hexp_le : Real.exp (-(24 * ε)) ≤ Real.exp (-pmfEntropy (uB₁.map ψ)) :=
          Real.exp_le_exp.mpr (by linarith)
        exact h_exp_ge.trans (hexp_le.trans hy₀)
      have hatom := pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom hψB_fin hy₀'
      have htri := entropicRuzsaDist_triangle hψB_fin hψA_fin hψB_fin
      have hcomm : entropicRuzsaDist (uB₁.map ψ) (uA₁.map ψ) =
          entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := entropicRuzsaDist_comm _ _
      linarith
    have hMψ_pos : 0 < pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) :=
      add_pmfEntropy_map_pos_of_span_top hA₁ hB₁ hspan ψ hψ_nontriv
    have hkbar_pos : 0 < entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := by linarith
    have hMψ_le : pmfEntropy (uA₁.map ψ) + pmfEntropy (uB₁.map ψ) ≤
        8 * entropicRuzsaDist (uA₁.map ψ) (uB₁.map ψ) := by linarith
    exact manners_fiber_step hA₁ hB₁ hspan ψ hψ_nontriv hkbar_pos hMψ_le

private lemma exists_subsets_card_and_realAffineDim_le_aux :
    let δ : ℝ := min (1 / 480) prop13Const
    let C₁ : ℝ := max (20 / δ) 100
    ∀ (N : ℕ) (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      #A + #B ≤ N →
      let k := entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB)
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) ≤ C₁ * k * (1 + k) ∧
        (Finset.realAffineDim A' : ℝ) ≤ C₁ * k ∧
        (Finset.realAffineDim B' : ℝ) ≤ C₁ * k := by
  intro δ C₁ N
  have hδ_pos : 0 < δ := lt_min (by norm_num) prop13Const_pos
  have hC₁_ge100 : 100 ≤ C₁ := le_max_right _ _
  have hC₁_ge_20δ : 20 / δ ≤ C₁ := le_max_left _ _
  have hC₁_nn : 0 ≤ C₁ := by linarith
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro D A B hA hB hN k
    obtain ⟨D', A₁, B₁, hA₁, hB₁, ι, a₀, b₀, hι_inj, hA₁_card, hB₁_card,
        hA₁_img, hB₁_img, hspan, hdist_eq⟩ :=
      exists_lattice_reduction hA hB
    suffices hred :
        let k₁ := entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁)
        ∃ A₁' ⊆ A₁, ∃ B₁' ⊆ B₁, A₁'.Nonempty ∧ B₁'.Nonempty ∧
          Real.log ((#A₁ : ℝ) / (#A₁' : ℝ)) + Real.log ((#B₁ : ℝ) / (#B₁' : ℝ)) ≤
            C₁ * k₁ * (1 + k₁) ∧
          (Finset.realAffineDim A₁' : ℝ) ≤ C₁ * k₁ ∧
          (Finset.realAffineDim B₁' : ℝ) ≤ C₁ * k₁ by
      obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_bd, hdimA₁', hdimB₁'⟩ := hred
      have hA_sub : (a₀ +ᵥ A₁'.image ι) ⊆ A := by
        intro z hz
        rw [Finset.mem_vadd_finset] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hy_img : y ∈ A₁.image ι := Finset.image_subset_image hA₁'sub hy
        rw [hA₁_img, Finset.mem_vadd_finset] at hy_img
        obtain ⟨a, ha, ha_eq⟩ := hy_img
        have hza : a₀ + y = a := by
          have := congrArg (a₀ + ·) ha_eq
          simpa [vadd_eq_add, add_assoc] using this.symm
        rwa [vadd_eq_add, hza]
      have hB_sub : (b₀ +ᵥ B₁'.image ι) ⊆ B := by
        intro z hz
        rw [Finset.mem_vadd_finset] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have hy_img : y ∈ B₁.image ι := Finset.image_subset_image hB₁'sub hy
        rw [hB₁_img, Finset.mem_vadd_finset] at hy_img
        obtain ⟨b, hb, hb_eq⟩ := hy_img
        have hzb : b₀ + y = b := by
          have := congrArg (b₀ + ·) hb_eq
          simpa [vadd_eq_add, add_assoc] using this.symm
        rwa [vadd_eq_add, hzb]
      refine ⟨a₀ +ᵥ A₁'.image ι, hA_sub, b₀ +ᵥ B₁'.image ι, hB_sub,
        (hA₁'ne.image ι).vadd_finset, (hB₁'ne.image ι).vadd_finset, ?_, ?_, ?_⟩
      · rw [Finset.card_vadd_finset, Finset.card_vadd_finset,
          Finset.card_image_of_injective A₁' hι_inj,
          Finset.card_image_of_injective B₁' hι_inj,
          ← hA₁_card, ← hB₁_card]
        dsimp only [k]; rw [← hdist_eq]; exact hlog_bd
      · rw [Finset.realAffineDim_vadd, Finset.realAffineDim_image_addMonoidHom_of_injective hι_inj]
        exact hdimA₁'.trans_eq (by rw [hdist_eq])
      · rw [Finset.realAffineDim_vadd, Finset.realAffineDim_image_addMonoidHom_of_injective hι_inj]
        exact hdimB₁'.trans_eq (by rw [hdist_eq])
    dsimp only
    rw [hdist_eq]
    have huA₁_fin := PMF.finite_support_uniformFinset A₁ hA₁
    have huB₁_fin := PMF.finite_support_uniformFinset B₁ hB₁
    have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg
      (PMF.finite_support_uniformFinset A hA) (PMF.finite_support_uniformFinset B hB)
    by_cases hD' : D' = 0
    · subst hD'
      refine ⟨A₁, Finset.Subset.rfl, B₁, Finset.Subset.rfl, hA₁, hB₁, ?_, ?_, ?_⟩
      · have hA₁pos : (#A₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA₁.card_pos).ne'
        have hB₁pos : (#B₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB₁.card_pos).ne'
        rw [div_self hA₁pos, div_self hB₁pos, Real.log_one, zero_add]
        exact mul_nonneg (mul_nonneg hC₁_nn hk_nn) (by linarith)
      · have hdim0 : Finset.realAffineDim A₁ = 0 :=
          Nat.eq_zero_of_le_zero (Finset.realAffineDim_le_dim A₁)
        rw [hdim0, Nat.cast_zero]
        exact mul_nonneg hC₁_nn hk_nn
      · have hdim0 : Finset.realAffineDim B₁ = 0 :=
          Nat.eq_zero_of_le_zero (Finset.realAffineDim_le_dim B₁)
        rw [hdim0, Nat.cast_zero]
        exact mul_nonneg hC₁_nn hk_nn
    · have hD'_pos : 0 < D' := Nat.pos_of_ne_zero hD'
      let φ : (Fin D' → ℤ) →+ (Fin D' → ZMod 2) := phiModTwo
      let ε : ℝ := entropicRuzsaDist ((PMF.uniformFinset A₁ hA₁).map φ)
        ((PMF.uniformFinset B₁ hB₁).map φ)
      by_cases hε_gt : δ < ε
      · have hφ_nontriv : ∃ v : Fin D' → ℤ, φ v ≠ 0 := by
          refine ⟨Pi.single ⟨0, hD'_pos⟩ 1, fun h0 ↦ ?_⟩
          have h1 := congrFun h0 ⟨0, hD'_pos⟩
          simp [φ] at h1
        have hM_le : pmfEntropy ((PMF.uniformFinset A₁ hA₁).map φ) +
            pmfEntropy ((PMF.uniformFinset B₁ hB₁).map φ) ≤ (20 / δ * k) * ε := by
          have hlem72 := pmfEntropy_map_phiModTwo_le huA₁_fin huB₁_fin
          rw [hdist_eq] at hlem72
          have hM20 : pmfEntropy ((PMF.uniformFinset A₁ hA₁).map φ) +
              pmfEntropy ((PMF.uniformFinset B₁ hB₁).map φ) ≤ 20 * k := by linarith
          have h20k_le : 20 * k ≤ (20 / δ * k) * ε := by
            have h1 : 1 ≤ ε / δ := (one_le_div hδ_pos).2 hε_gt.le
            have heq : (20 / δ * k) * ε = (20 * k) * (ε / δ) := by ring
            rw [heq]
            exact le_mul_of_one_le_right (mul_nonneg (by norm_num) hk_nn) h1
          exact hM20.trans h20k_le
        obtain ⟨Ax, By, hx, hy, hAx_sub, hBy_sub, hcard_lt, hk'_le, hlog_step⟩ :=
          manners_fiber_step hA₁ hB₁ hspan φ hφ_nontriv (hδ_pos.trans hε_gt) hM_le
        rw [hdist_eq] at hk'_le hlog_step
        let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
        have hk'_nn : 0 ≤ k' := entropicRuzsaDist_nonneg
          (PMF.finite_support_uniformFinset Ax hx) (PMF.finite_support_uniformFinset By hy)
        have hN_lt : #Ax + #By < N := lt_of_lt_of_le hcard_lt (by omega)
        obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_ih, hdimA₁', hdimB₁'⟩ :=
          ih (#Ax + #By) hN_lt D' Ax By hx hy le_rfl
        refine ⟨A₁', hA₁'sub.trans hAx_sub, B₁', hB₁'sub.trans hBy_sub, hA₁'ne, hB₁'ne, ?_, ?_, ?_⟩
        · rw [log_div_add_log_div_add hA₁'ne hx hA₁, log_div_add_log_div_add hB₁'ne hy hB₁]
          have hf_step := f_quadratic_step hC₁_nn hk'_nn hk'_le
          have hdiff_nn : 0 ≤ k - k' := sub_nonneg.mpr hk'_le
          have hBfac_le : (20 / δ * k) * (k - k') ≤ C₁ * (k - k') * (1 + k) := by
            calc (20 / δ * k) * (k - k')
                ≤ (C₁ * k) * (k - k') :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁_ge_20δ hk_nn) hdiff_nn
              _ = C₁ * (k - k') * k := by ring
              _ ≤ C₁ * (k - k') * (1 + k) :=
                  mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁_nn hdiff_nn)
          change Real.log ((#Ax : ℝ) / (#A₁' : ℝ)) + Real.log ((#By : ℝ) / (#B₁' : ℝ)) ≤
            C₁ * k' * (1 + k') at hlog_ih
          linarith
        · exact hdimA₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₁_nn)
        · exact hdimB₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₁_nn)
      · push Not at hε_gt
        rcases manners_small_mod2_step hA₁ hB₁ hspan hε_gt with
          hD'_bound | ⟨Ax, By, hx, hy, hAx_sub, hBy_sub, hcard_lt, hk'_le, hlog_step⟩
        · rw [hdist_eq] at hD'_bound
          have hD'_le : (D' : ℝ) ≤ C₁ * k :=
            hD'_bound.trans (mul_le_mul_of_nonneg_right hC₁_ge100 hk_nn)
          refine ⟨A₁, Finset.Subset.rfl, B₁, Finset.Subset.rfl, hA₁, hB₁, ?_, ?_, ?_⟩
          · have hA₁pos : (#A₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA₁.card_pos).ne'
            have hB₁pos : (#B₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB₁.card_pos).ne'
            rw [div_self hA₁pos, div_self hB₁pos, Real.log_one, zero_add]
            exact mul_nonneg (mul_nonneg hC₁_nn hk_nn) (by linarith)
          · exact (Nat.cast_le.mpr (Finset.realAffineDim_le_dim A₁)).trans hD'_le
          · exact (Nat.cast_le.mpr (Finset.realAffineDim_le_dim B₁)).trans hD'_le
        · rw [hdist_eq] at hk'_le hlog_step
          let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
          have hk'_nn : 0 ≤ k' := entropicRuzsaDist_nonneg
            (PMF.finite_support_uniformFinset Ax hx) (PMF.finite_support_uniformFinset By hy)
          have hN_lt : #Ax + #By < N := lt_of_lt_of_le hcard_lt (by omega)
          obtain ⟨A₁', hA₁'sub, B₁', hB₁'sub, hA₁'ne, hB₁'ne, hlog_ih, hdimA₁', hdimB₁'⟩ :=
            ih (#Ax + #By) hN_lt D' Ax By hx hy le_rfl
          refine ⟨A₁', hA₁'sub.trans hAx_sub, B₁', hB₁'sub.trans hBy_sub,
            hA₁'ne, hB₁'ne, ?_, ?_, ?_⟩
          · rw [log_div_add_log_div_add hA₁'ne hx hA₁, log_div_add_log_div_add hB₁'ne hy hB₁]
            have hf_step := f_quadratic_step hC₁_nn hk'_nn hk'_le
            have hdiff_nn : 0 ≤ k - k' := sub_nonneg.mpr hk'_le
            have h8_le : 8 * (k - k') ≤ C₁ * (k - k') * (1 + k) := by
              calc 8 * (k - k') ≤ C₁ * (k - k') :=
                    mul_le_mul_of_nonneg_right (by linarith) hdiff_nn
                _ ≤ C₁ * (k - k') * (1 + k) :=
                    le_mul_of_one_le_right (mul_nonneg hC₁_nn hdiff_nn) (by linarith)
            change Real.log ((#Ax : ℝ) / (#A₁' : ℝ)) + Real.log ((#By : ℝ) / (#B₁' : ℝ)) ≤
              C₁ * k' * (1 + k') at hlog_ih
            linarith
          · exact hdimA₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₁_nn)
          · exact hdimB₁'.trans (mul_le_mul_of_nonneg_left hk'_le hC₁_nn)

/-- **Bipartite dimension-reduction theorem**: there exists an absolute constant $C_1 > 0$ such
that for every dimension $D \in \mathbb{N}$ and nonempty subsets $A, B \subseteq \mathbb{Z}^D$
with entropic Ruzsa distance $k = d_{\mathrm{ent}}(U_A, U_B)$, there exist nonempty subsets
$A' \subseteq A$ and $B' \subseteq B$ satisfying
$$\log \frac{|A|}{|A'|} + \log \frac{|B|}{|B'|} \le C_1 k(1 + k)$$
and $\dim A', \dim B' \le C_1 k$. -/
theorem exists_subsets_card_and_realAffineDim_le :
    ∃ C₁ > (0 : ℝ), ∀ (D : ℕ) (A B : Finset (Fin D → ℤ)) (hA : A.Nonempty) (hB : B.Nonempty),
      let k := entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB)
      ∃ A' ⊆ A, ∃ B' ⊆ B, A'.Nonempty ∧ B'.Nonempty ∧
        Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) ≤ C₁ * k * (1 + k) ∧
        (Finset.realAffineDim A' : ℝ) ≤ C₁ * k ∧
        (Finset.realAffineDim B' : ℝ) ≤ C₁ * k := by
  let δ : ℝ := min (1 / 480) prop13Const
  let C₁ : ℝ := max (20 / δ) 100
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  exact ⟨C₁, hC₁_pos, fun D A B hA hB ↦
    exists_subsets_card_and_realAffineDim_le_aux (#A + #B) D A B hA hB le_rfl⟩


/-- **Manners' theorem (entropic proof)**: there exists an absolute constant $C > 0$ such that
for every dimension $D \in \mathbb{N}$ and nonempty finite subset $A \subseteq \mathbb{Z}^D$ with
doubling $\sigma[A] \le K$ ($K \ge 1$), there exists a nonempty subset $A' \subseteq A$ with
$$|A'| \ge \exp(-C \log^2 K)\, |A|$$
(and in particular $|A'| / |A| \gg \exp(-C \log^2 K)$) and $\dim A' \le C \log K$. -/
theorem exists_subset_realAffineDim_le_of_addConst_le :
    ∃ C > (0 : ℝ), ∀ (D : ℕ) (A : Finset (Fin D → ℤ)) (K : ℝ),
      A.Nonempty → 1 ≤ K → (σ[A] : ℝ) ≤ K →
      ∃ A' ⊆ A, A'.Nonempty ∧
        Real.exp (-C * (Real.log K) ^ 2) * (#A : ℝ) ≤ (#A' : ℝ) ∧
        (Finset.realAffineDim A' : ℝ) ≤ C * Real.log K := by
  obtain ⟨C₁, hC₁_pos, hbil⟩ := exists_subsets_card_and_realAffineDim_le
  let C : ℝ := C₁ * (1 / Real.log (3 / 2 : ℝ) + 1)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hfac_gt1 : 1 < 1 / Real.log (3 / 2 : ℝ) + 1 := by
    linarith [div_pos one_pos hlog32_pos]
  have hC_pos : 0 < C := mul_pos hC₁_pos (by linarith)
  have hC₁_le_C : C₁ ≤ C := by
    calc C₁ = C₁ * 1 := (mul_one C₁).symm
      _ ≤ C₁ * (1 / Real.log (3 / 2 : ℝ) + 1) := mul_le_mul_of_nonneg_left hfac_gt1.le hC₁_pos.le
  refine ⟨C, hC_pos, fun D A K hA hK1 hσK ↦ ?_⟩
  rcases lt_or_ge K (3 / 2 : ℝ) with hK_small | hK_ge
  · have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hσ_def : (σ[A] : ℝ) = (#(A + A) : ℝ) / (#A : ℝ) := by simp [Finset.addConst]
    have hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ) := by
      rw [hσ_def, div_le_iff₀ hA_pos] at hσK
      exact hσK.trans_lt (mul_lt_mul_of_pos_right hK_small hA_pos)
    obtain ⟨a, rfl⟩ := exists_eq_singleton_of_card_add_lt_three_halves hA hlt
    refine ⟨{a}, Finset.Subset.rfl, Finset.singleton_nonempty a, ?_, ?_⟩
    · have hexp_le1 : Real.exp (-C * (Real.log K) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.log K)])
      exact (mul_le_mul_of_nonneg_right hexp_le1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    · rw [Finset.realAffineDim_singleton, Nat.cast_zero]
      exact mul_nonneg hC_pos.le (Real.log_nonneg hK1)
  · have hK_pos : 0 < K := by linarith
    have hlogK_ge : Real.log (3 / 2 : ℝ) ≤ Real.log K := Real.log_le_log (by norm_num) hK_ge
    have hlogK_pos : 0 < Real.log K := hlog32_pos.trans_le hlogK_ge
    let B : Finset (Fin D → ℤ) := A.image Neg.neg
    have hB : B.Nonempty := hA.image Neg.neg
    let uA := PMF.uniformFinset A hA
    let uB := PMF.uniformFinset B hB
    have huB_eq : uB = uA.map Neg.neg := (uniformFinset_map_injective neg_injective hA).symm
    have hk_eq : entropicRuzsaDist uA uB = Real.log (entropicDoublingFinset A hA) := by
      rw [entropicDoublingFinset_def, entropicDoubling_eq_exp_entropicRuzsaDist_neg,
        Real.log_exp, huB_eq]
    have hk_le_logK : entropicRuzsaDist uA uB ≤ Real.log K := by
      rw [hk_eq]
      have hed_pos : 0 < entropicDoublingFinset A hA := by
        rw [entropicDoublingFinset_def, entropicDoubling_def]
        exact Real.exp_pos _
      exact Real.log_le_log hed_pos ((entropicDoublingFinset_le_addConst hA).trans hσK)
    have hk_nn : 0 ≤ entropicRuzsaDist uA uB :=
      entropicRuzsaDist_nonneg (PMF.finite_support_uniformFinset A hA)
        (PMF.finite_support_uniformFinset B hB)
    obtain ⟨A', hA'sub, B', hB'sub, hA'ne, hB'ne, hlog_bd, hdimA', _⟩ := hbil D A B hA hB
    have hB_le : 0 ≤ Real.log ((#B : ℝ) / (#B' : ℝ)) := by
      have hB'pos : (0 : ℝ) < #B' := Nat.cast_pos.mpr hB'ne.card_pos
      have hB'le : (#B' : ℝ) ≤ #B := Nat.cast_le.mpr (Finset.card_le_card hB'sub)
      exact Real.log_nonneg ((one_le_div hB'pos).2 hB'le)
    have hlogA'_le : Real.log ((#A : ℝ) / (#A' : ℝ)) ≤ C * (Real.log K) ^ 2 := by
      have h1_le : 1 ≤ (1 / Real.log (3 / 2 : ℝ)) * Real.log K := by
        rw [one_div_mul_eq_div, one_le_div hlog32_pos]
        exact hlogK_ge
      calc Real.log ((#A : ℝ) / (#A' : ℝ))
          ≤ Real.log ((#A : ℝ) / (#A' : ℝ)) + Real.log ((#B : ℝ) / (#B' : ℝ)) :=
            le_add_of_nonneg_right hB_le
        _ ≤ C₁ * entropicRuzsaDist uA uB * (1 + entropicRuzsaDist uA uB) := hlog_bd
        _ ≤ C₁ * Real.log K * (1 + Real.log K) := by
            have h1 : C₁ * entropicRuzsaDist uA uB ≤ C₁ * Real.log K :=
              mul_le_mul_of_nonneg_left hk_le_logK hC₁_pos.le
            exact mul_le_mul h1 (by linarith) (by linarith) (mul_nonneg hC₁_pos.le hlogK_pos.le)
        _ ≤ C₁ * Real.log K * ((1 / Real.log (3 / 2 : ℝ) + 1) * Real.log K) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁_pos.le hlogK_pos.le)
            nlinarith
        _ = C * (Real.log K) ^ 2 := by dsimp only [C]; ring
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hA'_pos : (0 : ℝ) < #A' := Nat.cast_pos.mpr hA'ne.card_pos
    have hdiv_le : (#A : ℝ) / (#A' : ℝ) ≤ Real.exp (C * (Real.log K) ^ 2) := by
      calc (#A : ℝ) / (#A' : ℝ)
          = Real.exp (Real.log ((#A : ℝ) / (#A' : ℝ))) :=
            (Real.exp_log (div_pos hA_pos hA'_pos)).symm
        _ ≤ Real.exp (C * (Real.log K) ^ 2) := Real.exp_le_exp.mpr hlogA'_le
    have hcard_ge : Real.exp (-C * (Real.log K) ^ 2) * (#A : ℝ) ≤ (#A' : ℝ) := by
      have hexp_pos : 0 < Real.exp (C * (Real.log K) ^ 2) := Real.exp_pos _
      rw [show -C * (Real.log K) ^ 2 = -(C * (Real.log K) ^ 2) by ring, Real.exp_neg,
        inv_mul_le_iff₀ hexp_pos]
      have hmul : (#A : ℝ) ≤ Real.exp (C * (Real.log K) ^ 2) * (#A' : ℝ) :=
        (div_le_iff₀ hA'_pos).1 hdiv_le
      linarith
    have hdim_le : (Finset.realAffineDim A' : ℝ) ≤ C * Real.log K := by
      calc (Finset.realAffineDim A' : ℝ) ≤ C₁ * entropicRuzsaDist uA uB := hdimA'
        _ ≤ C₁ * Real.log K := mul_le_mul_of_nonneg_left hk_le_logK hC₁_pos.le
        _ ≤ C * Real.log K := mul_le_mul_of_nonneg_right hC₁_le_C hlogK_pos.le
    exact ⟨A', hA'sub, hA'ne, hcard_ge, hdim_le⟩

end MannersTheorems

end Papers.arxiv_2306_13403

end
