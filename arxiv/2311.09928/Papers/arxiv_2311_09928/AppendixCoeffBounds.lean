module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clarice Poon, Gabriel Peyré,
   "Super-resolved Lasso", arXiv:2311.09928v1, https://arxiv.org/abs/2311.09928v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09928.TranslationInvariantCalculus

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Appendix Coefficient Bounds for Super-Resolved Lasso

Restricted Gram invertibility and explicit `ℓ^∞` coefficient bounds (`lem:coeffs`) for the
super-resolved Lasso dual precertificate under separation decay `IsKernelDecayBound κ Δmin δmin`
with `δmin < 1 / 2`.

## Main declarations

- `sum_normKernel_le_of_decay`: separation tail sum bound for `|κ̃_ℓ|` (`ℓ ≤ 4`).
- `gramRestrict_srAtoms_bijective_and_bounds`: Lemma `lem:coeffs` (bijectivity of the restricted
  Gram operator `Υ_I` and `ℓ^∞` coefficient bounds on `u` and `v`).
- `norm_u_add_tau_norm_v_le`: corollary bound `‖u‖_∞ + τ ‖v‖_∞ ≤ (1 / (1 - 2 δmin)) C_s`.

## Source correspondence

- `arXiv:2311.09928`, Appendix A (`sections/appendix-bound-coefs.tex`: Lemma `lem:coeffs`).
-/

namespace Papers.arxiv_2311_09928

open scoped RealInnerProductSpace

public section

section LemmaCoeffs

variable {ι : Type*}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma sum_normKernel_le_of_decay {κ : ℝ → ℝ} {Δmin δmin : ℝ}
    (hdec : IsKernelDecayBound κ Δmin δmin) (hΔ : 0 ≤ Δmin)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|)
    {ℓ : ℕ} (hℓ : ℓ ≤ 4) {z0 : ℝ} {S : Finset I}
    (hz0 : ∀ j ∈ S, Δmin / 2 ≤ |z0 - xGrid j.1|) :
    ∑ j ∈ S, |normKernel κ ℓ (z0 - xGrid j.1)| ≤ δmin := by
  classical
  have hdec' := (isKernelDecayBound_iff κ Δmin δmin).mp hdec
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hsum : ∑ j ∈ S, |normKernel κ ℓ (z0 - xGrid j.1)| =
      ∑ k : Fin S.card, |normKernel κ ℓ (z0 - xGrid (e k).1.1)| := by
    rw [← Finset.sum_attach S]
    symm
    exact Finset.sum_bijective e e.bijective (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hsum]
  refine hdec'.2 ℓ hℓ S.card z0 (fun k ↦ xGrid (e k).1.1) ?_ ?_
  · intro k
    exact hz0 (e k).1 (e k).2
  · intro j k hjk
    have hne : (e j).1.1 ≠ (e k).1.1 := by
      intro heq
      apply hjk
      apply e.injective
      exact Subtype.ext (Subtype.ext heq)
    have hfull := hsep (e j).1.1 (e j).1.2 (e k).1.1 (e k).1.2 hne
    linarith

private noncomputable def matrixOp {I : Finset ι} (M : I → I → ℝ) :
    (I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ ∑ j : I, M i j * v j
      map_add' := fun u v ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }

private lemma matrixOp_apply {I : Finset ι} (M : I → I → ℝ) (v : I → ℝ) (i : I) :
    matrixOp M v i = ∑ j : I, M i j * v j := rfl

private lemma opNorm_matrixOp_le {I : Finset ι} (M : I → I → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : I, ∑ j : I, |M i j| ≤ C) :
    ‖matrixOp M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun v ↦ ?_)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]
  intro i
  rw [matrixOp_apply, Real.norm_eq_abs]
  calc
    |∑ j : I, M i j * v j| ≤ ∑ j : I, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : I, |M i j| * ‖v j‖ := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : I, |M i j| * ‖v‖ := by
      refine Finset.sum_le_sum (fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : I, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v)

private lemma opNorm_oneSub_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ < 1) :
    ‖(((Units.oneSub T hT)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ ≤ (1 - ‖T‖)⁻¹ := by
  have h1 : 0 < 1 - ‖T‖ := sub_pos.mpr hT
  have hsum : HasSum (fun n : ℕ ↦ ‖T‖ ^ n) (1 - ‖T‖)⁻¹ :=
    hasSum_geometric_of_lt_one (norm_nonneg T) hT
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖T ^ n‖) :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      by_cases hn : n = 0
      · subst hn
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' T (Nat.pos_of_ne_zero hn))
  have htsum : (((Units.oneSub T hT)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = ∑' n : ℕ, T ^ n := rfl
  rw [htsum]
  calc
    ‖∑' n : ℕ, T ^ n‖ ≤ ∑' n : ℕ, ‖T ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖T‖ ^ n := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm_sum hsum.summable
      by_cases hn : n = 0
      · subst hn
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' T (Nat.pos_of_ne_zero hn)
    _ = (1 - ‖T‖)⁻¹ := hsum.tsum_eq

private lemma gramRestrict_srAtoms_coords {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    (xGrid : ι → ℝ) (τ : ℝ) (I : Finset ι)
    (w : GroupSubspace (fun _ : ι ↦ 2) I) (i : I) :
    gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 0 =
        ∑ j : I, (κ (xGrid i.1 - xGrid j.1) * w j 0 -
          τ * normKernel κ 1 (xGrid i.1 - xGrid j.1) * w j 1) ∧
    gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 1 =
        ∑ j : I, (τ * normKernel κ 1 (xGrid i.1 - xGrid j.1) * w j 0 -
          τ ^ 2 * normKernel κ 2 (xGrid i.1 - xGrid j.1) * w j 1) := by
  have hφ' := (isTranslationInvariantKernel_iff φ κ).mp hφ
  have hinner0 : ∀ j : I,
      ⟪φ (xGrid i.1),
          discretizedBlockOp (srAtoms φ τ) (xGrid j.1) (w j)⟫ =
        κ (xGrid i.1 - xGrid j.1) * w j 0 -
          τ * normKernel κ 1 (xGrid i.1 - xGrid j.1) * w j 1 := by
    intro j
    rw [discretizedBlockOp_apply, Fin.sum_univ_two, srAtoms_zero, srAtoms_one,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hφ' (xGrid i.1) (xGrid j.1),
      inner_normalizedDeriv_right hφ hφ2 hκ2 hκ2neg (xGrid i.1) (xGrid j.1)]
    ring
  have hinner1 : ∀ j : I,
      ⟪τ • normalizedDeriv φ (xGrid i.1),
          discretizedBlockOp (srAtoms φ τ) (xGrid j.1) (w j)⟫ =
        τ * normKernel κ 1 (xGrid i.1 - xGrid j.1) * w j 0 -
          τ ^ 2 * normKernel κ 2 (xGrid i.1 - xGrid j.1) * w j 1 := by
    intro j
    rw [discretizedBlockOp_apply, Fin.sum_univ_two, srAtoms_zero, srAtoms_one,
      inner_add_right, inner_smul_left, inner_smul_left, conj_trivial,
      inner_smul_right, inner_smul_right, inner_smul_right,
      inner_normalizedDeriv_left hφ hφ2 hκ2 hκ2neg (xGrid i.1) (xGrid j.1),
      inner_normalizedDeriv_normalizedDeriv hφ hφ2 hκ2 hκ2neg (xGrid i.1) (xGrid j.1)]
    ring
  constructor
  · rw [gramRestrict_apply, groupOpRestrict_adjoint_apply, discretizedGamma_apply,
      discretizedBlockOp_adjoint_apply, srAtoms_zero, groupOpRestrict_apply, inner_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [discretizedGamma_apply]
    exact hinner0 j
  · rw [gramRestrict_apply, groupOpRestrict_adjoint_apply, discretizedGamma_apply,
      discretizedBlockOp_adjoint_apply, srAtoms_one, groupOpRestrict_apply, inner_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [discretizedGamma_apply]
    exact hinner1 j

/-- Lemma `lem:coeffs` (invertibility and explicit `ℓ^∞` coefficient bounds): under minimum
separation `Δmin` with `IsKernelDecayBound κ Δmin δmin` and `δmin < 1 / 2`, the restricted Gram
operator `Υ_I` for SR-Lasso is bijective and any solution `(u, v)` of `Υ_I (u, v) = (s_a, s_b)`
satisfies the appendix `ℓ^∞` bounds. -/
theorem gramRestrict_srAtoms_bijective_and_bounds {φ : ℝ → H} {κ : ℝ → ℝ}
    (hφ : IsTranslationInvariantKernel φ κ) (hφ2 : ContDiff ℝ 2 φ)
    (hκ2 : ContDiff ℝ 2 κ) (heven : ∀ x, κ (-x) = κ x) (hκ0 : κ 0 = 1)
    (hκ2neg : iteratedDeriv 2 κ 0 < 0)
    {τ Δmin δmin : ℝ} (hτ : 0 < τ) (hΔ : 0 ≤ Δmin)
    (hdec : IsKernelDecayBound κ Δmin δmin) (hδ : δmin < 1 / 2)
    {I : Finset ι} {xGrid : ι → ℝ}
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Δmin ≤ |xGrid i - xGrid j|) :
    Function.Bijective (gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I) ∧
      ∀ (w s : GroupSubspace (fun _ : ι ↦ 2) I),
        gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s →
        let u : I → ℝ := fun i ↦ w i 0
        let v : I → ℝ := fun i ↦ w i 1
        let sa : I → ℝ := fun i ↦ s i 0
        let sb : I → ℝ := fun i ↦ s i 1
        ‖u - sa‖ ≤ (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) ∧
        ‖v - τ⁻¹ ^ 2 • sb‖ ≤ (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖) := by
  classical
  have hdec' := (isKernelDecayBound_iff κ Δmin δmin).mp hdec
  have hδ0 : 0 ≤ δmin := hdec'.1
  have hδ1 : δmin < 1 := by linarith
  have h1mδ : 0 < 1 - δmin := by linarith
  have h1m2δ : 0 < 1 - 2 * δmin := by linarith
  let A : (I → ℝ) →L[ℝ] (I → ℝ) := matrixOp (fun i j ↦ κ (xGrid i.1 - xGrid j.1))
  let B : (I → ℝ) →L[ℝ] (I → ℝ) :=
    matrixOp (fun i j ↦ -τ * normKernel κ 1 (xGrid i.1 - xGrid j.1))
  let Bt : (I → ℝ) →L[ℝ] (I → ℝ) :=
    matrixOp (fun i j ↦ τ * normKernel κ 1 (xGrid i.1 - xGrid j.1))
  let D : (I → ℝ) →L[ℝ] (I → ℝ) :=
    matrixOp (fun i j ↦ -τ ^ 2 * normKernel κ 2 (xGrid i.1 - xGrid j.1))
  let EA : (I → ℝ) →L[ℝ] (I → ℝ) := 1 - A
  let ED : (I → ℝ) →L[ℝ] (I → ℝ) := 1 - τ⁻¹ ^ 2 • D
  have hEA_eq :
      EA = matrixOp (fun i j ↦ if i = j then 0 else -κ (xGrid i.1 - xGrid j.1)) := by
    ext v i
    change v i - ∑ j : I, κ (xGrid i.1 - xGrid j.1) * v j =
      ∑ j : I, (if i = j then 0 else -κ (xGrid i.1 - xGrid j.1)) * v j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, hκ0, one_mul, ↓reduceIte, zero_mul, zero_add]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [hne]
  have hED_eq : ED =
      matrixOp (fun i j ↦ if i = j then 0 else normKernel κ 2 (xGrid i.1 - xGrid j.1)) := by
    ext v i
    change v i - τ⁻¹ ^ 2 * ∑ j : I, (-τ ^ 2 * normKernel κ 2 (xGrid i.1 - xGrid j.1)) * v j =
      ∑ j : I, (if i = j then 0 else normKernel κ 2 (xGrid i.1 - xGrid j.1)) * v j
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hdiag : τ⁻¹ ^ 2 * ((-τ ^ 2 * normKernel κ 2 (xGrid i.1 - xGrid i.1)) * v i) = v i := by
      rw [sub_self, normKernel_two_zero hκ2neg]
      field_simp [hτne]
    rw [hdiag, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add,
      sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    field_simp [hτne]
  have hEA_norm : ‖EA‖ ≤ δmin := by
    rw [hEA_eq]
    refine opNorm_matrixOp_le _ hδ0 (fun i ↦ ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), abs_zero, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        |if i = j then 0 else -κ (xGrid i.1 - xGrid j.1)| =
        ∑ j ∈ Finset.univ.erase i, |normKernel κ 0 (xGrid i.1 - xGrid j.1)| := by
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), abs_neg, normKernel_zero]
    rw [hcongr]
    refine sum_normKernel_le_of_decay hdec hΔ hsep (by decide) (fun j hj ↦ ?_)
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
    linarith [hsep i.1 i.2 j.1 j.2 hne]
  have hED_norm : ‖ED‖ ≤ δmin := by
    rw [hED_eq]
    refine opNorm_matrixOp_le _ hδ0 (fun i ↦ ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), abs_zero, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        |if i = j then 0 else normKernel κ 2 (xGrid i.1 - xGrid j.1)| =
        ∑ j ∈ Finset.univ.erase i, |normKernel κ 2 (xGrid i.1 - xGrid j.1)| := by
      refine Finset.sum_congr rfl (fun j hj ↦ ?_)
      have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [hcongr]
    refine sum_normKernel_le_of_decay hdec hΔ hsep (by decide) (fun j hj ↦ ?_)
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
    linarith [hsep i.1 i.2 j.1 j.2 hne]
  have hB_norm : ‖B‖ ≤ τ * δmin := by
    refine opNorm_matrixOp_le _ (mul_nonneg (le_of_lt hτ) hδ0) (fun i ↦ ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self,
      normKernel_one_zero heven, mul_zero, abs_zero, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase i,
        |-τ * normKernel κ 1 (xGrid i.1 - xGrid j.1)| =
        τ * ∑ j ∈ Finset.univ.erase i, |normKernel κ 1 (xGrid i.1 - xGrid j.1)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [abs_mul, abs_neg, abs_of_pos hτ]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hτ)
    refine sum_normKernel_le_of_decay hdec hΔ hsep (by decide) (fun j hj ↦ ?_)
    have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Subtype.ext h.symm)
    linarith [hsep i.1 i.2 j.1 j.2 hne]
  have hBt_norm : ‖Bt‖ ≤ τ * δmin := by
    have hBteq : Bt = -B := by
      ext v i
      simp [Bt, B, matrixOp_apply, Finset.sum_neg_distrib]
    rw [hBteq, norm_neg]
    exact hB_norm
  have hED_lt : ‖ED‖ < 1 := lt_of_le_of_lt hED_norm hδ1
  let EDinv : (I → ℝ) →L[ℝ] (I → ℝ) :=
    (((Units.oneSub ED hED_lt)⁻¹ : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ) : (I → ℝ) →L[ℝ] (I → ℝ))
  let Dinv : (I → ℝ) →L[ℝ] (I → ℝ) := τ⁻¹ ^ 2 • EDinv
  have hD_val : τ⁻¹ ^ 2 • D = 1 - ED := by simp [ED]
  have hD_mul_Dinv : D * Dinv = 1 := by
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hunit : (1 - ED) * EDinv = 1 := (Units.oneSub ED hED_lt).mul_inv
    calc
      D * Dinv = (τ ^ 2 • (τ⁻¹ ^ 2 • D)) * Dinv := by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hτne, one_pow, one_smul]
      _ = (τ ^ 2 * τ⁻¹ ^ 2) • ((1 - ED) * EDinv) := by
        change (τ ^ 2 • (τ⁻¹ ^ 2 • D)) * (τ⁻¹ ^ 2 • EDinv) = _
        rw [hD_val, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hτne, one_pow, one_smul, hunit]
  have hDinv_mul_D : Dinv * D = 1 := by
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hunit : EDinv * (1 - ED) = 1 := (Units.oneSub ED hED_lt).inv_mul
    calc
      Dinv * D = Dinv * (τ ^ 2 • (τ⁻¹ ^ 2 • D)) := by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hτne, one_pow, one_smul]
      _ = (τ⁻¹ ^ 2 * τ ^ 2) • (EDinv * (1 - ED)) := by
        change (τ⁻¹ ^ 2 • EDinv) * (τ ^ 2 • (τ⁻¹ ^ 2 • D)) = _
        rw [hD_val, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hτne, one_pow, one_smul, hunit]
  have hDinv_norm : ‖Dinv‖ ≤ τ⁻¹ ^ 2 / (1 - δmin) := by
    change ‖τ⁻¹ ^ 2 • EDinv‖ ≤ τ⁻¹ ^ 2 / (1 - δmin)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg τ⁻¹), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ⁻¹)
    calc
      ‖EDinv‖ ≤ (1 - ‖ED‖)⁻¹ := opNorm_oneSub_inv_le hED_lt
      _ ≤ (1 - δmin)⁻¹ := by
        rw [inv_le_inv₀ (sub_pos.mpr hED_lt) h1mδ]
        linarith
  let S : (I → ℝ) →L[ℝ] (I → ℝ) := A - B * Dinv * Bt
  let ES : (I → ℝ) →L[ℝ] (I → ℝ) := 1 - S
  have hES_eq : ES = EA + B * Dinv * Bt := by
    simp [ES, S, EA]
    abel
  have hES_norm : ‖ES‖ ≤ δmin / (1 - δmin) := by
    rw [hES_eq]
    have h1 : ‖B * Dinv * Bt‖ ≤ (τ * δmin) * (τ⁻¹ ^ 2 / (1 - δmin)) * (τ * δmin) := by
      calc
        ‖B * Dinv * Bt‖ ≤ ‖B * Dinv‖ * ‖Bt‖ := norm_mul_le _ _
        _ ≤ (‖B‖ * ‖Dinv‖) * ‖Bt‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((τ * δmin) * (τ⁻¹ ^ 2 / (1 - δmin))) * (τ * δmin) := by
          gcongr
    have hsimp :
        (τ * δmin) * (τ⁻¹ ^ 2 / (1 - δmin)) * (τ * δmin) = δmin ^ 2 / (1 - δmin) := by
      have hτne : τ ≠ 0 := ne_of_gt hτ
      field_simp [hτne, ne_of_gt h1mδ]
    calc
      ‖EA + B * Dinv * Bt‖ ≤ ‖EA‖ + ‖B * Dinv * Bt‖ := norm_add_le _ _
      _ ≤ δmin + δmin ^ 2 / (1 - δmin) := by linarith [hEA_norm, h1, hsimp]
      _ = δmin / (1 - δmin) := by
        field_simp [ne_of_gt h1mδ]
        ring
  have hES_lt : ‖ES‖ < 1 := by
    refine lt_of_le_of_lt hES_norm ?_
    rw [div_lt_one h1mδ]
    linarith
  let Sinv : (I → ℝ) →L[ℝ] (I → ℝ) :=
    (((Units.oneSub ES hES_lt)⁻¹ : ((I → ℝ) →L[ℝ] (I → ℝ))ˣ) : (I → ℝ) →L[ℝ] (I → ℝ))
  have hS_eq : S = 1 - ES := by
    simp [ES]
  have hS_mul_Sinv : S * Sinv = 1 := by
    rw [hS_eq]
    exact (Units.oneSub ES hES_lt).mul_inv
  have hSinv_mul_S : Sinv * S = 1 := by
    rw [hS_eq]
    exact (Units.oneSub ES hES_lt).inv_mul
  have hSinv_norm : ‖Sinv‖ ≤ (1 - δmin) / (1 - 2 * δmin) := by
    have hpos : 0 < 1 - δmin / (1 - δmin) := by
      have : 1 - δmin / (1 - δmin) = (1 - 2 * δmin) / (1 - δmin) := by
        field_simp [ne_of_gt h1mδ]
        ring
      rw [this]
      exact div_pos h1m2δ h1mδ
    calc
      ‖Sinv‖ ≤ (1 - ‖ES‖)⁻¹ := opNorm_oneSub_inv_le hES_lt
      _ ≤ (1 - δmin / (1 - δmin))⁻¹ := by
        rw [inv_le_inv₀ (sub_pos.mpr hES_lt) hpos]
        linarith
      _ = (1 - δmin) / (1 - 2 * δmin) := by
        field_simp [ne_of_gt h1mδ, ne_of_gt h1m2δ]
        ring
  have hblock : ∀ (w s : GroupSubspace (fun _ : ι ↦ 2) I),
      gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w = s ↔
        A (fun i ↦ w i 0) + B (fun i ↦ w i 1) = (fun i ↦ s i 0) ∧
        Bt (fun i ↦ w i 0) + D (fun i ↦ w i 1) = (fun i ↦ s i 1) := by
    intro w s
    constructor
    · intro h
      have h0 : ∀ i : I, gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 0 = s i 0 :=
        fun i ↦ by rw [h]
      have h1 : ∀ i : I, gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 1 = s i 1 :=
        fun i ↦ by rw [h]
      constructor <;> ext i
      · rw [Pi.add_apply, ← h0 i,
          (gramRestrict_srAtoms_coords hφ hφ2 hκ2 hκ2neg xGrid τ I w i).1]
        simp only [A, B, matrixOp_apply, Fin.isValue]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
      · rw [Pi.add_apply, ← h1 i,
          (gramRestrict_srAtoms_coords hφ hφ2 hκ2 hκ2neg xGrid τ I w i).2]
        simp only [Bt, D, matrixOp_apply, Fin.isValue]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    · rintro ⟨hA, hD⟩
      ext i k
      fin_cases k
      · change gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 0 = s i 0
        rw [(gramRestrict_srAtoms_coords hφ hφ2 hκ2 hκ2neg xGrid τ I w i).1]
        have hi := congrFun hA i
        simp only [Pi.add_apply, A, B, matrixOp_apply, Fin.isValue] at hi
        rw [← hi, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
      · change gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I w i 1 = s i 1
        rw [(gramRestrict_srAtoms_coords hφ hφ2 hκ2 hκ2neg xGrid τ I w i).2]
        have hi := congrFun hD i
        simp only [Pi.add_apply, Bt, D, matrixOp_apply, Fin.isValue] at hi
        rw [← hi, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  have hsolve : ∀ (u v sa sb : I → ℝ),
      (A u + B v = sa ∧ Bt u + D v = sb) ↔
        (u = Sinv sa - (Sinv * B * Dinv) sb ∧
         v = (Dinv + Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa) := by
    intro u v sa sb
    have hDD : ∀ x, D (Dinv x) = x := fun x ↦ by
      have := congrArg (fun T : (I → ℝ) →L[ℝ] (I → ℝ) ↦ T x) hD_mul_Dinv
      simpa using this
    have hDiD : ∀ x, Dinv (D x) = x := fun x ↦ by
      have := congrArg (fun T : (I → ℝ) →L[ℝ] (I → ℝ) ↦ T x) hDinv_mul_D
      simpa using this
    have hSS : ∀ x, S (Sinv x) = x := fun x ↦ by
      have := congrArg (fun T : (I → ℝ) →L[ℝ] (I → ℝ) ↦ T x) hS_mul_Sinv
      simpa using this
    have hSiS : ∀ x, Sinv (S x) = x := fun x ↦ by
      have := congrArg (fun T : (I → ℝ) →L[ℝ] (I → ℝ) ↦ T x) hSinv_mul_S
      simpa using this
    constructor
    · rintro ⟨h1, h2⟩
      have hv : v = Dinv sb - Dinv (Bt u) := by
        have h := congrArg Dinv h2
        rw [map_add, hDiD] at h
        exact eq_sub_of_add_eq' h
      have hSu : S u = sa - B (Dinv sb) := by
        have hSapp : S u = A u - B (Dinv (Bt u)) := rfl
        rw [hSapp, ← h1, hv, map_sub]
        abel
      have hu : u = Sinv sa - (Sinv * B * Dinv) sb := by
        have h := congrArg Sinv hSu
        rw [hSiS, map_sub] at h
        exact h
      refine ⟨hu, ?_⟩
      rw [hv, hu, map_sub, map_sub]
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, FunLike.coe_add,
        Pi.add_apply]
      abel
    · rintro ⟨hu, hv⟩
      constructor
      · have hBu : A u + B v = S u + B (Dinv sb) := by
          have hSapp : S u = A u - B (Dinv (Bt u)) := rfl
          rw [hSapp, hv]
          simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_apply, map_sub, map_add]
          rw [hu]
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_sub]
          abel
        rw [hBu, hu, map_sub]
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        rw [hSS, hSS]
        abel
      · rw [hv, hu]
        simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, map_sub, map_add]
        rw [hDD, hDD, hDD]
        abel
  constructor
  · constructor
    · intro w1 w2 heq
      have h0 : gramRestrict (discretizedGamma (srAtoms φ τ) xGrid) I (w1 - w2) = 0 := by
        rw [map_sub, heq, sub_self]
      have hb := (hblock (w1 - w2) 0).mp h0
      have hs := (hsolve _ _ _ _).mp hb
      have hdiff : w1 - w2 = 0 := by
        ext i k
        fin_cases k
        · have h1 := congrFun hs.1 i
          change (w1 i 0 - w2 i 0) = Sinv 0 i - (Sinv * B * Dinv) 0 i at h1
          simpa using h1
        · have h2 := congrFun hs.2 i
          change (w1 i 1 - w2 i 1) =
            (Dinv + Dinv * Bt * Sinv * B * Dinv) 0 i - (Dinv * Bt * Sinv) 0 i at h2
          simpa using h2
      exact sub_eq_zero.mp hdiff
    · intro s
      let sa : I → ℝ := fun i ↦ s i 0
      let sb : I → ℝ := fun i ↦ s i 1
      let u : I → ℝ := Sinv sa - (Sinv * B * Dinv) sb
      let v : I → ℝ := (Dinv + Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa
      let w : GroupSubspace (fun _ : ι ↦ 2) I :=
        WithLp.toLp 2 (fun i : I ↦ WithLp.toLp 2 ![u i, v i])
      refine ⟨w, (hblock w s).mpr ((hsolve u v sa sb).mpr ⟨rfl, rfl⟩)⟩
  · intro w s hws
    dsimp only
    set u : I → ℝ := fun i ↦ w i 0
    set v : I → ℝ := fun i ↦ w i 1
    set sa : I → ℝ := fun i ↦ s i 0
    set sb : I → ℝ := fun i ↦ s i 1
    obtain ⟨hu, hv⟩ := (hsolve u v sa sb).mp ((hblock w s).mp hws)
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have hSinv_ES : ‖Sinv * ES‖ ≤ δmin / (1 - 2 * δmin) := by
      calc
        ‖Sinv * ES‖ ≤ ‖Sinv‖ * ‖ES‖ := norm_mul_le _ _
        _ ≤ ((1 - δmin) / (1 - 2 * δmin)) * (δmin / (1 - δmin)) := by gcongr
        _ = δmin / (1 - 2 * δmin) := by field_simp [ne_of_gt h1mδ, ne_of_gt h1m2δ]
    have hSBD : ‖Sinv * B * Dinv‖ ≤ δmin / (1 - 2 * δmin) * τ⁻¹ := by
      calc
        ‖Sinv * B * Dinv‖ ≤ ‖Sinv * B‖ * ‖Dinv‖ := norm_mul_le _ _
        _ ≤ (‖Sinv‖ * ‖B‖) * ‖Dinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((1 - δmin) / (1 - 2 * δmin)) * (τ * δmin)) * (τ⁻¹ ^ 2 / (1 - δmin)) := by gcongr
        _ = δmin / (1 - 2 * δmin) * τ⁻¹ := by
          field_simp [hτne, ne_of_gt h1mδ, ne_of_gt h1m2δ]
    have hDBtS : ‖Dinv * Bt * Sinv‖ ≤ δmin / (1 - 2 * δmin) * τ⁻¹ := by
      calc
        ‖Dinv * Bt * Sinv‖ ≤ ‖Dinv * Bt‖ * ‖Sinv‖ := norm_mul_le _ _
        _ ≤ (‖Dinv‖ * ‖Bt‖) * ‖Sinv‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ((τ⁻¹ ^ 2 / (1 - δmin)) * (τ * δmin)) * ((1 - δmin) / (1 - 2 * δmin)) := by gcongr
        _ = δmin / (1 - 2 * δmin) * τ⁻¹ := by
          field_simp [hτne, ne_of_gt h1mδ, ne_of_gt h1m2δ]
    have hSinv_sub : Sinv - 1 = Sinv * ES := by
      have h1 : Sinv * (1 - ES) = 1 := by
        simpa [ES] using hSinv_mul_S
      rw [mul_sub, mul_one] at h1
      have h2 : Sinv = 1 + Sinv * ES := by
        calc
          Sinv = (Sinv - Sinv * ES) + Sinv * ES := (sub_add_cancel _ _).symm
          _ = 1 + Sinv * ES := by rw [h1]
      exact sub_eq_of_eq_add' h2
    have hDinv_sub : Dinv - τ⁻¹ ^ 2 • (1 : (I → ℝ) →L[ℝ] (I → ℝ)) = Dinv * ED := by
      have h1 : Dinv * (τ ^ 2 • (1 - ED)) = 1 := by
        have : τ ^ 2 • (1 - ED) = D := by
          rw [← hD_val, smul_smul, ← mul_pow, mul_inv_cancel₀ hτne, one_pow, one_smul]
        rw [this]
        exact hDinv_mul_D
      rw [mul_smul_comm, mul_sub, mul_one] at h1
      have h2 := congrArg (fun T : (I → ℝ) →L[ℝ] (I → ℝ) ↦ τ⁻¹ ^ 2 • T) h1
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hτne, one_pow, one_smul] at h2
      have h3 : Dinv = τ⁻¹ ^ 2 • (1 : (I → ℝ) →L[ℝ] (I → ℝ)) + Dinv * ED := by
        calc
          Dinv = (Dinv - Dinv * ED) + Dinv * ED := (sub_add_cancel _ _).symm
          _ = τ⁻¹ ^ 2 • (1 : (I → ℝ) →L[ℝ] (I → ℝ)) + Dinv * ED := by rw [h2]
      exact sub_eq_of_eq_add' h3
    constructor
    · have hdiff : u - sa = (Sinv * ES) sa - (Sinv * B * Dinv) sb := by
        rw [hu]
        have h : Sinv sa - sa = (Sinv * ES) sa := by
          rw [← hSinv_sub]
          rfl
        rw [sub_right_comm, h]
      rw [hdiff]
      calc
        ‖(Sinv * ES) sa - (Sinv * B * Dinv) sb‖
            ≤ ‖(Sinv * ES) sa‖ + ‖(Sinv * B * Dinv) sb‖ := norm_sub_le _ _
        _ ≤ ‖Sinv * ES‖ * ‖sa‖ + ‖Sinv * B * Dinv‖ * ‖sb‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (δmin / (1 - 2 * δmin)) * ‖sa‖ + (δmin / (1 - 2 * δmin) * τ⁻¹) * ‖sb‖ := by
          gcongr
        _ = (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by ring
    · have hdiff : v - τ⁻¹ ^ 2 • sb =
          (Dinv * ED) sb + (Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa := by
        rw [hv]
        have h : Dinv sb - τ⁻¹ ^ 2 • sb = (Dinv * ED) sb := by
          rw [← hDinv_sub]
          rfl
        simp only [FunLike.coe_add, Pi.add_apply]
        calc
          Dinv sb + (Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa - τ⁻¹ ^ 2 • sb
              = (Dinv sb - τ⁻¹ ^ 2 • sb) + (Dinv * Bt * Sinv * B * Dinv) sb -
                  (Dinv * Bt * Sinv) sa := by abel
          _ = (Dinv * ED) sb + (Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa := by
            rw [h]
      have hDED : ‖Dinv * ED‖ ≤ τ⁻¹ ^ 2 * δmin / (1 - δmin) := by
        calc
          ‖Dinv * ED‖ ≤ ‖Dinv‖ * ‖ED‖ := norm_mul_le _ _
          _ ≤ (τ⁻¹ ^ 2 / (1 - δmin)) * δmin := by gcongr
          _ = τ⁻¹ ^ 2 * δmin / (1 - δmin) := by ring
      have hquad : ‖Dinv * Bt * Sinv * B * Dinv‖ ≤
          τ⁻¹ ^ 2 * δmin ^ 2 / ((1 - 2 * δmin) * (1 - δmin)) := by
        have hfactor : Dinv * Bt * Sinv * B * Dinv = (Dinv * Bt * Sinv) * (B * Dinv) := by
          simp [mul_assoc]
        rw [hfactor]
        have hBD : ‖B * Dinv‖ ≤ τ⁻¹ * δmin / (1 - δmin) := by
          calc
            ‖B * Dinv‖ ≤ ‖B‖ * ‖Dinv‖ := norm_mul_le _ _
            _ ≤ (τ * δmin) * (τ⁻¹ ^ 2 / (1 - δmin)) := by gcongr
            _ = τ⁻¹ * δmin / (1 - δmin) := by field_simp [hτne, ne_of_gt h1mδ]
        calc
          ‖(Dinv * Bt * Sinv) * (B * Dinv)‖ ≤ ‖Dinv * Bt * Sinv‖ * ‖B * Dinv‖ := norm_mul_le _ _
          _ ≤ (δmin / (1 - 2 * δmin) * τ⁻¹) * (τ⁻¹ * δmin / (1 - δmin)) := by gcongr
          _ = τ⁻¹ ^ 2 * δmin ^ 2 / ((1 - 2 * δmin) * (1 - δmin)) := by
            field_simp [hτne, ne_of_gt h1mδ, ne_of_gt h1m2δ]
      have hcomb : τ⁻¹ ^ 2 * δmin / (1 - δmin) +
          τ⁻¹ ^ 2 * δmin ^ 2 / ((1 - 2 * δmin) * (1 - δmin)) =
          (δmin / (1 - 2 * δmin)) * τ⁻¹ ^ 2 := by
        have hd1 : 1 - δmin ≠ 0 := ne_of_gt h1mδ
        have hd2 : 1 - 2 * δmin ≠ 0 := ne_of_gt h1m2δ
        rw [div_add_div _ _ hd1 (mul_ne_zero hd2 hd1), div_mul_eq_mul_div,
          div_eq_div_iff (mul_ne_zero hd1 (mul_ne_zero hd2 hd1)) hd2]
        ring
      rw [hdiff]
      calc
        ‖(Dinv * ED) sb + (Dinv * Bt * Sinv * B * Dinv) sb - (Dinv * Bt * Sinv) sa‖
            ≤ ‖(Dinv * ED) sb + (Dinv * Bt * Sinv * B * Dinv) sb‖ +
              ‖(Dinv * Bt * Sinv) sa‖ :=
          norm_sub_le _ _
        _ ≤ ‖(Dinv * ED) sb‖ + ‖(Dinv * Bt * Sinv * B * Dinv) sb‖ +
              ‖(Dinv * Bt * Sinv) sa‖ := by
          linarith [norm_add_le ((Dinv * ED) sb) ((Dinv * Bt * Sinv * B * Dinv) sb)]
        _ ≤ ‖Dinv * ED‖ * ‖sb‖ + ‖Dinv * Bt * Sinv * B * Dinv‖ * ‖sb‖ +
              ‖Dinv * Bt * Sinv‖ * ‖sa‖ := by
          linarith [ContinuousLinearMap.le_opNorm (Dinv * ED) sb,
            ContinuousLinearMap.le_opNorm (Dinv * Bt * Sinv * B * Dinv) sb,
            ContinuousLinearMap.le_opNorm (Dinv * Bt * Sinv) sa]
        _ ≤ (τ⁻¹ ^ 2 * δmin / (1 - δmin)) * ‖sb‖ +
              (τ⁻¹ ^ 2 * δmin ^ 2 / ((1 - 2 * δmin) * (1 - δmin))) * ‖sb‖ +
              (δmin / (1 - 2 * δmin) * τ⁻¹) * ‖sa‖ := by
          gcongr
        _ = (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖) := by
          linarith [congrArg (· * ‖sb‖) hcomb]

/-- Corollary of Lemma `lem:coeffs`:
`‖u‖_∞ + τ ‖v‖_∞ ≤ (1 / (1 - 2 δmin)) (‖s_a‖_∞ + τ⁻¹ ‖s_b‖_∞)`. -/
theorem norm_u_add_tau_norm_v_le {I : Finset ι} {τ δmin : ℝ} (hτ : 0 < τ)
    (_hδ0 : 0 ≤ δmin) (hδ : δmin < 1 / 2) {u v sa sb : I → ℝ}
    (hu : ‖u - sa‖ ≤ (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖))
    (hv : ‖v - τ⁻¹ ^ 2 • sb‖ ≤ (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖)) :
    ‖u‖ + τ * ‖v‖ ≤ (1 / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
  have h1m2δ : 0 < 1 - 2 * δmin := by linarith
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hu' : ‖u‖ ≤ ‖sa‖ + ‖u - sa‖ := by
    calc
      ‖u‖ = ‖sa + (u - sa)‖ := by abel_nf
      _ ≤ ‖sa‖ + ‖u - sa‖ := norm_add_le _ _
  have hv' : ‖v‖ ≤ τ⁻¹ ^ 2 * ‖sb‖ + ‖v - τ⁻¹ ^ 2 • sb‖ := by
    calc
      ‖v‖ = ‖τ⁻¹ ^ 2 • sb + (v - τ⁻¹ ^ 2 • sb)‖ := by abel_nf
      _ ≤ ‖τ⁻¹ ^ 2 • sb‖ + ‖v - τ⁻¹ ^ 2 • sb‖ := norm_add_le _ _
      _ = τ⁻¹ ^ 2 * ‖sb‖ + ‖v - τ⁻¹ ^ 2 • sb‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg τ⁻¹)]
  have hτv : τ * ‖v‖ ≤ τ⁻¹ * ‖sb‖ + (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hv' (add_le_add_right hv _)) (le_of_lt hτ)
    have hrhs : τ * (τ⁻¹ ^ 2 * ‖sb‖ +
        (δmin / (1 - 2 * δmin)) * (τ⁻¹ ^ 2 * ‖sb‖ + τ⁻¹ * ‖sa‖)) =
        τ⁻¹ * ‖sb‖ + (δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
      field_simp [hτne, ne_of_gt h1m2δ]
      ring
    linarith
  have hsum : (‖sa‖ + τ⁻¹ * ‖sb‖) + 2 * ((δmin / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖)) =
      (1 / (1 - 2 * δmin)) * (‖sa‖ + τ⁻¹ * ‖sb‖) := by
    field_simp [ne_of_gt h1m2δ]
    ring
  linarith

end LemmaCoeffs

end

end Papers.arxiv_2311_09928
