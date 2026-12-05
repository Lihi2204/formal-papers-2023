module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07887.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Spectral Regularization Filters, Operator Monotonicity, and Christoffel Capacity Bounds

This module formalizes the operator-theoretic and spectral-filter foundations of
`arXiv:2308.07887v1` (*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and
Pereverzyev):

1. **Real Hilbert-space Löwner–Heinz and Cordes inequalities**: `rpow_le_rpow_real` and
   `norm_rpow_comp_rpow_le_real` on bounded operators `H →L[ℝ] H`, lifted to complexifications via
   `ContinuousLinearMap.complexifyL2`.
2. **Spectral norm and functional-calculus bounds on positive operators**:
   `spectrum_subset_Icc_norm_of_nonneg` and `opNorm_cfc_le_of_nonneg`.
3. **Operator monotone and operator concave index functions**: scalar monotonicity
   (`IsOperatorMonotoneOn.monotoneOn`), scalar concavity (`IsOperatorConcaveOn.concaveOn`),
   sub-homogeneity (`IsOperatorConcaveOn.smul_le_of_one_le`, `CoversIndexFun.smul_le_of_one_le`,
   `IsOperatorMonotoneOn.smul_le_of_one_le`), and qualification `s = 1` covering
   (`IsOperatorMonotoneOn.coversIndexFun_one`) proved via `2 × 2` matrix tests on
   `PiLp 2 (fun _ : ULift (Fin 2) ↦ ℝ)` (universe-polymorphic in `.{u}`).
4. **General regularization filter residual bound (`Lemma 3.1`)**: `sup_regResidual_mul_le`.
5. **Regularized Christoffel function and uniform capacity bound (`Lemma 3.3`)**:
   `christoffelFun_eq_norm_rpow_sq`, `christoffelFun_nonneg`, `christoffelFun_le_div_lam`, and
   `supChristoffelFun_le_of_kernelSourceCondition`.
6. **Filter resolvent-power inequalities & qualification transfer (`eq:A1.2`, `eq:A1.3`,
   `Proposition 5.2`)**: `abs_regResidual_mul_add_rpow_half_le`,
   `abs_regResidual_mul_add_rpow_three_halves_le`, `abs_regFilter_mul_add_le`,
   `abs_regFilter_mul_add_le_on_Icc`, `coversIndexFun_of_mul_rpow_le`, `hasQualification_of_le`,
   and `hasQualification_half_of_classF`.
7. **Lavrentiev and iterated Lavrentiev filters (`eq:beta_tilde`, `eq6.1.1`)**:
   `lavrentievFilter`, `iteratedLavrentievFilter`,
   `isRegularizationFilter_iteratedLavrentievFilter`, and
   `hasQualification_iteratedLavrentievFilter`.

## Main declarations

* `Papers.arxiv_2308_07887.rpow_le_rpow_real`
* `Papers.arxiv_2308_07887.norm_rpow_comp_rpow_le_real`
* `Papers.arxiv_2308_07887.spectrum_subset_Icc_norm_of_nonneg`
* `Papers.arxiv_2308_07887.opNorm_cfc_le_of_nonneg`
* `Papers.arxiv_2308_07887.isStrictlyPositive_add_smul_one`
* `Papers.arxiv_2308_07887.add_smul_one_rpow_eq_cfc`
* `Papers.arxiv_2308_07887.rpow_neg_one_eq_posAddSmulEquiv_symm`
* `Papers.arxiv_2308_07887.IsOperatorMonotoneOn.monotoneOn`
* `Papers.arxiv_2308_07887.IsOperatorConcaveOn.concaveOn`
* `Papers.arxiv_2308_07887.IsOperatorMonotoneOn.coversIndexFun_one`
* `Papers.arxiv_2308_07887.IsOperatorMonotoneOn.smul_le_of_one_le`
* `Papers.arxiv_2308_07887.IsOperatorConcaveOn.smul_le_of_one_le`
* `Papers.arxiv_2308_07887.sup_regResidual_mul_le`
* `Papers.arxiv_2308_07887.christoffelFun_eq_norm_rpow_sq`
* `Papers.arxiv_2308_07887.supChristoffelFun_le_of_kernelSourceCondition`
* `Papers.arxiv_2308_07887.abs_regResidual_mul_add_rpow_half_le`
* `Papers.arxiv_2308_07887.abs_regResidual_mul_add_rpow_three_halves_le`
* `Papers.arxiv_2308_07887.abs_regFilter_mul_add_le`
* `Papers.arxiv_2308_07887.abs_regFilter_mul_add_le_on_Icc`
* `Papers.arxiv_2308_07887.coversIndexFun_of_three_halves`
* `Papers.arxiv_2308_07887.coversIndexFun_mul_id_of_three_halves`
* `Papers.arxiv_2308_07887.hasQualification_of_le`
* `Papers.arxiv_2308_07887.hasQualification_half_of_classF`
* `Papers.arxiv_2308_07887.lavrentievFilter`, `Papers.arxiv_2308_07887.iteratedLavrentievFilter`
* `Papers.arxiv_2308_07887.isRegularizationFilter_iteratedLavrentievFilter`
* `Papers.arxiv_2308_07887.hasQualification_iteratedLavrentievFilter`
* `Papers.arxiv_2308_07887.lavrentievEstimator_eq_genRegEstimator`

## Source correspondence

`arXiv:2308.07887v1`:
* Section 2 (`sec_2_assum.tex`):
  `christoffelFun_eq_norm_rpow_sq`, `christoffelFun_nonneg`, `christoffelFun_le_div_lam`.
* Section 3 (`sec_3_gen_reg.tex`):
  `sup_regResidual_mul_le`, `supChristoffelFun_le_of_kernelSourceCondition`,
  `isRegularizationFilter_iteratedLavrentievFilter`, `hasQualification_iteratedLavrentievFilter`,
  `lavrentievEstimator_eq_genRegEstimator`.
* Section 5 (`sec_5_pointwise.tex`, Proposition 5.2):
  `abs_regResidual_mul_add_rpow_half_le`, `abs_regResidual_mul_add_rpow_three_halves_le`,
  `abs_regFilter_mul_add_le`, `hasQualification_half_of_classF`.
* Section 6 (`sec_6_experiment.tex`): `iteratedLavrentievFilter`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Topology
open scoped InnerProductSpace NNReal CStarAlgebra

namespace Papers.arxiv_2308_07887

/-! ### 1. Real Hilbert-Space Löwner–Heinz and Cordes Inequalities -/

section RealCordes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma nonneg_complexifyL2 {T : H →L[ℝ] H} (hT : 0 ≤ T) : 0 ≤ T.complexifyL2 := by
  simpa only [complexifyL2StarAlgHom_apply] using map_nonneg (complexifyL2StarAlgHom H) hT

private lemma nonneg_of_complexifyL2 {T : H →L[ℝ] H} (hT_sa : IsSelfAdjoint T)
    (hTc : 0 ≤ T.complexifyL2) : 0 ≤ T := by
  rw [nonneg_iff_isPositive, isPositive_iff']
  refine ⟨hT_sa, fun x ↦ ?_⟩
  have hpos := (nonneg_iff_isPositive.mp hTc).re_inner_nonneg_left
    (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
  simpa using hpos

private lemma complexifyL2_sub_op (A B : H →L[ℝ] H) :
    (B - A).complexifyL2 = B.complexifyL2 - A.complexifyL2 := by
  simpa only [complexifyL2StarAlgHom_apply] using map_sub (complexifyL2StarAlgHom H) B A

private lemma complexifyL2_rpow {A : H →L[ℝ] H} (hA : 0 ≤ A) {p : ℝ} :
    (A ^ p).complexifyL2 = (A.complexifyL2) ^ p := by
  rw [CFC.rpow_def, CFC.rpow_def,
    cfc_nnreal_eq_real (fun x : ℝ≥0 ↦ x ^ p) A hA,
    cfc_nnreal_eq_real (fun x : ℝ≥0 ↦ x ^ p) A.complexifyL2 (nonneg_complexifyL2 hA)]
  exact complexifyL2_cfc _ A

/-- **Löwner–Heinz operator monotonicity** for real powers `p ∈ [0, 1]` on bounded positive
operators on a real Hilbert space. -/
theorem rpow_le_rpow_real {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hAB : A ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    A ^ p ≤ B ^ p := by
  have hB : 0 ≤ B := hA.trans hAB
  have hABc : A.complexifyL2 ≤ B.complexifyL2 := by
    rw [← sub_nonneg, ← complexifyL2_sub_op]
    exact nonneg_complexifyL2 (sub_nonneg.mpr hAB)
  have hrpowc : (A ^ p).complexifyL2 ≤ (B ^ p).complexifyL2 := by
    rw [complexifyL2_rpow hA, complexifyL2_rpow hB]
    exact CFC.rpow_le_rpow hp hABc
  rw [← sub_nonneg] at hrpowc ⊢
  rw [← complexifyL2_sub_op] at hrpowc
  have hdiff_sa : IsSelfAdjoint (B ^ p - A ^ p) :=
    (CFC.rpow_nonneg (a := B) (y := p)).isSelfAdjoint.sub
      (CFC.rpow_nonneg (a := A) (y := p)).isSelfAdjoint
  exact nonneg_of_complexifyL2 hdiff_sa hrpowc

/-- **Cordes' inequality on a real Hilbert space**: for positive bounded operators
`A, B : H →L[ℝ] H` and `p ∈ [0, 1]`, `‖(A ^ p) ∘L (B ^ p)‖ ≤ ‖A ∘L B‖ ^ p`. -/
theorem norm_rpow_comp_rpow_le_real {A B : H →L[ℝ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ‖(A ^ p) ∘L (B ^ p)‖ ≤ ‖A ∘L B‖ ^ p := by
  rw [← norm_complexifyL2 ((A ^ p) ∘L (B ^ p)), complexifyL2_comp,
    complexifyL2_rpow hA, complexifyL2_rpow hB, ← norm_complexifyL2 (A ∘L B),
    complexifyL2_comp]
  exact ContinuousLinearMap.norm_rpow_comp_rpow_le (nonneg_complexifyL2 hA)
    (nonneg_complexifyL2 hB) hp

end RealCordes

/-! ### 2. Spectrum and Operator-Norm Bounds on Positive Operators -/

section PositiveSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The real spectrum of a nonnegative bounded operator `T : H →L[ℝ] H` lies in `[0, ‖T‖]`. -/
theorem spectrum_subset_Icc_norm_of_nonneg {T : H →L[ℝ] H} (hT : 0 ≤ T) :
    spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := by
  have hTc : 0 ≤ T.complexifyL2 := nonneg_complexifyL2 hT
  rw [← spectrum_complexifyL2 hT.isSelfAdjoint, ← norm_complexifyL2 T]
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg hTc ht, ?_⟩
  have hsub : 0 ≤ algebraMap ℝ _ ‖T.complexifyL2‖ - T.complexifyL2 :=
    sub_nonneg.mpr hTc.isSelfAdjoint.le_algebraMap_norm_self
  have ht_sub : ‖T.complexifyL2‖ - t ∈
      spectrum ℝ (algebraMap ℝ _ ‖T.complexifyL2‖ - T.complexifyL2) := by
    rw [spectrum.mem_iff] at ht ⊢
    intro hunit
    apply ht
    have hneg := hunit.neg
    convert hneg using 1
    rw [map_sub]
    abel
  linarith [spectrum_nonneg_of_nonneg hsub ht_sub]

/-- Functional-calculus operator-norm bound for a nonnegative bounded operator `T : H →L[ℝ] H`
with `‖T‖ ≤ c` and a function `f` continuous and bounded by `B ≥ 0` on `[0, c]`. -/
theorem opNorm_cfc_le_of_nonneg {T : H →L[ℝ] H} (hT : 0 ≤ T) {c B : ℝ} (hc : ‖T‖ ≤ c)
    (hB : 0 ≤ B) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 c))
    (hf_bound : ∀ t ∈ Set.Icc 0 c, |f t| ≤ B) :
    ‖cfc f T‖ ≤ B := by
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT).trans (Set.Icc_subset_Icc_right hc)
  have hcont_c : ContinuousOn f (spectrum ℝ T.complexifyL2) := by
    rw [spectrum_complexifyL2 hT.isSelfAdjoint]
    exact hf_cont.mono hspec
  rw [← norm_complexifyL2 (cfc f T), complexifyL2_cfc f T,
    norm_cfc_le_iff f T.complexifyL2 hB hcont_c (nonneg_complexifyL2 hT).isSelfAdjoint]
  intro t ht
  rw [spectrum_complexifyL2 hT.isSelfAdjoint] at ht
  exact hf_bound t (hspec ht)

/-- `T + λ • 1` is strictly positive for `0 ≤ T` and `0 < λ`. -/
theorem isStrictlyPositive_add_smul_one {T : H →L[ℝ] H} (hT0 : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    IsStrictlyPositive (T + lam • (1 : H →L[ℝ] H)) := by
  rw [add_comm, ← Algebra.algebraMap_eq_smul_one]
  exact (isStrictlyPositive_algebraMap hlam).add_nonneg_real hT0

/-- Continuous functional calculus representation `T + λ • 1 = cfc (fun t ↦ λ + t) T`. -/
theorem add_smul_one_eq_cfc {T : H →L[ℝ] H} (hT_sa : IsSelfAdjoint T) (lam : ℝ) :
    T + lam • (1 : H →L[ℝ] H) = cfc (fun t : ℝ ↦ lam + t) T := by
  rw [cfc_add T (fun _ : ℝ ↦ lam) (fun t : ℝ ↦ t), cfc_id' ℝ T, cfc_const lam T hT_sa,
    Algebra.algebraMap_eq_smul_one, add_comm]

/-- Continuous functional calculus representation `(T + λ • 1) ^ r = cfc (fun t ↦ (λ + t) ^ r) T`
for `0 ≤ T` and `0 < λ`. -/
theorem add_smul_one_rpow_eq_cfc {T : H →L[ℝ] H} (hT0 : 0 ≤ T) {lam : ℝ} (hlam : 0 < lam)
    (r : ℝ) :
    (T + lam • (1 : H →L[ℝ] H)) ^ r = cfc (fun t : ℝ ↦ (lam + t) ^ r) T := by
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := spectrum_subset_Icc_norm_of_nonneg hT0
  have hcomp : ContinuousOn (fun u : ℝ ↦ u ^ r) ((fun t : ℝ ↦ lam + t) '' spectrum ℝ T) :=
    continuousOn_id.rpow_const fun u ⟨t, ht, htu⟩ ↦
      Or.inl (by change u ≠ 0; linarith [(hspec ht).1, hlam])
  rw [CFC.rpow_eq_cfc_real (add_nonneg hT0 (smul_nonneg hlam.le zero_le_one)),
    add_smul_one_eq_cfc hT0.isSelfAdjoint lam,
    ← cfc_comp (fun u : ℝ ↦ u ^ r) (fun t : ℝ ↦ lam + t) T hT0.isSelfAdjoint hcomp
      (continuousOn_const.add continuousOn_id)]
  rfl

/-- `(A ^ (1 / 2)) ∘L (A ^ (-(1 / 2))) = 1` for strictly positive `A`. -/
theorem rpow_half_comp_rpow_neg_half {A : H →L[ℝ] H} (hA : IsStrictlyPositive A) :
    (A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ))) = 1 := by
  rw [← mul_def, ← CFC.rpow_add hA.isUnit, show (1 / 2 : ℝ) + -(1 / 2 : ℝ) = 0 by norm_num,
    CFC.rpow_zero A hA.nonneg]

/-- Resolvent-power cancellation `(T + λ • 1) ^ r₁ ((T + λ • 1) ^ r₂ v) = v` when `r₁ + r₂ = 0`. -/
theorem rpow_add_rpow_apply {T : H →L[ℝ] H} (hT : T.IsPositive)
    {lam r₁ r₂ : ℝ} (hlam : 0 < lam) (hr : r₁ + r₂ = 0) (v : H) :
    ((T + lam • (1 : H →L[ℝ] H)) ^ r₁) (((T + lam • (1 : H →L[ℝ] H)) ^ r₂) v) = v := by
  have hsp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hT) hlam
  set A := T + lam • (1 : H →L[ℝ] H)
  have h1 : A ^ r₁ * A ^ r₂ = 1 := by rw [← CFC.rpow_add hsp.isUnit, hr, CFC.rpow_zero A hsp.nonneg]
  simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self] using DFunLike.congr_fun h1 v

/-- `(T + λ • 1) ^ (-(1 / 2)) ((T + λ • 1) ^ (1 / 2) v) = v`. -/
theorem rpow_neg_half_rpow_half_apply {T : H →L[ℝ] H} (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (v : H) :
    ((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
      (((T + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ)) v) = v :=
  rpow_add_rpow_apply hT hlam (by norm_num) v

/-- `(T + λ • 1) ^ (1 / 2) ((T + λ • 1) ^ (-(1 / 2)) v) = v`. -/
theorem rpow_half_rpow_neg_half_apply {T : H →L[ℝ] H} (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (v : H) :
    ((T + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ))
      (((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) v) = v :=
  rpow_add_rpow_apply hT hlam (by norm_num) v

/-- `(T + λ • 1) ((T + λ • 1) ^ (-1) v) = v`. -/
theorem rpow_one_rpow_neg_one_apply {T : H →L[ℝ] H} (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (v : H) :
    (T + lam • (1 : H →L[ℝ] H)) (((T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ)) v) = v := by
  have hsp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hT) hlam
  have h1 : (T + lam • (1 : H →L[ℝ] H)) ^ (1 : ℝ) * (T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ) = 1 :=
    by rw [← CFC.rpow_add hsp.isUnit, add_neg_cancel, CFC.rpow_zero _ hsp.nonneg]
  rw [CFC.rpow_one _ hsp.nonneg] at h1
  simpa only [mul_apply_eq_comp, comp_apply, one_apply_eq_self] using DFunLike.congr_fun h1 v

/-- `(T + λ • 1) * cfc (fun t ↦ (λ + t)⁻¹) T = 1` for `0 ≤ T` and `0 < λ`. -/
theorem cfc_inv_add_smul_mul_self {T : H →L[ℝ] H} (hT0 : 0 ≤ T)
    {c lam : ℝ} (hlam : 0 < lam) (hTc : ‖T‖ ≤ c) :
    (T + lam • (1 : H →L[ℝ] H)) * cfc (fun t : ℝ ↦ (lam + t)⁻¹) T = 1 := by
  have hT_sa : IsSelfAdjoint T := hT0.isSelfAdjoint
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT0).trans (Set.Icc_subset_Icc_right hTc)
  have hcont : ContinuousOn (fun t : ℝ ↦ (lam + t)⁻¹) (Set.Icc 0 c) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ht.1, hlam]
  rw [add_smul_one_eq_cfc hT_sa lam, ← cfc_mul (fun t : ℝ ↦ lam + t) (fun t : ℝ ↦ (lam + t)⁻¹) T
    ((continuousOn_const.add continuousOn_id).mono hspec) (hcont.mono hspec),
    show cfc (fun t : ℝ ↦ (lam + t) * (lam + t)⁻¹) T = cfc (fun _ : ℝ ↦ (1 : ℝ)) T from
      cfc_congr fun t ht ↦ mul_inv_cancel₀ (by linarith [(hspec ht).1, hlam]),
    cfc_const (1 : ℝ) T hT_sa, Algebra.algebraMap_eq_smul_one, one_smul]

/-- `cfc (fun t ↦ (λ + t)⁻¹) T` coincides with `(posAddSmulEquiv T hT hlam).symm`. -/
theorem cfc_inv_add_smul_eq_posAddSmulEquiv_symm {T : H →L[ℝ] H} (hT : T.IsPositive)
    {c lam : ℝ} (hlam : 0 < lam) (hTc : ‖T‖ ≤ c) :
    cfc (fun t : ℝ ↦ (lam + t)⁻¹) T =
      (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ (posAddSmulEquiv T hT hlam).injective ?_
  rw [ContinuousLinearEquiv.coe_coe, (posAddSmulEquiv T hT hlam).apply_symm_apply,
    posAddSmulEquiv_apply]
  change (T + lam • (1 : H →L[ℝ] H)) (cfc (fun t : ℝ ↦ (lam + t)⁻¹) T v) = v
  rw [← comp_apply, ← mul_def, cfc_inv_add_smul_mul_self (nonneg_iff_isPositive.mpr hT) hlam hTc,
    one_apply_eq_self]

/-- `(T + λ • 1) ^ (-1) = (posAddSmulEquiv T hT hlam).symm` for positive `T` and `λ > 0`. -/
theorem rpow_neg_one_eq_posAddSmulEquiv_symm {T : H →L[ℝ] H} (hT : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    (T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ) =
      (posAddSmulEquiv T hT hlam).symm.toContinuousLinearMap := by
  have hsp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hT) hlam
  set A := T + lam • (1 : H →L[ℝ] H)
  refine ContinuousLinearMap.ext fun v ↦ (posAddSmulEquiv T hT hlam).injective ?_
  rw [ContinuousLinearEquiv.coe_coe, (posAddSmulEquiv T hT hlam).apply_symm_apply,
    posAddSmulEquiv_apply]
  change A ((A ^ (-1 : ℝ)) v) = v
  rw [← comp_apply, ← mul_def,
    show A * A ^ (-1 : ℝ) = 1 by simpa only [CFC.rpow_one A] using CFC.rpow_mul_rpow_neg 1 hsp,
    one_apply_eq_self]

end PositiveSpectrum

/-- Continuity of `t ↦ (λ + t) ^ r` on `[0, c]` for `λ > 0`. -/
theorem continuousOn_add_rpow {c lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (lam + t) ^ r) (Set.Icc 0 c) :=
  (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦ by
    simp only [Pi.add_apply, id_eq]; exact Or.inl (by linarith [ht.1, hlam])

/-- Continuity of `regResidual g λ` on `[0, c]` whenever `g λ` is continuous on `[0, c]`. -/
theorem continuousOn_regResidual {c lam : ℝ} {g : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c)) :
    ContinuousOn (regResidual g lam) (Set.Icc 0 c) := by
  rw [show regResidual g lam = fun t ↦ 1 - t * g lam t from funext (regResidual_apply g lam)]
  exact continuousOn_const.sub (continuousOn_id.mul hg_cont)

/-! ### 3. Operator Monotone and Operator Concave Index Functions -/

section OperatorMonotoneConcave

private abbrev H2.{u} := PiLp 2 (fun _ : ULift.{u} (Fin 2) ↦ ℝ)

private lemma sum_ulift_fin2.{u} (f : ULift.{u} (Fin 2) → ℝ) :
    ∑ i : ULift.{u} (Fin 2), f i = f ⟨0⟩ + f ⟨1⟩ := by
  rw [← (Equiv.ulift (α := Fin 2)).symm.sum_comp f, Fin.sum_univ_two]
  rfl

private lemma isSelfAdjoint_smul_one_H2.{u} (a : ℝ) :
    IsSelfAdjoint (a • (1 : H2.{u} →L[ℝ] H2.{u})) :=
  isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp [real_inner_smul_left, real_inner_smul_right]

private lemma spectrum_smul_one_H2.{u} (a : ℝ) :
    spectrum ℝ (a • (1 : H2.{u} →L[ℝ] H2.{u})) ⊆ {a} := by
  intro t ht
  rw [Set.mem_singleton_iff]
  by_contra hta
  refine ht (isUnit_iff_exists.mpr ⟨(t - a)⁻¹ • (1 : H2.{u} →L[ℝ] H2.{u}), ?_, ?_⟩) <;>
    · ext x i
      simp [Algebra.algebraMap_eq_smul_one]
      field_simp [sub_ne_zero.mpr hta]

private lemma cfc_smul_one_H2.{u} (f : ℝ → ℝ) (a : ℝ) :
    cfc f (a • (1 : H2.{u} →L[ℝ] H2.{u})) = f a • (1 : H2.{u} →L[ℝ] H2.{u}) := by
  rw [← Algebra.algebraMap_eq_smul_one, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]

private lemma le_of_smul_one_H2_le.{u} {x y : ℝ}
    (h : x • (1 : H2.{u} →L[ℝ] H2.{u}) ≤ y • (1 : H2.{u} →L[ℝ] H2.{u})) : x ≤ y := by
  let e0 : H2.{u} := EuclideanSpace.single (⟨0⟩ : ULift.{u} (Fin 2)) (1 : ℝ)
  have he0 : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
  have hre := (nonneg_iff_isPositive.mp (sub_nonneg.mpr h)).re_inner_nonneg_left e0
  simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    he0, mul_one, RCLike.re_to_real] at hre
  linarith

/-- An operator monotone function on `[0, c]` is scalar monotone non-decreasing on `[0, c]`. -/
theorem IsOperatorMonotoneOn.monotoneOn.{u} {c : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsOperatorMonotoneOn.{u} c ψ) :
    MonotoneOn ψ (Set.Icc 0 c) := by
  intro a ha b hb hab
  have hUV : a • (1 : H2.{u} →L[ℝ] H2.{u}) ≤ b • (1 : H2.{u} →L[ℝ] H2.{u}) := by
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hab) zero_le_one
  have hle := ((isOperatorMonotoneOn_iff.{u} c ψ).mp hψ).2 H2.{u} (a • 1) (b • 1)
    (isSelfAdjoint_smul_one_H2.{u} a) (isSelfAdjoint_smul_one_H2.{u} b)
    ((spectrum_smul_one_H2.{u} a).trans (Set.singleton_subset_iff.mpr ha))
    ((spectrum_smul_one_H2.{u} b).trans (Set.singleton_subset_iff.mpr hb)) hUV
  rw [cfc_smul_one_H2.{u}, cfc_smul_one_H2.{u}] at hle
  exact le_of_smul_one_H2_le.{u} hle

/-- An operator concave function on `[0, c]` is scalar concave on `[0, c]`. -/
theorem IsOperatorConcaveOn.concaveOn.{u} {c : ℝ} {ξ : ℝ → ℝ}
    (hξ : IsOperatorConcaveOn.{u} c ξ) :
    ConcaveOn ℝ (Set.Icc 0 c) ξ := by
  refine ⟨convex_Icc 0 c, fun a ha b hb u v hu hv huv ↦ ?_⟩
  have hle := ((isOperatorConcaveOn_iff.{u} c ξ).mp hξ).2 H2.{u} (a • 1) (b • 1)
    (isSelfAdjoint_smul_one_H2.{u} a) (isSelfAdjoint_smul_one_H2.{u} b)
    ((spectrum_smul_one_H2.{u} a).trans (Set.singleton_subset_iff.mpr ha))
    ((spectrum_smul_one_H2.{u} b).trans (Set.singleton_subset_iff.mpr hb))
    (θ := v) ⟨hv, by linarith⟩
  rw [show 1 - v = u by linarith, cfc_smul_one_H2.{u}, cfc_smul_one_H2.{u},
    show u • (a • (1 : H2.{u} →L[ℝ] H2.{u})) + v • (b • (1 : H2.{u} →L[ℝ] H2.{u})) =
      (u * a + v * b) • (1 : H2.{u} →L[ℝ] H2.{u}) by simp [smul_smul, add_smul],
    cfc_smul_one_H2.{u},
    show u • (ξ a • (1 : H2.{u} →L[ℝ] H2.{u})) + v • (ξ b • (1 : H2.{u} →L[ℝ] H2.{u})) =
      (u * ξ a + v * ξ b) • (1 : H2.{u} →L[ℝ] H2.{u}) by simp [smul_smul, add_smul]] at hle
  simpa only [smul_eq_mul] using le_of_smul_one_H2_le.{u} hle

/-- Sub-homogeneity of an operator concave function vanishing at `0`:
`ξ (α * t) ≤ α * ξ t` for `1 ≤ α`, `0 ≤ t`, and `α * t ≤ c`. -/
theorem IsOperatorConcaveOn.smul_le_of_one_le.{u} {c : ℝ} {ξ : ℝ → ℝ}
    (hξ : IsOperatorConcaveOn.{u} c ξ) (hξ0 : ξ 0 = 0)
    {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) (hat : α * t ≤ c) :
    ξ (α * t) ≤ α * ξ t := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hconc := hξ.concaveOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, (mul_nonneg hα_pos.le ht).trans hat⟩
  have hat_mem : α * t ∈ Set.Icc 0 c := ⟨mul_nonneg hα_pos.le ht, hat⟩
  have h1 : 0 ≤ 1 - α⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hα)
  have h2 : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
  have hsum : (1 - α⁻¹) + α⁻¹ = 1 := sub_add_cancel 1 α⁻¹
  have hpt : (1 - α⁻¹) * 0 + α⁻¹ * (α * t) = t := by
    rw [mul_zero, zero_add, inv_mul_cancel_left₀ hα_pos.ne']
  have hle := hconc.2 h0_mem hat_mem h1 h2 hsum
  simp only [smul_eq_mul] at hle
  rw [hpt, hξ0, mul_zero, zero_add] at hle
  calc ξ (α * t) = α * (α⁻¹ * ξ (α * t)) := (mul_inv_cancel_left₀ hα_pos.ne' _).symm
    _ ≤ α * ξ t := mul_le_mul_of_nonneg_left hle hα_pos.le

/-- Sub-homogeneity of any function covered by qualification `s = 1` and vanishing at `0`:
`ψ (α * t) ≤ α * ψ t` for `1 ≤ α`, `0 ≤ t`, and `α * t ≤ c`. -/
theorem CoversIndexFun.smul_le_of_one_le {c : ℝ} {ψ : ℝ → ℝ}
    (hcov : CoversIndexFun c 1 ψ) (hψ0 : ψ 0 = 0)
    {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) (hat : α * t ≤ c) :
    ψ (α * t) ≤ α * ψ t := by
  rw [coversIndexFun_iff] at hcov
  rcases hcov with ⟨hψpos, hcov_mono⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hψ0]
  · have hα_pos : 0 < α := zero_lt_one.trans_le hα
    have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, (le_mul_of_one_le_left ht_pos.le hα).trans hat⟩
    have hat_mem : α * t ∈ Set.Ioc 0 c := ⟨mul_pos hα_pos ht_pos, hat⟩
    have hmono := hcov_mono ht_mem hat_mem (le_mul_of_one_le_left ht_pos.le hα)
    simp only [Real.rpow_one] at hmono
    have hψt_pos : 0 < ψ t := hψpos t ht_mem
    have hψat_pos : 0 < ψ (α * t) := hψpos (α * t) hat_mem
    rw [div_le_div_iff₀ hψt_pos hψat_pos] at hmono
    nlinarith

private noncomputable def diagOp2.{u} (a b : ℝ) : H2.{u} →L[ℝ] H2.{u} :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i : ULift.{u} (Fin 2) ↦
      if i.down = 0 then a • PiLp.proj 2 (fun _ : ULift.{u} (Fin 2) ↦ ℝ) ⟨0⟩
      else b • PiLp.proj 2 (fun _ : ULift.{u} (Fin 2) ↦ ℝ) ⟨1⟩))

private lemma diagOp2_apply.{u} (a b : ℝ) (x : H2.{u}) (i : ULift.{u} (Fin 2)) :
    diagOp2.{u} a b x i = if i.down = 0 then a * x ⟨0⟩ else b * x ⟨1⟩ := by
  rcases i with ⟨i⟩
  fin_cases i <;> simp [diagOp2]

private lemma isSelfAdjoint_diagOp2.{u} (a b : ℝ) : IsSelfAdjoint (diagOp2.{u} a b) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, sum_ulift_fin2.{u}, diagOp2_apply,
    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, RCLike.inner_apply, conj_trivial]
  ring

private lemma spectrum_diagOp2.{u} (a b : ℝ) : spectrum ℝ (diagOp2.{u} a b) ⊆ {a, b} := by
  intro t ht
  by_contra htab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htab
  have hta : t - a ≠ 0 := sub_ne_zero.mpr htab.1
  have htb : t - b ≠ 0 := sub_ne_zero.mpr htab.2
  have hunit : IsUnit (algebraMap ℝ (H2.{u} →L[ℝ] H2.{u}) t - diagOp2.{u} a b) := by
    refine isUnit_iff_exists.mpr ⟨diagOp2.{u} (t - a)⁻¹ (t - b)⁻¹, ?_, ?_⟩
    · ext x ⟨i⟩
      fin_cases i
      · simp [Algebra.algebraMap_eq_smul_one, diagOp2_apply]; field_simp [hta]
      · simp [Algebra.algebraMap_eq_smul_one, diagOp2_apply]; field_simp [htb]
    · ext x ⟨i⟩
      fin_cases i
      · simp [Algebra.algebraMap_eq_smul_one, diagOp2_apply]; field_simp [hta]
      · simp [Algebra.algebraMap_eq_smul_one, diagOp2_apply]; field_simp [htb]
  exact ht hunit

private lemma cfc_diagOp2.{u} (f : ℝ → ℝ) (a b : ℝ) :
    cfc f (diagOp2.{u} a b) = diagOp2.{u} (f a) (f b) := by
  have hsa : IsSelfAdjoint (diagOp2.{u} a b) := isSelfAdjoint_diagOp2.{u} a b
  have hspec : spectrum ℝ (diagOp2.{u} a b) ⊆ {a, b} := spectrum_diagOp2.{u} a b
  by_cases hab : a = b
  · subst hab
    have hcongr : cfc f (diagOp2.{u} a a) = cfc (fun _ : ℝ ↦ f a) (diagOp2.{u} a a) := by
      refine cfc_congr fun z hz ↦ ?_
      have hza : z = a := by simpa using hspec hz
      subst hza
      rfl
    rw [hcongr, cfc_const (f a) (diagOp2.{u} a a) hsa, Algebra.algebraMap_eq_smul_one]
    ext x ⟨i⟩
    fin_cases i <;> simp [diagOp2_apply]
  · let m : ℝ := (f b - f a) / (b - a)
    let c₀ : ℝ := f a - m * a
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have ha_val : c₀ + m * a = f a := by dsimp only [c₀]; ring
    have hb_val : c₀ + m * b = f b := by dsimp only [c₀, m]; field_simp [hba]; ring
    have hcongr : cfc f (diagOp2.{u} a b) = cfc (fun x : ℝ ↦ c₀ + m * x) (diagOp2.{u} a b) := by
      refine cfc_congr fun z hz ↦ ?_
      rcases Set.mem_insert_iff.mp (hspec hz) with rfl | hzb
      · exact ha_val.symm
      · rw [Set.mem_singleton_iff.mp hzb]; exact hb_val.symm
    have hlin : cfc (fun x : ℝ ↦ c₀ + m * x) (diagOp2.{u} a b) =
        c₀ • (1 : H2.{u} →L[ℝ] H2.{u}) + m • diagOp2.{u} a b := by
      rw [cfc_add (diagOp2.{u} a b) (fun _ : ℝ ↦ c₀) (fun x : ℝ ↦ m * x),
        cfc_const c₀ (diagOp2.{u} a b) hsa, Algebra.algebraMap_eq_smul_one]
      simp only [← smul_eq_mul]
      rw [cfc_smul m (fun x : ℝ ↦ x) (diagOp2.{u} a b), cfc_id' ℝ (diagOp2.{u} a b)]
    rw [hcongr, hlin]
    ext x ⟨i⟩
    fin_cases i
    · simp only [add_apply, smul_apply, one_apply_eq_self, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagOp2_apply]
      calc c₀ * x ⟨0⟩ + m * (a * x ⟨0⟩) = (c₀ + m * a) * x ⟨0⟩ := by ring
        _ = f a * x ⟨0⟩ := by rw [ha_val]
    · simp only [add_apply, smul_apply, one_apply_eq_self, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagOp2_apply]
      calc c₀ * x ⟨1⟩ + m * (b * x ⟨1⟩) = (c₀ + m * b) * x ⟨1⟩ := by ring
        _ = f b * x ⟨1⟩ := by rw [hb_val]

private noncomputable def rotEquiv2.{u} {r q : ℝ} (hrq : r ^ 2 + q ^ 2 = 1) :
    H2.{u} ≃ₗᵢ[ℝ] H2.{u} where
  toFun x := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).symm fun i ↦
    if i.down = 0 then r * x ⟨0⟩ - q * x ⟨1⟩ else q * x ⟨0⟩ + r * x ⟨1⟩
  invFun x := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).symm fun i ↦
    if i.down = 0 then r * x ⟨0⟩ + q * x ⟨1⟩ else -q * x ⟨0⟩ + r * x ⟨1⟩
  map_add' x y := by
    ext ⟨i⟩; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext ⟨i⟩; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext ⟨i⟩
    fin_cases i
    · simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ↓reduceIte]
      calc r * (r * x ⟨0⟩ - q * x ⟨1⟩) + q * (q * x ⟨0⟩ + r * x ⟨1⟩)
          = (r ^ 2 + q ^ 2) * x ⟨0⟩ := by ring
        _ = x ⟨0⟩ := by rw [hrq, one_mul]
    · simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      calc -q * (r * x ⟨0⟩ - q * x ⟨1⟩) + r * (q * x ⟨0⟩ + r * x ⟨1⟩)
          = (r ^ 2 + q ^ 2) * x ⟨1⟩ := by ring
        _ = x ⟨1⟩ := by rw [hrq, one_mul]
  right_inv x := by
    ext ⟨i⟩
    fin_cases i
    · simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ↓reduceIte]
      calc r * (r * x ⟨0⟩ + q * x ⟨1⟩) - q * (-q * x ⟨0⟩ + r * x ⟨1⟩)
          = (r ^ 2 + q ^ 2) * x ⟨0⟩ := by ring
        _ = x ⟨0⟩ := by rw [hrq, one_mul]
    · simp only [PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      calc q * (r * x ⟨0⟩ + q * x ⟨1⟩) + r * (-q * x ⟨0⟩ + r * x ⟨1⟩)
          = (r ^ 2 + q ^ 2) * x ⟨1⟩ := by ring
        _ = x ⟨1⟩ := by rw [hrq, one_mul]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      sum_ulift_fin2.{u}, sum_ulift_fin2.{u}]
    simp only [PiLp.continuousLinearEquiv_symm_apply, Real.norm_eq_abs, sq_abs]
    calc (r * x ⟨0⟩ - q * x ⟨1⟩) ^ 2 + (q * x ⟨0⟩ + r * x ⟨1⟩) ^ 2
        = (r ^ 2 + q ^ 2) * (x ⟨0⟩ ^ 2 + x ⟨1⟩ ^ 2) := by ring
      _ = x ⟨0⟩ ^ 2 + x ⟨1⟩ ^ 2 := by rw [hrq, one_mul]

/-- An operator monotone function on `[0, ∞)` (`∀ M > 0, IsOperatorMonotoneOn M ψ`) with
`ψ 0 = 0` and `ψ > 0` on `(0, c]` is covered by qualification `s = 1` on `(0, c]`. -/
theorem IsOperatorMonotoneOn.coversIndexFun_one.{u} {c : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ M > 0, IsOperatorMonotoneOn.{u} M ψ) (hψ0 : ψ 0 = 0)
    (hψpos : ∀ t ∈ Set.Ioc 0 c, 0 < ψ t) :
    CoversIndexFun c 1 ψ := by
  rw [coversIndexFun_iff]
  refine ⟨hψpos, fun s hs t ht hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · exact le_rfl
  simp only [Real.rpow_one]
  have hs_pos : 0 < s := hs.1
  have ht_pos : 0 < t := ht.1
  rw [div_le_div_iff₀ (hψpos s hs) (hψpos t ht)]
  suffices hmul : ψ t * (s / t) ≤ ψ s by
    have h1 := mul_le_mul_of_nonneg_right hmul ht_pos.le
    rw [mul_assoc, div_mul_cancel₀ s ht_pos.ne'] at h1
    linarith [mul_comm s (ψ t)]
  let r : ℝ := Real.sqrt (s / t)
  let q : ℝ := Real.sqrt (1 - s / t)
  have hr2 : r ^ 2 = s / t := Real.sq_sqrt (div_nonneg hs_pos.le ht_pos.le)
  have hq2 : q ^ 2 = 1 - s / t := Real.sq_sqrt (sub_nonneg.mpr ((div_le_one ht_pos).mpr hst_lt.le))
  have hrq : r ^ 2 + q ^ 2 = 1 := by linarith
  let W := rotEquiv2.{u} hrq
  let U : H2.{u} →L[ℝ] H2.{u} := W.conjStarAlgEquiv (diagOp2.{u} t 0)
  have hU_sa : IsSelfAdjoint U := (isSelfAdjoint_diagOp2.{u} t 0).map W.conjStarAlgEquiv
  have hU_spec : spectrum ℝ U ⊆ {t, 0} := by
    change spectrum ℝ (W.conjStarAlgEquiv.toAlgEquiv (diagOp2.{u} t 0)) ⊆ {t, 0}
    rw [AlgEquiv.spectrum_eq]; exact spectrum_diagOp2.{u} t 0
  have hW_symm : ∀ (z : H2.{u}) (i : ULift.{u} (Fin 2)),
      W.symm z i = if i.down = 0 then r * z ⟨0⟩ + q * z ⟨1⟩ else r * z ⟨1⟩ - q * z ⟨0⟩ := by
    intro z i
    let y : H2.{u} := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ULift.{u} (Fin 2) ↦ ℝ)).symm
      fun j ↦ if j.down = 0 then r * z ⟨0⟩ + q * z ⟨1⟩ else r * z ⟨1⟩ - q * z ⟨0⟩
    have hy : W.symm z = y := by
      rw [LinearIsometryEquiv.symm_apply_eq]; ext ⟨j⟩; fin_cases j
      · simp only [W, rotEquiv2, LinearIsometryEquiv.coe_mk,
          PiLp.continuousLinearEquiv_symm_apply, y]
        calc z ⟨0⟩ = (r ^ 2 + q ^ 2) * z ⟨0⟩ := by rw [hrq, one_mul]
          _ = r * (r * z ⟨0⟩ + q * z ⟨1⟩) - q * (r * z ⟨1⟩ - q * z ⟨0⟩) := by ring
      · simp only [W, rotEquiv2, LinearIsometryEquiv.coe_mk,
          PiLp.continuousLinearEquiv_symm_apply, y]
        calc z ⟨1⟩ = (r ^ 2 + q ^ 2) * z ⟨1⟩ := by rw [hrq, one_mul]
          _ = q * (r * z ⟨0⟩ + q * z ⟨1⟩) + r * (r * z ⟨1⟩ - q * z ⟨0⟩) := by ring
    rw [hy]; rcases i with ⟨i⟩; fin_cases i <;> simp [y]
  have h2c_cont : ContinuousOn ψ (Set.Icc 0 (2 * c)) :=
    ((isOperatorMonotoneOn_iff.{u} (c := 2 * c) (ψ := ψ)).mp (hψ (2 * c) (by linarith [ht.2]))).1
  have hU_cfc : cfc ψ U = W.conjStarAlgEquiv (diagOp2.{u} (ψ t) (ψ 0)) := by
    have hcont : ContinuousOn ψ {t, 0} := h2c_cont.mono fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | h0
      · exact ⟨ht_pos.le, by linarith [ht.2]⟩
      · rw [Set.mem_singleton_iff.mp h0]; exact ⟨le_rfl, by linarith [ht.2]⟩
    have hmap := W.conjStarAlgEquiv.toStarAlgHom.map_cfc ψ (diagOp2.{u} t 0)
      (hcont.mono (spectrum_diagOp2.{u} t 0)) W.continuous_conjStarAlgEquiv
      (isSelfAdjoint_diagOp2.{u} t 0) hU_sa
    change cfc ψ (W.conjStarAlgEquiv.toStarAlgHom (diagOp2.{u} t 0)) = _
    rw [← hmap, cfc_diagOp2.{u} ψ t 0]; rfl
  let eps : ℕ → ℝ := fun k ↦ (s * (t - s)) / ((k + 2 : ℝ) * c - t + s)
  have hc_pos : 0 < c := hs_pos.trans_le hs.2
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_pos (mul_pos hs_pos (sub_pos.mpr hst_lt)) (by nlinarith [ht.2])
  have heps_le_2c : ∀ k : ℕ, s + eps k ≤ 2 * c := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : 0 < (k + 2 : ℝ) * c - t + s := by nlinarith [ht.2]
    have hnum : s * (t - s) ≤ c * ((k + 2 : ℝ) * c - t + s) := by
      have h1 : s * (t - s) ≤ c * c :=
        mul_le_mul hs.2 (by linarith [ht.2, hs_pos]) (by linarith [hst_lt]) hc_pos.le
      have h2 : c ≤ (k + 2 : ℝ) * c - t + s := by nlinarith [hc_pos, hk, ht.2, hs_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_pos.le)
    linarith [hs.2, (div_le_iff₀ hden).mpr hnum]
  have heps_le : ∀ k : ℕ, s + eps k ≤ (k + 2 : ℝ) * c := fun k ↦
    (heps_le_2c k).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    have hden_tend : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) * c - t + s) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hc_pos
        |>.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    simpa only [eps, zero_div] using tendsto_const_nhds.div_atTop hden_tend
  have hbound_k : ∀ k : ℕ, ψ t * (s / t) ≤ ψ (s + eps k) := fun k ↦ by
    let Mk : ℝ := (k + 2 : ℝ) * c
    have hMk : 0 < Mk := by positivity
    have hMk_mono := ((isOperatorMonotoneOn_iff.{u} (c := Mk) (ψ := ψ)).mp (hψ Mk hMk)).2
    let V : H2.{u} →L[ℝ] H2.{u} := diagOp2.{u} (s + eps k) Mk
    have hV_sa : IsSelfAdjoint V := isSelfAdjoint_diagOp2.{u} (s + eps k) Mk
    have hU_spec_k : spectrum ℝ U ⊆ Set.Icc 0 Mk := hU_spec.trans fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | h0
      · exact ⟨ht_pos.le, by nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) k]⟩
      · rw [Set.mem_singleton_iff.mp h0]; exact ⟨le_rfl, hMk.le⟩
    have hV_spec_k : spectrum ℝ V ⊆ Set.Icc 0 Mk := (spectrum_diagOp2.{u} _ _).trans fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hM
      · exact ⟨by linarith [heps_pos k], heps_le k⟩
      · rw [Set.mem_singleton_iff.mp hM]; exact ⟨hMk.le, le_rfl⟩
    have hUV : U ≤ V := by
      rw [← sub_nonneg, nonneg_iff_isPositive, isPositive_iff']
      refine ⟨hV_sa.sub hU_sa, fun x ↦ ?_⟩
      simp only [sub_apply, inner_sub_left, sub_nonneg]
      have hVx : ⟪V x, x⟫_ℝ = (s + eps k) * x ⟨0⟩ ^ 2 + Mk * x ⟨1⟩ ^ 2 := by
        simp only [V, PiLp.inner_apply, sum_ulift_fin2.{u}, diagOp2_apply, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff, RCLike.inner_apply, conj_trivial]; ring
      have hUx : ⟪U x, x⟫_ℝ = t * (r * x ⟨0⟩ + q * x ⟨1⟩) ^ 2 := by
        have hadj : ⟪U x, x⟫_ℝ = ⟪diagOp2.{u} t 0 (W.symm x), W.symm x⟫_ℝ := by
          change ⟪W (diagOp2.{u} t 0 (W.symm x)), x⟫_ℝ = _
          have hmap := W.inner_map_map (diagOp2.{u} t 0 (W.symm x)) (W.symm x)
          rwa [W.apply_symm_apply] at hmap
        rw [hadj]; simp only [PiLp.inner_apply, sum_ulift_fin2.{u}, diagOp2_apply, hW_symm,
          ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, RCLike.inner_apply, conj_trivial]; ring
      rw [hVx, hUx]
      have hden_ne : (Mk - t + s) ≠ 0 := by
        have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [ht.2]
      have hquad : (s + eps k) * x ⟨0⟩ ^ 2 + Mk * x ⟨1⟩ ^ 2 - t * (r * x ⟨0⟩ + q * x ⟨1⟩) ^ 2 =
          eps k * (x ⟨0⟩ - ((t * r * q) / eps k) * x ⟨1⟩) ^ 2 := by
        have htr2 : t * r ^ 2 = s := by rw [hr2, mul_div_cancel₀ s ht_pos.ne']
        have htq2 : t * q ^ 2 = t - s := by
          rw [hq2, mul_sub, mul_one, mul_div_cancel₀ s ht_pos.ne']
        have htrq2 : (t * r * q) ^ 2 = s * (t - s) := by
          calc (t * r * q) ^ 2 = (t * r ^ 2) * (t * q ^ 2) := by ring
            _ = s * (t - s) := by rw [htr2, htq2]
        have heps_ne : eps k ≠ 0 := (heps_pos k).ne'
        have heps_div : (t * r * q) ^ 2 / eps k = Mk - t + s := by
          rw [htrq2]; dsimp only [eps, Mk]
          field_simp [hden_ne, (mul_pos hs_pos (sub_pos.mpr hst_lt)).ne']
        calc (s + eps k) * x ⟨0⟩ ^ 2 + Mk * x ⟨1⟩ ^ 2 - t * (r * x ⟨0⟩ + q * x ⟨1⟩) ^ 2
            = ((s - t * r ^ 2) + eps k) * x ⟨0⟩ ^ 2 - 2 * (t * r * q) * x ⟨0⟩ * x ⟨1⟩ +
                (Mk - t * q ^ 2) * x ⟨1⟩ ^ 2 := by ring
          _ = eps k * x ⟨0⟩ ^ 2 - 2 * (t * r * q) * x ⟨0⟩ * x ⟨1⟩ +
                ((t * r * q) ^ 2 / eps k) * x ⟨1⟩ ^ 2 := by rw [htr2, htq2, heps_div]; ring
          _ = eps k * (x ⟨0⟩ - ((t * r * q) / eps k) * x ⟨1⟩) ^ 2 := by
              field_simp [heps_ne]; ring
      rw [← sub_nonneg, hquad]
      exact mul_nonneg (heps_pos k).le (sq_nonneg _)
    have hle := hMk_mono H2.{u} U V hU_sa hV_sa hU_spec_k hV_spec_k hUV
    rw [hU_cfc, cfc_diagOp2.{u} ψ (s + eps k) Mk] at hle
    have hpos := nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)
    let e0 : H2.{u} := EuclideanSpace.single (⟨0⟩ : ULift.{u} (Fin 2)) (1 : ℝ)
    have hre := hpos.re_inner_nonneg_left e0
    simp only [sub_apply, inner_sub_left] at hre
    have he0_0 : e0 ⟨0⟩ = 1 := by simp [e0]
    have he0_1 : e0 ⟨1⟩ = 0 := by simp [e0]
    have hLHS : ⟪W.conjStarAlgEquiv (diagOp2.{u} (ψ t) (ψ 0)) e0, e0⟫_ℝ = ψ t * (s / t) := by
      have hadj0 : ⟪W.conjStarAlgEquiv (diagOp2.{u} (ψ t) (ψ 0)) e0, e0⟫_ℝ =
          ⟪diagOp2.{u} (ψ t) (ψ 0) (W.symm e0), W.symm e0⟫_ℝ := by
        change ⟪W (diagOp2.{u} (ψ t) (ψ 0) (W.symm e0)), e0⟫_ℝ = _
        have hmap := W.inner_map_map (diagOp2.{u} (ψ t) (ψ 0) (W.symm e0)) (W.symm e0)
        rwa [W.apply_symm_apply] at hmap
      rw [hadj0]
      simp only [PiLp.inner_apply, sum_ulift_fin2.{u}, diagOp2_apply, hW_symm, he0_0, he0_1,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, RCLike.inner_apply, conj_trivial]
      calc (r * 1 + q * 0) * (ψ t * (r * 1 + q * 0)) +
            (r * 0 - q * 1) * (ψ 0 * (r * 0 - q * 1))
          = ψ t * r ^ 2 + ψ 0 * q ^ 2 := by ring
        _ = ψ t * (s / t) := by rw [hψ0, hr2]; ring
    have hRHS : ⟪diagOp2.{u} (ψ (s + eps k)) (ψ Mk) e0, e0⟫_ℝ = ψ (s + eps k) := by
      simp [PiLp.inner_apply, sum_ulift_fin2.{u}, diagOp2_apply, he0_0, he0_1]
    rw [hLHS, hRHS, RCLike.re_to_real, sub_nonneg] at hre
    exact hre
  have hlim : Tendsto (fun k : ℕ ↦ ψ (s + eps k)) atTop (𝓝 (ψ s)) := by
    have hcont := h2c_cont.continuousWithinAt ⟨hs_pos.le, by linarith [hs.2]⟩
    have hseq : Tendsto (fun k : ℕ ↦ s + eps k) atTop (𝓝[Set.Icc 0 (2 * c)] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add heps_tend)
        (Eventually.of_forall fun k ↦ ⟨by linarith [heps_pos k], heps_le_2c k⟩)
    exact hcont.tendsto.comp hseq
  exact ge_of_tendsto' hlim hbound_k

/-- Sub-homogeneity of an operator monotone function on `[0, ∞)` vanishing at `0`:
`ψ (α * t) ≤ α * ψ t` for `1 ≤ α`, `0 ≤ t`, and `α * t ≤ c`. -/
theorem IsOperatorMonotoneOn.smul_le_of_one_le.{u} {c : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ M > 0, IsOperatorMonotoneOn.{u} M ψ) (hψ0 : ψ 0 = 0)
    (hψpos : ∀ t ∈ Set.Ioc 0 c, 0 < ψ t)
    {α t : ℝ} (hα : 1 ≤ α) (ht : 0 ≤ t) (hat : α * t ≤ c) :
    ψ (α * t) ≤ α * ψ t :=
  (IsOperatorMonotoneOn.coversIndexFun_one.{u} hψ hψ0 hψpos).smul_le_of_one_le hψ0 hα ht hat

/-- `Real.sqrt` is operator monotone on `[0, c]` in every Hilbert-space universe `u`. -/
theorem isOperatorMonotoneOn_sqrt.{u} (c : ℝ) : IsOperatorMonotoneOn.{u} c Real.sqrt := by
  rw [isOperatorMonotoneOn_iff.{u}]
  refine ⟨Real.continuous_sqrt.continuousOn, fun H _ _ _ U V _ _ hU_spec hV_spec hUV ↦ ?_⟩
  have hU0 : 0 ≤ U := (cfc_id' ℝ U) ▸ cfc_nonneg fun t ht ↦ (hU_spec ht).1
  have hV0 : 0 ≤ V := (cfc_id' ℝ V) ▸ cfc_nonneg fun t ht ↦ (hV_spec ht).1
  have hU_eq : cfc Real.sqrt U = U ^ (1 / 2 : ℝ) := by
    rw [CFC.rpow_eq_cfc_real hU0]; exact cfc_congr fun t _ ↦ Real.sqrt_eq_rpow t
  have hV_eq : cfc Real.sqrt V = V ^ (1 / 2 : ℝ) := by
    rw [CFC.rpow_eq_cfc_real hV0]; exact cfc_congr fun t _ ↦ Real.sqrt_eq_rpow t
  rw [hU_eq, hV_eq]
  exact rpow_le_rpow_real hU0 hUV ⟨by norm_num, by norm_num⟩

end OperatorMonotoneConcave

/-! ### 4. General Regularization Filter Residual Bound (Lemma 3.1) -/

section Lemma31

/-- **Lemma 3.1 (`lem:prop3.1_sergei_book`)**: for a regularization scheme `g` with constants
`γ_0, γ_{-1/2}, γ_{-1}` and qualification `s` covering a non-decreasing index function `φ`
vanishing at `0`, `sup_{t ∈ [0, c]} |r_λ(t) φ(t)| ≤ max γ_0 γ_s * φ(λ)` for `λ ∈ (0, c]`. -/
theorem sup_regResidual_mul_le {c s γ₀ γ_half γ_neg1 γ_s : ℝ} {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hq : HasQualification c s γ_s g)
    (hφ_mono : MonotoneOn φ (Set.Icc 0 c)) (hφ0 : φ 0 = 0)
    (hcov : CoversIndexFun c s φ)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 c) :
    ∀ t ∈ Set.Icc 0 c, |regResidual g lam t * φ t| ≤ max γ₀ γ_s * φ lam := by
  rw [hasQualification_iff] at hq
  rw [coversIndexFun_iff] at hcov
  rcases hq with ⟨hs_pos, hγs_pos, hq_bound⟩
  rcases hcov with ⟨hφ_pos, hcov_mono⟩
  intro t ht
  have hlam_pos : 0 < lam := hlam.1
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hφlam_pos : 0 < φ lam := hφ_pos lam hlam
  have hmax_pos : 0 < max γ₀ γ_s := lt_of_lt_of_le hγ₀_pos (le_max_left _ _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hφ0, mul_nonneg hmax_pos.le hφlam_pos.le]
  · have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, ht.2⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, ht_pos.le.trans ht.2⟩
    rcases le_or_gt t lam with htl | hlt
    · have hres := hg.residual_bound hlam_pos ht_mem
      have hφt_nn : 0 ≤ φ t := hφ0 ▸ hφ_mono h0_mem ht ht_pos.le
      have hφt_le : φ t ≤ φ lam := hφ_mono ht ⟨hlam_pos.le, hlam.2⟩ htl
      rw [regResidual_apply, abs_mul, abs_of_nonneg hφt_nn]
      calc |1 - t * g lam t| * φ t ≤ γ₀ * φ lam :=
            mul_le_mul hres hφt_le hφt_nn hγ₀_pos.le
        _ ≤ max γ₀ γ_s * φ lam :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hφlam_pos.le
    · have hqual := hq_bound hlam_pos ht_mem
      have hφt_pos : 0 < φ t := hφ_pos t ht_mem
      have hts_pos : 0 < t ^ s := Real.rpow_pos_of_pos ht_pos s
      have hcov_le := hcov_mono hlam ht_mem hlt.le
      rw [div_le_div_iff₀ hφlam_pos hφt_pos] at hcov_le
      rw [regResidual_apply, abs_mul, abs_of_nonneg hφt_pos.le]
      have h1 : |1 - t * g lam t| ≤ γ_s * lam ^ s / t ^ s :=
        (le_div_iff₀' hts_pos).mpr hqual
      calc |1 - t * g lam t| * φ t ≤ (γ_s * lam ^ s / t ^ s) * φ t :=
            mul_le_mul_of_nonneg_right h1 hφt_pos.le
        _ = γ_s * (lam ^ s * φ t) / t ^ s := by ring
        _ ≤ γ_s * (t ^ s * φ lam) / t ^ s := by
            gcongr
        _ = γ_s * φ lam := by
            rw [mul_left_comm, mul_div_cancel_left₀ _ hts_pos.ne']
        _ ≤ max γ₀ γ_s * φ lam :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hφlam_pos.le

end Lemma31

/-! ### 5. Regularized Christoffel Function and Uniform Capacity Bound (Lemma 3.3) -/

section ChristoffelBounds

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Operator-square-root representation of the regularized Christoffel function:
`C_λ(x) = ‖(T_p + λ I)^{-1/2} K(·, x)‖_H^2`. -/
theorem christoffelFun_eq_norm_rpow_sq (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    christoffelFun H p hTp hlam x =
      ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) (RKHS.kerFun H x 1)‖ ^ 2 := by
  rw [christoffelFun_def]
  set T : H →L[ℝ] H := popCovOp H p
  set A : H →L[ℝ] H := T + lam • (1 : H →L[ℝ] H)
  set k : H := RKHS.kerFun H x 1
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hone_sp : IsStrictlyPositive (1 : H →L[ℝ] H) := ⟨zero_le_one, isUnit_one⟩
  have hlam_sp : IsStrictlyPositive (lam • (1 : H →L[ℝ] H)) := IsStrictlyPositive.smul hlam hone_sp
  have hA_sp : IsStrictlyPositive A := hlam_sp.nonneg_add_real hT0
  set B : H →L[ℝ] H := A ^ (-(1 / 2 : ℝ))
  have hB_sa : IsSelfAdjoint B := CFC.rpow_nonneg.isSelfAdjoint
  have hBB : B * B = A ^ (-1 : ℝ) := by
    rw [← CFC.rpow_add hA_sp.isUnit]
    norm_num
  have hAinvA : A ^ (-1 : ℝ) * A = 1 := by
    simpa only [CFC.rpow_one A hA_sp.nonneg] using CFC.rpow_neg_mul_rpow 1 hA_sp
  set w : H := (posAddSmulEquiv T hTp hlam).symm k
  have hAw : A w = k := by
    have h1 := (posAddSmulEquiv T hTp hlam).apply_symm_apply k
    rw [posAddSmulEquiv_apply] at h1
    exact h1
  have hBBk : B (B k) = w := by
    calc B (B k) = (B * B) k := rfl
      _ = (A ^ (-1 : ℝ)) (A w) := by rw [hBB, hAw]
      _ = (A ^ (-1 : ℝ) * A) w := rfl
      _ = (1 : H →L[ℝ] H) w := by rw [hAinvA]
      _ = w := rfl
  have hsymm : ⟪B k, B k⟫_ℝ = ⟪k, B (B k)⟫_ℝ := hB_sa.isSymmetric k (B k)
  rw [← real_inner_self_eq_norm_sq, hsymm, hBBk]

/-- The regularized Christoffel function `C_λ(x)` is nonnegative. -/
theorem christoffelFun_nonneg (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    0 ≤ christoffelFun H p hTp hlam x := by
  rw [christoffelFun_eq_norm_rpow_sq]
  exact sq_nonneg _

/-- Pointwise upper bound `C_λ(x) ≤ ‖K(·, x)‖_H^2 / λ`. -/
theorem christoffelFun_le_div_lam (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    christoffelFun H p hTp hlam x ≤ ‖RKHS.kerFun H x 1‖ ^ 2 / lam := by
  set k : H := RKHS.kerFun H x 1
  set Rinv := (posAddSmulEquiv (popCovOp H p) hTp hlam).symm.toContinuousLinearMap
  have hnorm : ‖Rinv‖ ≤ lam⁻¹ := opNorm_posAddSmulEquiv_symm_le (popCovOp H p) hTp hlam
  rw [christoffelFun_def]
  calc ⟪k, Rinv k⟫_ℝ ≤ |⟪k, Rinv k⟫_ℝ| := le_abs_self _
    _ ≤ ‖k‖ * ‖Rinv k‖ := abs_real_inner_le_norm k (Rinv k)
    _ ≤ ‖k‖ * (‖Rinv‖ * ‖k‖) :=
        mul_le_mul_of_nonneg_left (Rinv.le_opNorm k) (norm_nonneg k)
    _ ≤ ‖k‖ * (lam⁻¹ * ‖k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg k)) (norm_nonneg k)
    _ = ‖k‖ ^ 2 / lam := by ring

/-- Lavrentiev (Tikhonov) spectral filter `g_λ(t) = (λ + t)⁻¹`. -/
@[expose] def lavrentievFilter (lam t : ℝ) : ℝ :=
  (lam + t)⁻¹

/-- Definitional unfolding for `lavrentievFilter`. -/
theorem lavrentievFilter_def (lam t : ℝ) :
    lavrentievFilter lam t = (lam + t)⁻¹ := rfl

/-- Evaluation lemma for `lavrentievFilter`. -/
@[simp, grind =]
theorem lavrentievFilter_apply (lam t : ℝ) :
    lavrentievFilter lam t = (lam + t)⁻¹ := rfl

/-- Iterated Lavrentiev spectral filter `g_{λ, k}(t) = (1 - (λ / (λ + t))^k) / t` for `t ≠ 0`
and `k / λ` at `t = 0`. -/
@[expose] def iteratedLavrentievFilter (k : ℕ) (lam t : ℝ) : ℝ :=
  if t = 0 then (k : ℝ) / lam else (1 - (lam / (lam + t)) ^ k) / t

/-- Definitional unfolding for `iteratedLavrentievFilter`. -/
theorem iteratedLavrentievFilter_def (k : ℕ) (lam t : ℝ) :
    iteratedLavrentievFilter k lam t =
      if t = 0 then (k : ℝ) / lam else (1 - (lam / (lam + t)) ^ k) / t := rfl

/-- Geometric-sum representation of `iteratedLavrentievFilter` valid for all `t` with `λ + t ≠ 0`
(including `t = 0`). -/
theorem iteratedLavrentievFilter_eq_geomSum (k : ℕ) {lam t : ℝ} (hlam : 0 < lam)
    (hlt : lam + t ≠ 0) :
    iteratedLavrentievFilter k lam t =
      (lam + t)⁻¹ * ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i := by
  by_cases ht : t = 0
  · subst ht
    simp [iteratedLavrentievFilter_def, hlam.ne', div_eq_mul_inv, mul_comm]
  · simp only [iteratedLavrentievFilter_def, ht, ↓reduceIte]
    set q : ℝ := lam / (lam + t)
    have hgeom : (1 - q) * ∑ i ∈ Finset.range k, q ^ i = 1 - q ^ k := by
      have h := geom_sum_mul q k
      linarith
    have h1q : 1 - q = t * (lam + t)⁻¹ := by
      dsimp only [q]
      field_simp [hlt]
      ring
    rw [← hgeom, h1q, mul_assoc, mul_div_cancel_left₀ _ ht]

/-- Continuity of `iteratedLavrentievFilter k lam` on `[0, c]` for `λ > 0`. -/
theorem continuousOn_iteratedLavrentievFilter (k : ℕ) {c lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (iteratedLavrentievFilter k lam) (Set.Icc 0 c) := by
  have hsum_cont : ContinuousOn
      (fun t : ℝ ↦ ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i) (Set.Icc 0 c) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact continuousOn_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      refine ih.add ?_
      exact (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun t ht ↦ by simp only [Pi.add_apply, id_eq]; linarith [ht.1]).pow m
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (lam + t)⁻¹ * ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i) (Set.Icc 0 c) :=
    ((continuousOn_const.add continuousOn_id).inv₀
      fun t ht ↦ by simp only [Pi.add_apply, id_eq]; linarith [ht.1]).mul hsum_cont
  exact hcont.congr fun t ht ↦ iteratedLavrentievFilter_eq_geomSum k hlam (by linarith [ht.1])

/-- **Iterated Lavrentiev filter constants (`Section 3.1`)**: for `1 ≤ k` and `0 < c`,
`iteratedLavrentievFilter k` is a general regularization filter on `[0, c]` with constants
`γ_0 = 1`, `γ_{-1/2} = √k`, and `γ_{-1} = k`. -/
theorem isRegularizationFilter_iteratedLavrentievFilter {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    IsRegularizationFilter c 1 (Real.sqrt (k : ℝ)) (k : ℝ) (iteratedLavrentievFilter k) where
  constants_pos := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
    exact ⟨zero_lt_one, Real.sqrt_pos.mpr hk_pos, hk_pos⟩
  residual_bound {lam t} hlam ht := by
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hlt_pos : 0 < lam + t := add_pos hlam ht.1
    simp only [iteratedLavrentievFilter_def, ht_ne, ↓reduceIte, mul_div_cancel₀ _ ht_ne,
      sub_sub_cancel]
    have hq_nn : 0 ≤ lam / (lam + t) := div_nonneg hlam.le hlt_pos.le
    have hq_le : lam / (lam + t) ≤ 1 := (div_le_one hlt_pos).mpr (by linarith [ht.1])
    rw [abs_of_nonneg (pow_nonneg hq_nn k)]
    exact pow_le_one₀ hq_nn hq_le
  sqrt_filter_bound {lam t} hlam ht := by
    have ht_pos : 0 < t := ht.1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hlt_pos : 0 < lam + t := add_pos hlam ht_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
    have hq_nn : 0 ≤ lam / (lam + t) := div_nonneg hlam.le hlt_pos.le
    have hq_le : lam / (lam + t) ≤ 1 := (div_le_one hlt_pos).mpr (by linarith)
    have h1 : |iteratedLavrentievFilter k lam t| ≤ 1 / t := by
      simp only [iteratedLavrentievFilter_def, ht_ne, ↓reduceIte]
      have hnum_nn : 0 ≤ 1 - (lam / (lam + t)) ^ k := sub_nonneg.mpr (pow_le_one₀ hq_nn hq_le)
      rw [abs_of_nonneg (div_nonneg hnum_nn ht_pos.le)]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn k]) ht_pos.le
    have h2 : |iteratedLavrentievFilter k lam t| ≤ (k : ℝ) / lam := by
      rw [iteratedLavrentievFilter_eq_geomSum k hlam hlt_pos.ne']
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg hq_nn i
      have hsum_le : ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i ≤ (k : ℝ) := by
        calc ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i
            ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hq_nn hq_le
          _ = (k : ℝ) := by simp
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlt_pos.le) hsum_nn)]
      calc (lam + t)⁻¹ * ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i
          ≤ lam⁻¹ * (k : ℝ) :=
            mul_le_mul (inv_anti₀ hlam (by linarith)) hsum_le hsum_nn (inv_nonneg.mpr hlam.le)
        _ = (k : ℝ) / lam := by rw [inv_mul_eq_div]
    rw [← sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg t) (abs_nonneg _)) (by positivity),
      mul_pow, Real.sq_sqrt ht_pos.le, div_pow, Real.sq_sqrt hk_pos.le, Real.sq_sqrt hlam.le, sq]
    calc t * (|iteratedLavrentievFilter k lam t| * |iteratedLavrentievFilter k lam t|)
        ≤ t * ((1 / t) * ((k : ℝ) / lam)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) ht_pos.le
      _ = (k : ℝ) / lam := by field_simp [ht_ne, hlam.ne']
  filter_bound {lam t} hlam ht := by
    have hlt_pos : 0 < lam + t := add_pos hlam ht.1
    have hq_nn : 0 ≤ lam / (lam + t) := div_nonneg hlam.le hlt_pos.le
    have hq_le : lam / (lam + t) ≤ 1 := (div_le_one hlt_pos).mpr (by linarith [ht.1])
    rw [iteratedLavrentievFilter_eq_geomSum k hlam hlt_pos.ne']
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg hq_nn i
    have hsum_le : ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i ≤ (k : ℝ) := by
      calc ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i
          ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hq_nn hq_le
        _ = (k : ℝ) := by simp
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlt_pos.le) hsum_nn)]
    calc (lam + t)⁻¹ * ∑ i ∈ Finset.range k, (lam / (lam + t)) ^ i
        ≤ lam⁻¹ * (k : ℝ) :=
          mul_le_mul (inv_anti₀ hlam (by linarith [ht.1])) hsum_le hsum_nn (inv_nonneg.mpr hlam.le)
      _ = (k : ℝ) / lam := by rw [inv_mul_eq_div]

/-- **Iterated Lavrentiev qualification (`Section 3.1`)**: for `1 ≤ k`, `iteratedLavrentievFilter k`
has qualification `s = k` with constant `γ_k = 1`. -/
theorem hasQualification_iteratedLavrentievFilter {k : ℕ} (hk : 1 ≤ k) {c : ℝ} :
    HasQualification c (k : ℝ) 1 (iteratedLavrentievFilter k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  rw [hasQualification_iff]
  refine ⟨hk_pos, zero_lt_one, fun {lam t} hlam ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have hlt_pos : 0 < lam + t := add_pos hlam ht_pos
  simp only [iteratedLavrentievFilter_def, ht_ne, ↓reduceIte, mul_div_cancel₀ _ ht_ne,
    sub_sub_cancel, Real.rpow_natCast]
  have hq_nn : 0 ≤ lam / (lam + t) := div_nonneg hlam.le hlt_pos.le
  rw [abs_of_nonneg (pow_nonneg hq_nn k), one_mul]
  calc t ^ k * (lam / (lam + t)) ^ k = (t / (lam + t)) ^ k * lam ^ k := by ring
    _ ≤ 1 ^ k * lam ^ k := by
        gcongr
        exact (div_le_one hlt_pos).mpr (by linarith)
    _ = lam ^ k := by rw [one_pow, one_mul]

/-- Lavrentiev filter equals `iteratedLavrentievFilter 1` whenever `λ + t ≠ 0`. -/
theorem lavrentievFilter_eq_iteratedLavrentievFilter_one {lam t : ℝ} (hlt : lam + t ≠ 0) :
    lavrentievFilter lam t = iteratedLavrentievFilter 1 lam t := by
  by_cases ht : t = 0
  · subst ht
    simp [iteratedLavrentievFilter_def]
  · simp only [lavrentievFilter_def, iteratedLavrentievFilter_def, ht, ↓reduceIte, pow_one]
    field_simp [ht, hlt]
    ring

/-- Regularization filter constants `(γ_0 = 1, γ_{-1/2} = 1, γ_{-1} = 1)` for
`lavrentievFilter`. -/
theorem isRegularizationFilter_lavrentievFilter {c : ℝ} :
    IsRegularizationFilter c 1 1 1 lavrentievFilter := by
  have h1 := isRegularizationFilter_iteratedLavrentievFilter (k := 1) le_rfl (c := c)
  refine ⟨by simp [h1.constants_pos], ?_, ?_, ?_⟩
  · intro lam t hlam ht
    rw [lavrentievFilter_eq_iteratedLavrentievFilter_one (by linarith [hlam, ht.1])]
    exact h1.residual_bound hlam ht
  · intro lam t hlam ht
    rw [lavrentievFilter_eq_iteratedLavrentievFilter_one (by linarith [hlam, ht.1])]
    simpa only [Nat.cast_one, Real.sqrt_one] using h1.sqrt_filter_bound hlam ht
  · intro lam t hlam ht
    rw [lavrentievFilter_eq_iteratedLavrentievFilter_one (by linarith [hlam, ht.1])]
    simpa only [Nat.cast_one] using h1.filter_bound hlam ht

/-- Qualification `(s = 1, γ_1 = 1)` for `lavrentievFilter`. -/
theorem hasQualification_lavrentievFilter {c : ℝ} :
    HasQualification c 1 1 lavrentievFilter := by
  have h1 := hasQualification_iteratedLavrentievFilter (k := 1) le_rfl (c := c)
  rw [hasQualification_iff] at h1 ⊢
  rcases h1 with ⟨_, hγ, hbound⟩
  refine ⟨zero_lt_one, hγ, fun {lam t} hlam ht ↦ ?_⟩
  rw [lavrentievFilter_eq_iteratedLavrentievFilter_one (by linarith [hlam, ht.1])]
  simpa only [Nat.cast_one, Real.rpow_one, one_mul] using hbound hlam ht

/-- **Lemma 3.3 (`lem:N_infty_bound`)**: under the kernel source condition `K(·, x) = ξ(T_p) v_x`
with `‖v_x‖ ≤ c_ker`, `N_∞(λ) ≤ c_ker^2 * (ξ(λ)^2 / λ)` for `λ ∈ (0, ‖T_p‖]`. -/
theorem supChristoffelFun_le_of_kernelSourceCondition [Nonempty X] (p : Measure X)
    (hTp : (popCovOp H p).IsPositive) {c_ker : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 ‖popCovOp H p‖) :
    supChristoffelFun H p hTp hlam.1 ≤ c_ker ^ 2 * (ξ lam ^ 2 / lam) := by
  rw [supChristoffelFun_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  set T : H →L[ℝ] H := popCovOp H p
  set c : ℝ := ‖T‖
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hT_sa : IsSelfAdjoint T := hTp.isSelfAdjoint
  obtain ⟨v, hv_norm, hk_eq⟩ := hsrc.section_source x
  rw [christoffelFun_eq_norm_rpow_sq H p hTp hlam.1 x, hk_eq]
  have hA_eq : T + lam • (1 : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) T := by
    have h1 : lam • (1 : H →L[ℝ] H) = cfc (fun _ : ℝ ↦ lam) T := by
      rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const lam T hT_sa]
    rw [cfc_add T (fun t : ℝ ↦ t) (fun _ : ℝ ↦ lam), cfc_id' ℝ T, ← h1]
  have hA0 : 0 ≤ T + lam • (1 : H →L[ℝ] H) :=
    add_nonneg hT0 (smul_nonneg hlam.1.le zero_le_one)
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c := spectrum_subset_Icc_norm_of_nonneg hT0
  have hcont1 : ContinuousOn (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 c) :=
    (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]
      exact Or.inl (by linarith [ht.1, hlam.1])
  have hrpow_eq : (T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)) =
      cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) T := by
    have hcomp_cont : ContinuousOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)))
        ((fun t : ℝ ↦ t + lam) '' spectrum ℝ T) := by
      refine continuousOn_id.rpow_const fun u hu ↦ Or.inl ?_
      rcases hu with ⟨t, ht, rfl⟩
      dsimp only [id_eq]
      linarith [(hspec ht).1, hlam.1]
    rw [CFC.rpow_eq_cfc_real hA0, hA_eq,
      ← cfc_comp (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (fun t : ℝ ↦ t + lam) T
        hT_sa hcomp_cont (continuousOn_id.add continuousOn_const)]
    rfl
  have hcont2 : ContinuousOn ξ (Set.Icc 0 c) :=
    ((isOperatorConcaveOn_iff (c := c) (ξ := ξ)).mp hsrc.xi_opConcave).1
  have hcomp_op : ((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) (cfc ξ T v) =
      cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T v := by
    rw [hrpow_eq, ← mul_apply_eq_comp,
      ← cfc_mul (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ))) ξ T (hcont1.mono hspec)
        (hcont2.mono hspec)]
  have hφ_mono : MonotoneOn (fun t ↦ ξ t ^ 2) (Set.Icc 0 c) := fun a ha b hb hab ↦
    (sq_le_sq₀ (hsrc.xi_nonneg a ha) (hsrc.xi_nonneg b hb)).mpr (hξ_mono ha hb hab)
  have hφ0 : ξ 0 ^ 2 = 0 := by rw [hsrc.xi_zero, sq, zero_mul]
  have hres_bound := sup_regResidual_mul_le (isRegularizationFilter_lavrentievFilter (c := c))
    (hasQualification_lavrentievFilter (c := c)) hφ_mono hφ0 hsrc.xi_sq_covered hlam
  have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.1.le, hlam.2⟩
  have hB_nn : 0 ≤ ξ lam / Real.sqrt lam := div_nonneg hξlam_nn (Real.sqrt_nonneg lam)
  have hop_le : ‖cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T‖ ≤
      ξ lam / Real.sqrt lam := by
    refine opNorm_cfc_le_of_nonneg hT0 le_rfl hB_nn (hcont1.mul hcont2) fun t ht ↦ ?_
    have hlt_pos : 0 < lam + t := by linarith [hlam.1, ht.1]
    rw [← sq_le_sq₀ (abs_nonneg _) hB_nn, sq_abs, mul_pow, div_pow, Real.sq_sqrt hlam.1.le]
    have hpow : ((t + lam) ^ (-(1 / 2 : ℝ))) ^ 2 = (lam + t)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hlt_pos])]
      norm_num [Real.rpow_neg_one, add_comm]
    rw [hpow]
    have hres_t := hres_bound t ht
    have hres_eq : regResidual lavrentievFilter lam t = lam * (lam + t)⁻¹ := by
      simp only [regResidual_apply, lavrentievFilter_apply]
      field_simp [hlt_pos.ne']
      ring
    rw [hres_eq, abs_mul, abs_of_nonneg (mul_nonneg hlam.1.le (inv_nonneg.mpr hlt_pos.le)),
      abs_of_nonneg (sq_nonneg _), max_self, one_mul] at hres_t
    rw [le_div_iff₀ hlam.1]
    linarith
  have hv_le : ‖cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T v‖ ≤
      c_ker * (ξ lam / Real.sqrt lam) := by
    calc ‖cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T v‖
        ≤ ‖cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ (ξ lam / Real.sqrt lam) * c_ker :=
          mul_le_mul hop_le hv_norm (norm_nonneg v) hB_nn
      _ = c_ker * (ξ lam / Real.sqrt lam) := mul_comm _ _
  rw [hcomp_op]
  calc ‖cfc (fun t : ℝ ↦ (t + lam) ^ (-(1 / 2 : ℝ)) * ξ t) T v‖ ^ 2
      ≤ (c_ker * (ξ lam / Real.sqrt lam)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hv_le 2
    _ = c_ker ^ 2 * (ξ lam ^ 2 / lam) := by
        rw [mul_pow, div_pow, Real.sq_sqrt hlam.1.le]

end ChristoffelBounds

/-- KuLSIF / Lavrentiev estimator equals `genRegEstimator` with
`lavrentievFilter` (`sec_3_gen_reg.tex:25`). -/
theorem lavrentievEstimator_eq_genRegEstimator {X : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {n m : ℕ} (x : Fin n → X) (y : Fin m → X) {lam : ℝ} (hlam : 0 < lam) :
    lavrentievEstimator H x y hlam = genRegEstimator H x y lavrentievFilter lam := by
  rw [lavrentievEstimator_def, genRegEstimator_def]
  apply (RKHS.empiricalResolvent H x hlam).injective
  rw [(RKHS.empiricalResolvent H x hlam).apply_symm_apply, RKHS.empiricalResolvent_apply]
  set Tx : H →L[ℝ] H := empCovOp H x
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H x
  have hTx_sa : IsSelfAdjoint Tx := isSelfAdjoint_empCovOp H x
  have hspec : spectrum ℝ Tx ⊆ Set.Icc 0 ‖Tx‖ := spectrum_subset_Icc_norm_of_nonneg hTx0
  have hadd : Tx + lam • (1 : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) Tx := by
    have h1 : lam • (1 : H →L[ℝ] H) = cfc (fun _ : ℝ ↦ lam) Tx := by
      rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const lam Tx hTx_sa]
    rw [cfc_add Tx (fun t : ℝ ↦ t) (fun _ : ℝ ↦ lam), cfc_id' ℝ Tx, ← h1]
  have hcont1 : ContinuousOn (fun t : ℝ ↦ t + lam) (spectrum ℝ Tx) :=
    continuousOn_id.add continuousOn_const
  have hcont2 : ContinuousOn (lavrentievFilter lam) (spectrum ℝ Tx) :=
    ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ht.1]).mono hspec
  have hmul_id : (Tx + lam • (1 : H →L[ℝ] H)) * cfc (lavrentievFilter lam) Tx = 1 := by
    rw [hadd, ← cfc_mul (fun t : ℝ ↦ t + lam) (lavrentievFilter lam) Tx hcont1 hcont2]
    have hcongr : cfc (fun t : ℝ ↦ (t + lam) * lavrentievFilter lam t) Tx =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) Tx :=
      cfc_congr fun t ht ↦ by
        have hlt : lam + t ≠ 0 := by linarith [(hspec ht).1]
        rw [lavrentievFilter_apply, add_comm t lam, mul_inv_cancel₀ hlt]
    rw [hcongr, cfc_const 1 Tx hTx_sa, map_one]
  have hv := congrArg (fun f : H →L[ℝ] H ↦ f (empRHS H y)) hmul_id
  simp only [mul_apply_eq_comp, add_apply, smul_apply, one_apply_eq_self] at hv
  rw [← empCovOp_def H x]
  exact hv.symm

/-! ### 6. Spectral Filter Resolvent-Power Inequalities (`eq:A1.2`, `eq:A1.3`, `Proposition 5.2`) -/

section FilterBounds

/-- **Equation `(A1.2)` (`sec_5_pointwise.tex:34`)**: for a regularization filter `g` with
qualification `s = 1/2` (constant `γ_{1/2}`),
`|r_λ(t) (λ + t)^{1/2}| ≤ (max 1 γ_0 + γ_{1/2}) λ^{1/2}` for all `λ > 0` and `t ∈ [0, c]`. -/
theorem abs_regResidual_mul_add_rpow_half_le {c γ₀ γ_half γ_neg1 γ_half' : ℝ}
    {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hq : HasQualification c (1 / 2 : ℝ) γ_half' g)
    {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Set.Icc 0 c) :
    |regResidual g lam t * (lam + t) ^ (1 / 2 : ℝ)| ≤
      (max 1 γ₀ + γ_half') * lam ^ (1 / 2 : ℝ) := by
  rw [hasQualification_iff] at hq
  rcases hq with ⟨_, hγh'_pos, hq_bound⟩
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [regResidual_apply, zero_mul, sub_zero, add_zero, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg lam)]
    have hmax1 : (1 : ℝ) ≤ max 1 γ₀ := le_max_left 1 γ₀
    nlinarith [Real.sqrt_nonneg lam]
  · have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, ht.2⟩
    have hres := hg.residual_bound hlam ht_mem
    have hqual := hq_bound hlam ht_mem
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hqual
    rw [regResidual_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (lam + t))]
    have hsqrt_le : Real.sqrt (lam + t) ≤ Real.sqrt lam + Real.sqrt t := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
        Real.sq_sqrt (add_nonneg hlam.le ht_pos.le), add_sq, Real.sq_sqrt hlam.le,
        Real.sq_sqrt ht_pos.le]
      nlinarith [Real.sqrt_nonneg lam, Real.sqrt_nonneg t]
    calc |1 - t * g lam t| * Real.sqrt (lam + t)
        ≤ |1 - t * g lam t| * (Real.sqrt lam + Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg _)
      _ = |1 - t * g lam t| * Real.sqrt lam + Real.sqrt t * |1 - t * g lam t| := by ring
      _ ≤ γ₀ * Real.sqrt lam + γ_half' * Real.sqrt lam :=
          add_le_add (mul_le_mul_of_nonneg_right hres (Real.sqrt_nonneg lam)) hqual
      _ ≤ (max 1 γ₀ + γ_half') * Real.sqrt lam := by
          have hmax : γ₀ ≤ max 1 γ₀ := le_max_right 1 γ₀
          nlinarith [Real.sqrt_nonneg lam]

/-- **Equation `(A1.3)` (`sec_5_pointwise.tex:38`)**: for a regularization filter `g` with
qualification `s = 3/2` (constant `γ_{3/2}`),
`|r_λ(t) (λ + t)^{3/2}| ≤ 2 (max 1 γ_0 + γ_{3/2}) λ^{3/2}` for all `λ > 0` and `t ∈ [0, c]`. -/
theorem abs_regResidual_mul_add_rpow_three_halves_le {c γ₀ γ_half γ_neg1 γ_three_half : ℝ}
    {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hq : HasQualification c (3 / 2 : ℝ) γ_three_half g)
    {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Set.Icc 0 c) :
    |regResidual g lam t * (lam + t) ^ (3 / 2 : ℝ)| ≤
      2 * (max 1 γ₀ + γ_three_half) * lam ^ (3 / 2 : ℝ) := by
  rw [hasQualification_iff] at hq
  rcases hq with ⟨_, hγ32_pos, hq_bound⟩
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hlt_nn : 0 ≤ lam + t := add_nonneg hlam.le ht.1
  have hlam32_nn : 0 ≤ lam ^ (3 / 2 : ℝ) := Real.rpow_nonneg hlam.le _
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [regResidual_apply, zero_mul, sub_zero, add_zero, one_mul,
      abs_of_nonneg hlam32_nn]
    have hmax1 : (1 : ℝ) ≤ max 1 γ₀ := le_max_left 1 γ₀
    nlinarith
  · have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, ht.2⟩
    have hres := hg.residual_bound hlam ht_mem
    have hqual := hq_bound hlam ht_mem
    have ht32_nn : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht_pos.le _
    have hadd_rpow : (lam + t) ^ (3 / 2 : ℝ) ≤ 2 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) := by
      rw [← sq_le_sq₀ (Real.rpow_nonneg hlt_nn _) (by positivity)]
      have hsq_lhs : ((lam + t) ^ (3 / 2 : ℝ)) ^ 2 = (lam + t) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlt_nn]
        norm_num
      have hsq_lam : (lam ^ (3 / 2 : ℝ)) ^ 2 = lam ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
        norm_num
      have hsq_t : (t ^ (3 / 2 : ℝ)) ^ 2 = t ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        norm_num
      rw [hsq_lhs]
      have hcube : (lam + t) ^ 3 ≤ 4 * (lam ^ 3 + t ^ 3) := by
        nlinarith [sq_nonneg (lam - t), mul_nonneg (sq_nonneg (lam - t)) hlt_nn]
      calc (lam + t) ^ 3 ≤ 4 * (lam ^ 3 + t ^ 3) := hcube
        _ = 4 * ((lam ^ (3 / 2 : ℝ)) ^ 2 + (t ^ (3 / 2 : ℝ)) ^ 2) := by rw [hsq_lam, hsq_t]
        _ ≤ 4 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ)) ^ 2 := by
            nlinarith [mul_nonneg hlam32_nn ht32_nn]
        _ = (2 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ))) ^ 2 := by ring
    rw [regResidual_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlt_nn _)]
    calc |1 - t * g lam t| * (lam + t) ^ (3 / 2 : ℝ)
        ≤ |1 - t * g lam t| * (2 * (lam ^ (3 / 2 : ℝ) + t ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hadd_rpow (abs_nonneg _)
      _ = 2 * (|1 - t * g lam t| * lam ^ (3 / 2 : ℝ) +
            t ^ (3 / 2 : ℝ) * |1 - t * g lam t|) := by ring
      _ ≤ 2 * (γ₀ * lam ^ (3 / 2 : ℝ) + γ_three_half * lam ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hres hlam32_nn) hqual) (by norm_num)
      _ ≤ 2 * (max 1 γ₀ + γ_three_half) * lam ^ (3 / 2 : ℝ) := by
          have hmax : γ₀ ≤ max 1 γ₀ := le_max_right 1 γ₀
          nlinarith [hlam32_nn]

/-- **Proposition 5.2 filter-resolvent bound (`sec_5_pointwise.tex:131-132`)**: for any
regularization filter `g` with constants `γ_0, γ_{-1/2}, γ_{-1}`, `λ > 0`, and `t ∈ (0, c]`,
`|g_λ(t) (λ + t)| ≤ γ_{-1} + γ_0 + 1`. -/
theorem abs_regFilter_mul_add_le {c γ₀ γ_half γ_neg1 : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    {lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Set.Ioc 0 c) :
    |g lam t * (lam + t)| ≤ γ_neg1 + γ₀ + 1 := by
  have hres := hg.residual_bound hlam ht
  have hfilt := hg.filter_bound hlam ht
  have hid : g lam t * (lam + t) = lam * g lam t + 1 - (1 - t * g lam t) := by ring
  rw [hid]
  calc |lam * g lam t + 1 - (1 - t * g lam t)|
      ≤ |lam * g lam t + 1| + |1 - t * g lam t| := abs_sub _ _
    _ ≤ |lam * g lam t| + |1| + |1 - t * g lam t| := by linarith [abs_add_le (lam * g lam t) 1]
    _ = lam * |g lam t| + 1 + |1 - t * g lam t| := by
        rw [abs_mul, abs_of_pos hlam, abs_one]
    _ ≤ lam * (γ_neg1 / lam) + 1 + γ₀ := by
        gcongr
    _ = γ_neg1 + γ₀ + 1 := by
        rw [mul_div_cancel₀ _ hlam.ne']
        ring

/-- Boundary residual and filter-norm bounds at `t = 0` for a continuous regularization filter
on `[0, c]` (`0 < c`). -/
theorem filter_zero_bounds_of_continuousOn {c γ₀ γ_half γ_neg1 lam : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c)) (hlam : 0 < lam) (hc : 0 < c) :
    1 ≤ γ₀ ∧ |g lam 0| ≤ γ_neg1 / lam := by
  let t : ℕ → ℝ := fun k ↦ min c (((k : ℝ) + 1)⁻¹)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ lt_min hc (inv_pos.mpr (by positivity))
  have ht_mem : ∀ k : ℕ, t k ∈ Set.Ioc 0 c := fun k ↦ ⟨ht_pos k, min_le_left _ _⟩
  have ht_inv_tend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have ht_within : Tendsto t atTop (𝓝[Set.Icc 0 c] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [t, min_eq_right hc.le] using (tendsto_const_nhds (x := c)).min ht_inv_tend)
      (Eventually.of_forall fun k ↦ ⟨(ht_pos k).le, min_le_left _ _⟩)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hc.le⟩
  refine ⟨?_, ?_⟩
  · have hlim := (((continuousOn_const (c := (1 : ℝ))).sub
      (continuousOn_id.mul hg_cont)).abs.continuousWithinAt h0_mem).tendsto.comp ht_within
    simp only [Function.comp_def, Pi.sub_apply, Pi.mul_apply, id_eq, zero_mul, sub_zero,
      abs_one] at hlim
    exact le_of_tendsto' hlim fun k ↦ hg.residual_bound hlam (ht_mem k)
  · exact le_of_tendsto' ((hg_cont.abs.continuousWithinAt h0_mem).tendsto.comp ht_within)
      fun k ↦ hg.filter_bound hlam (ht_mem k)

/-- Extension of `abs_regFilter_mul_add_le` to the closed interval `t ∈ [0, c]` when `g λ` is
continuous on `[0, c]` (`0 < λ ≤ c`). -/
theorem abs_regFilter_mul_add_le_on_Icc {c γ₀ γ_half γ_neg1 : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    {lam : ℝ} (hlam : 0 < lam) (hlc : lam ≤ c)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c)) {t : ℝ} (ht : t ∈ Set.Icc 0 c) :
    |g lam t * (lam + t)| ≤ γ_neg1 + γ₀ + 1 := by
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hg0 := (filter_zero_bounds_of_continuousOn hg hg_cont hlam (hlam.trans_le hlc)).2
    rw [add_zero, abs_mul, abs_of_pos hlam]
    calc |g lam 0| * lam ≤ (γ_neg1 / lam) * lam := mul_le_mul_of_nonneg_right hg0 hlam.le
      _ = γ_neg1 := div_mul_cancel₀ _ hlam.ne'
      _ ≤ γ_neg1 + γ₀ + 1 := by linarith
  · exact abs_regFilter_mul_add_le hg hlam ⟨ht_pos, ht.2⟩

/-- Covering monotonicity transfers downward in power: `CoversIndexFun c s (ϑ · t^{r₂})`
implies `CoversIndexFun c s (ϑ · t^{r₁})` whenever `r₁ ≤ r₂`. -/
theorem coversIndexFun_of_mul_rpow_le {c s r₁ r₂ : ℝ} {ϑ : ℝ → ℝ}
    (hcov : CoversIndexFun c s (fun t ↦ ϑ t * t ^ r₂)) (hr : r₁ ≤ r₂) :
    CoversIndexFun c s (fun t ↦ ϑ t * t ^ r₁) := by
  rw [coversIndexFun_iff] at hcov ⊢
  rcases hcov with ⟨hpos2, hmono2⟩
  have hϑ_pos : ∀ t ∈ Set.Ioc 0 c, 0 < ϑ t := fun t ht ↦
    pos_of_mul_pos_left (hpos2 t ht) (Real.rpow_nonneg ht.1.le r₂)
  refine ⟨fun t ht ↦ mul_pos (hϑ_pos t ht) (Real.rpow_pos_of_pos ht.1 r₁),
    fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
  have hid : ∀ t ∈ Set.Ioc 0 c,
      (t ^ s / (ϑ t * t ^ r₂)) * t ^ (r₂ - r₁) = t ^ s / (ϑ t * t ^ r₁) := fun t ht ↦ by
    have ht_pos := ht.1
    have hpow : t ^ r₂ = t ^ r₁ * t ^ (r₂ - r₁) := by
      rw [← Real.rpow_add ht_pos, add_sub_cancel]
    rw [hpow]
    have h1 : t ^ r₁ ≠ 0 := (Real.rpow_pos_of_pos ht_pos r₁).ne'
    have h2 : t ^ (r₂ - r₁) ≠ 0 := (Real.rpow_pos_of_pos ht_pos (r₂ - r₁)).ne'
    have h3 : ϑ t ≠ 0 := (hϑ_pos t ht).ne'
    field_simp [h1, h2, h3]
  dsimp only
  rw [← hid t₁ ht₁, ← hid t₂ ht₂]
  have h01 : 0 ≤ t₁ ^ s / (ϑ t₁ * t₁ ^ r₂) :=
    div_nonneg (Real.rpow_nonneg ht₁.1.le s) (hpos2 t₁ ht₁).le
  exact mul_le_mul (hmono2 ht₁ ht₂ hle) (Real.rpow_le_rpow ht₁.1.le hle (sub_nonneg.mpr hr))
    (Real.rpow_nonneg ht₁.1.le _) (h01.trans (hmono2 ht₁ ht₂ hle))

/-- Qualification `s` covering `ϑ(t) t^{3/2}` automatically covers `ϑ(t)`. -/
theorem coversIndexFun_of_three_halves {c s : ℝ} {ϑ : ℝ → ℝ}
    (hcov : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ))) :
    CoversIndexFun c s ϑ := by
  simpa only [Real.rpow_zero, mul_one] using
    coversIndexFun_of_mul_rpow_le hcov (by norm_num : (0 : ℝ) ≤ 3 / 2)

/-- Qualification `s` covering `ϑ(t) t^{3/2}` automatically covers `ϑ(t) t`. -/
theorem coversIndexFun_mul_id_of_three_halves {c s : ℝ} {ϑ : ℝ → ℝ}
    (hcov : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ))) :
    CoversIndexFun c s (fun t ↦ ϑ t * t) := by
  simpa only [Real.rpow_one] using
    coversIndexFun_of_mul_rpow_le hcov (by norm_num : (1 : ℝ) ≤ 3 / 2)

/-- If `ϑ` is non-decreasing on `[0, c]` (`0 < c`) and `s` covers `ϑ(t) t^{3/2}`, then
necessarily `3 / 2 ≤ s`. -/
theorem three_halves_le_of_coversIndexFun {c s : ℝ} {ϑ : ℝ → ℝ}
    (hc : 0 < c) (hϑ_mono : MonotoneOn ϑ (Set.Icc 0 c))
    (hcov : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ))) :
    3 / 2 ≤ s := by
  rw [coversIndexFun_iff] at hcov
  rcases hcov with ⟨hpos, hmono⟩
  have ht₁ : c / 2 ∈ Set.Ioc 0 c := ⟨half_pos hc, half_le_self hc.le⟩
  have ht₂ : c ∈ Set.Ioc 0 c := ⟨hc, le_rfl⟩
  have hϑ₁ : 0 < ϑ (c / 2) := pos_of_mul_pos_left (hpos _ ht₁) (Real.rpow_nonneg ht₁.1.le _)
  have hϑ₂ : 0 < ϑ c := pos_of_mul_pos_left (hpos _ ht₂) (Real.rpow_nonneg hc.le _)
  have hϑ_le : ϑ (c / 2) ≤ ϑ c :=
    hϑ_mono ⟨ht₁.1.le, ht₁.2⟩ ⟨hc.le, le_rfl⟩ (half_le_self hc.le)
  have hstep := hmono ht₁ ht₂ (half_le_self hc.le)
  dsimp only at hstep
  have hrew : ∀ t : ℝ, 0 < t → 0 < ϑ t →
      t ^ s / (ϑ t * t ^ (3 / 2 : ℝ)) = t ^ (s - 3 / 2 : ℝ) / ϑ t := fun t ht hϑ ↦ by
    rw [Real.rpow_sub ht]
    field_simp [hϑ.ne', (Real.rpow_pos_of_pos ht _).ne']
  rw [hrew (c / 2) ht₁.1 hϑ₁, hrew c hc hϑ₂] at hstep
  have hdiv : (c / 2) ^ (s - 3 / 2 : ℝ) / ϑ (c / 2) ≤ c ^ (s - 3 / 2 : ℝ) / ϑ (c / 2) :=
    hstep.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hc.le _) hϑ₁ hϑ_le)
  have hpow_le : (c / 2) ^ (s - 3 / 2 : ℝ) ≤ c ^ (s - 3 / 2 : ℝ) :=
    (div_le_div_iff_of_pos_right hϑ₁).mp hdiv
  by_contra hlt; push Not at hlt
  have hc_le := (Real.rpow_le_rpow_iff_of_neg ht₁.1 hc (sub_neg.mpr hlt)).mp hpow_le
  linarith

/-- Monotonicity of filter qualification: a regularization filter with qualification `s` also
has qualification `r` with constant `max γ_0 γ_s` for any `0 < r ≤ s`. -/
theorem hasQualification_of_le {c γ₀ γ_half γ_neg1 s γ_s r : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hq : HasQualification c s γ_s g) (hr₀ : 0 < r) (hrs : r ≤ s) :
    HasQualification c r (max γ₀ γ_s) g := by
  rw [hasQualification_iff] at hq ⊢
  rcases hq with ⟨hs₀, hγs₀, hq_bound⟩
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  refine ⟨hr₀, lt_of_lt_of_le hγ₀_pos (le_max_left _ _), fun {lam t} hlam ht ↦ ?_⟩
  rcases le_or_gt t lam with htl | hlt
  · calc t ^ r * |1 - t * g lam t|
        ≤ lam ^ r * γ₀ :=
          mul_le_mul (Real.rpow_le_rpow ht.1.le htl hr₀.le) (hg.residual_bound hlam ht)
            (abs_nonneg _) (Real.rpow_nonneg hlam.le r)
      _ ≤ max γ₀ γ_s * lam ^ r := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hlam.le r)
  · have hqual := hq_bound hlam ht
    have hpow : t ^ (r - s) ≤ lam ^ (r - s) :=
      Real.rpow_le_rpow_of_nonpos hlam hlt.le (sub_nonpos.mpr hrs)
    calc t ^ r * |1 - t * g lam t|
        = t ^ (r - s) * (t ^ s * |1 - t * g lam t|) := by
          rw [← mul_assoc, ← Real.rpow_add ht.1, sub_add_cancel]
      _ ≤ lam ^ (r - s) * (γ_s * lam ^ s) :=
          mul_le_mul hpow hqual (mul_nonneg (Real.rpow_nonneg ht.1.le s) (abs_nonneg _))
            (Real.rpow_nonneg hlam.le _)
      _ = γ_s * (lam ^ (r - s) * lam ^ s) := by ring
      _ = γ_s * lam ^ r := by rw [← Real.rpow_add hlam, sub_add_cancel]
      _ ≤ max γ₀ γ_s * lam ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam.le r)

/-- Any regularization filter whose qualification `s` covers `ϑ(t) t^{3/2}` for a class
`F(0, c)` function (`0 < c`) automatically has qualification `1 / 2` with constant
`max γ_0 γ_s`. -/
theorem hasQualification_half_of_classF.{u} {c L_ϑ γ₀ γ_half γ_neg1 s γ_s : ℝ}
    {φ ϑ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hF : ClassFIndexFun.{u} c L_ϑ φ ϑ ψ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hq : HasQualification c s γ_s g)
    (hcov : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ))) :
    HasQualification c (1 / 2 : ℝ) (max γ₀ γ_s) g :=
  hasQualification_of_le hg hq (by norm_num)
    ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 2).trans
      (three_halves_le_of_coversIndexFun hc hF.theta_mono hcov))

end FilterBounds
end Papers.arxiv_2308_07887
end
