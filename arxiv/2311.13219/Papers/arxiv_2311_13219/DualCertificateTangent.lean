module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.DualCertificatePerp

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Inexact Dual Certificate: Fixed-Direction Tangent Frobenius Concentration

Frobenius-norm concentration on the tangent space `T_{u₀}` for a fixed unit direction
`u₀ : Fin n → ℝ`:

1. Diagonal entry `(u₀ᵀ Y u₀)` concentration (`|u₀ᵀ Y u₀| ≤ Δ / 3`) via sub-exponential Bernstein
   inequality (`lemma9_bernstein_subexponential_centered`).
2. Coefficient energy `‖μ‖₂² ≤ 20 m` and product-measure decoupling `F₁`/`F₂` with
   `stdGaussianMatrix_unit_lin_law` and $\chi^2(n)$ Chernoff concentration to bound
   `‖(I - u₀ u₀ᵀ) Y u₀‖₂² ≤ Δ² / 6`.
3. Fixed-direction tangent Frobenius concentration `dualCert_tangent_frob_fixed_unit` showing
   `frobeniusNorm (projTangent u₀ (dualCertMatrix a S ε u₀)) ≤ 2 * Δ / 3` with probability at
   least `1 - 5 * exp (-tanFrobRateConst * m * Δ²)` when `m ≥ tanFrobSampleConst * n / Δ²`.

## Main declarations

* `Papers.arxiv_2311_13219.tanFrobSampleConst`,
  `Papers.arxiv_2311_13219.tanFrobRateConst`,
  `Papers.arxiv_2311_13219.stdGaussianMatrix_unit_lin_law`,
  `Papers.arxiv_2311_13219.dualCert_tangent_frob_fixed_unit`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 4.2 of `arXiv:2311.13219v1`.

## Formalization Notes

In `arXiv:2311.13219v1` Section 4.2 (lines 853–862 and 890–942), the authors bound
`‖Y_T‖_F² ≤ Δ / 3 + 2 (Δ / 6) = 2 Δ / 3` under `m ≥ C Δ⁻¹ n` with failure probability
`5 e^{-c m Δ}` and then drop the square root without replacing `Δ` by `Δ²`. Here we establish the
corrected quadratic-in-`Δ` tangent concentration (`m ≥ tanFrobSampleConst * n / Δ²` and tail
`5 exp (-tanFrobRateConst * m * Δ²)`); see `DualCertificateCounterexample.lean` for the formal
refutation of the literal linear-in-`Δ` bound.
-/

public section
noncomputable section

open Complex Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### Tangent Frobenius Concentration (`‖Y_T‖_F ≤ 2 Δ / 3`) for Fixed Unit `u₀` -/

/-- Sample-complexity constant `4 * 10 ^ 6` for fixed-direction tangent Frobenius concentration. -/
def tanFrobSampleConst : ℝ := 4 * 10 ^ 6

theorem tanFrobSampleConst_def : tanFrobSampleConst = 4 * 10 ^ 6 := by rfl

@[simp] theorem tanFrobSampleConst_pos : 0 < tanFrobSampleConst := by
  rw [tanFrobSampleConst_def]; norm_num

/-- Exponential tail-rate constant `1 / 10 ^ 6` for fixed-direction tangent Frobenius
concentration. -/
def tanFrobRateConst : ℝ := 1 / 10 ^ 6

theorem tanFrobRateConst_def : tanFrobRateConst = 1 / 10 ^ 6 := by rfl

@[simp] theorem tanFrobRateConst_pos : 0 < tanFrobRateConst := by
  rw [tanFrobRateConst_def]; norm_num

private lemma p_measureReal_compl_ge_tan {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} (hBm : MeasurableSet B) {p : ℝ} (hB : μ.real B ≤ p)
    (hsub : Bᶜ ⊆ G) : 1 - p ≤ μ.real G :=
  (by rw [measureReal_compl hBm, probReal_univ]; linarith : 1 - p ≤ μ.real Bᶜ).trans
    (measureReal_mono hsub)

private lemma p_eOrlicz_one_mp_tan {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} (hf : MeasurePreserving f μ₁ μ₂)
    {g : Ω₂ → ℝ} (hg : Measurable g) :
    eOrliczPsiNorm 1 (g ∘ f) μ₁ = eOrliczPsiNorm 1 g μ₂ := by
  simp only [eOrliczPsiNorm_def, Function.comp_apply]
  congr 1; ext c; congr 1; ext _
  have hmc : Measurable fun ω₂ : Ω₂ ↦ ENNReal.ofReal (psiOrlicz 1 (|g ω₂| / (c : ℝ))) := by
    simp only [psiOrlicz_def, Real.rpow_one]
    exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
      ((continuous_abs.measurable.comp hg).div_const _)).sub measurable_const)
  rw [← hf.map_eq, lintegral_map hmc hf.measurable]

/-- Measurability of `p ↦ dualCertMatrix p.1 S p.2 u₀`. -/
theorem measurable_dualCertMatrix {m n : ℕ} (S : Finset (Fin m)) (u₀ : Fin n → ℝ) :
    Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dualCertMatrix p.1 S p.2 u₀) :=
  Measurable.of_eval_matrix _ fun j l ↦ by
    simp only [dualCertMatrix_def, measureAdjoint_def, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, rankOneLift_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hp1j : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have hp1l : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.1 i l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst)
    have hp2 : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    have hX : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ dotProduct (p.1 i) u₀) :=
      (measurable_dotProduct_const u₀).comp ((measurable_pi_apply i).comp measurable_fst)
    by_cases hi : i ∈ S
    · simp only [dualCertWeights_apply, hi, ↓reduceIte]
      exact (measurable_const.mul hp2).mul (hp1j.mul hp1l)
    · simp only [dualCertWeights_apply, hi, ↓reduceIte]
      exact (measurable_const.mul (measurable_const.sub ((hX.pow_const 2).mul
        ((measurable_const.indicator measurableSet_Icc).comp hX)))).mul (hp1j.mul hp1l)

private lemma tan_diag_tail {m n : ℕ} (hm : 1 ≤ m) {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) 1)
    (S : Finset (Fin m)) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1) :
    (phaseLiftJointMeasure m n).real
      {p | Δ / 3 < |dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀)|} ≤
      2 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
  let μ := phaseLiftJointMeasure m n
  let rowFn (i : Fin m) : (Fin n → ℝ) × ℝ → ℝ := fun q ↦
    if i ∈ S then -((9 - beta0) * q.2 * (dotProduct q.1 u₀) ^ 2)
    else beta0 * (dotProduct q.1 u₀) ^ 2 - (dotProduct q.1 u₀) ^ 4 *
      (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct q.1 u₀)
  let ξ : Fin m → (Fin m → Fin n → ℝ) × (Fin m → ℝ) → ℝ :=
    fun i p ↦ rowFn i (p.1 i, p.2 i)
  have hdiag_eq : ∀ p : (Fin m → Fin n → ℝ) × (Fin m → ℝ),
      dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀) =
        (1 / (m : ℝ)) * ∑ i : Fin m, ξ i p := fun p ↦ by
    rw [dualCertMatrix_def, measureAdjoint_def, sum_mulVec, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, rankOneLift_def, vecOuter_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_comm u₀ (p.1 i), ← sq, dualCertWeights_apply]
    by_cases hi : i ∈ S <;> simp [ξ, rowFn, hi] <;> ring
  have hrow_meas : ∀ i : Fin m, Measurable (rowFn i) := fun i ↦ by
    have hX : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ dotProduct q.1 u₀) :=
      (measurable_dotProduct_const u₀).comp measurable_fst
    by_cases hi : i ∈ S
    · simp only [rowFn, hi, ↓reduceIte]
      exact ((measurable_const.mul measurable_snd).mul (hX.pow_const 2)).neg
    · simp only [rowFn, hi, ↓reduceIte]
      exact (measurable_const.mul (hX.pow_const 2)).sub ((hX.pow_const 4).mul
        ((measurable_const.indicator measurableSet_Icc).comp hX))
  have hξ_meas : ∀ i : Fin m, Measurable (ξ i) := fun i ↦
    (hrow_meas i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hξ_indep : iIndepFun ξ μ :=
    (iIndepFun_rowPair_phaseLiftJointMeasure m n).comp rowFn hrow_meas
  let projPair (i : Fin m) : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → ℝ × ℝ :=
    fun p ↦ (dotProduct (p.1 i) u₀, p.2 i)
  have hmp_pair : ∀ i : Fin m, MeasurePreserving (projPair i) μ
      ((gaussianReal 0 1).prod rademacherMeasure) := fun i ↦
    (MeasurePreserving.prod ⟨measurable_dotProduct_const u₀,
      map_dotProduct_stdGaussianVecMeasure_of_unit hu₀⟩
      (MeasurePreserving.id rademacherMeasure)).comp
      ⟨((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd), map_rowPair_phaseLiftJointMeasure m n i⟩
  have hξ_props : ∀ i : Fin m, ∫ p, ξ i p ∂μ = 0 ∧
      MemOrliczPsi 1 (ξ i) μ ∧ psiOrliczNorm 1 (ξ i) μ ≤ 30 := fun i ↦ by
    let gS : ℝ × ℝ → ℝ := fun q ↦ -((9 - beta0) * q.2 * q.1 ^ 2)
    let gS_pos : ℝ × ℝ → ℝ := fun q ↦ (9 - beta0) * q.2 * q.1 ^ 2
    let gSc : ℝ → ℝ := fun x ↦ beta0 * x ^ 2 - x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x
    by_cases hi : i ∈ S
    · have hξ_eq : ξ i = gS ∘ projPair i := by ext p; simp [ξ, rowFn, hi, gS, projPair]
      have hgS_meas : Measurable gS := by fun_prop
      have hgm := centered_and_psiOrliczNorm_rademacher_mul_sq
      have he_eq : eOrliczPsiNorm 1 (ξ i) μ =
          eOrliczPsiNorm 1 gS_pos ((gaussianReal 0 1).prod rademacherMeasure) := by
        rw [hξ_eq, p_eOrlicz_one_mp_tan (hmp_pair i) hgS_meas]
        have hneg : gS = -gS_pos := by ext q; simp [gS, gS_pos]
        rw [hneg, eOrliczPsiNorm_neg]
      have hmean : ∫ p, ξ i p ∂μ = 0 := by
        have hm_eq := integral_map (μ := μ) (hmp_pair i).measurable.aemeasurable
          (by fun_prop : Continuous gS).aestronglyMeasurable
        rw [hξ_eq]; change ∫ p, gS (projPair i p) ∂μ = 0
        rw [← hm_eq, (hmp_pair i).map_eq]
        simp only [gS, integral_neg, hgm.1, neg_zero]
      exact ⟨hmean, by rw [memOrliczPsi_iff, he_eq]; exact hgm.2.1,
        by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; linarith [hgm.2.2.2]⟩
    · have hX_mp : MeasurePreserving (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          dotProduct (p.1 i) u₀) μ (gaussianReal 0 1) :=
        measurePreserving_fst.comp (hmp_pair i)
      have hξ_eq : ξ i = gSc ∘ (fun p ↦ dotProduct (p.1 i) u₀) := by ext p; simp [ξ, rowFn, hi, gSc]
      have hgSc_meas : Measurable gSc :=
        (measurable_const.mul (continuous_pow 2).measurable).sub
          ((continuous_pow 4).measurable.mul (measurable_const.indicator measurableSet_Icc))
      have hgm := centered_and_psiOrliczNorm_beta0_sq_sub_pow_four
      have he_eq : eOrliczPsiNorm 1 (ξ i) μ = eOrliczPsiNorm 1 gSc (gaussianReal 0 1) := by
        rw [hξ_eq]; exact p_eOrlicz_one_mp_tan hX_mp hgSc_meas
      have hmean : ∫ p, ξ i p ∂μ = 0 := by
        have hm_eq := integral_map (μ := μ) hX_mp.measurable.aemeasurable
          hgSc_meas.aestronglyMeasurable
        rw [hξ_eq]; change ∫ p, gSc (dotProduct (p.1 i) u₀) ∂μ = 0
        rw [← hm_eq, hX_mp.map_eq]
        exact hgm.1
      exact ⟨hmean, by rw [memOrliczPsi_iff, he_eq]; exact hgm.2.1,
        by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; exact hgm.2.2⟩
  have hbern := lemma9_bernstein_subexponential_centered hm
    (fun i ↦ (hξ_meas i).aestronglyMeasurable) hξ_indep (fun i ↦ (hξ_props i).1)
    (by norm_num : (0 : ℝ) < 30) (fun i ↦ (hξ_props i).2.1) (fun i ↦ (hξ_props i).2.2)
    (by linarith [hΔ.1] : 0 ≤ Δ / 3)
  have hsub : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      Δ / 3 < |dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀)|} ⊆
      {p | Δ / 3 ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, ξ i p|} := fun p hp ↦ by
    rw [mem_ofPred_eq, hdiag_eq p] at hp; exact le_of_lt hp
  have hr_ge : tanFrobRateConst * (m : ℝ) * Δ ^ 2 ≤
      bernsteinSubexpConst * (m : ℝ) * min ((Δ / 3) ^ 2 / 30 ^ 2) (Δ / 3 / 30) := by
    rw [tanFrobRateConst_def, bernsteinSubexpConst_def]
    have hmin_eq : min ((Δ / 3) ^ 2 / 30 ^ 2) (Δ / 3 / 30) = Δ ^ 2 / 90 ^ 2 := by
      rw [min_eq_left]
      · ring
      · have hΔ_sq : Δ ^ 2 ≤ Δ := by nlinarith [hΔ.1, hΔ.2]
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith [hΔ.1, hΔ_sq]
    rw [hmin_eq]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (sq_nonneg Δ)]
  exact ((measureReal_mono hsub).trans hbern).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)

private lemma strongDual_pi_eq_dotProduct_dc {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ))
    (u : Fin n → ℝ) : f u = dotProduct u (fun j ↦ f (Pi.single j 1)) := by
  conv_lhs => rw [show u = ∑ j : Fin n, u j • Pi.single j (1 : ℝ) by ext k; simp [Pi.single_apply]]
  simp [map_sum, map_smul, dotProduct, smul_eq_mul]

private lemma integral_cexp_dotProduct_stdGaussianVecMeasure_dc {n : ℕ} (x : Fin n → ℝ) :
    ∫ v : Fin n → ℝ, cexp (↑(dotProduct v x) * I) ∂(stdGaussianVecMeasure n) =
      cexp (-((dotProduct x x : ℝ) : ℂ) / 2) := by
  have hm : Measurable (fun v : Fin n → ℝ ↦ dotProduct v x) := measurable_dotProduct_const x
  have him : ∫ y : ℝ, cexp (↑(1 : ℝ) * ↑y * I) ∂((stdGaussianVecMeasure n).map
      (fun v ↦ dotProduct v x)) =
      ∫ v : Fin n → ℝ, cexp (↑(1 : ℝ) * ↑(dotProduct v x) * I) ∂(stdGaussianVecMeasure n) :=
    integral_map hm.aemeasurable (by fun_prop)
  simp only [ofReal_one, one_mul] at him
  rw [← him, map_dotProduct_stdGaussianVecMeasure x]
  have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal (dotProduct x x)) 1
  rw [charFun_apply_real] at hcf
  simpa only [ofReal_one, one_mul, ofReal_zero, mul_zero, zero_mul, zero_sub,
    Real.coe_toNNReal _ (dotProduct_self_nonneg x), one_pow, mul_one, neg_div] using hcf

/-- For any unit vector `e : Fin m → ℝ`, the linear combination `fun a j ↦ ∑ i, e i * a i j` of
the i.i.d. standard Gaussian rows of `stdGaussianMatrixMeasure m n` has law
`stdGaussianVecMeasure n`. -/
theorem stdGaussianMatrix_unit_lin_law {m n : ℕ} {e : Fin m → ℝ} (he : dotProduct e e = 1) :
    (stdGaussianMatrixMeasure m n).map
      (fun a : Fin m → Fin n → ℝ ↦ fun j : Fin n ↦ ∑ i : Fin m, e i * a i j) =
      stdGaussianVecMeasure n := by
  let g : (Fin m → Fin n → ℝ) → (Fin n → ℝ) := fun a j ↦ ∑ i : Fin m, e i * a i j
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun j ↦
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have _ : IsProbabilityMeasure ((stdGaussianMatrixMeasure m n).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFunDual; ext L
  let v : Fin n → ℝ := fun j ↦ L (Pi.single j 1)
  have hLg : ∀ a : Fin m → Fin n → ℝ,
      L (g a) = ∑ i : Fin m, dotProduct (a i) (e i • v) := fun a ↦ by
    rw [strongDual_pi_eq_dotProduct_dc L (g a)]
    simp only [g, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [charFunDual_apply, integral_map hg_meas.aemeasurable (by fun_prop), charFunDual_apply]
  have hL_rhs : (fun u : Fin n → ℝ ↦ cexp (↑(L u) * I)) =
      fun u ↦ cexp (↑(dotProduct u v) * I) := by
    ext u; rw [strongDual_pi_eq_dotProduct_dc L u]
  rw [hL_rhs, integral_cexp_dotProduct_stdGaussianVecMeasure_dc v]
  have hfac : (fun a : Fin m → Fin n → ℝ ↦ cexp (↑(L (g a)) * I)) =
      fun a ↦ ∏ i : Fin m, cexp (↑(dotProduct (a i) (e i • v)) * I) := by
    ext a; rw [hLg a, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hfac, stdGaussianMatrixMeasure_def, integral_fintype_prod_eq_prod
    (f := fun (i : Fin m) (u : Fin n → ℝ) ↦ cexp (↑(dotProduct u (e i • v)) * I))]
  have hpi : ∀ i : Fin m,
      ∫ u : Fin n → ℝ, cexp (↑(dotProduct u (e i • v)) * I) ∂(stdGaussianVecMeasure n) =
        cexp (-(((e i ^ 2 * dotProduct v v : ℝ) : ℂ) / 2)) := fun i ↦ by
    rw [integral_cexp_dotProduct_stdGaussianVecMeasure_dc (e i • v)]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1; push_cast; ring
  simp_rw [hpi]
  rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← ofReal_sum,
    ← Finset.sum_mul, show ∑ i : Fin m, e i ^ 2 = dotProduct e e by
      rw [dotProduct_self_eq_sum_sq], he, one_mul, neg_div]

private lemma p_vecNorm_one_sub_rankOneLift_le {n : ℕ} {u₀ : Fin n → ℝ}
    (hu₀ : dotProduct u₀ u₀ = 1) (z : Fin n → ℝ) :
    (vecNorm ((1 - rankOneLift u₀).mulVec z)) ^ 2 ≤ dotProduct z z := by
  rw [vecNorm_sq, sub_mulVec, one_mulVec, rankOneLift_def, vecOuter_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hu₀, dotProduct_comm z u₀]
  nlinarith [sq_nonneg (dotProduct u₀ z)]

private lemma p_tan_coeff_sq_tail {m n : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) 1) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1) :
    let μCoeff : Fin m → (Fin m → ℝ × ℝ) → ℝ := fun i q ↦
      if i ∈ S then -((9 - beta0) * (q i).2 * (q i).1)
      else beta0 * (q i).1 - (q i).1 ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 (q i).1
    let F₁ : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ × ℝ :=
      fun p i ↦ (dotProduct (p.1 i) u₀, p.2 i)
    (phaseLiftJointMeasure m n).real {p | 20 * (m : ℝ) < ∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2} ≤
      2 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
  intro μCoeff F₁
  let μ := phaseLiftJointMeasure m n
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let E_val : Fin m → ℝ := fun i ↦ if i ∈ S then (9 - beta0) ^ 2 else eta0 - beta0 ^ 2
  let rowZ (i : Fin m) : (Fin n → ℝ) × ℝ → ℝ := fun q ↦
    if i ∈ S then (-((9 - beta0) * q.2 * dotProduct q.1 u₀)) ^ 2 - (9 - beta0) ^ 2
    else (beta0 * dotProduct q.1 u₀ - (dotProduct q.1 u₀) ^ 3 *
      (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct q.1 u₀)) ^ 2 - (eta0 - beta0 ^ 2)
  let ζ : Fin m → (Fin m → Fin n → ℝ) × (Fin m → ℝ) → ℝ :=
    fun i p ↦ rowZ i (p.1 i, p.2 i)
  have hζ_val : ∀ i p, ζ i p = (μCoeff i (F₁ p)) ^ 2 - E_val i := fun i p ↦ by
    by_cases hi : i ∈ S <;> simp [ζ, rowZ, μCoeff, F₁, E_val, hi]
  have hrowZ_meas : ∀ i : Fin m, Measurable (rowZ i) := fun i ↦ by
    have hX : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ dotProduct q.1 u₀) :=
      (measurable_dotProduct_const u₀).comp measurable_fst
    by_cases hi : i ∈ S
    · simp only [rowZ, hi, ↓reduceIte]
      exact ((((measurable_const.mul measurable_snd).mul hX).neg).pow_const 2).sub
        measurable_const
    · simp only [rowZ, hi, ↓reduceIte]
      exact (((measurable_const.mul hX).sub ((hX.pow_const 3).mul
        ((measurable_const.indicator measurableSet_Icc).comp hX))).pow_const 2).sub
          measurable_const
  have hζ_meas : ∀ i : Fin m, Measurable (ζ i) := fun i ↦
    (hrowZ_meas i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hζ_indep : iIndepFun ζ μ :=
    (iIndepFun_rowPair_phaseLiftJointMeasure m n).comp rowZ hrowZ_meas
  let projPair (i : Fin m) : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → ℝ × ℝ :=
    fun p ↦ (dotProduct (p.1 i) u₀, p.2 i)
  have hmp_pair : ∀ i : Fin m, MeasurePreserving (projPair i) μ
      ((gaussianReal 0 1).prod rademacherMeasure) := fun i ↦
    (MeasurePreserving.prod ⟨measurable_dotProduct_const u₀,
      map_dotProduct_stdGaussianVecMeasure_of_unit hu₀⟩
      (MeasurePreserving.id rademacherMeasure)).comp
      ⟨((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd), map_rowPair_phaseLiftJointMeasure m n i⟩
  have hζ_props : ∀ i : Fin m, ∫ p, ζ i p ∂μ = 0 ∧
      MemOrliczPsi 1 (ζ i) μ ∧ psiOrliczNorm 1 (ζ i) μ ≤ 250 := fun i ↦ by
    let hS_fn : ℝ × ℝ → ℝ := fun q ↦ ((9 - beta0) * q.2 * q.1) ^ 2 - (9 - beta0) ^ 2
    let hSc_fn : ℝ → ℝ := fun x ↦
      (beta0 * x - x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2 - (eta0 - beta0 ^ 2)
    by_cases hi : i ∈ S
    · have hζ_eq : ζ i = hS_fn ∘ projPair i := by
        ext p; simp only [ζ, rowZ, hi, ↓reduceIte, Function.comp_apply, projPair, hS_fn, neg_sq]
      have hhS_meas : Measurable hS_fn := by fun_prop
      have hgm := centered_and_psiOrliczNorm_sq_rademacher_mul
      have he_eq : eOrliczPsiNorm 1 (ζ i) μ =
          eOrliczPsiNorm 1 hS_fn ((gaussianReal 0 1).prod rademacherMeasure) := by
        rw [hζ_eq]; exact p_eOrlicz_one_mp_tan (hmp_pair i) hhS_meas
      have hmean : ∫ p, ζ i p ∂μ = 0 := by
        have hm_eq := integral_map (μ := μ) (hmp_pair i).measurable.aemeasurable
          (by fun_prop : Continuous hS_fn).aestronglyMeasurable
        rw [hζ_eq]; change ∫ p, hS_fn (projPair i p) ∂μ = 0
        rw [← hm_eq, (hmp_pair i).map_eq]
        exact hgm.1
      exact ⟨hmean, by rw [memOrliczPsi_iff, he_eq]; exact hgm.2.1,
        by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; exact hgm.2.2.2⟩
    · have hX_mp : MeasurePreserving (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          dotProduct (p.1 i) u₀) μ (gaussianReal 0 1) :=
        measurePreserving_fst.comp (hmp_pair i)
      have hζ_eq : ζ i = hSc_fn ∘ (fun p ↦ dotProduct (p.1 i) u₀) := by
        ext p; simp [ζ, rowZ, hi, hSc_fn]
      have hhSc_meas : Measurable hSc_fn :=
        (((continuous_id.const_mul beta0).measurable.sub ((continuous_pow 3).measurable.mul
          (measurable_const.indicator measurableSet_Icc))).pow_const 2).sub measurable_const
      have hgm := centered_and_psiOrliczNorm_sq_beta0_sub_cube
      have he_eq : eOrliczPsiNorm 1 (ζ i) μ = eOrliczPsiNorm 1 hSc_fn (gaussianReal 0 1) := by
        rw [hζ_eq]; exact p_eOrlicz_one_mp_tan hX_mp hhSc_meas
      have hmean : ∫ p, ζ i p ∂μ = 0 := by
        have hm_eq := integral_map (μ := μ) hX_mp.measurable.aemeasurable
          hhSc_meas.aestronglyMeasurable
        rw [hζ_eq]; change ∫ p, hSc_fn (dotProduct (p.1 i) u₀) ∂μ = 0
        rw [← hm_eq, hX_mp.map_eq]
        exact hgm.1
      exact ⟨hmean, by rw [memOrliczPsi_iff, he_eq]; exact hgm.2.1,
        by rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; linarith [hgm.2.2]⟩
  have hE_avg : (1 / (m : ℝ)) * ∑ i : Fin m, E_val i ≤ 10 := by
    have hsplit : ∑ i : Fin m, E_val i =
        (S.card : ℝ) * (9 - beta0) ^ 2 + (Sᶜ.card : ℝ) * (eta0 - beta0 ^ 2) := by
      rw [← Finset.sum_add_sum_compl S]
      have h1 : ∑ i ∈ S, E_val i = (S.card : ℝ) * (9 - beta0) ^ 2 := by
        calc ∑ i ∈ S, E_val i = ∑ _ ∈ S, (9 - beta0) ^ 2 :=
              Finset.sum_congr rfl fun i hi ↦ by simp [E_val, hi]
          _ = (S.card : ℝ) * (9 - beta0) ^ 2 := by simp [nsmul_eq_mul]
      have h2 : ∑ i ∈ Sᶜ, E_val i = (Sᶜ.card : ℝ) * (eta0 - beta0 ^ 2) := by
        calc ∑ i ∈ Sᶜ, E_val i = ∑ _ ∈ Sᶜ, (eta0 - beta0 ^ 2) :=
              Finset.sum_congr rfl fun i hi ↦ by simp [E_val, Finset.mem_compl.mp hi]
          _ = (Sᶜ.card : ℝ) * (eta0 - beta0 ^ 2) := by simp [nsmul_eq_mul]; ring
      rw [h1, h2]
    have hadd : (S.card : ℝ) + (Sᶜ.card : ℝ) = (m : ℝ) := by
      exact_mod_cast (Finset.card_add_card_compl S).trans (Fintype.card_fin m)
    have htau := tau0_le_ten (s := (S.card : ℝ) / (m : ℝ))
      ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        (div_le_iff₀ hm_pos).mpr (hS.trans (mul_le_mul_of_nonneg_right
          (hs_lt.trans criticalOutlierRatio_lt_three_twentieths).le hm_pos.le))⟩
    have hSc_div : 1 - (S.card : ℝ) / (m : ℝ) = (Sᶜ.card : ℝ) / (m : ℝ) := by
      field_simp [hm_pos.ne']; linarith
    calc (1 / (m : ℝ)) * ∑ i : Fin m, E_val i
        = (1 / (m : ℝ)) *
            ((S.card : ℝ) * (9 - beta0) ^ 2 + (Sᶜ.card : ℝ) * (eta0 - beta0 ^ 2)) := by
            rw [hsplit]
      _ = ((Sᶜ.card : ℝ) / (m : ℝ)) * (eta0 - beta0 ^ 2) +
            ((S.card : ℝ) / (m : ℝ)) * (9 - beta0) ^ 2 := by ring
      _ = (1 - (S.card : ℝ) / (m : ℝ)) * (eta0 - beta0 ^ 2) +
            ((S.card : ℝ) / (m : ℝ)) * (9 - beta0) ^ 2 := by rw [hSc_div]
      _ ≤ 10 := htau
  have hsub : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      20 * (m : ℝ) < ∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2} ⊆
      {p | 10 ≤ |(1 / (m : ℝ)) * ∑ i : Fin m, ζ i p|} := fun p hp ↦ by
    rw [mem_ofPred_eq] at hp ⊢
    have hsum : ∑ i : Fin m, ζ i p =
        (∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2) - ∑ i : Fin m, E_val i := by
      simp_rw [hζ_val, Finset.sum_sub_distrib]
    have hgt : 10 < (1 / (m : ℝ)) * ∑ i : Fin m, ζ i p := by
      rw [hsum, mul_sub]
      have h1 : 20 < (1 / (m : ℝ)) * ∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2 := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hm_pos]; linarith
      linarith
    exact hgt.le.trans (le_abs_self _)
  have hbern := lemma9_bernstein_subexponential_centered hm
    (fun i ↦ (hζ_meas i).aestronglyMeasurable) hζ_indep (fun i ↦ (hζ_props i).1)
    (by norm_num : (0 : ℝ) < 250) (fun i ↦ (hζ_props i).2.1) (fun i ↦ (hζ_props i).2.2)
    (by norm_num : (0 : ℝ) ≤ 10)
  have hexp : tanFrobRateConst * (m : ℝ) * Δ ^ 2 ≤
      bernsteinSubexpConst * (m : ℝ) * min ((10 : ℝ) ^ 2 / 250 ^ 2) ((10 : ℝ) / 250) := by
    rw [tanFrobRateConst_def, bernsteinSubexpConst_def,
      show min ((10 : ℝ) ^ 2 / 250 ^ 2) ((10 : ℝ) / 250) = 1 / 625 by norm_num]
    have hΔ_sq : Δ ^ 2 ≤ 1 := by nlinarith [hΔ.1, hΔ.2]
    nlinarith [hm_pos.le, sq_nonneg Δ]
  exact ((measureReal_mono hsub).trans hbern).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two)

private lemma tan_offdiag_tail {m n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) 1) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    (hm_ge : tanFrobSampleConst * (n : ℝ) / Δ ^ 2 ≤ (m : ℝ)) :
    (phaseLiftJointMeasure m n).real
      {p | Δ ^ 2 / 6 <
        (vecNorm ((1 - rankOneLift u₀).mulVec ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀))) ^ 2} ≤
      3 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by
    rw [tanFrobSampleConst_def] at hm_ge
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hΔ_sq : Δ ^ 2 ≤ 1 := by nlinarith [hΔ.1, hΔ.2]
    have hden : 0 < Δ ^ 2 := sq_pos_of_pos hΔ.1
    calc (0 : ℝ) < 4 * 10 ^ 6 := by norm_num
      _ ≤ 4 * 10 ^ 6 * (n : ℝ) / Δ ^ 2 := by
          rw [le_div_iff₀ hden]; nlinarith [h1, hΔ_sq]
      _ ≤ m := hm_ge
  have hm1 : 1 ≤ m := by
    rw [tanFrobSampleConst_def] at hm_ge
    have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hΔ_sq : Δ ^ 2 ≤ 1 := by nlinarith [hΔ.1, hΔ.2]
    have hden : 0 < Δ ^ 2 := sq_pos_of_pos hΔ.1
    have hmul : (4 * 10 ^ 6 : ℝ) * (n : ℝ) ≤ (m : ℝ) * Δ ^ 2 := (div_le_iff₀ hden).mp hm_ge
    exact_mod_cast (by nlinarith [hmul, h1, hΔ_sq] : (1 : ℝ) ≤ m)
  let μCoeff : Fin m → (Fin m → ℝ × ℝ) → ℝ := fun i q ↦
    if i ∈ S then -((9 - beta0) * (q i).2 * (q i).1)
    else beta0 * (q i).1 - (q i).1 ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 (q i).1
  let F₁ : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ × ℝ :=
    fun p i ↦ (dotProduct (p.1 i) u₀, p.2 i)
  let F₂ : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → Fin m → Fin n → ℝ :=
    fun p i ↦ (1 - rankOneLift u₀).mulVec (p.1 i)
  have hF₁m : Measurable F₁ := measurable_pi_iff.mpr fun i ↦
    ((measurable_dotProduct_const u₀).comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hF₂m : Measurable F₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp only [F₂, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
      ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_fst))
  have hμ_meas : ∀ i : Fin m, Measurable (μCoeff i) := fun i ↦ by
    have hq1 : Measurable (fun q : Fin m → ℝ × ℝ ↦ (q i).1) :=
      measurable_fst.comp (measurable_pi_apply i)
    have hq2 : Measurable (fun q : Fin m → ℝ × ℝ ↦ (q i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    by_cases hi : i ∈ S
    · simp only [μCoeff, hi, ↓reduceIte]; exact ((measurable_const.mul hq2).mul hq1).neg
    · simp only [μCoeff, hi, ↓reduceIte]
      exact (measurable_const.mul hq1).sub ((hq1.pow_const 3).mul
        ((measurable_const.indicator measurableSet_Icc).comp hq1))
  have hid_off : ∀ p : (Fin m → Fin n → ℝ) × (Fin m → ℝ),
      (1 - rankOneLift u₀).mulVec ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀) =
        (1 / (m : ℝ)) • ∑ i : Fin m, μCoeff i (F₁ p) • F₂ p i := fun p ↦ by
    rw [dualCertMatrix_def, measureAdjoint_def, sum_mulVec, Matrix.mulVec_sum, smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mulVec, show rankOneLift (p.1 i) *ᵥ u₀ = (dotProduct (p.1 i) u₀) • p.1 i by
        rw [rankOneLift_def, vecOuter_mulVec],
      Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1; simp only [dualCertWeights_apply, μCoeff, F₁]
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  let μ := phaseLiftJointMeasure m n
  let E_big : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
    {p | 20 * (m : ℝ) < ∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2}
  let E_pair : Set ((Fin m → ℝ × ℝ) × (Fin m → Fin n → ℝ)) :=
    {z | ∑ i : Fin m, (μCoeff i z.1) ^ 2 ≤ 20 * (m : ℝ) ∧
      Δ ^ 2 / 6 < (vecNorm ((1 / (m : ℝ)) • ∑ i : Fin m, μCoeff i z.1 • z.2 i)) ^ 2}
  have hE_pair_meas : MeasurableSet E_pair := by
    have hm1' : Measurable (fun z : (Fin m → ℝ × ℝ) × (Fin m → Fin n → ℝ) ↦
        ∑ i : Fin m, (μCoeff i z.1) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ ((hμ_meas i).comp measurable_fst).pow_const 2
    have hm2' : Measurable (fun z : (Fin m → ℝ × ℝ) × (Fin m → Fin n → ℝ) ↦
        (vecNorm ((1 / (m : ℝ)) • ∑ i : Fin m, μCoeff i z.1 • z.2 i)) ^ 2) := by
      simp_rw [vecNorm_sq, dotProduct_self_eq_sum_sq]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hμ_meas i).comp measurable_fst).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)))).pow_const 2
    exact (measurableSet_le hm1' measurable_const).inter (measurableSet_lt measurable_const hm2')
  have hslice_le : ∀ q : Fin m → ℝ × ℝ,
      (μ.map F₂) {W | (q, W) ∈ E_pair} ≤
        ENNReal.ofReal (rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) := fun q ↦ by
    have _ : IsProbabilityMeasure (μ.map F₂) :=
      (Measure.isProbabilityMeasure_map_iff hF₂m.aemeasurable).2 inferInstance
    by_cases hq_le : ∑ i : Fin m, (μCoeff i q) ^ 2 ≤ 20 * (m : ℝ)
    · let Φ_proj : (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ) :=
        fun a i ↦ (1 - rankOneLift u₀).mulVec (a i)
      have hΦ_meas : Measurable Φ_proj := measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun j ↦ by
          simp only [Φ_proj, Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun l _ ↦
            measurable_const.mul ((measurable_pi_apply l).comp (measurable_pi_apply i))
      have hF₂_eq : μ.map F₂ = (stdGaussianMatrixMeasure m n).map Φ_proj := by
        have hid : F₂ = Φ_proj ∘ Prod.fst := rfl
        rw [hid, ← Measure.map_map hΦ_meas measurable_fst, map_fst_phaseLiftJointMeasure]
      let r2 : ℝ := ∑ i : Fin m, (μCoeff i q) ^ 2
      have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hr2_nn with hr0 | hr_pos
      · have hzero : ∀ i : Fin m, μCoeff i q = 0 := fun i ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hr0.symm i
            (Finset.mem_univ i))
        have hemp : {W : Fin m → Fin n → ℝ | (q, W) ∈ E_pair} = ∅ := by
          ext W; simp only [E_pair, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
          intro _
          have hzv : (1 / (m : ℝ)) • ∑ i : Fin m, μCoeff i q • W i = 0 := by
            simp_rw [hzero, zero_smul, Finset.sum_const_zero, smul_zero]
          rw [hzv, vecNorm_sq, dotProduct_zero]
          exact div_nonneg (sq_nonneg Δ) (by norm_num)
        rw [hemp, measure_empty]; exact bot_le
      · let r : ℝ := √r2; have hr_gt0 : 0 < r := Real.sqrt_pos.mpr hr_pos
        let e : Fin m → ℝ := fun i ↦ μCoeff i q / r
        have he_unit : dotProduct e e = 1 := by
          rw [dotProduct_self_eq_sum_sq]; simp only [e, div_pow, ← Finset.sum_div]
          rw [show r ^ 2 = r2 from Real.sq_sqrt hr2_nn]; exact div_self hr_pos.ne'
        let lin : (Fin m → Fin n → ℝ) → (Fin n → ℝ) :=
          fun a j ↦ ∑ i : Fin m, e i * a i j
        have hlin_meas : Measurable lin := measurable_pi_iff.mpr fun j ↦
          Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
        have hsub_chi : Φ_proj ⁻¹' {W | (q, W) ∈ E_pair} ⊆
            lin ⁻¹' {v | (m : ℝ) * Δ ^ 2 / 120 ≤ ∑ j : Fin n, (1 : ℝ) * v j ^ 2} := fun a ha ↦ by
          simp only [Set.mem_preimage, E_pair, mem_ofPred_eq] at ha ⊢
          have hlin_vec : lin a = ∑ i : Fin m, e i • a i := by
            ext j; simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          have hlin_eq : (1 / (m : ℝ)) • ∑ i : Fin m, μCoeff i q • Φ_proj a i =
              (r / (m : ℝ)) • ((1 - rankOneLift u₀).mulVec (lin a)) := by
            rw [hlin_vec, Matrix.mulVec_sum, Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mulVec_smul, smul_smul, smul_smul]
            have hcoef : (1 / (m : ℝ)) * μCoeff i q = (r / (m : ℝ)) * e i := by
              dsimp [e]; field_simp [hr_gt0.ne']
            rw [hcoef]
          have hnorm_le : (vecNorm ((r / (m : ℝ)) • (1 - rankOneLift u₀).mulVec (lin a))) ^ 2 ≤
              (r / (m : ℝ)) ^ 2 * dotProduct (lin a) (lin a) := by
            rw [vecNorm_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
              ← sq, ← vecNorm_sq]
            exact mul_le_mul_of_nonneg_left (p_vecNorm_one_sub_rankOneLift_le hu₀ (lin a))
              (sq_nonneg _)
          have hlt := ha.2.trans_le ((congrArg (fun v ↦ (vecNorm v) ^ 2) hlin_eq).le.trans hnorm_le)
          have h20m : r ^ 2 ≤ 20 * (m : ℝ) := by rw [Real.sq_sqrt hr2_nn]; exact hq_le
          have hdot_le : (r / (m : ℝ)) ^ 2 * dotProduct (lin a) (lin a) ≤
              (20 / (m : ℝ)) * dotProduct (lin a) (lin a) := by
            refine mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg _)
            rw [div_pow, show (20 : ℝ) / (m : ℝ) = (20 * (m : ℝ)) / (m : ℝ) ^ 2 by
              field_simp [hm_pos.ne']]
            exact div_le_div_of_nonneg_right h20m (sq_nonneg _)
          have hgt2 : Δ ^ 2 / 6 < (20 / (m : ℝ)) * dotProduct (lin a) (lin a) :=
            hlt.trans_le hdot_le
          have hgt3 : (m : ℝ) * Δ ^ 2 / 120 < dotProduct (lin a) (lin a) := by
            have := mul_lt_mul_of_pos_left hgt2 (by positivity : 0 < (m : ℝ) / 20)
            have h1 : (m : ℝ) / 20 * (Δ ^ 2 / 6) = (m : ℝ) * Δ ^ 2 / 120 := by ring
            have h2 : (m : ℝ) / 20 * ((20 / (m : ℝ)) * dotProduct (lin a) (lin a)) =
                dotProduct (lin a) (lin a) := by field_simp [hm_pos.ne']
            linarith
          simp_rw [one_mul, ← dotProduct_self_eq_sum_sq]; exact hgt3.le
        have hint_exp : Integrable (fun v : Fin n → ℝ ↦
            rexp ((1 / 4 : ℝ) * ∑ j : Fin n, (1 : ℝ) * v j ^ 2)) (stdGaussianVecMeasure n) := by
          rw [stdGaussianVecMeasure_def]
          exact integrable_of_mem_integrableExpSet
            ((TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
              (fun _ : Fin n ↦ (1 : ℝ)) (1 / 4)).mpr fun _ ↦ by norm_num)
        have hmgf := measure_ge_le_exp_mul_mgf (μ := stdGaussianVecMeasure n)
          ((m : ℝ) * Δ ^ 2 / 120) (by norm_num : (0 : ℝ) ≤ 1 / 4) hint_exp
        have hmgf_val : mgf (fun v : Fin n → ℝ ↦ ∑ j : Fin n, (1 : ℝ) * v j ^ 2)
            (stdGaussianVecMeasure n) (1 / 4) ≤ rexp ((n : ℝ) / 2) := by
          rw [stdGaussianVecMeasure_def, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal
            (fun _ ↦ by norm_num)]
          have hsqrt2 : (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ) ≤ rexp (1 / 2) := by
            rw [show (1 - 2 * (1 / 4 : ℝ) * 1 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
              Real.inv_rpow zero_le_two, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
              Real.rpow_neg zero_le_two, inv_inv, ← Real.sqrt_eq_rpow]
            refine (sq_le_sq₀ (Real.sqrt_nonneg 2) (Real.exp_nonneg _)).mp ?_
            rw [Real.sq_sqrt zero_le_two, sq, ← Real.exp_add, add_halves]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          calc ∏ _ : Fin n, (1 - 2 * (1 / 4 : ℝ) * 1) ^ (-1 / 2 : ℝ)
              ≤ ∏ _ : Fin n, rexp (1 / 2) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun _ _ ↦ hsqrt2
            _ = (rexp (1 / 2)) ^ n := by simp
            _ = rexp ((n : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
        have hchi_le : (stdGaussianVecMeasure n).real
            {v : Fin n → ℝ | (m : ℝ) * Δ ^ 2 / 120 ≤ ∑ j : Fin n, (1 : ℝ) * v j ^ 2} ≤
            rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
          have hexp_le : rexp (-(1 / 4 : ℝ) * ((m : ℝ) * Δ ^ 2 / 120)) * rexp ((n : ℝ) / 2) ≤
              rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
            rw [← Real.exp_add, Real.exp_le_exp, tanFrobRateConst_def]
            have hm_mul : (4 * 10 ^ 6 : ℝ) * (n : ℝ) ≤ (m : ℝ) * Δ ^ 2 := by
              rw [tanFrobSampleConst_def] at hm_ge
              exact (div_le_iff₀ (sq_pos_of_pos hΔ.1)).mp hm_ge
            linarith
          exact hmgf.trans ((mul_le_mul_of_nonneg_left hmgf_val (Real.exp_nonneg _)).trans hexp_le)
        have hprob_real : (μ.map F₂).real {W | (q, W) ∈ E_pair} ≤
            rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
          change (μ.map F₂).real (Prod.mk q ⁻¹' E_pair) ≤ _
          rw [hF₂_eq, map_measureReal_apply hΦ_meas
            (hE_pair_meas.preimage measurable_prodMk_left)]
          refine (measureReal_mono hsub_chi).trans ?_
          have hchi_m : MeasurableSet
              {v : Fin n → ℝ | (m : ℝ) * Δ ^ 2 / 120 ≤ ∑ j : Fin n, (1 : ℝ) * v j ^ 2} :=
            measurableSet_le measurable_const (by fun_prop)
          rw [← map_measureReal_apply hlin_meas hchi_m, stdGaussianMatrix_unit_lin_law he_unit]
          exact hchi_le
        rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map F₂) {W | (q, W) ∈ E_pair})]
        exact ENNReal.ofReal_le_ofReal hprob_real
    · have hemp : {W : Fin m → Fin n → ℝ | (q, W) ∈ E_pair} = ∅ := by
        ext W; simp only [E_pair, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hle _; exact (hq_le hle).elim
      rw [hemp, measure_empty]; exact bot_le
  have hprod_le : μ.real {p | (F₁ p, F₂ p) ∈ E_pair} ≤
      rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hF₁m.aemeasurable
      hF₂m.aemeasurable).mp (indepFun_rowProj_one_sub_rankOneLift_phaseLiftJointMeasure m hu₀)
    have _ : IsProbabilityMeasure (μ.map F₁) :=
      (Measure.isProbabilityMeasure_map_iff hF₁m.aemeasurable).2 inferInstance
    have hmap : μ ((fun p ↦ (F₁ p, F₂ p)) ⁻¹' E_pair) =
        ((μ.map F₁).prod (μ.map F₂)) E_pair := by
      rw [← hind, Measure.map_apply (hF₁m.prodMk hF₂m) hE_pair_meas]
    have hle_enn : μ ((fun p ↦ (F₁ p, F₂ p)) ⁻¹' E_pair) ≤
        ENNReal.ofReal (rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) := by
      rw [hmap, Measure.prod_apply hE_pair_meas]
      calc ∫⁻ q, (μ.map F₂) (Prod.mk q ⁻¹' E_pair) ∂(μ.map F₁)
          ≤ ∫⁻ _, ENNReal.ofReal (rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) ∂(μ.map F₁) :=
            lintegral_mono hslice_le
        _ = ENNReal.ofReal (rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2)) := by
            rw [lintegral_const, measure_univ, mul_one]
    rw [Measure.real]
    change (μ ((fun p ↦ (F₁ p, F₂ p)) ⁻¹' E_pair)).toReal ≤ _
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  have hsub_u : {p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) |
      Δ ^ 2 / 6 <
        (vecNorm ((1 - rankOneLift u₀).mulVec ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀))) ^ 2} ⊆
      E_big ∪ {p | (F₁ p, F₂ p) ∈ E_pair} := fun p hp ↦ by
    rw [mem_ofPred_eq, hid_off p] at hp
    by_cases hbig : 20 * (m : ℝ) < ∑ i : Fin m, (μCoeff i (F₁ p)) ^ 2
    · exact Or.inl hbig
    · exact Or.inr ⟨not_lt.mp hbig, hp⟩
  have hbig_le := p_tan_coeff_sq_tail hm1 hs_lt hS hΔ hu₀
  exact (measureReal_mono hsub_u).trans ((measureReal_union_le E_big _).trans (by linarith))

/-- **Fixed-direction tangent Frobenius concentration**: for `s < criticalOutlierRatio`,
`|S| ≤ s m`, `Δ ∈ (0, 1]`, unit `u₀`, and `m ≥ tanFrobSampleConst * n / Δ²`, with
`phaseLiftJointMeasure m n`-probability at least `1 - 5 * exp (-tanFrobRateConst * m * Δ²)`,
`frobeniusNorm (projTangent u₀ (dualCertMatrix a S ε u₀)) ≤ 2 * Δ / 3`. -/
theorem dualCert_tangent_frob_fixed_unit {m n : ℕ} {s : ℝ}
    (hs_lt : s < criticalOutlierRatio) {S : Finset (Fin m)} (hS : (S.card : ℝ) ≤ s * (m : ℝ))
    {Δ : ℝ} (hΔ : Δ ∈ Ioc (0 : ℝ) 1) {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    (hm_ge : tanFrobSampleConst * (n : ℝ) / Δ ^ 2 ≤ (m : ℝ)) :
    1 - 5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) ≤
      (phaseLiftJointMeasure m n).real
        {p | frobeniusNorm (projTangent u₀ (dualCertMatrix p.1 S p.2 u₀)) ≤ 2 * Δ / 3} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : u₀ = 0 := Subsingleton.elim u₀ 0
    have h1 : dotProduct (0 : Fin 0 → ℝ) 0 = 0 := rfl
    rw [hzero, h1] at hu₀; norm_num at hu₀
  · have hm1 : 1 ≤ m := by
      rw [tanFrobSampleConst_def] at hm_ge
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      have hΔ_sq : Δ ^ 2 ≤ 1 := by nlinarith [hΔ.1, hΔ.2]
      have hmul : (4 * 10 ^ 6 : ℝ) * (n : ℝ) ≤ (m : ℝ) * Δ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hΔ.1)).mp hm_ge
      exact_mod_cast (by nlinarith [hmul, h1, hΔ_sq] : (1 : ℝ) ≤ m)
    let E_diag : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | Δ / 3 < |dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀)|}
    let E_off : Set ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
      {p | Δ ^ 2 / 6 <
        (vecNorm ((1 - rankOneLift u₀).mulVec ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀))) ^ 2}
    have hmat_meas : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
        dualCertMatrix p.1 S p.2 u₀) := measurable_dualCertMatrix S u₀
    have hmul_meas : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
        (dualCertMatrix p.1 S p.2 u₀).mulVec u₀) := measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun l _ ↦
        (Matrix.measurable_apply (m := Fin n) (n := Fin n) (α := ℝ)).comp hmat_meas
          |>.mul measurable_const
    have hEd_meas : MeasurableSet E_diag := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).comp hmul_meas)))
    have hEo_meas : MeasurableSet E_off := by
      have hm_sq : Measurable (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦
          (vecNorm ((1 - rankOneLift u₀).mulVec
            ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀))) ^ 2) := by
        simp_rw [vecNorm_sq, dotProduct_self_eq_sum_sq]
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        exact (Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul ((measurable_pi_apply l).comp hmul_meas)).pow_const 2
      exact measurableSet_lt measurable_const hm_sq
    have hbad : (phaseLiftJointMeasure m n).real (E_diag ∪ E_off) ≤
        5 * rexp (-tanFrobRateConst * (m : ℝ) * Δ ^ 2) := by
      have hu := measureReal_union_le (μ := phaseLiftJointMeasure m n) E_diag E_off
      linarith [tan_diag_tail hm1 hΔ S hu₀, tan_offdiag_tail hn hs_lt hS hΔ hu₀ hm_ge]
    refine p_measureReal_compl_ge_tan (hEd_meas.union hEo_meas) hbad fun p hp ↦ ?_
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hp
    have hd : |dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀)| ≤ Δ / 3 :=
      le_of_not_gt hp.1
    have ho : (vecNorm ((1 - rankOneLift u₀).mulVec
        ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀))) ^ 2 ≤ Δ ^ 2 / 6 := le_of_not_gt hp.2
    have hsq : (frobeniusNorm (projTangent u₀ (dualCertMatrix p.1 S p.2 u₀))) ^ 2 ≤
        (2 * Δ / 3) ^ 2 := by
      rw [frobeniusNorm_projTangent_sq_eq_vecNorm hu₀ (isSymm_dualCertMatrix p.1 S p.2 u₀)]
      have hd_sq : (dotProduct u₀ ((dualCertMatrix p.1 S p.2 u₀).mulVec u₀)) ^ 2 ≤ (Δ / 3) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
      linarith
    have hΔ_pos := hΔ.1
    exact le_of_sq_le_sq hsq (by positivity)

end Papers.arxiv_2311_13219
end
