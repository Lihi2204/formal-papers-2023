module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Mikhail V. Inyakin,
   "Properties of moments of density for nonlocal mean field game equations with a quadratic cost
   function", arXiv:2301.07076, https://arxiv.org/abs/2301.07076. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2301.07076/README.md.
-/

public import Papers.arxiv_2301_07076.CharacteristicMoments
public import Papers.arxiv_2301_07076.Defs
public import Papers.arxiv_2301_07076.MomentODEs

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Papers.arxiv_2301_07076.FourierKFFP
import Papers.arxiv_2301_07076.HJBReduction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Nonlocal Characteristic Factorization, Gaussian Fundamental Solutions, and End-to-End Witness

Formalization of Section 5 (Theorem 1 `\label{Ghat}` and Corollary 1 `\label{GG}`) and the
Section 8 pure-diffusion and jump-diffusion density-maximum properties of Olga S. Rozanova and
Mikhail V. Inyakin, *Properties of moments of density for nonlocal mean field game equations with a
quadratic cost function* (`arXiv:2301.07076`, `main.tex`,
lines 285–306, 393), building on `CharacteristicMoments` (Section 4, Lemma 2) together with
Errata #3/#4 disproofs and an end-to-end `n = 2` joint intended-domain witness.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2301.07076»`:

- **Factorization and pure-diffusion moment determinacy (Section 5, Theorem 1)**:
  `intervalIntegrable_B_of_isBoundedRiccatiCond`, `fundCharFun_eq_exp_moments`,
  `fundCharFun_eq_exp_moments_one`, `fundCharFun_zero_lam_eq`, `mfgFourier_gaussianFundSol`,
  `memLp_id_jumpMeasure_gaussianFundSol`, `measureMfgFourier_gaussianFundSol`,
  `jumpFirstMoment_gaussianFundSol`, `jumpSecondMoment_gaussianFundSol`,
  `eq_gaussianMeasure_or_dirac_of_measureMfgFourier_eq_fundCharFun`,
  `integral_prod_inner_eq_of_measureMfgFourier_eq_fundCharFun`.
- **Gaussian fundamental solution and maximizer (Section 5, Corollary 1 & Section 8)**:
  `corollary1_mfgFourier_gaussianFundSol`,
  `corollary1_gaussianFundSol_isQuadDriftKFFPSolOn`,
  `corollary1_gaussianFundSol_isClassicalKFFPSolOn`,
  `gaussianFundSol_le_at_mean`, `gaussianFundSol_eq_at_mean_iff`,
  `exists_jumpDiffusion_kffp_mode_ne_mean`.
- **Source erratum counterexamples and end-to-end `n = 2` witness**:
  `not_literalMean_literalVar_eq_solCharFun_moments`,
  `not_fundCharFun_eq_literal_jumpRemainder`,
  `exists_end_to_end_mfg_witness_fin_two`.

## Source correspondence

- `main.tex`, Section 5 (lines 285–299, Theorem 1, `\label{Ghat}`):
  `fundCharFun_eq_exp_moments`, `fundCharFun_eq_exp_moments_one`, `fundCharFun_zero_lam_eq`,
  `eq_gaussianMeasure_or_dirac_of_measureMfgFourier_eq_fundCharFun`,
  `integral_prod_inner_eq_of_measureMfgFourier_eq_fundCharFun`.
- `main.tex`, Section 5 (lines 302–306, Corollary 1, `\label{GG}`):
  `corollary1_mfgFourier_gaussianFundSol`,
  `corollary1_gaussianFundSol_isQuadDriftKFFPSolOn`,
  `corollary1_gaussianFundSol_isClassicalKFFPSolOn`.
- `main.tex`, Section 8 (lines 393–394):
  `gaussianFundSol_le_at_mean`, `gaussianFundSol_eq_at_mean_iff`,
  `exists_jumpDiffusion_kffp_mode_ne_mean`.

## Formalization notes

- Proof line 275 of `main.tex` sets $\hat{m}(t,\omega) = \hat{G}(t,\omega)\hat{m}_0(\omega)$
  rather than $\hat{G}(t,\omega)\hat{m}_0(\mathcal{R}(t,0,\omega))$, dropping scaling factors
  on initial moments (`not_literalMean_literalVar_eq_solCharFun_moments`).
- Theorem 1 (`\label{Ghat}`, lines 289–292) omits $+\frac{1}{2}\mathcal{M}_2|\mathcal{R}|^2$
  (or $+\frac{1}{2n}\mathcal{M}_2\|\mathcal{R}\|^2$ in $\mathbb{R}^n$) from $\mathcal{Q}(t,w)$,
  double-counting the jump second moment (`not_fundCharFun_eq_literal_jumpRemainder`).
- Corollary 1 (`\label{GG}`, line 304) uses the per-coordinate variance
  $v(t) = \mathbb{V}(X_t^0)/n$ when $\mathbb{V}$ is the total trace variance in $\mathbb{R}^n$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_07076

open Filter MeasureTheory InnerProductSpace Laplacian
open scoped Convolution Gradient FourierTransform Topology

private lemma hasFDerivAt_complex_norm_sq {n : ℕ} (r : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ 2 : ℂ))
      (Complex.ofRealCLM ∘L (2 • innerSL ℝ r)) r := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp r (hasStrictFDerivAt_norm_sq r).hasFDerivAt
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [Complex.ofRealCLM_apply]

/-! ### 3. Theorem 1 (`\label{Ghat}`): Factorization and pure-diffusion moment determinacy -/

section Theorem1Factorization

private lemma continuousOn_riccatiExponent_of_intervalIntegrable {A : ℝ → ℝ} {T t : ℝ}
    (hA : IntervalIntegrable A volume 0 T) (ht : t ∈ Set.Icc 0 T) :
    ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hprim : ContinuousOn (fun η ↦ ∫ τ in (0 : ℝ)..η, A τ) (Set.Icc 0 T) := by
    rw [← Set.uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval' hA (by rw [Set.uIcc_of_le hT]; exact h0)
  have heq : Set.EqOn (fun η ↦ (∫ τ in (0 : ℝ)..t, A τ) - ∫ τ in (0 : ℝ)..η, A τ)
      (fun η ↦ riccatiExponent A t η) (Set.Icc 0 T) := fun η hη ↦ by
    dsimp only; rw [riccatiExponent_apply]
    have hIt : IntervalIntegrable A volume 0 t :=
      hA.mono_set (by rw [Set.uIcc_of_le hT]; exact Set.ordConnected_Icc.uIcc_subset h0 ht)
    have hIη : IntervalIntegrable A volume 0 η :=
      hA.mono_set (by rw [Set.uIcc_of_le hT]; exact Set.ordConnected_Icc.uIcc_subset h0 hη)
    exact intervalIntegral.integral_interval_sub_left hIt hIη
  exact (continuousOn_const.sub hprim).congr fun η hη ↦ (heq hη).symm

/-- Under the bounded-exponent condition `IsBoundedRiccatiCond A B T` with `0 ≤ T`, the linear
drift coefficient `B` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_B_of_isBoundedRiccatiCond {n : ℕ} {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hT : 0 ≤ T)
    (hcond : IsBoundedRiccatiCond A B T) :
    IntervalIntegrable B volume 0 T := by
  obtain ⟨hA_int, hB_int⟩ := isBoundedRiccatiCond_iff.mp hcond
  have hR : ContinuousOn (fun η ↦ riccatiExponent A T η) (Set.Icc 0 T) :=
    continuousOn_riccatiExponent_of_intervalIntegrable hA_int ⟨hT, le_rfl⟩
  have hexp : ContinuousOn (fun η ↦ Real.exp (-2 * riccatiExponent A T η)) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (-2 : ℝ)) (Set.Icc 0 T)).mul hR)
  have heq : (fun η ↦ Real.exp (-2 * riccatiExponent A T η) •
      (Real.exp (2 * riccatiExponent A T η) • B η)) = B := by
    ext η i; rw [smul_smul, ← Real.exp_add,
      show -2 * riccatiExponent A T η + 2 * riccatiExponent A T η = 0 by ring,
      Real.exp_zero, one_smul]
  rw [← heq]; exact hB_int.continuousOn_smul hexp

private lemma intervalIntegrable_of_clm_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {f : ℝ → E}
    (L : E →L[ℝ] F) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun η ↦ L (f η)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

/-- Under the bounded-exponent condition `IsBoundedRiccatiCond A B T` and `IsJumpDensity p`,
for `0 < n` and any `t ∈ Set.Icc 0 T`, the characteristic function `fundCharFun A B p δ lam t`
factorizes in terms of `fundMean`, `fundVar / n`, and `jumpRemainder`. -/
theorem fundCharFun_eq_exp_moments {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ lam T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) (w : EuclideanSpace ℝ (Fin n)) :
    fundCharFun A B p δ lam t w =
      Complex.exp (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * ((fundVar A p δ lam t / n : ℝ) : ℂ) -
        Complex.I * (⟪w, fundMean A B p lam t⟫_ℝ : ℂ) +
        (lam : ℂ) * jumpRemainder A p t w) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := Set.ordConnected_Icc.uIcc_subset h0 ht
  have hsub_T : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by rwa [Set.uIcc_of_le hT]
  obtain ⟨hA_int, _⟩ := isBoundedRiccatiCond_iff.mp hcond
  have hB_int := intervalIntegrable_B_of_isBoundedRiccatiCond hT hcond
  have hR : ContinuousOn (fun η ↦ riccatiExponent A t η) (Set.uIcc 0 t) :=
    (continuousOn_riccatiExponent_of_intervalIntegrable hA_int ht).mono hsub
  have hexp_mul (c : ℝ) :
      ContinuousOn (fun η ↦ Real.exp (c * riccatiExponent A t η)) (Set.uIcc 0 t) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ c) (Set.uIcc 0 t)).mul hR)
  have hexp2 := hexp_mul 2
  have hexp4 := hexp_mul 4
  have hcf : ContinuousOn (fun η ↦ charFlow A t η w) (Set.uIcc 0 t) := hexp2.smul continuousOn_const
  have hint_norm : IntervalIntegrable (fun η ↦ (‖charFlow A t η w‖ ^ 2 : ℂ)) volume 0 t :=
    (((Complex.continuous_ofReal.comp_continuousOn hcf.norm).pow 2).congr fun _ _ ↦ by
      simp only [Pi.pow_apply, Function.comp_apply]).intervalIntegrable
  have hint_B : IntervalIntegrable (fun η ↦ Real.exp (2 * riccatiExponent A t η) • B η)
      volume 0 t := (hB_int.mono_set hsub_T).continuousOn_smul hexp2
  have hint_M1 : IntervalIntegrable (fun η ↦
      Real.exp (2 * riccatiExponent A t η) • (lam • jumpFirstMoment p)) volume 0 t :=
    (hexp2.smul continuousOn_const).intervalIntegrable
  have hint_f2 : IntervalIntegrable (fun η ↦
      Complex.I * (⟪B η, charFlow A t η w⟫_ℝ : ℂ)) volume 0 t := by
    have hL := (intervalIntegrable_of_clm_comp (Complex.ofRealCLM ∘L innerSL ℝ w)
      hint_B).const_mul Complex.I
    refine ⟨hL.1.congr (Filter.Eventually.of_forall fun η ↦ ?_),
      hL.2.congr (Filter.Eventually.of_forall fun η ↦ ?_)⟩ <;>
    · simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        charFlow_apply, real_inner_smul_right, real_inner_comm w (B η)]
  have hint_f3 : IntervalIntegrable (fun η ↦
      (mfgFourier p (charFlow A t η w) - 1) * (lam : ℂ)) volume 0 t :=
    (((hp.contDiff_mfgFourier.continuous.comp_continuousOn hcf).sub
      continuousOn_const).mul continuousOn_const).intervalIntegrable
  have hint_rem1 : IntervalIntegrable (fun η ↦ mfgFourier p (charFlow A t η w) - 1 +
      Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ)) volume 0 t :=
    (((hp.contDiff_mfgFourier.continuous.comp_continuousOn hcf).sub continuousOn_const).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.inner hcf)))).intervalIntegrable
  have hint_rem_p : IntervalIntegrable (fun η ↦ mfgFourier p (charFlow A t η w) - 1) volume 0 t :=
    ((hp.contDiff_mfgFourier.continuous.comp_continuousOn hcf).sub
      continuousOn_const).intervalIntegrable
  have hint_rem_m1 : IntervalIntegrable (fun η ↦
      Complex.I * (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ)) volume 0 t :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.inner hcf))).intervalIntegrable
  have hnorm_cf : ∀ η, ‖charFlow A t η w‖ ^ 2 =
      Real.exp (4 * riccatiExponent A t η) * ‖w‖ ^ 2 := fun η ↦ by
    rw [charFlow_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h_norm_int : (∫ η in (0 : ℝ)..t, (‖charFlow A t η w‖ ^ 2 : ℂ)) =
      (‖w‖ ^ 2 : ℂ) * ((∫ η in (0 : ℝ)..t, Real.exp (4 * riccatiExponent A t η) : ℝ) : ℂ) := by
    have heq : (fun η ↦ (‖charFlow A t η w‖ ^ 2 : ℂ)) =
        fun η ↦ (‖w‖ ^ 2 : ℂ) * (Real.exp (4 * riccatiExponent A t η) : ℂ) := funext fun η ↦ by
      rw [← Complex.ofReal_pow, hnorm_cf]; push_cast; ring
    rw [heq, intervalIntegral.integral_const_mul]; congr 1
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.intervalIntegral_comp_comm hexp4.intervalIntegrable
  have h_B_int_c : (∫ η in (0 : ℝ)..t, (⟪B η, charFlow A t η w⟫_ℝ : ℂ)) =
      (⟪w, ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) • B η⟫_ℝ : ℂ) := by
    have heq : (fun η ↦ (⟪B η, charFlow A t η w⟫_ℝ : ℂ)) =
        fun η ↦ (Complex.ofRealCLM ∘L innerSL ℝ w)
          (Real.exp (2 * riccatiExponent A t η) • B η) := funext fun η ↦ by
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        charFlow_apply, real_inner_smul_right, real_inner_comm w (B η)]
    rw [heq, (Complex.ofRealCLM ∘L innerSL ℝ w).intervalIntegral_comp_comm hint_B]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
  have h_M1_int_c : (∫ η in (0 : ℝ)..t, (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ)) =
      (⟪w, ∫ η in (0 : ℝ)..t,
        Real.exp (2 * riccatiExponent A t η) • jumpFirstMoment p⟫_ℝ : ℂ) := by
    have hint_m1_base : IntervalIntegrable
        (fun η ↦ Real.exp (2 * riccatiExponent A t η) • jumpFirstMoment p) volume 0 t :=
      (hexp2.smul continuousOn_const).intervalIntegrable
    have heq : (fun η ↦ (⟪jumpFirstMoment p, charFlow A t η w⟫_ℝ : ℂ)) =
        fun η ↦ (Complex.ofRealCLM ∘L innerSL ℝ w)
          (Real.exp (2 * riccatiExponent A t η) • jumpFirstMoment p) := funext fun η ↦ by
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        charFlow_apply, real_inner_smul_right, real_inner_comm w (jumpFirstMoment p)]
    rw [heq, (Complex.ofRealCLM ∘L innerSL ℝ w).intervalIntegral_comp_comm hint_m1_base]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply]
  have h_mean_split : ⟪w, fundMean A B p lam t⟫_ℝ =
      ⟪w, ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) • B η⟫_ℝ +
        lam * ⟪w, ∫ η in (0 : ℝ)..t, Real.exp (2 * riccatiExponent A t η) •
          jumpFirstMoment p⟫_ℝ := by
    rw [fundMean_apply, show (fun η ↦ Real.exp (2 * riccatiExponent A t η) •
        (B η + lam • jumpFirstMoment p)) = (fun η ↦ Real.exp (2 * riccatiExponent A t η) • B η +
          Real.exp (2 * riccatiExponent A t η) • (lam • jumpFirstMoment p)) from
        funext fun η ↦ smul_add _ _ _,
      intervalIntegral.integral_add hint_B hint_M1, inner_add_right]
    congr 1; rw [show (fun η ↦ Real.exp (2 * riccatiExponent A t η) • (lam • jumpFirstMoment p)) =
        fun η ↦ lam • (Real.exp (2 * riccatiExponent A t η) • jumpFirstMoment p) from
        funext fun η ↦ smul_comm _ _ _,
      intervalIntegral.integral_smul, real_inner_smul_right]
  rw [fundCharFun_apply]; congr 1; simp_rw [mfgSymbol_apply, jumpRemainder_apply]
  rw [intervalIntegral.integral_sub ((hint_norm.const_mul _).add hint_f2) hint_f3,
    intervalIntegral.integral_add (hint_norm.const_mul _) hint_f2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, h_B_int_c,
    intervalIntegral.integral_add hint_rem1 (hint_norm.const_mul _),
    intervalIntegral.integral_add hint_rem_p hint_rem_m1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    h_M1_int_c, h_norm_int, fundVar_apply, h_mean_split]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast; field_simp [hn_ne]; ring

/-- One-dimensional characteristic factorization: under `IsBoundedRiccatiCond A B T` and
`IsJumpDensity p`, for `t ∈ Set.Icc 0 T` and dimension `n = 1`, `fundCharFun A B p δ lam t w`
factors exponentially in terms of `fundVar A p δ lam t`, `fundMean A B p lam t`, and
`jumpRemainder A p t w`. -/
theorem fundCharFun_eq_exp_moments_one {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin 1)} {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {δ lam T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) (w : EuclideanSpace ℝ (Fin 1)) :
    fundCharFun A B p δ lam t w =
      Complex.exp (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * (fundVar A p δ lam t : ℂ) -
        Complex.I * (⟪w, fundMean A B p lam t⟫_ℝ : ℂ) +
        (lam : ℂ) * jumpRemainder A p t w) := by
  simpa using fundCharFun_eq_exp_moments zero_lt_one hcond hp ht w

/-- Pure-diffusion characteristic factorization (`lam = 0`): under `IsBoundedRiccatiCond A B T`
and `IsJumpDensity p`, for `0 < n` and `t ∈ Set.Icc 0 T`, `fundCharFun A B p δ 0 t w` equals the
Gaussian characteristic function determined by `fundVar A p δ 0 t / n` and
`fundMean A B p 0 t`. -/
theorem fundCharFun_zero_lam_eq {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) (w : EuclideanSpace ℝ (Fin n)) :
    fundCharFun A B p δ 0 t w =
      Complex.exp (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * ((fundVar A p δ 0 t / n : ℝ) : ℂ) -
        Complex.I * (⟪w, fundMean A B p 0 t⟫_ℝ : ℂ)) := by
  simpa using fundCharFun_eq_exp_moments (δ := δ) (lam := 0) hn hcond hp ht w

/-- Explicit Fourier transform of the isotropic Gaussian density `gaussianFundSol n v μ`
for `0 < v`. -/
theorem mfgFourier_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (gaussianFundSol n v μ) ω =
      Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ) -
        Complex.I * (⟪ω, μ⟫_ℝ : ℂ)) := by
  have htrans : mfgFourier (gaussianFundSol n v μ) ω =
      Complex.exp (-(⟪μ, ω⟫_ℝ : ℂ) * Complex.I) *
        mfgFourier (TauCeti.heatKernel (v / 2)) ω := by
    rw [mfgFourier_apply, mfgFourier_apply, ← integral_const_mul,
      show ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(⟪x, ω⟫_ℝ : ℂ) * Complex.I) * (gaussianFundSol n v μ x : ℂ) =
        ∫ x : EuclideanSpace ℝ (Fin n),
          Complex.exp (-(⟪(x - μ) + μ, ω⟫_ℝ : ℂ) * Complex.I) *
            (TauCeti.heatKernel (v / 2) (x - μ) : ℂ) from
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [sub_add_cancel, gaussianFundSol_eq_heatKernel hv μ x]),
      integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(⟪y + μ, ω⟫_ℝ : ℂ) * Complex.I) * (TauCeti.heatKernel (v / 2) y : ℂ)) μ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [inner_add_left]; push_cast
    rw [show -((⟪y, ω⟫_ℝ : ℂ) + (⟪μ, ω⟫_ℝ : ℂ)) * Complex.I =
        -(⟪μ, ω⟫_ℝ : ℂ) * Complex.I + -(⟪y, ω⟫_ℝ : ℂ) * Complex.I by ring, Complex.exp_add]; ring
  have hfour : mfgFourier (TauCeti.heatKernel (v / 2)) ω =
      Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ)) := by
    rw [mfgFourier_eq_fourierIntegral, TauCeti.fourier_heatKernel (half_pos hv), Complex.ofReal_exp]
    congr 1; rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (mul_pos two_pos Real.pi_pos), mul_pow]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  rw [htrans, hfour, ← Complex.exp_add]; congr 1; rw [real_inner_comm μ ω]; ring

/-- Every Gaussian density measure `jumpMeasure (gaussianFundSol n v μ)` (`0 < v`) has finite
moments of all orders `k : ℕ`. -/
theorem memLp_id_jumpMeasure_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    MemLp id k (jumpMeasure (gaussianFundSol n v μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using memLp_zero_iff_aestronglyMeasurable.mpr
      (continuous_id.aestronglyMeasurable (μ := jumpMeasure (gaussianFundSol n v μ)))
  have hpG : IsJumpDensity (gaussianFundSol n v μ) := isJumpDensity_gaussianFundSol hv μ
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (gaussianFundSol n v μ x)) volume :=
    hpG.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_heatKernel_le
    (E := EuclideanSpace ℝ (Fin n)) (half_pos hv) k
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (C * (1 + ‖μ‖) ^ k) * TauCeti.heatKernel (2 * (v / 2)) (x - μ)) :=
    ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n))
      (by positivity)).comp_sub_right μ).const_mul _
  have hint_vol : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ k * gaussianFundSol n v μ x) := by
    refine hdom.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((continuous_norm.pow k).mul
        ((TauCeti.contDiff_heatKernel (k := ⊤) (v / 2)).continuous.comp
          (continuous_id.sub (continuous_const (y := μ))))).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_def, Pi.sub_apply, id_eq]
          rw [gaussianFundSol_eq_heatKernel hv μ x])
    · have hKx : 0 ≤ gaussianFundSol n v μ x := (gaussianFundSol_pos hv μ x).le
      have hK2 : 0 ≤ TauCeti.heatKernel (2 * (v / 2)) (x - μ) :=
        (TauCeti.heatKernel_pos (by positivity) (x - μ)).le
      have htri : ‖x‖ ≤ (1 + ‖x - μ‖) * (1 + ‖μ‖) := by
        have h1 : ‖x‖ ≤ ‖x - μ‖ + ‖μ‖ := by simpa [sub_add_cancel] using norm_add_le (x - μ) μ
        nlinarith [norm_nonneg (x - μ), norm_nonneg μ]
      have hpow : ‖x‖ ^ k ≤ (1 + ‖x - μ‖) ^ k * (1 + ‖μ‖) ^ k := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri k
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) hKx),
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC0.le (by positivity)) hK2),
        gaussianFundSol_eq_heatKernel hv μ x]
      calc ‖x‖ ^ k * TauCeti.heatKernel (v / 2) (x - μ)
          ≤ ((1 + ‖x - μ‖) ^ k * (1 + ‖μ‖) ^ k) * TauCeti.heatKernel (v / 2) (x - μ) :=
            mul_le_mul_of_nonneg_right hpow (TauCeti.heatKernel_pos (half_pos hv) _).le
        _ = (1 + ‖μ‖) ^ k * ((1 + ‖x - μ‖) ^ k * TauCeti.heatKernel (v / 2) (x - μ)) := by ring
        _ ≤ (1 + ‖μ‖) ^ k * (C * TauCeti.heatKernel (2 * (v / 2)) (x - μ)) :=
            mul_le_mul_of_nonneg_left (hC (x - μ)) (by positivity)
        _ = C * (1 + ‖μ‖) ^ k * TauCeti.heatKernel (2 * (v / 2)) (x - μ) := by ring
  have hint_jmp : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ k)
      (jumpMeasure (gaussianFundSol n v μ)) := by
    rw [jumpMeasure_def, integrable_withDensity_iff_integrable_smul₀' hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hint_vol.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hpG.nonneg x), mul_comm])
  exact (integrable_norm_rpow_iff (continuous_id.aestronglyMeasurable
    (μ := jumpMeasure (gaussianFundSol n v μ))) (by simp [hk]) (by simp)).mp
    (by simpa [Real.rpow_natCast] using hint_jmp)

/-- Characteristic function `measureMfgFourier` of `jumpMeasure (gaussianFundSol n v μ)`
for `0 < v`. -/
theorem measureMfgFourier_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ ω : EuclideanSpace ℝ (Fin n)) :
    measureMfgFourier (jumpMeasure (gaussianFundSol n v μ)) ω =
      Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ) -
        Complex.I * (⟪ω, μ⟫_ℝ : ℂ)) := by
  rw [← mfgFourier_eq_measureMfgFourier_jumpMeasure (isJumpDensity_gaussianFundSol hv μ)]
  exact mfgFourier_gaussianFundSol hv μ ω

/-- Mean of the Gaussian probability density `gaussianFundSol n v μ` equals `μ` (`0 < v`). -/
theorem jumpFirstMoment_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ : EuclideanSpace ℝ (Fin n)) :
    jumpFirstMoment (gaussianFundSol n v μ) = μ := by
  have hpG := isJumpDensity_gaussianFundSol hv μ
  have _ := isProbabilityMeasure_jumpMeasure hpG
  have h1 := (memLp_id_jumpMeasure_gaussianFundSol hv μ 2).mono_exponent one_le_two
  refine ext_inner_right ℝ fun w ↦ Complex.ofReal_injective ?_
  rw [← integral_id_jumpMeasure hpG, ← fderiv_measureMfgFourier_zero h1 w]
  let Lμ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
    (-Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ μ)
  have hlin : HasFDerivAt
      (fun ω : EuclideanSpace ℝ (Fin n) ↦ -Complex.I * (⟪ω, μ⟫_ℝ : ℂ)) Lμ 0 := by
    rw [show (fun ω : EuclideanSpace ℝ (Fin n) ↦ -Complex.I * (⟪ω, μ⟫_ℝ : ℂ)) = ⇑Lμ from
      funext fun ω ↦ by simp [Lμ, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm μ ω]]
    exact Lμ.hasFDerivAt
  have hquad : HasFDerivAt (fun ω : EuclideanSpace ℝ (Fin n) ↦
      -(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) 0 :=
    ((hasFDerivAt_complex_norm_sq (0 : EuclideanSpace ℝ (Fin n))).const_mul
      (-(1 / 2 : ℂ) * (v : ℂ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; ring) |>.congr_fderiv (by ext u; simp)
  have hcexp : HasFDerivAt (measureMfgFourier (jumpMeasure (gaussianFundSol n v μ))) Lμ 0 := by
    rw [funext (measureMfgFourier_gaussianFundSol hv μ)]
    have hsub : HasFDerivAt (fun ω : EuclideanSpace ℝ (Fin n) ↦
        -(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ) - Complex.I * (⟪ω, μ⟫_ℝ : ℂ)) Lμ 0 :=
      (hquad.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; ring) |>.congr_fderiv (by ext u; simp)
    simpa using hsub.cexp
  rw [hcexp.fderiv]
  simp only [Lμ, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- Second moment of the isotropic Gaussian probability density `gaussianFundSol n v μ`
equals `n * v + ‖μ‖ ^ 2` (`0 < v`). -/
theorem jumpSecondMoment_gaussianFundSol {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ : EuclideanSpace ℝ (Fin n)) :
    jumpSecondMoment (gaussianFundSol n v μ) = (n : ℝ) * v + ‖μ‖ ^ 2 := by
  have hpG := isJumpDensity_gaussianFundSol hv μ
  have _ := isProbabilityMeasure_jumpMeasure hpG
  have h2 := memLp_id_jumpMeasure_gaussianFundSol hv μ 2
  refine Complex.ofReal_injective ?_
  have hΔ := laplacian_measureMfgFourier_zero h2
  rw [integral_norm_sq_jumpMeasure hpG] at hΔ
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun ω ↦
    Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * (v : ℂ) - Complex.I * (⟪ω, μ⟫_ℝ : ℂ))
  have hfun : measureMfgFourier (jumpMeasure (gaussianFundSol n v μ)) = f :=
    funext (measureMfgFourier_gaussianFundSol hv μ)
  let Dϕ : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) := fun ω ↦
    -(v : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ ω) -
      Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ μ)
  have hfd : ∀ ω, HasFDerivAt f (f ω • Dϕ ω) ω := fun ω ↦ by
    have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        -(1 / 2 : ℂ) * (‖y‖ ^ 2 : ℂ) * (v : ℂ))
        (-(v : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ ω)) ω := by
      refine ((hasFDerivAt_complex_norm_sq ω).const_mul (-(1 / 2 : ℂ) * (v : ℂ))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring)
        |>.congr_fderiv ?_)
      ext u; simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        innerSL_apply_apply, smul_eq_mul]; push_cast; ring
    let Lμ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
      Complex.I • (Complex.ofRealCLM ∘L innerSL ℝ μ)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.I * (⟪y, μ⟫_ℝ : ℂ)) Lμ ω := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Complex.I * (⟪y, μ⟫_ℝ : ℂ)) = ⇑Lμ from
        funext fun y ↦ by simp [Lμ, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm μ y]]
      exact Lμ.hasFDerivAt
    exact (hq.sub hlin).cexp
  have hfd_eq : fderiv ℝ f = fun ω ↦ f ω • Dϕ ω := funext fun ω ↦ (hfd ω).fderiv
  have hf_cd : ContDiff ℝ 2 f := by
    rw [← hfun]; exact contDiff_measureMfgFourier (by simpa using h2)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) 0 :=
    (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero 0
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hΔf : Δ f 0 = -((n : ℝ) * v + ‖μ‖ ^ 2 : ℂ) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff]
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) 0 (b i) =
          -(v : ℂ) - (⟪μ, b i⟫_ℝ : ℂ) ^ 2 := fun i ↦ by
      let Li : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
        -(v : ℂ) • (Complex.ofRealCLM ∘L innerSL ℝ (b i))
      have h2 : HasFDerivAt (fun ω ↦ Dϕ ω (b i)) Li 0 := by
        rw [show (fun ω ↦ Dϕ ω (b i)) = fun ω ↦ Li ω - Complex.I * (⟪μ, b i⟫_ℝ : ℂ) from
          funext fun ω ↦ by simp [Dϕ, Li, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm ω (b i)]]
        exact Li.hasFDerivAt.sub_const _
      have hmul : HasFDerivAt (fun ω ↦ fderiv ℝ f ω (b i))
          (f 0 • Li + Dϕ 0 (b i) • (f 0 • Dϕ 0)) 0 := by
        rw [show (fun ω ↦ fderiv ℝ f ω (b i)) = fun ω ↦ f ω * Dϕ ω (b i) from
          funext fun ω ↦ by rw [hfd_eq, smul_apply, smul_eq_mul]]
        exact ((hfd 0).mul h2).congr_fderiv (by ext w; simp [smul_eq_mul])
      rw [hmul.fderiv, show f 0 = 1 by simp [f]]
      simp only [add_apply, one_smul, smul_apply, Li, Dϕ, sub_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        smul_eq_mul, inner_zero_left, Complex.ofReal_zero, mul_zero, zero_sub,
        real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow, Complex.ofReal_one,
        mul_one]
      have hsqI : (-(Complex.I * (⟪μ, b i⟫_ℝ : ℂ))) * (-(Complex.I * (⟪μ, b i⟫_ℝ : ℂ))) =
          -(⟪μ, b i⟫_ℝ : ℂ) ^ 2 := by
        calc (-(Complex.I * (⟪μ, b i⟫_ℝ : ℂ))) * (-(Complex.I * (⟪μ, b i⟫_ℝ : ℂ)))
            = Complex.I ^ 2 * (⟪μ, b i⟫_ℝ : ℂ) ^ 2 := by ring
          _ = -(⟪μ, b i⟫_ℝ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      rw [hsqI]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
      b.sum_sq_inner_left μ]
    push_cast; ring
  rw [hfun, hΔf] at hΔ
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    at hΔ ⊢
  linear_combination hΔ

/-- Gaussian/Dirac uniqueness for `lam = 0`: under `IsBoundedRiccatiCond A B T` and
`IsJumpDensity p`, for `0 < n` and `t ∈ Set.Icc 0 T`, any probability measure `ν` with
`measureMfgFourier ν = fundCharFun A B p δ 0 t` satisfies either `fundVar A p δ 0 t = 0` with
`ν = Measure.dirac (fundMean A B p 0 t)` or `0 < fundVar A p δ 0 t` with
`ν = jumpMeasure (gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t))`. -/
theorem eq_gaussianMeasure_or_dirac_of_measureMfgFourier_eq_fundCharFun {n : ℕ} (hn : 0 < n)
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] (hν : ∀ ω, measureMfgFourier ν ω = fundCharFun A B p δ 0 t ω) :
    (fundVar A p δ 0 t = 0 ∧ ν = Measure.dirac (fundMean A B p 0 t)) ∨
      (0 < fundVar A p δ 0 t ∧
        ν = jumpMeasure (gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t))) := by
  have hnonneg : 0 ≤ fundVar A p δ 0 t :=
    fundVar_nonneg (by rw [zero_mul, add_zero]; positivity) ht.1
  rcases hnonneg.eq_or_lt with hV0 | hVpos
  · refine Or.inl ⟨hV0.symm, Measure.ext_of_charFun (funext fun ω ↦ ?_)⟩
    have h1 := hν (-ω)
    rw [measureMfgFourier_apply, neg_neg, fundCharFun_zero_lam_eq hn hcond hp ht, ← hV0] at h1
    rw [h1, MeasureTheory.charFun_dirac]; simp [real_inner_comm ω, mul_comm Complex.I]
  · refine Or.inr ⟨hVpos, ?_⟩
    have hv_pos : 0 < fundVar A p δ 0 t / n := div_pos hVpos (Nat.cast_pos.mpr hn)
    have _ := isProbabilityMeasure_jumpMeasure
      (isJumpDensity_gaussianFundSol hv_pos (fundMean A B p 0 t))
    refine Measure.ext_of_charFun (funext fun ω ↦ ?_)
    have h1 := hν (-ω)
    have h2 := measureMfgFourier_gaussianFundSol hv_pos (fundMean A B p 0 t) (-ω)
    rw [measureMfgFourier_apply, neg_neg, fundCharFun_zero_lam_eq hn hcond hp ht] at h1
    rw [measureMfgFourier_apply, neg_neg] at h2; exact h1.trans h2.symm

/-- Pure-diffusion moment determinacy for `lam = 0`: under `IsBoundedRiccatiCond A B T` and
`IsJumpDensity p`, for `0 < n` and `t ∈ Set.Icc 0 T`, any probability measure `ν` with
`measureMfgFourier ν = fundCharFun A B p δ 0 t` satisfies `MemLp id k ν` for every `k : ℕ`, and
each multilinear moment `∫ y, ∏ i : Fin k, ⟪y, v i⟫_ℝ ∂ν` is given by `Complex.I ^ k` times
`iteratedFDeriv ℝ k` at `0` of the Gaussian characteristic function determined by
`fundVar A p δ 0 t / n` and `fundMean A B p 0 t`. -/
theorem integral_prod_inner_eq_of_measureMfgFourier_eq_fundCharFun {n : ℕ} (hn : 0 < n)
    {A : ℝ → ℝ} {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure ν] (hν : ∀ ω, measureMfgFourier ν ω = fundCharFun A B p δ 0 t ω)
    (k : ℕ) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    MemLp id k ν ∧
      ((∫ y, ∏ i : Fin k, ⟪y, v i⟫_ℝ ∂ν : ℝ) : ℂ) =
        Complex.I ^ k * iteratedFDeriv ℝ k (fun ω ↦
          Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * ((fundVar A p δ 0 t / n : ℝ) : ℂ) -
            Complex.I * (⟪ω, fundMean A B p 0 t⟫_ℝ : ℂ))) 0 v := by
  have hmem : MemLp id k ν := by
    rcases eq_gaussianMeasure_or_dirac_of_measureMfgFourier_eq_fundCharFun hn hcond hp ht hν with
      ⟨_, rfl⟩ | ⟨hVpos, rfl⟩
    · exact memLp_dirac (by simp)
    · exact memLp_id_jumpMeasure_gaussianFundSol (div_pos hVpos (Nat.cast_pos.mpr hn)) _ k
  refine ⟨hmem, ?_⟩
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun ω ↦
    Complex.exp (-(1 / 2 : ℂ) * (‖ω‖ ^ 2 : ℂ) * ((fundVar A p δ 0 t / n : ℝ) : ℂ) -
      Complex.I * (⟪ω, fundMean A B p 0 t⟫_ℝ : ℂ))
  have h_cf_eq : MeasureTheory.charFun ν =
      f ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
    ext ω; have h1 := hν (-ω)
    rw [measureMfgFourier_apply, neg_neg, fundCharFun_zero_lam_eq hn hcond hp ht] at h1; exact h1
  have hf_cd : ContDiff ℝ k f := by
    rw [show f = fun ω ↦ MeasureTheory.charFun ν (-ω) from funext fun ω ↦ by
      have h1 := hν ω; rw [measureMfgFourier_apply, fundCharFun_zero_lam_eq hn hcond hp ht] at h1
      exact h1.symm]
    exact (MeasureTheory.contDiff_charFun (by simpa using hmem)).comp contDiff_neg
  have h_iter := MeasureTheory.iteratedFDeriv_charFun (n := k) (t := 0) (μ := ν)
    (by simpa using hmem) v
  have h_lhs_int : (∫ y, ((∏ i : Fin k, ⟪y, v i⟫_ℝ : ℝ) : ℂ) *
      Complex.exp ((⟪y, 0⟫_ℝ : ℂ) * Complex.I) ∂ν) =
      ((∫ y, ∏ i : Fin k, ⟪y, v i⟫_ℝ ∂ν : ℝ) : ℂ) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((∏ i : Fin k, ⟪y, v i⟫_ℝ : ℝ) : ℂ) * Complex.exp ((⟪y, 0⟫_ℝ : ℂ) * Complex.I)) =
        fun y ↦ ((∏ i : Fin k, ⟪y, v i⟫_ℝ : ℝ) : ℂ) from funext fun y ↦ by simp]
    exact integral_ofReal
  have h_comp : iteratedFDeriv ℝ k (MeasureTheory.charFun ν) 0 v =
      (-1 : ℂ) ^ k * iteratedFDeriv ℝ k f 0 v := by
    rw [h_cf_eq, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf_cd 0 le_rfl]
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_zero]
    change iteratedFDeriv ℝ k f 0 (fun i : Fin k ↦ -(v i)) = _
    rw [show (fun i : Fin k ↦ -(v i)) = fun i ↦ (-1 : ℝ) • v i from funext fun i ↦ by simp,
      ContinuousMultilinearMap.map_smul_univ]; simp [Complex.real_smul]
  rw [h_lhs_int, h_comp] at h_iter
  have hmul := congrArg (fun z : ℂ ↦ (-Complex.I) ^ k * z) h_iter
  rw [← mul_assoc, ← mul_pow, show (-Complex.I) * (-1 : ℂ) = Complex.I by ring,
    ← mul_assoc, ← mul_pow, show (-Complex.I) * Complex.I = 1 by
      rw [neg_mul, Complex.I_mul_I, neg_neg], one_pow, one_mul] at hmul
  exact hmul.symm

end Theorem1Factorization

/-! ### 4. Corollary 1 (`\label{GG}`): Gaussian fundamental solution and KFFP verification -/

section Corollary1Gaussian

/-- Fourier identification for `lam = 0`: under `IsBoundedRiccatiCond A B T` and
`IsJumpDensity p`, for `0 < n`, `t ∈ Set.Icc 0 T`, and `0 < fundVar A p δ 0 t`, the Fourier
transform `mfgFourier` of `gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t)`
equals `fundCharFun A B p δ 0 t`. -/
theorem corollary1_mfgFourier_gaussianFundSol {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ T t : ℝ} (hcond : IsBoundedRiccatiCond A B T) (hp : IsJumpDensity p)
    (ht : t ∈ Set.Icc 0 T) (hv : 0 < fundVar A p δ 0 t) (ω : EuclideanSpace ℝ (Fin n)) :
    mfgFourier (gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t)) ω =
      fundCharFun A B p δ 0 t ω := by
  rw [mfgFourier_gaussianFundSol (div_pos hv (Nat.cast_pos.mpr hn)),
    fundCharFun_zero_lam_eq hn hcond hp ht]

private lemma hasDerivWithinAt_gaussianFundSol_param {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ T t : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hδ : δ ≠ 0) (ht : t ∈ Set.Ioc 0 T) (x : EuclideanSpace ℝ (Fin n)) :
    let v : ℝ → ℝ := fun s ↦ fundVar A p δ 0 s / n
    let μ : ℝ → EuclideanSpace ℝ (Fin n) := fundMean A B p 0
    let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ gaussianFundSol n (v s) (μ s) y
    let v' : ℝ := δ ^ 2 + 4 * A t * v t
    let μ' : EuclideanSpace ℝ (Fin n) := B t + (2 * A t) • μ t
    HasDerivWithinAt (fun s ↦ G s x)
      (G t x * (-(n : ℝ) * v' / (2 * v t) + v' * ‖x - μ t‖ ^ 2 / (2 * v t ^ 2) +
        ⟪x - μ t, μ'⟫_ℝ / v t))
      (Set.Ioc 0 T) t := by
  intro v μ G v' μ'
  have ht_Icc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : 0 < (n : ℝ) * δ ^ 2 + 0 * jumpSecondMoment p := by
    rw [zero_mul, add_zero]; exact mul_pos hn_pos (sq_pos_of_ne_zero hδ)
  have hv_pos_on : ∀ s ∈ Set.Ioc 0 T, 0 < v s := fun s hs ↦
    div_pos (fundVar_pos hA hK_pos hs) hn_pos
  have hvt_pos : 0 < v t := hv_pos_on t ht
  have hv_deriv : HasDerivWithinAt v v' (Set.Ioc 0 T) t := by
    refine (((hasDerivWithinAt_fundVar (n := n) (p := p) (δ := δ) (lam := 0)
      hA ht_Icc).div_const (n : ℝ)).mono Set.Ioc_subset_Icc_self).congr_deriv ?_
    simp only [zero_mul, add_zero, v', v]; field_simp [hn_pos.ne']
  have hμ_deriv : HasDerivWithinAt μ μ' (Set.Ioc 0 T) t := by
    simpa [zero_smul, add_zero, μ', μ] using
      (hasDerivWithinAt_fundMean (p := p) (lam := 0) hA hB ht_Icc).mono Set.Ioc_subset_Icc_self
  have h2πv : 0 < 2 * Real.pi * v t := by positivity
  have hpow : HasDerivWithinAt (fun s ↦ (2 * Real.pi * v s) ^ (-(n : ℝ) / 2))
      ((2 * Real.pi * v' * (-(n : ℝ) / 2)) *
        ((2 * Real.pi * v t) ^ (-(n : ℝ) / 2) / (2 * Real.pi * v t)))
      (Set.Ioc 0 T) t := by
    refine ((hv_deriv.const_mul (2 * Real.pi)).rpow_const (Or.inl h2πv.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one h2πv.ne']
  have hdiff_y : HasDerivWithinAt (fun s ↦ x - μ s) (-μ') (Set.Ioc 0 T) t :=
    ((hasDerivWithinAt_const t (Set.Ioc 0 T) x).sub hμ_deriv).congr_deriv (by rw [zero_sub])
  have hnorm_sq : HasDerivWithinAt (fun s ↦ ‖x - μ s‖ ^ 2)
      (-2 * ⟪x - μ t, μ'⟫_ℝ) (Set.Ioc 0 T) t := by
    rw [show (fun s ↦ ‖x - μ s‖ ^ 2) = fun s ↦ ⟪x - μ s, x - μ s⟫_ℝ from
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    refine (hdiff_y.inner ℝ hdiff_y).congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, real_inner_comm (μ') (x - μ t)]; ring
  have hexp_arg : HasDerivWithinAt (fun s ↦ -‖x - μ s‖ ^ 2 / (2 * v s))
      (⟪x - μ t, μ'⟫_ℝ / v t + v' * ‖x - μ t‖ ^ 2 / (2 * v t ^ 2)) (Set.Ioc 0 T) t := by
    have hneg_norm : HasDerivWithinAt (fun s ↦ -‖x - μ s‖ ^ 2)
        (-(-2 * ⟪x - μ t, μ'⟫_ℝ)) (Set.Ioc 0 T) t := hnorm_sq.neg
    refine (hneg_norm.div (hv_deriv.const_mul 2) (by positivity)).congr_deriv ?_
    field_simp [hvt_pos.ne']; ring
  have heq_G : Set.EqOn (fun s ↦ G s x)
      (fun s ↦ (2 * Real.pi * v s) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - μ s‖ ^ 2 / (2 * v s)))
      (Set.Ioc 0 T) := fun s hs ↦ by
    have hvs : 0 < v s := hv_pos_on s hs
    dsimp only [G]; rw [gaussianFundSol_eq_heatKernel hvs, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin, show 4 * Real.pi * (v s / 2) = 2 * Real.pi * v s by ring,
      show 4 * (v s / 2) = 2 * v s by ring]
  refine ((hpow.mul hexp_arg.exp).congr (fun s hs ↦ heq_G hs) (heq_G ht)).congr_deriv ?_
  have hGt : G t x = (2 * Real.pi * v t) ^ (-(n : ℝ) / 2) *
      Real.exp (-‖x - μ t‖ ^ 2 / (2 * v t)) := heq_G ht
  rw [hGt]; field_simp [Real.pi_ne_zero, hvt_pos.ne']; ring

/-- Quadratic-drift KFFP verification for `lam = 0`: for `0 < n`, `δ ≠ 0`, `IsJumpDensity p`,
and `A`, `B` continuous on `Set.Icc 0 T`, the Gaussian density
`t x ↦ gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t) x` satisfies
`IsQuadDriftKFFPSolOn A B p δ 0 (Set.Ioc 0 T)`. -/
theorem corollary1_gaussianFundSol_isQuadDriftKFFPSolOn {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) → ℝ} {δ T : ℝ}
    (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (hδ : δ ≠ 0) :
    IsQuadDriftKFFPSolOn A B p δ 0 (Set.Ioc 0 T)
      (fun t x ↦ gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t) x) := by
  rw [isQuadDriftKFFPSolOn_iff]
  let v : ℝ → ℝ := fun s ↦ fundVar A p δ 0 s / n
  let μ : ℝ → EuclideanSpace ℝ (Fin n) := fundMean A B p 0
  let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ gaussianFundSol n (v s) (μ s) y
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_pos : 0 < (n : ℝ) * δ ^ 2 + 0 * jumpSecondMoment p := by
    rw [zero_mul, add_zero]; exact mul_pos hn_pos (sq_pos_of_ne_zero hδ)
  intro t ht
  have hvt : 0 < v t := div_pos (fundVar_pos hA hK_pos ht) hn_pos
  have hGt_eq : G t = fun y ↦ TauCeti.heatKernel (v t / 2) (y - μ t) :=
    funext (gaussianFundSol_eq_heatKernel hvt (μ t))
  have hcm : ContDiff ℝ 2 (G t) := by
    rw [hGt_eq]
    exact (TauCeti.contDiff_heatKernel (v t / 2)).comp (contDiff_id.sub contDiff_const)
  refine ⟨hcm, fun x ↦ ⟨?_, ?_⟩⟩
  · set K₀ : ℝ :=
      (4 * Real.pi * (v t / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)
    refine (hp.integrable.const_mul K₀).mono ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · exact ((hcm.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hp.integrable.aestronglyMeasurable
    · have hKxz_le : G t (x - z) ≤ K₀ := by
        rw [hGt_eq]; exact TauCeti.heatKernel_le (half_pos hvt) (x - z - μ t)
      have hGx_nn : 0 ≤ G t (x - z) := (gaussianFundSol_pos hvt (μ t) (x - z)).le
      rw [Real.norm_of_nonneg (mul_nonneg hGx_nn (hp.nonneg z)),
        Real.norm_of_nonneg (mul_nonneg (by positivity) (hp.nonneg z))]
      exact mul_le_mul_of_nonneg_right hKxz_le (hp.nonneg z)
  · have hdt := hasDerivWithinAt_gaussianFundSol_param (p := p) hn hA hB hδ ht x
    have hgrad : ∇ (G t) x = (-1 / v t * G t x) • (x - μ t) := by
      have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y - μ t‖ ^ 2 / (2 * v t))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ((-1 / v t) • (x - μ t))) x := by
        have hsub_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - μ t)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
          (hasFDerivAt_id x).sub_const (μ t)
        have hns := ((hasStrictFDerivAt_norm_sq (x - μ t)).hasFDerivAt.comp x
          hsub_d).const_mul (-1 / (2 * v t))
        refine (hns.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [Function.comp_def]; ring)).congr_fderiv ?_
        ext w
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
          smul_eq_mul]; field_simp [hvt.ne']; ring
      have hfull : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
            (Real.sqrt (2 * Real.pi * v t))⁻¹ ^ n * Real.exp (-‖y - μ t‖ ^ 2 / (2 * v t)))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            ((-1 / v t * G t x) • (x - μ t))) x := by
        refine ((HasFDerivAt.exp harg).const_mul _).congr_fderiv ?_
        ext w; simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
          real_inner_smul_left, G, gaussianFundSol_apply]; ring
      exact (hasGradientAt_iff_hasFDerivAt.mpr
        (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
          simp [G, gaussianFundSol_apply]))).gradient
    have hΔ : Δ (G t) x = (‖x - μ t‖ ^ 2 / v t ^ 2 - (n : ℝ) / v t) * G t x := by
      have hΔ_eq : Δ (G t) x =
          Δ (TauCeti.heatKernel (v t / 2) : EuclideanSpace ℝ (Fin n) → ℝ) (x - μ t) := by
        rw [hGt_eq]; simpa [sub_eq_add_neg] using congrFun (TauCeti.laplacian_comp_add_right
          (TauCeti.heatKernel (v t / 2) : EuclideanSpace ℝ (Fin n) → ℝ) (-μ t)) x
      rw [hΔ_eq, TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin,
        ← gaussianFundSol_eq_heatKernel hvt (μ t) x]; field_simp [hvt.ne']; ring
    refine hdt.congr_deriv ?_
    have hx_split : (2 * A t) • x + B t = (2 * A t) • (x - μ t) + (B t + (2 * A t) • μ t) := by
      rw [smul_sub]; abel
    dsimp only [v, μ, G] at hgrad hΔ hx_split ⊢
    rw [hΔ, hgrad, hx_split]
    simp only [zero_mul, add_zero, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (fundMean A B p 0 t) (x - fundMean A B p 0 t),
      real_inner_comm (B t) (x - fundMean A B p 0 t)]
    have hvt' : fundVar A p δ 0 t ≠ 0 := (fundVar_pos hA hK_pos ht).ne'
    field_simp [hn_pos.ne', hvt']; ring

/-- Classical divergence-form KFFP verification for `lam = 0`: for `0 < n`, `δ ≠ 0`,
`IsJumpDensity p`, any `C : ℝ → ℝ`, and `A`, `B` continuous on `Set.Icc 0 T`, the
Gaussian density `t x ↦ gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t) x`
satisfies `IsClassicalKFFPSolOn (quadValueFun A B C) p δ 0 (Set.Ioc 0 T)`. -/
theorem corollary1_gaussianFundSol_isClassicalKFFPSolOn {n : ℕ} (hn : 0 < n) {A : ℝ → ℝ}
    {B : ℝ → EuclideanSpace ℝ (Fin n)} (C : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin n) → ℝ}
    {δ T : ℝ} (hA : ContinuousOn A (Set.Icc 0 T)) (hB : ContinuousOn B (Set.Icc 0 T))
    (hp : IsJumpDensity p) (hδ : δ ≠ 0) :
    IsClassicalKFFPSolOn (quadValueFun A B C) p δ 0 (Set.Ioc 0 T)
      (fun t x ↦ gaussianFundSol n (fundVar A p δ 0 t / n) (fundMean A B p 0 t) x) :=
  (isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn A B C p δ 0 (Set.Ioc 0 T) _).mpr
    (corollary1_gaussianFundSol_isQuadDriftKFFPSolOn hn hA hB hp hδ)

/-- For `0 < v`, the isotropic Gaussian density `gaussianFundSol n v μ` attains its global
maximum at its mean `μ`. -/
theorem gaussianFundSol_le_at_mean {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ x : EuclideanSpace ℝ (Fin n)) :
    gaussianFundSol n v μ x ≤ gaussianFundSol n v μ μ := by
  rw [gaussianFundSol_apply, gaussianFundSol_apply, sub_self, norm_zero, zero_pow two_ne_zero,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

/-- Equality `gaussianFundSol n v μ x = gaussianFundSol n v μ μ` holds iff `x = μ` (`0 < v`). -/
theorem gaussianFundSol_eq_at_mean_iff {n : ℕ} {v : ℝ} (hv : 0 < v)
    (μ x : EuclideanSpace ℝ (Fin n)) :
    gaussianFundSol n v μ x = gaussianFundSol n v μ μ ↔ x = μ := by
  rw [gaussianFundSol_apply, gaussianFundSol_apply, sub_self, norm_zero, zero_pow two_ne_zero,
    neg_zero, zero_div, Real.exp_zero, mul_one]
  have hpref : (Real.sqrt (2 * Real.pi * v))⁻¹ ^ n ≠ 0 := by positivity
  rw [mul_eq_left₀ hpref, Real.exp_eq_one_iff, div_eq_zero_iff, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.resolve_right (by positivity), fun h ↦ Or.inl h⟩

end Corollary1Gaussian

/-! ### 5. Jump-diffusion density maximizer vs. expectation -/

section Section8JumpDiffusion

private def e₀₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private def posPowExp (k : ℕ) (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 < z 0 then (z 0) ^ k * Real.exp (-z 0) else 0

private def gammaConv (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (TauCeti.heatKernel (1 / 2 : ℝ) ⋆ posPowExp 1) x

private lemma gammaConv_def : gammaConv = TauCeti.heatKernel (1 / 2 : ℝ) ⋆ posPowExp 1 := rfl

private def finOneEquivReal : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma mp_finOne : MeasurePreserving finOneEquivReal volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma integral_finOne_ite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : (∫ x : EuclideanSpace ℝ (Fin 1), if 0 < x 0 then g (x 0) else 0) =
      ∫ r in Set.Ioi (0 : ℝ), g r := by
  rw [← mp_finOne.integral_comp', ← MeasureTheory.integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ by
    simp [finOneEquivReal, Set.indicator_apply])

private lemma integrable_finOne_ite {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : IntegrableOn g (Set.Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ if 0 < x 0 then g (x 0) else 0) := by
  rw [← mp_finOne.integrable_comp_emb finOneEquivReal.measurableEmbedding]
  exact ((integrable_indicator_iff measurableSet_Ioi).mpr hg).congr
    (Filter.Eventually.of_forall fun r ↦ by simp [finOneEquivReal, Set.indicator_apply])

private lemma integrableOn_pow_exp (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * Real.exp (-r)) (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := k)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one).congr_fun
    (fun r _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi

private lemma integral_Ioi_pow_exp :
    ∀ k : ℕ, (∫ r in Set.Ioi (0 : ℝ), r ^ k * Real.exp (-r)) = (Nat.factorial k : ℝ)
  | 0 => by
    simpa [Real.exp_zero] using integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
      (m := (0 : ℝ)) (f := fun r ↦ -Real.exp (-r)) (f' := fun r ↦ (r ^ 0 : ℝ) * Real.exp (-r))
      (fun r _ ↦ ((hasDerivAt_id r).neg.exp.fun_neg).congr_deriv (by simp))
      (integrableOn_pow_exp 0)
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).neg)
  | k + 1 => by
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun s : ℝ ↦ -(s ^ (k + 1) * Real.exp (-s)))
      (f' := fun r ↦ -(k + 1 : ℝ) * (r ^ k * Real.exp (-r)) + r ^ (k + 1) * Real.exp (-r))
      (fun r _ ↦ (((hasDerivAt_pow (k + 1) r).mul ((hasDerivAt_id r).neg.exp)).fun_neg).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; push_cast; ring))
      (((integrableOn_pow_exp k).const_mul _).add (integrableOn_pow_exp (k + 1)))
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).neg)
    rw [integral_add ((integrableOn_pow_exp k).const_mul _) (integrableOn_pow_exp (k + 1)),
      integral_const_mul, integral_Ioi_pow_exp k] at h0
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, neg_zero, sub_zero] at h0
    rw [Nat.factorial_succ]; push_cast; linarith

private lemma posPowExp_norm_le {k : ℕ} (hk : k ≤ 1) (z : EuclideanSpace ℝ (Fin 1)) :
    ‖posPowExp k z‖ ≤ 1 := by
  dsimp only [posPowExp]; split_ifs with hz
  · have hpow : (z 0) ^ k ≤ Real.exp (z 0) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · simpa using Real.one_le_exp hz.le
      · linarith [Real.add_one_le_exp (z 0)]
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hz.le k) (Real.exp_pos _).le)]
    calc (z 0) ^ k * Real.exp (-z 0) ≤ Real.exp (z 0) * Real.exp (-z 0) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 1 := by simp [← Real.exp_add]
  · simp

private lemma isJumpDensity_posPowExp {k : ℕ} (hk : k ≤ 1) : IsJumpDensity (posPowExp k) := by
  refine ⟨fun z ↦ ?_, integrable_finOne_ite (integrableOn_pow_exp k), ?_, ?_⟩
  · dsimp only [posPowExp]; split_ifs with hz <;> positivity
  · dsimp only [posPowExp]; rw [integral_finOne_ite (fun r ↦ r ^ k * Real.exp (-r)),
      integral_Ioi_pow_exp]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> norm_num
  · rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 * posPowExp k z) =
        fun z ↦ if 0 < z 0 then (z 0) ^ (k + 2) * Real.exp (-z 0) else 0 by
      ext z; dsimp only [posPowExp]; simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]; split_ifs <;> ring]
    exact integrable_finOne_ite (integrableOn_pow_exp (k + 2))

private lemma jumpFirstMoment_posPowExp (k : ℕ) :
    jumpFirstMoment (posPowExp k) = (Nat.factorial (k + 1) : ℝ) • e₀₁ := by
  rw [jumpFirstMoment_eq_integral, show (fun z : EuclideanSpace ℝ (Fin 1) ↦ posPowExp k z • z) =
      fun z ↦ if 0 < z 0 then ((z 0) ^ (k + 1) * Real.exp (-z 0)) • e₀₁ else 0 by
    ext z i; fin_cases i; dsimp only [posPowExp]; split_ifs <;> simp [e₀₁]; ring,
    integral_finOne_ite (fun r ↦ (r ^ (k + 1) * Real.exp (-r)) • e₀₁),
    integral_smul_const, integral_Ioi_pow_exp]

private lemma posPowExp1_conv_0 (y : EuclideanSpace ℝ (Fin 1)) :
    (posPowExp 1 ⋆ posPowExp 0) y = (1 / 2 : ℝ) * posPowExp 2 y := by
  rw [convolution_def, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
      ContinuousLinearMap.lsmul ℝ ℝ (posPowExp 1 z) (posPowExp 0 (y - z))) =
      fun z ↦ if 0 < z 0 ∧ z 0 < y 0 then z 0 * Real.exp (-y 0) else 0 by
    ext z; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, posPowExp, PiLp.sub_apply,
      pow_one, pow_zero, one_mul]
    have hyz' : z 0 < y 0 ↔ 0 < y 0 - z 0 := sub_pos.symm
    by_cases hz : 0 < z 0 <;> by_cases hyz : 0 < y 0 - z 0 <;>
      simp only [hz, hyz, hyz', ↓reduceIte, mul_zero, zero_mul, and_self, true_and, false_and]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring, ← mp_finOne.integral_comp']
  simp_rw [show ∀ r : ℝ, (finOneEquivReal r) 0 = r from fun r ↦ by simp [finOneEquivReal]]
  dsimp only [posPowExp]; split_ifs with hy
  · rw [show (fun r : ℝ ↦ if 0 < r ∧ r < y 0 then r * Real.exp (-y 0) else 0) =
        Set.indicator (Set.Ioo 0 (y 0)) (fun r ↦ r * Real.exp (-y 0)) by
      ext r; simp [Set.indicator_apply, Set.mem_Ioo],
      MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_mul_const, integral_id]; ring
  · rw [show (fun r : ℝ ↦ if 0 < r ∧ r < y 0 then r * Real.exp (-y 0) else 0) = fun _ ↦ 0 from
      funext fun r ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2) hy,
      integral_zero, mul_zero]

private lemma heatKernel_half_le_one (y : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.heatKernel (1 / 2 : ℝ) y ≤ 1 :=
  (TauCeti.heatKernel_le (by norm_num) y).trans (by
    rw [finrank_euclideanSpace_fin, Nat.cast_one,
      show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num))

private lemma contDiff_gammaConv : ContDiff ℝ (⊤ : ℕ∞) gammaConv :=
  TauCeti.contDiff_heatKernel_convolution (by norm_num)
    (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl))

private lemma isJumpDensity_gammaConv : IsJumpDensity gammaConv := by
  have hK := isJumpDensity_heatKernel_half 1
  have hm₀ := isJumpDensity_posPowExp (k := 1) le_rfl
  have hnn : ∀ x, 0 ≤ gammaConv x := fun x ↦ integral_nonneg fun y ↦
    mul_nonneg (hK.nonneg y) (hm₀.nonneg (x - y))
  refine ⟨hnn, hK.integrable.integrable_convolution _ hm₀.integrable, ?_, ?_⟩
  · rw [gammaConv_def, MeasureTheory.integral_convolution _ hK.integrable hm₀.integrable,
      hK.integral_eq_one, hm₀.integral_eq_one]; simp [ContinuousLinearMap.lsmul_apply]
  · refine (((hK.integrable_norm_sq_mul.integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hm₀.integrable).const_mul (2 : ℝ)).add
      ((hK.integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        hm₀.integrable_norm_sq_mul).const_mul (2 : ℝ))).mono
      ((continuous_norm.pow 2).mul contDiff_gammaConv.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 := convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ)
      hK.integrable_norm_sq_mul hm₀.integrable.aestronglyMeasurable
      (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl)) x
    have h2 := convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.lsmul ℝ ℝ)
      (TauCeti.contDiff_heatKernel (k := ⊤) (1 / 2 : ℝ)).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hK.nonneg y)]; exact heatKernel_half_le_one y)
      hm₀.integrable_norm_sq_mul x
    have hpt : ‖x‖ ^ 2 * gammaConv x ≤
        2 * ((fun y ↦ ‖y‖ ^ 2 * TauCeti.heatKernel (1 / 2 : ℝ) y) ⋆ posPowExp 1) x +
          2 * (TauCeti.heatKernel (1 / 2 : ℝ) ⋆ (fun u ↦ ‖u‖ ^ 2 * posPowExp 1 u)) x := by
      dsimp only [gammaConv]; rw [convolution_def, ← integral_const_mul, convolution_def,
        convolution_def, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1.const_mul (2 : ℝ)) (h2.const_mul (2 : ℝ))]
      refine integral_mono ((convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousLinearMap.lsmul ℝ ℝ) hK.integrable hm₀.integrable.aestronglyMeasurable
        (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl)) x).const_mul _)
        ((h1.const_mul (2 : ℝ)).add (h2.const_mul (2 : ℝ))) fun y ↦ ?_
      have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa [add_sub_cancel] using norm_add_le y (x - y)
      have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
        nlinarith [norm_nonneg x, sq_nonneg (‖y‖ - ‖x - y‖)]
      dsimp only [Pi.add_apply]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (hK.nonneg y) (hm₀.nonneg (x - y))]
    have hnnx : 0 ≤ ‖x‖ ^ 2 * gammaConv x := mul_nonneg (sq_nonneg _) (hnn x)
    dsimp only [Pi.add_apply]; rwa [Real.norm_of_nonneg hnnx, Real.norm_of_nonneg (hnnx.trans hpt)]

private lemma jumpFirstMoment_gammaConv : jumpFirstMoment gammaConv = (2 : ℝ) • e₀₁ := by
  have hK := isJumpDensity_heatKernel_half 1
  have hm₀ := isJumpDensity_posPowExp (k := 1) le_rfl
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin 1), gammaConv x • x =
      (posPowExp 1 ⋆ (fun y ↦ TauCeti.heatKernel (1 / 2 : ℝ) y • y)) x +
        (TauCeti.heatKernel (1 / 2 : ℝ) ⋆ (fun u ↦ posPowExp 1 u • u)) x := fun x ↦ by
    have h1 : Integrable (fun y ↦ posPowExp 1 (x - y) • (TauCeti.heatKernel (1 / 2 : ℝ) y • y)) :=
      hK.integrable_smul.mono ((hm₀.integrable.comp_sub_left x).aestronglyMeasurable.smul
        hK.integrable_smul.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (posPowExp_norm_le le_rfl _))
    have h2 : Integrable (fun y ↦
        TauCeti.heatKernel (1 / 2 : ℝ) y • (posPowExp 1 (x - y) • (x - y))) :=
      (hm₀.integrable_smul.comp_sub_left x).mono ((TauCeti.contDiff_heatKernel (k := ⊤)
        (1 / 2 : ℝ)).continuous.aestronglyMeasurable.smul
        (hm₀.integrable_smul.comp_sub_left x).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hK.nonneg y)]
          exact mul_le_of_le_one_left (norm_nonneg _) (heatKernel_half_le_one y))
    have hconv1 : (posPowExp 1 ⋆ (fun y ↦ TauCeti.heatKernel (1 / 2 : ℝ) y • y)) x =
        ∫ y, posPowExp 1 (x - y) • (TauCeti.heatKernel (1 / 2 : ℝ) y • y) := by
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun y ↦ posPowExp 1 (x - y) • (TauCeti.heatKernel (1 / 2 : ℝ) y • y)) volume x
      simp only [sub_sub_cancel] at hsub; rw [convolution_def, ← hsub]; rfl
    dsimp only [gammaConv]; rw [convolution_def, ← integral_smul_const, hconv1, convolution_def]
    simp_rw [ContinuousLinearMap.lsmul_apply]; rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [smul_eq_mul, show (TauCeti.heatKernel (1 / 2 : ℝ) y * posPowExp 1 (x - y)) • x =
      (TauCeti.heatKernel (1 / 2 : ℝ) y * posPowExp 1 (x - y)) • (y + (x - y)) by
      rw [add_sub_cancel], smul_add]; congr 1 <;> [rw [mul_comm, mul_smul]; rw [mul_smul]]
  rw [jumpFirstMoment_eq_integral, funext hsplit,
    integral_add (hm₀.integrable.integrable_convolution _ hK.integrable_smul)
      (hK.integrable.integrable_convolution _ hm₀.integrable_smul),
    MeasureTheory.integral_convolution _ hm₀.integrable hK.integrable_smul,
    MeasureTheory.integral_convolution _ hK.integrable hm₀.integrable_smul,
    hm₀.integral_eq_one, hK.integral_eq_one]
  change (1 : ℝ) • jumpFirstMoment (TauCeti.heatKernel (1 / 2 : ℝ)) +
    (1 : ℝ) • jumpFirstMoment (posPowExp 1) = _
  rw [jumpFirstMoment_heatKernel_half 1, jumpFirstMoment_posPowExp]; simp

private lemma convolution_posPowExp (Φ : EuclideanSpace ℝ (Fin 1) → ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (Φ ⋆ posPowExp k) x = ∫ r in Set.Ioi (0 : ℝ), Φ (x - r • e₀₁) * (r ^ k * Real.exp (-r)) := by
  rw [convolution_def]; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ Φ (x - y) * posPowExp k y) volume x
  simp only [sub_sub_cancel] at hsub
  rw [hsub, show (fun y : EuclideanSpace ℝ (Fin 1) ↦ Φ (x - y) * posPowExp k y) =
      fun y ↦ if 0 < y 0 then Φ (x - (y 0) • e₀₁) * ((y 0) ^ k * Real.exp (-y 0)) else 0 by
    ext y; dsimp only [posPowExp]; split_ifs
    · rw [show Φ (x - y) = Φ (x - (y 0) • e₀₁) from
        congrArg (fun u ↦ Φ (x - u)) (by ext i; fin_cases i; simp [e₀₁])]
    · simp, integral_finOne_ite (fun r ↦ Φ (x - r • e₀₁) * (r ^ k * Real.exp (-r)))]

private lemma hasFDerivAt_heatKernel_half (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (TauCeti.heatKernel (1 / 2 : ℝ))
      (-TauCeti.heatKernel (1 / 2 : ℝ) z • innerSL ℝ z) z := by
  set c := (4 * Real.pi * (1 / 2 : ℝ)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / 2)
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -‖y‖ ^ 2 / (4 * (1 / 2 : ℝ)))
      (-(1 : ℝ) • innerSL ℝ z) z :=
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (-1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only; ring) |>.congr_fderiv
      (by ext v; simp [nsmul_eq_mul]; ring)
  rw [show TauCeti.heatKernel (1 / 2 : ℝ) = fun y : EuclideanSpace ℝ (Fin 1) ↦
    c * Real.exp (-‖y‖ ^ 2 / (4 * (1 / 2 : ℝ))) from funext (TauCeti.heatKernel_apply _)]
  refine (harg.exp.const_mul c).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, neg_smul, one_smul, neg_apply]; ring

private lemma fderiv_gammaConv_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ gammaConv x v = ∫ r in Set.Ioi (0 : ℝ),
      -(x 0 - r) * v 0 * TauCeti.heatKernel (1 / 2 : ℝ) (x - r • e₀₁) * (r * Real.exp (-r)) := by
  have hm₀ := isJumpDensity_posPowExp (k := 1) le_rfl
  have hint : Integrable fun z : EuclideanSpace ℝ (Fin 1) ↦
      (iteratedFDeriv ℝ 1 (TauCeti.heatKernel (1 / 2 : ℝ)) z).smulRight (posPowExp 1 (x - z)) := by
    simpa only [ConvolutionExistsAt, ContinuousMultilinearMap.smulRightL_apply] using
      convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 1)) ℝ)
        (TauCeti.integrable_iteratedFDeriv_heatKernel (E := EuclideanSpace ℝ (Fin 1))
          (by norm_num) 1) hm₀.integrable.aestronglyMeasurable
        (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl)) x
  rw [← iteratedFDeriv_one_apply (fun _ : Fin 1 ↦ v), gammaConv_def,
    TauCeti.iteratedFDeriv_heatKernel_convolution (E := EuclideanSpace ℝ (Fin 1)) (by norm_num)
      hm₀.integrable.aestronglyMeasurable
      (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl)) 1 x,
    ContinuousMultilinearMap.integral_apply hint,
    show (∫ z : EuclideanSpace ℝ (Fin 1), ((iteratedFDeriv ℝ 1 (TauCeti.heatKernel (1 / 2 : ℝ))
      z).smulRight (posPowExp 1 (x - z))) (fun _ ↦ v)) =
      ((fun z ↦ -TauCeti.heatKernel (1 / 2 : ℝ) z * ⟪z, v⟫_ℝ) ⋆ posPowExp 1) x by
    rw [convolution_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply,
      (hasFDerivAt_heatKernel_half z).fderiv]
    simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm], convolution_posPowExp]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hin : ⟪x - r • e₀₁, v⟫_ℝ = (x 0 - r) * v 0 := by simp [e₀₁, PiLp.inner_apply, mul_comm]
  rw [hin]; ring

private lemma integrableOn_heatKernel_pow_exp (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    IntegrableOn (fun r : ℝ ↦
      TauCeti.heatKernel (1 / 2 : ℝ) (x - r • e₀₁) * (r ^ k * Real.exp (-r))) (Set.Ioi 0) :=
  Integrable.mono (integrableOn_pow_exp k) (((TauCeti.contDiff_heatKernel (k := ⊤)
    (1 / 2 : ℝ)).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))).mul
    ((continuous_pow k).mul (Real.continuous_exp.comp continuous_id.neg))).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr_nn : 0 ≤ r ^ k * Real.exp (-r) :=
          mul_nonneg (pow_nonneg hr.le k) (Real.exp_pos _).le
        rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le hr_nn),
          Real.norm_of_nonneg hr_nn]; exact mul_le_of_le_one_left hr_nn (heatKernel_half_le_one _))

private lemma integrableOn_hk_quad (c₀ c₁ c₂ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    IntegrableOn (fun r : ℝ ↦ (c₀ + c₁ * r + c₂ * r ^ 2) *
      TauCeti.heatKernel (1 / 2 : ℝ) (x - r • e₀₁) * (r * Real.exp (-r))) (Set.Ioi 0) :=
  ((((integrableOn_heatKernel_pow_exp 1 x).const_mul c₀).add
    ((integrableOn_heatKernel_pow_exp 2 x).const_mul c₁)).add
    ((integrableOn_heatKernel_pow_exp 3 x).const_mul c₂)).congr
    (Filter.Eventually.of_forall fun r ↦ by simp only [Pi.add_apply]; ring)

private lemma gammaConv_kffp_identity (x : EuclideanSpace ℝ (Fin 1)) :
    (1 / 2 : ℝ) * Δ gammaConv x + (1 / 2 : ℝ) * fderiv ℝ gammaConv x x -
      (1 / 2 : ℝ) * gammaConv x + (gammaConv ⋆ posPowExp 0) x = 0 := by
  have hK := isJumpDensity_heatKernel_half 1
  have hm₀ := isJumpDensity_posPowExp (k := 1) le_rfl
  have hp := isJumpDensity_posPowExp (k := 0) (Nat.zero_le 1)
  let K : ℝ → ℝ := fun r ↦ TauCeti.heatKernel (1 / 2 : ℝ) (x - r • e₀₁)
  have hΔ : Δ gammaConv x =
      ∫ r in Set.Ioi (0 : ℝ), ((x 0 - r) ^ 2 - 1) * K r * (r * Real.exp (-r)) := by
    rw [gammaConv_def, TauCeti.laplacian_heatKernel_convolution (E := EuclideanSpace ℝ (Fin 1))
      (by norm_num) hm₀.integrable.aestronglyMeasurable
      (Filter.Eventually.of_forall (posPowExp_norm_le le_rfl)) x, convolution_posPowExp]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_unique, Fin.default_eq_zero, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs, show e₀₁ 0 = 1 by simp [e₀₁], mul_one,
      Nat.cast_one, pow_one, K]; ring
  have hm_eq : gammaConv x = ∫ r in Set.Ioi (0 : ℝ), K r * (r * Real.exp (-r)) := by
    dsimp only [gammaConv]; rw [convolution_posPowExp]; simp [pow_one, K]
  have hconv_p : (gammaConv ⋆ posPowExp 0) x =
      ∫ r in Set.Ioi (0 : ℝ), K r * ((r ^ 2 / 2) * Real.exp (-r)) := by
    have hassoc := congrFun (MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun x y z ↦ mul_assoc x y z)
      hK.integrable hm₀.integrable hp.integrable.aestronglyMeasurable
      (Filter.Eventually.of_forall (posPowExp_norm_le (Nat.zero_le 1)))) x
    rw [gammaConv_def, hassoc, show posPowExp 1 ⋆ posPowExp 0 = (1 / 2 : ℝ) • posPowExp 2 from
      funext posPowExp1_conv_0, MeasureTheory.convolution_smul, Pi.smul_apply, smul_eq_mul,
      convolution_posPowExp, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp only [K]; ring
  have hint_q (c₀ c₁ c₂ : ℝ) : IntegrableOn (fun r ↦
      (c₀ + c₁ * r + c₂ * r ^ 2) * K r * (r * Real.exp (-r))) (Set.Ioi 0) :=
    integrableOn_hk_quad c₀ c₁ c₂ x
  have hintΔ : IntegrableOn (fun r ↦ ((x 0 - r) ^ 2 - 1) * K r * (r * Real.exp (-r))) (Set.Ioi 0) :=
    (hint_q ((x 0) ^ 2 - 1) (-2 * x 0) 1).congr (Filter.Eventually.of_forall fun r ↦ by ring)
  have hintD : IntegrableOn (fun r ↦ -(x 0 - r) * x 0 * K r * (r * Real.exp (-r))) (Set.Ioi 0) :=
    (hint_q (-(x 0) ^ 2) (x 0) 0).congr (Filter.Eventually.of_forall fun r ↦ by ring)
  have hintm : IntegrableOn (fun r ↦ K r * (r * Real.exp (-r))) (Set.Ioi 0) :=
    (hint_q 1 0 0).congr (Filter.Eventually.of_forall fun r ↦ by ring)
  have hintp : IntegrableOn (fun r ↦ K r * ((r ^ 2 / 2) * Real.exp (-r))) (Set.Ioi 0) :=
    (hint_q 0 (1 / 2) 0).congr (Filter.Eventually.of_forall fun r ↦ by ring)
  let F : ℝ → ℝ := fun r ↦ -K r * ((r ^ 2 / 2) * Real.exp (-r))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt F
      ((1 / 2 : ℝ) * (((x 0 - r) ^ 2 - 1) * K r * (r * Real.exp (-r))) +
        (1 / 2 : ℝ) * (-(x 0 - r) * x 0 * K r * (r * Real.exp (-r))) -
        (1 / 2 : ℝ) * (K r * (r * Real.exp (-r))) + K r * ((r ^ 2 / 2) * Real.exp (-r))) r :=
    fun r _ ↦ by
      have hK_r : HasDerivAt K ((x 0 - r) * K r) r := by
        refine ((hasFDerivAt_heatKernel_half (x - r • e₀₁)).comp_hasDerivAt r
          (by simpa using ((hasDerivAt_const r x).fun_sub
            ((hasDerivAt_id r).smul_const e₀₁)))).congr_deriv ?_
        simp [e₀₁, PiLp.inner_apply, K]; ring
      have hrexp : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * Real.exp (-s))
          ((r - r ^ 2 / 2) * Real.exp (-r)) r :=
        (((hasDerivAt_pow 2 r).div_const 2).mul ((hasDerivAt_id r).neg.exp)).congr_deriv
          (by simp; ring)
      refine ((hK_r.fun_neg).mul hrexp).congr_deriv ?_; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (by simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (1 / 2 : ℝ)))
    have hr_nn : 0 ≤ (r ^ 2 / 2) * Real.exp (-r) := by positivity
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (TauCeti.heatKernel_pos (by norm_num) _).le,
      Real.norm_of_nonneg hr_nn]
    linarith [mul_le_of_le_one_left hr_nn (heatKernel_half_le_one (x - r • e₀₁))]
  have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((((hintΔ.const_mul _).add (hintD.const_mul _)).sub (hintm.const_mul _)).add hintp) htend
  rw [show F 0 = 0 by dsimp only [F]; norm_num, sub_zero] at h0
  rw [hΔ, fderiv_gammaConv_apply, hm_eq, hconv_p, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  exact ((congrArg (· + _) ((congrArg (· - _) (integral_add (hintΔ.const_mul (1 / 2 : ℝ))
    (hintD.const_mul (1 / 2 : ℝ))).symm).trans (integral_sub ((hintΔ.const_mul (1 / 2 : ℝ)).add
    (hintD.const_mul _)) (hintm.const_mul (1 / 2 : ℝ))).symm)).trans (integral_add
    (((hintΔ.const_mul _).add (hintD.const_mul _)).sub (hintm.const_mul _)) hintp).symm).trans h0

private lemma exists_gammaConv_gt_at_two :
    ∃ x : EuclideanSpace ℝ (Fin 1), gammaConv ((2 : ℝ) • e₀₁) < gammaConv x := by
  set c₀ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-3 / 2)
  have hc₀ : 0 < c₀ := by positivity
  let G : ℝ → ℝ := fun r ↦ -c₀ * (r - 1) * Real.exp (-(r - 1) ^ 2 / 2)
  have hK_eq : ∀ r : ℝ,
      TauCeti.heatKernel (1 / 2 : ℝ) ((2 : ℝ) • e₀₁ - r • e₀₁) * Real.exp (-r) =
        c₀ * Real.exp (-(r - 1) ^ 2 / 2) := fun r ↦ by
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, ← sub_smul, norm_smul,
      show ‖e₀₁‖ = 1 by simp [e₀₁], mul_one, Real.norm_eq_abs, sq_abs]; simp only [Nat.cast_one]
    rw [show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, show 4 * (1 / 2 : ℝ) = 2 by ring,
      mul_assoc, ← Real.exp_add, show -(2 - r) ^ 2 / 2 + -r = (-3 / 2) + -(r - 1) ^ 2 / 2 by ring,
      Real.exp_add]; dsimp only [c₀]; ring
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt G (-((2 : ℝ) - r) *
      TauCeti.heatKernel (1 / 2 : ℝ) ((2 : ℝ) • e₀₁ - r • e₀₁) * (r * Real.exp (-r))) r :=
    fun r _ ↦ by
      refine ((((hasDerivAt_id r).sub_const 1).const_mul (-c₀)).mul
        ((((hasDerivAt_id r).sub_const 1).pow 2).neg.div_const 2).exp).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [mul_assoc _ (TauCeti.heatKernel _ _), ← mul_assoc _ r _,
        mul_comm (TauCeti.heatKernel _ _) r, mul_assoc r (TauCeti.heatKernel _ _) _, hK_eq r]
      simp only [Pi.neg_apply, Pi.pow_apply]; ring
  have htend : Tendsto G atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa only [Function.comp_def, id_eq, pow_one, ← sub_eq_add_neg, mul_zero] using
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (tendsto_atTop_add_const_right atTop (-1) tendsto_id)).const_mul c₀))
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hc₀, abs_of_nonneg (by linarith),
      abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -(r - 1) ^ 2 / 2 ≤ -(r - 1) by nlinarith))
      (mul_nonneg hc₀.le (by linarith : 0 ≤ r - 1))]
  have hf_neg : fderiv ℝ gammaConv ((2 : ℝ) • e₀₁) e₀₁ < 0 := by
    rw [fderiv_gammaConv_apply, show (∫ r in Set.Ioi (0 : ℝ), -(((2 : ℝ) • e₀₁) 0 - r) * e₀₁ 0 *
        TauCeti.heatKernel (1 / 2 : ℝ) ((2 : ℝ) • e₀₁ - r • e₀₁) * (r * Real.exp (-r))) =
        ∫ r in Set.Ioi (0 : ℝ), -((2 : ℝ) - r) *
          TauCeti.heatKernel (1 / 2 : ℝ) ((2 : ℝ) • e₀₁ - r • e₀₁) * (r * Real.exp (-r)) from
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by simp [e₀₁],
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((integrableOn_hk_quad (-2) 1 0
        ((2 : ℝ) • e₀₁)).congr (Filter.Eventually.of_forall fun r ↦ by ring)) htend]
    rw [show G 0 = c₀ * Real.exp (-((1 : ℝ) / 2)) by
      dsimp only [G]; rw [show -((0 : ℝ) - 1) ^ 2 / 2 = -(1 / 2 : ℝ) by norm_num]; ring]
    linarith [mul_pos hc₀ (Real.exp_pos (-((1 : ℝ) / 2)))]
  have hφ : HasDerivAt (fun r : ℝ ↦ gammaConv (r • e₀₁))
      (fderiv ℝ gammaConv ((2 : ℝ) • e₀₁) e₀₁) 2 :=
    (contDiff_gammaConv.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 2
      (by simpa using (hasDerivAt_id (2 : ℝ)).smul_const e₀₁)
  obtain ⟨r, hr_lt, hr_mem⟩ := ((((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
    (nhdsLT_le_nhdsNE 2)).eventually (gt_mem_nhds hf_neg)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.mpr hr_mem), zero_mul, sub_pos] at hr_lt
  exact ⟨r • e₀₁, hr_lt⟩

/-- Explicit one-dimensional jump-diffusion counterexample showing that the spatial maximizer of a
classical KFFP density need not coincide with its mean: with exponential jump density
$p(z) = \mathbf{1}_{z > 0} e^{-z}$, initial Gamma$(2, 1)$ density, and stationary convolution
density $m(t, x) = (K_{1/2} \star m_0)(x)$ under quadratic cost $(a, b, c) = (-1/8, e_0/2, 3/4)$
and quadratic value ansatz $(A, B, C) = (-1/4, 0, 0)$ on $[0, 1]$, `p` and `m t` are jump
densities with `m t` smooth, `jumpFirstMoment (m 0) = 2 • e₀`, `(Phi, m)` solves the nonlocal HJB
and KFFP equations, and for every `t ∈ [0, 1]` there exists `x` with
`m t (jumpFirstMoment (m t)) < m t x`. -/
theorem exists_jumpDiffusion_kffp_mode_ne_mean :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ if 0 < z 0 then Real.exp (-z 0) else 0
    let m₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ if 0 < y 0 then y 0 * Real.exp (-y 0) else 0
    let m : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ x ↦ (TauCeti.heatKernel (1 / 2 : ℝ) ⋆ m₀) x
    let a : ℝ → ℝ := fun _ ↦ -1 / 8
    let b : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ (1 / 2 : ℝ) • e₀
    let c : ℝ → ℝ := fun _ ↦ 3 / 4
    let A : ℝ → ℝ := fun _ ↦ -1 / 4
    let B : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let C : ℝ → ℝ := fun _ ↦ 0
    IsJumpDensity p ∧ (∀ t, IsJumpDensity (m t)) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (m t)) ∧
      jumpFirstMoment (m 0) = (2 : ℝ) • e₀ ∧
      IsClassicalHJBSolOn a b c (-1 / 4) 0 0 p 1 1 1 (Set.Icc 0 1) (quadValueFun A B C) ∧
      IsQuadDriftKFFPSolOn A B p 1 1 (Set.Icc 0 1) m ∧
      IsClassicalKFFPSolOn (quadValueFun A B C) p 1 1 (Set.Icc 0 1) m ∧
      (∃ x, m 0 (jumpFirstMoment (m 0)) < m 0 x) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ x, m t (jumpFirstMoment (m t)) < m t x := by
  intro e₀ p m₀ m a b c A B C
  have hp_eq : p = posPowExp 0 := funext fun z ↦ by simp [p, posPowExp]
  have hm₀_eq : m₀ = posPowExp 1 := funext fun y ↦ by simp [m₀, posPowExp]
  have hm_eq : ∀ t, m t = gammaConv := fun _ ↦ funext fun x ↦ by simp [m, gammaConv, hm₀_eq]
  have hp : IsJumpDensity p := by rw [hp_eq]; exact isJumpDensity_posPowExp (Nat.zero_le 1)
  have hm_cd : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (m t) := fun t ↦ by rw [hm_eq t]; exact contDiff_gammaConv
  have hode : IsQuadAnsatzODERepairedOn a b c (-1 / 4) 0 0 p 1 1 1 (Set.Icc 0 1) A B C := by
    rw [isQuadAnsatzODERepairedOn_iff]
    have hpM1 : jumpFirstMoment p = e₀ := by rw [hp_eq, jumpFirstMoment_posPowExp]; simp [e₀₁, e₀]
    have hpM2 : jumpSecondMoment p = 2 := by
      rw [hp_eq, jumpSecondMoment_eq_integral,
        show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2 * posPowExp 0 z) =
          fun z ↦ if 0 < z 0 then (z 0) ^ 2 * Real.exp (-z 0) else 0 by
        ext z; dsimp only [posPowExp]; simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs]; split_ifs <;> ring,
        integral_finOne_ite (fun r ↦ r ^ 2 * Real.exp (-r))]
      simpa using integral_Ioi_pow_exp 2
    refine ⟨ODE.isRiccatiSolOn_iff.mpr fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_,
      fun _ ↦ ⟨rfl, rfl, rfl⟩⟩ <;>
      refine (hasDerivWithinAt_const t (Set.Icc 0 1) _).congr_deriv ?_
    · simp [a]; norm_num
    · simp [A, B, b, hpM1]; module
    · simp [A, B, c, hpM1, hpM2]; norm_num
  have hKFFP_quad : IsQuadDriftKFFPSolOn A B p 1 1 (Set.Icc 0 1) m := by
    rw [isQuadDriftKFFPSolOn_iff]; intro t _
    refine ⟨(hm_cd t).of_le (WithTop.coe_le_coe.mpr (by simp)), fun x ↦ ⟨?_, ?_⟩⟩
    · rw [hm_eq t, hp_eq]
      have hconv := convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousLinearMap.lsmul ℝ ℝ) isJumpDensity_gammaConv.integrable
        (isJumpDensity_posPowExp (Nat.zero_le 1)).integrable.aestronglyMeasurable
        (Filter.Eventually.of_forall (posPowExp_norm_le (Nat.zero_le 1))) x
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        (hconv.comp_sub_left x).congr (Filter.Eventually.of_forall fun z ↦ by simp)
    · have hc : HasDerivWithinAt (fun s ↦ m s x) 0 (Set.Icc 0 1) t := by
        simpa [hm_eq] using hasDerivWithinAt_const t (Set.Icc 0 1) (gammaConv x)
      refine hc.congr_deriv ?_; rw [hm_eq t, hp_eq]
      have hid := gammaConv_kffp_identity x
      have hin : ⟪x, ∇ gammaConv x⟫_ℝ = fderiv ℝ gammaConv x x := by rw [inner_gradient_right]; simp
      have hconv_eq : (∫ z, gammaConv (x - z) * posPowExp 0 z) = (gammaConv ⋆ posPowExp 0) x := by
        rw [convolution_def]; simpa using (MeasureTheory.integral_sub_left_eq_self
          (fun z ↦ gammaConv (x - z) * posPowExp 0 z) volume x).symm
      simp only [A, B, Nat.cast_one, one_pow, one_div, real_inner_smul_left, add_zero, hin,
        hconv_eq]; linarith
  exact ⟨hp, fun t ↦ by rw [hm_eq t]; exact isJumpDensity_gammaConv, hm_cd,
    by rw [hm_eq 0]; exact jumpFirstMoment_gammaConv,
    isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn hp hode, hKFFP_quad,
    (isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn A B C p 1 1 (Set.Icc 0 1) m).mpr
      hKFFP_quad,
    by rw [hm_eq 0, jumpFirstMoment_gammaConv]; exact exists_gammaConv_gt_at_two,
    fun t _ ↦ by rw [hm_eq t, jumpFirstMoment_gammaConv]; exact exists_gammaConv_gt_at_two⟩

end Section8JumpDiffusion

/-! ### 6. Source Discrepancy Counterexamples and End-to-End `n = 2` Witness -/

section ErrataAndWitness

/-- Counterexample showing that `literalMean` and `literalVar` fail to match the moments of
`solCharFun` and `solVar` when the initial expectation is nonzero: in dimension `n = 1` with
`A ≡ 1`, `B ≡ 0`, `p = TauCeti.heatKernel (1 / 2)`, `δ = 1`, `lam = 0`, and initial density
`m₀ = gaussianFundSol 1 1 e₀` (`e₀ = EuclideanSpace.single 0 1`), both `p` and `m₀` satisfy
`IsJumpDensity`, `E₀ = jumpFirstMoment m₀ = e₀`, and `V₀ = jumpSecondMoment m₀ - ‖E₀‖ ^ 2 = 1`,
while at `t = 1` the formulas `literalMean A B p 0 E₀ 1` and `literalVar A p 1 0 V₀ 1` disagree
with the zero-frequency Fréchet derivative and Laplacian variance of
`solCharFun A B p 1 0 (jumpMeasure m₀) 1` as well as with `solVar A p 1 0 V₀ 1`. -/
theorem not_literalMean_literalVar_eq_solCharFun_moments :
    let A : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let m₀ : EuclideanSpace ℝ (Fin 1) → ℝ := gaussianFundSol 1 1 e₀
    let E₀ := jumpFirstMoment m₀
    let V₀ := jumpSecondMoment m₀ - ‖E₀‖ ^ 2
    IsJumpDensity p ∧ IsJumpDensity m₀ ∧ E₀ = e₀ ∧ V₀ = 1 ∧
      Complex.I * fderiv ℝ (solCharFun A B p 1 0 (jumpMeasure m₀) 1) 0 e₀ ≠
        (⟪literalMean A B p 0 E₀ 1, e₀⟫_ℝ : ℂ) ∧
      (literalVar A p 1 0 V₀ 1 : ℂ) ≠
        -Δ (solCharFun A B p 1 0 (jumpMeasure m₀) 1) 0 -
          (‖literalMean A B p 0 E₀ 1‖ ^ 2 : ℂ) ∧
      literalVar A p 1 0 V₀ 1 ≠ solVar A p 1 0 V₀ 1 := by
  intro A B p e₀ m₀ E₀ V₀
  have hm₀ : IsJumpDensity m₀ := isJumpDensity_gaussianFundSol zero_lt_one e₀
  have hE₀ : E₀ = e₀ := jumpFirstMoment_gaussianFundSol zero_lt_one e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hV₀ : V₀ = 1 := by
    dsimp only [V₀]; rw [hE₀, jumpSecondMoment_gaussianFundSol zero_lt_one e₀, he₀_norm]; norm_num
  have hR10 : riccatiExponent A 1 0 = 1 := by rw [riccatiExponent_apply]; simp [A]
  have hfundMean0 : fundMean A B p 0 1 = 0 := by rw [fundMean_apply]; simp [B]
  have hsolMean1 : solMean A B p 0 E₀ 1 = Real.exp 2 • e₀ := by
    rw [solMean_apply, hfundMean0, hR10, hE₀, zero_add]; congr 2; norm_num
  have hder := fderiv_solCharFun_zero_jumpMeasure (A := A) (B := B) (δ := 1) (lam := 0) hm₀
    continuousOn_const continuousOn_const (isJumpDensity_heatKernel_half 1) ⟨zero_le_one, le_rfl⟩ e₀
  have hlap := solVar_eq_neg_laplacian_sub_norm_sq_solCharFun_jumpMeasure (A := A) (B := B)
    (δ := 1) (lam := 0) hm₀ continuousOn_const continuousOn_const
    (isJumpDensity_heatKernel_half 1) ⟨zero_le_one, le_rfl⟩
  have h_mean_ne : Complex.I * fderiv ℝ (solCharFun A B p 1 0 (jumpMeasure m₀) 1) 0 e₀ ≠
      (⟪literalMean A B p 0 E₀ 1, e₀⟫_ℝ : ℂ) := by
    rw [hder, hsolMean1, literalMean_apply, hfundMean0, hE₀, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₀_norm]
    intro h; have hr := Complex.ofReal_injective h
    have hexp : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two; linarith
  have hsol_lit_diff : solVar A p 1 0 V₀ 1 - literalVar A p 1 0 V₀ 1 = Real.exp 4 - 1 := by
    rw [solVar_apply, literalVar_apply, fundVar_apply, hV₀, hR10]
    simp only [Nat.cast_one, one_mul, one_pow, zero_mul, add_zero]; ring_nf
  have h_var_ne_sol : literalVar A p 1 0 V₀ 1 ≠ solVar A p 1 0 V₀ 1 := fun h ↦ by
    have hexp4 : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [h, sub_self] at hsol_lit_diff; linarith
  have h_var_ne_lap : (literalVar A p 1 0 V₀ 1 : ℂ) ≠
      -Δ (solCharFun A B p 1 0 (jumpMeasure m₀) 1) 0 -
        (‖literalMean A B p 0 E₀ 1‖ ^ 2 : ℂ) := by
    intro h
    have hΔ_eq : -Δ (solCharFun A B p 1 0 (jumpMeasure m₀) 1) 0 =
        (solVar A p 1 0 V₀ 1 : ℂ) + (‖solMean A B p 0 E₀ 1‖ ^ 2 : ℂ) := by linear_combination -hlap
    rw [hΔ_eq, hsolMean1, literalMean_apply, hfundMean0, hE₀, zero_add, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, he₀_norm, mul_one] at h
    have hre := congrArg Complex.re h
    simp only [one_pow, Complex.ofReal_one, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, ← Complex.ofReal_pow] at hre
    have hpow2 : (1 : ℝ) < Real.exp 2 ^ 2 := by
      have := Real.one_lt_exp_iff.mpr zero_lt_two; nlinarith
    linarith [hsol_lit_diff, Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 4 by norm_num)]
  exact ⟨isJumpDensity_heatKernel_half 1, hm₀, hE₀, hV₀, h_mean_ne, h_var_ne_lap, h_var_ne_sol⟩

/-- Counterexample showing that replacing `jumpRemainder` by `literalJumpRemainder` breaks the
exponential moment factorization of `fundCharFun`: in dimension `n = 1` with `A ≡ 0`, `B ≡ 0`,
`p = TauCeti.heatKernel (1 / 2)`, `δ = 0`, `lam = 1`, `t = 1`, and
`w = EuclideanSpace.single 0 1`, both `IsJumpDensity p` and `IsBoundedRiccatiCond A B 1` hold,
while `fundCharFun A B p 0 1 1 w` differs from the exponential formula using `fundVar A p 0 1 1`,
`fundMean A B p 1 1`, and `literalJumpRemainder A p 1 w`. -/
theorem not_fundCharFun_eq_literal_jumpRemainder :
    let A : ℝ → ℝ := fun _ ↦ 0
    let B : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsJumpDensity p ∧ IsBoundedRiccatiCond A B 1 ∧
      fundCharFun A B p 0 1 1 w ≠
        Complex.exp (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * (fundVar A p 0 1 1 : ℂ) -
          Complex.I * (⟪w, fundMean A B p 1 1⟫_ℝ : ℂ) +
          (1 : ℂ) * literalJumpRemainder A p 1 w) := by
  intro A B p w
  have hcond : IsBoundedRiccatiCond A B 1 :=
    isBoundedRiccatiCond_of_continuousOn zero_le_one continuousOn_const continuousOn_const
  have hrep := fundCharFun_eq_exp_moments_one (δ := 0) (lam := 1) hcond
    (isJumpDensity_heatKernel_half 1) ⟨zero_le_one, le_rfl⟩ w
  have hcf_id : ∀ η, charFlow A 1 η w = w := fun η ↦ by
    simp [charFlow_apply, riccatiExponent_apply, A]
  have hrem_eq : jumpRemainder A p 1 w =
      literalJumpRemainder A p 1 w + (jumpSecondMoment p / 2 : ℂ) := by
    rw [jumpRemainder_apply, literalJumpRemainder_apply,
      intervalIntegral.integral_add (by simp_rw [hcf_id]; exact intervalIntegrable_const)
        (by simp_rw [hcf_id, show ‖w‖ = 1 by simp [w]]; exact intervalIntegrable_const)]
    congr 1; simp_rw [hcf_id, show ‖w‖ = 1 by simp [w]]
    simp only [Nat.cast_one, mul_one, one_pow, Complex.ofReal_one,
      intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨isJumpDensity_heatKernel_half 1, hcond, fun h ↦ ?_⟩
  have hnorm := congrArg norm h
  rw [hrep, hrem_eq, Complex.norm_exp, Complex.norm_exp, Complex.ofReal_one,
    show (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * (fundVar A p 0 1 1 : ℂ) -
      Complex.I * (⟪w, fundMean A B p 1 1⟫_ℝ : ℂ) +
      (1 : ℂ) * (literalJumpRemainder A p 1 w + (jumpSecondMoment p / 2 : ℂ))).re =
      (-(1 / 2 : ℂ) * (‖w‖ ^ 2 : ℂ) * (fundVar A p 0 1 1 : ℂ) -
        Complex.I * (⟪w, fundMean A B p 1 1⟫_ℝ : ℂ) +
        (1 : ℂ) * literalJumpRemainder A p 1 w).re + jumpSecondMoment p / 2 by
      simp only [one_mul, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re]; ring] at hnorm
  linarith [Real.exp_injective hnorm, jumpSecondMoment_heatKernel_half_pos zero_lt_one]

/-- Joint non-degenerate `n = 2` witness on `[0, 1]` with nonconstant `A(t) = (2 * (t + 1))⁻¹`,
nonzero drift coefficients `B ≡ v₀` and `b(t) = -(t + 1)⁻¹ • v₀`, nonzero initial expectation
`E₀ = EuclideanSpace.single 1 1`, positive diffusion `δ = 1`, jump density
`p = TauCeti.heatKernel (1 / 2)`, and Gaussian initial density `m₀ = gaussianFundSol 2 1 E₀`.
Simultaneously establishes `IsJumpDensity` for `p` and `m₀`, `IsClassicalHJBSolOn` for
`quadValueFun A B C₁` (`lam = 1`), `IsBoundedRiccatiCond A B 1`, `IsCharFunPDESolOn` for
`solCharFun`, the moment boundary value conditions `IsMeanBVPSolOn` and `IsVarBVPClearedSolOn`
for `solMean` and `solVar`, the zero-frequency derivative and Laplacian moment identities for
`solCharFun` at `t = 1`, the characteristic factorization of `fundCharFun` at `t = 1` (`lam = 1`),
and both `IsQuadDriftKFFPSolOn` and `IsClassicalKFFPSolOn` on `Set.Ioc 0 1` together with Fourier
identification `mfgFourier (G 1) ω = fundCharFun A B p 1 0 1 ω` for the pure-diffusion Gaussian
fundamental solution `G` (`lam = 0`). -/
theorem exists_end_to_end_mfg_witness_fin_two :
    let a : ℝ → ℝ := fun _ ↦ 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let b : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(t + 1)⁻¹ • v₀
    let c : ℝ → ℝ := fun _ ↦ 0
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := TauCeti.heatKernel (1 / 2 : ℝ)
    let A : ℝ → ℝ := fun t ↦ (2 * (t + 1))⁻¹
    let B : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v₀
    let C₁ : ℝ → ℝ :=
      fun t ↦ (1 / 2 : ℝ) * (1 - t) - ((2 : ℝ) + jumpSecondMoment p) / 2 * Real.log ((t + 1) / 2)
    let C₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (1 - t) - Real.log ((t + 1) / 2)
    let E₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let m₀ : EuclideanSpace ℝ (Fin 2) → ℝ := gaussianFundSol 2 1 E₀
    let G : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ gaussianFundSol 2 (fundVar A p 1 0 t / 2) (fundMean A B p 0 t) x
    IsJumpDensity p ∧ IsJumpDensity m₀ ∧ A 0 ≠ A 1 ∧ B 0 ≠ 0 ∧ E₀ ≠ 0 ∧
      IsClassicalHJBSolOn a b c (1 / 4) v₀ 0 p 1 1 1 (Set.Icc 0 1) (quadValueFun A B C₁) ∧
      IsBoundedRiccatiCond A B 1 ∧
      IsCharFunPDESolOn A B p 1 1 (measureMfgFourier (jumpMeasure m₀)) (Set.Icc 0 1)
        (solCharFun A B p 1 1 (jumpMeasure m₀)) ∧
      IsMeanBVPSolOn a b E₀ (solMean A B p 1 E₀ 1) 1 (Set.Icc 0 1) (solMean A B p 1 E₀) ∧
      IsVarBVPClearedSolOn a (2 + jumpSecondMoment p) 2
        (solVar A p 1 1 2 1) 1 (Set.Icc 0 1) (solVar A p 1 1 2) ∧
      Complex.I * fderiv ℝ (solCharFun A B p 1 1 (jumpMeasure m₀) 1) 0 E₀ =
        (⟪solMean A B p 1 E₀ 1, E₀⟫_ℝ : ℂ) ∧
      (solVar A p 1 1 2 1 : ℂ) =
        -Δ (solCharFun A B p 1 1 (jumpMeasure m₀) 1) 0 -
          (‖solMean A B p 1 E₀ 1‖ ^ 2 : ℂ) ∧
      fundCharFun A B p 1 1 1 v₀ =
        Complex.exp (-(1 / 2 : ℂ) * (‖v₀‖ ^ 2 : ℂ) * ((fundVar A p 1 1 1 / 2 : ℝ) : ℂ) -
          Complex.I * (⟪v₀, fundMean A B p 1 1⟫_ℝ : ℂ) +
          (1 : ℂ) * jumpRemainder A p 1 v₀) ∧
      IsQuadDriftKFFPSolOn A B p 1 0 (Set.Ioc 0 1) G ∧
      IsClassicalKFFPSolOn (quadValueFun A B C₀) p 1 0 (Set.Ioc 0 1) G ∧
      (∀ ω, mfgFourier (G 1) ω = fundCharFun A B p 1 0 1 ω) := by
  intro a v₀ b c p A B C₁ C₀ E₀ m₀ G
  obtain ⟨hp, hAne, hBne, hE₀ne, _, hAB₁, hcond, _, _, _, _⟩ :=
    exists_joint_moment_ode_witness_finTwo
  have hA_cont := (isQuadAnsatzODERepairedOn_iff.mp hAB₁).1.continuousOn
  have hm₀ : IsJumpDensity m₀ := isJumpDensity_gaussianFundSol zero_lt_one E₀
  have _ := isProbabilityMeasure_jumpMeasure hm₀
  have hvarODE' : IsVarBVPClearedSolOn a (2 + jumpSecondMoment p) 2 (solVar A p 1 1 2 1) 1
      (Set.Icc 0 1) (solVar A p 1 1 2) := by
    simpa only [Nat.cast_ofNat, one_pow, mul_one, one_mul] using
      solVar_satisfies_varODE_cleared 2 hAB₁
  have hlem2_E := fderiv_solCharFun_zero_jumpMeasure (B := B) (δ := 1) (lam := 1) hm₀
    hA_cont continuousOn_const hp ⟨zero_le_one, le_rfl⟩ E₀
  have hlem2_V := solVar_eq_neg_laplacian_sub_norm_sq_solCharFun_jumpMeasure (B := B)
    (δ := 1) (lam := 1) hm₀ hA_cont continuousOn_const hp ⟨zero_le_one, le_rfl⟩
  rw [jumpFirstMoment_gaussianFundSol zero_lt_one E₀] at hlem2_E hlem2_V
  rw [jumpSecondMoment_gaussianFundSol zero_lt_one E₀, show ‖E₀‖ = 1 by simp [E₀],
    show ((2 : ℕ) : ℝ) * 1 + 1 ^ 2 - 1 ^ 2 = 2 by norm_num] at hlem2_V
  refine ⟨hp, hm₀, hAne, hBne, hE₀ne,
    isClassicalHJBSolOn_quadValueFun_of_isQuadAnsatzODERepairedOn hp hAB₁, hcond,
    isCharFunPDESolOn_solCharFun A B p 1 1 1 hA_cont continuousOn_const hp
      ((memLp_id_jumpMeasure_gaussianFundSol zero_lt_one E₀ 2).mono_exponent one_le_two),
    solMean_satisfies_meanODE E₀ hAB₁, hvarODE', hlem2_E, hlem2_V,
    fundCharFun_eq_exp_moments (δ := 1) (lam := 1) zero_lt_two hcond hp ⟨zero_le_one, le_rfl⟩ v₀,
    corollary1_gaussianFundSol_isQuadDriftKFFPSolOn zero_lt_two hA_cont continuousOn_const hp
      one_ne_zero,
    corollary1_gaussianFundSol_isClassicalKFFPSolOn zero_lt_two C₀ hA_cont continuousOn_const hp
      one_ne_zero,
    fun ω ↦ corollary1_mfgFourier_gaussianFundSol zero_lt_two hcond hp ⟨zero_le_one, le_rfl⟩
      (fundVar_pos hA_cont (by norm_num) ⟨zero_lt_one, le_rfl⟩) ω⟩

end ErrataAndWitness

end Papers.arxiv_2301_07076

end
