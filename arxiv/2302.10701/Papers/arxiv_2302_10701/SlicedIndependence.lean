module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanzhi Chen, Weihao Sun, Yingzhen Li,
   Adrian Weller, "Scalable Infomin Learning", arXiv:2302.10701 (v1),
   https://arxiv.org/abs/2302.10701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10701.Defs

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characterization of Independence via Sliced Rényi Correlation

Complete proof of Theorem 1 from Yanzhi Chen, Weihao Sun, Yingzhen Li, and Adrian Weller,
*"Scalable Infomin Learning"* (`arXiv:2302.10701v1`, `sections/methodology.tex`):

For Euclidean random vectors `Z : Ω → EuclideanSpace ℝ (Fin D)` and
`T : Ω → EuclideanSpace ℝ (Fin d)` on a probability space `(Ω, μ)`, `Z` and `T` are
statistically independent (`Z ⟂ᵢ[μ] T`) if and only if their sliced Rényi correlation vanishes:
`slicedRenyiCorr Z T μ = 0`.

## Proof architecture

1. **Zero Pearson Correlation Implies Zero Covariance
   (`covariance_eq_zero_of_pearsonCorr_eq_zero`)**:
   For square-integrable real random variables under a probability measure, `pearsonCorr X Y μ = 0`
   implies `cov[X, Y; μ] = 0` (either directly when both variances are positive, or via almost-sure
   constancy when either variance vanishes).
2. **Trigonometric Slice Factorization (`integral_mul_eq_of_slicedRenyiCorr_eq_zero`)**:
   If `slicedRenyiCorr Z T μ = 0`, then for all directions `v ∈ ℝ^D`, `w ∈ ℝ^d` and functions
   `f, g ∈ {Real.cos, Real.sin}`, the expectation
   `∫ ω, f (inner ℝ v (Z ω)) * g (inner ℝ w (T ω)) ∂μ` factors into
   `(∫ ω, f (inner ℝ v (Z ω)) ∂μ) * (∫ ω, g (inner ℝ w (T ω)) ∂μ)`.
3. **Characteristic Function Product Identity
   (`theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun`)**:
   Expanding `Complex.exp (x * Complex.I) = Real.cos x + Real.sin x * Complex.I` yields
   factorization of the joint characteristic function `MeasureTheory.charFun` of
   `(Z, T)`, which implies `Z ⟂ᵢ[μ] T` via `ProbabilityTheory.indepFun_iff_charFun_prod`.
4. **Corollaries**: Characterization of `renyiMaxCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T` and downstream
   post-processing independence `(F_pred ∘ Z) ⟂ᵢ[μ] T` (`sections/experiments.tex`).

## Main declarations

* `Papers.arxiv_2302_10701.theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun`:
  Theorem 1 (`slicedRenyiCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T`).
* `Papers.arxiv_2302_10701.renyiMaxCorr_eq_zero_iff_indepFun`:
  equivalence `renyiMaxCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T`.
* `Papers.arxiv_2302_10701.indepFun_comp_of_slicedRenyiCorr_eq_zero`:
  downstream uninformativeness `(F_pred ∘ Z) ⟂ᵢ[μ] T` whenever `slicedRenyiCorr Z T μ = 0`.

## Source correspondence

* `sections/methodology.tex` (Theorem 1):
  `theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun`.
* `sections/experiments.tex` (Eq. (9) properties):
  `renyiMaxCorr_eq_zero_iff_indepFun`, `indepFun_comp_of_slicedRenyiCorr_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_10701

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma covariance_eq_zero_of_pearsonCorr_eq_zero [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hcorr : pearsonCorr X Y μ = 0) :
    cov[X, Y; μ] = 0 := by
  rw [pearsonCorr_def, div_eq_zero_iff] at hcorr
  rcases hcorr with hcov | hden
  · exact hcov
  · rw [mul_eq_zero] at hden
    rcases hden with hVX | hVY
    · rw [Real.sqrt_eq_zero (variance_nonneg X μ)] at hVX
      have hae := ae_eq_integral_of_variance_eq_zero hX hVX
      rw [covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]
    · rw [Real.sqrt_eq_zero (variance_nonneg Y μ)] at hVY
      have hae := ae_eq_integral_of_variance_eq_zero hY hVY
      rw [covariance]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      simp [hω]

private lemma memLp_comp_inner_of_bdd {D : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (v : EuclideanSpace ℝ (Fin D)) {f : ℝ → ℝ} (hf : Measurable f)
    (hbdd : ∀ x : ℝ, |f x| ≤ 1) :
    MemLp (fun ω ↦ f (inner ℝ v (Z ω))) 2 μ := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin D) ↦ f (inner ℝ v x)) :=
    hf.comp (Continuous.measurable (continuous_const.inner continuous_id))
  refine MemLp.of_bound (hmeas.comp_aemeasurable hZ).aestronglyMeasurable 1
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbdd (inner ℝ v (Z ω))

private lemma covariance_inner_eq_zero_of_slicedRenyiCorr_eq_zero {D d : ℕ}
    [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ)
    (hSI : slicedRenyiCorr Z T μ = 0)
    (v : EuclideanSpace ℝ (Fin D)) (w : EuclideanSpace ℝ (Fin d))
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nc : IsNonconstant f) (hg_nc : IsNonconstant g)
    (hf_bdd : ∀ x : ℝ, |f x| ≤ 1) (hg_bdd : ∀ x : ℝ, |g x| ≤ 1) :
    cov[fun ω ↦ f (inner ℝ v (Z ω)), fun ω ↦ g (inner ℝ w (T ω)); μ] = 0 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : (fun ω ↦ f (inner ℝ (0 : EuclideanSpace ℝ (Fin D)) (Z ω))) = fun _ ↦ f 0 := by
      ext ω
      simp
    rw [h0]
    exact covariance_const_left (f 0)
  · by_cases hw : w = 0
    · subst hw
      have h0 : (fun ω ↦ g (inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (T ω))) = fun _ ↦ g 0 := by
        ext ω
        simp
      rw [h0]
      exact covariance_const_right (g 0)
    · have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let θ : EuclideanSpace ℝ (Fin D) := ‖v‖⁻¹ • v
      let φ : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
      have hθ : θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp [θ, norm_smul, inv_mul_cancel₀ hr.ne']
      have hφ : φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp [φ, norm_smul, inv_mul_cancel₀ hs.ne']
      let h : ℝ → ℝ := fun x ↦ f (x * ‖v‖)
      let g' : ℝ → ℝ := fun y ↦ g (y * ‖w‖)
      have hh_eq : (fun ω ↦ h (inner ℝ θ (Z ω))) = fun ω ↦ f (inner ℝ v (Z ω)) := by
        ext ω
        simp only [h, θ, real_inner_smul_left]
        congr 1
        calc
          ‖v‖⁻¹ * inner ℝ v (Z ω) * ‖v‖ = (‖v‖⁻¹ * ‖v‖) * inner ℝ v (Z ω) := by ring
          _ = inner ℝ v (Z ω) := by rw [inv_mul_cancel₀ hr.ne', one_mul]
      have hg'_eq : (fun ω ↦ g' (inner ℝ φ (T ω))) = fun ω ↦ g (inner ℝ w (T ω)) := by
        ext ω
        simp only [g', φ, real_inner_smul_left]
        congr 1
        calc
          ‖w‖⁻¹ * inner ℝ w (T ω) * ‖w‖ = (‖w‖⁻¹ * ‖w‖) * inner ℝ w (T ω) := by ring
          _ = inner ℝ w (T ω) := by rw [inv_mul_cancel₀ hs.ne', one_mul]
      have hh_meas : Measurable h := hf_meas.comp (measurable_id.mul_const ‖v‖)
      have hg'_meas : Measurable g' := hg_meas.comp (measurable_id.mul_const ‖w‖)
      have hh_nc : IsNonconstant h := isNonconstant_comp_mul_right hf_nc hr.ne'
      have hg'_nc : IsNonconstant g' := isNonconstant_comp_mul_right hg_nc hs.ne'
      have hhZ : MemLp (fun ω ↦ h (inner ℝ θ (Z ω))) 2 μ := by
        rw [hh_eq]
        exact memLp_comp_inner_of_bdd hZ v hf_meas hf_bdd
      have hg'T : MemLp (fun ω ↦ g' (inner ℝ φ (T ω))) 2 μ := by
        rw [hg'_eq]
        exact memLp_comp_inner_of_bdd hT w hg_meas hg_bdd
      have hpos_mem : pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g' (inner ℝ φ (T ω))) μ ∈ slicedRenyiCorrSet Z T μ :=
        mem_slicedRenyiCorrSet_iff.mpr
          ⟨θ, φ, h, g', hθ, hφ, hh_meas, hg'_meas, hh_nc, hg'_nc, hhZ, hg'T, rfl⟩
      have hneg_mem : -pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g' (inner ℝ φ (T ω))) μ ∈ slicedRenyiCorrSet Z T μ :=
        mem_slicedRenyiCorrSet_iff.mpr
          ⟨θ, φ, -h, g', hθ, hφ, hh_meas.neg, hg'_meas, isNonconstant_neg_iff.mpr hh_nc, hg'_nc,
            hhZ.neg, hg'T, (pearsonCorr_neg_left (fun ω ↦ h (inner ℝ θ (Z ω)))
              (fun ω ↦ g' (inner ℝ φ (T ω))) μ).symm⟩
      have hle1 : pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g' (inner ℝ φ (T ω))) μ ≤ 0 := by
        rw [← hSI]
        exact le_csSup (bddAbove_slicedRenyiCorrSet Z T) hpos_mem
      have hle2 : -pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g' (inner ℝ φ (T ω))) μ ≤ 0 := by
        rw [← hSI]
        exact le_csSup (bddAbove_slicedRenyiCorrSet Z T) hneg_mem
      have hcorr_zero : pearsonCorr (fun ω ↦ h (inner ℝ θ (Z ω)))
          (fun ω ↦ g' (inner ℝ φ (T ω))) μ = 0 := by
        linarith
      rw [← hh_eq, ← hg'_eq]
      exact covariance_eq_zero_of_pearsonCorr_eq_zero hhZ hg'T hcorr_zero

private lemma integral_mul_eq_of_slicedRenyiCorr_eq_zero {D d : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ)
    (hSI : slicedRenyiCorr Z T μ = 0)
    (v : EuclideanSpace ℝ (Fin D)) (w : EuclideanSpace ℝ (Fin d))
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nc : IsNonconstant f) (hg_nc : IsNonconstant g)
    (hf_bdd : ∀ x : ℝ, |f x| ≤ 1) (hg_bdd : ∀ x : ℝ, |g x| ≤ 1) :
    ∫ ω, f (inner ℝ v (Z ω)) * g (inner ℝ w (T ω)) ∂μ =
      (∫ ω, f (inner ℝ v (Z ω)) ∂μ) * (∫ ω, g (inner ℝ w (T ω)) ∂μ) := by
  have hX : MemLp (fun ω ↦ f (inner ℝ v (Z ω))) 2 μ :=
    memLp_comp_inner_of_bdd hZ v hf_meas hf_bdd
  have hY : MemLp (fun ω ↦ g (inner ℝ w (T ω))) 2 μ :=
    memLp_comp_inner_of_bdd hT w hg_meas hg_bdd
  have hcov : cov[fun ω ↦ f (inner ℝ v (Z ω)), fun ω ↦ g (inner ℝ w (T ω)); μ] = 0 :=
    covariance_inner_eq_zero_of_slicedRenyiCorr_eq_zero hZ hT hSI v w hf_meas hg_meas
      hf_nc hg_nc hf_bdd hg_bdd
  rw [covariance_eq_sub hX hY] at hcov
  change (∫ ω, f (inner ℝ v (Z ω)) * g (inner ℝ w (T ω)) ∂μ) -
    (∫ ω, f (inner ℝ v (Z ω)) ∂μ) * (∫ ω, g (inner ℝ w (T ω)) ∂μ) = 0 at hcov
  linarith

private lemma integral_complex_exp_inner_eq {D : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} (hZ : AEMeasurable Z μ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ∫ ω, Complex.exp ((inner ℝ v (Z ω) : ℂ) * I) ∂μ =
      ((∫ ω, Real.cos (inner ℝ v (Z ω)) ∂μ : ℝ) : ℂ) +
        ((∫ ω, Real.sin (inner ℝ v (Z ω)) ∂μ : ℝ) : ℂ) * I := by
  have hcos_int : Integrable (fun ω ↦ Real.cos (inner ℝ v (Z ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_cos Real.abs_cos_le_one).integrable one_le_two
  have hsin_int : Integrable (fun ω ↦ Real.sin (inner ℝ v (Z ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_sin Real.abs_sin_le_one).integrable one_le_two
  have hexp : (fun ω ↦ Complex.exp ((inner ℝ v (Z ω) : ℂ) * I)) =
      fun ω ↦ ((Real.cos (inner ℝ v (Z ω)) : ℂ) + (Real.sin (inner ℝ v (Z ω)) : ℂ) * I) := by
    ext ω
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_ofReal : ∫ a, (Real.cos (inner ℝ v (Z a)) : ℂ) ∂μ =
      (∫ a, Real.cos (inner ℝ v (Z a)) ∂μ : ℝ) := integral_ofReal
  have hsin_ofReal : ∫ a, (Real.sin (inner ℝ v (Z a)) : ℂ) ∂μ =
      (∫ a, Real.sin (inner ℝ v (Z a)) ∂μ : ℝ) := integral_ofReal
  rw [hexp,
    integral_add (f := fun ω ↦ (Real.cos (inner ℝ v (Z ω)) : ℂ))
      (g := fun ω ↦ (Real.sin (inner ℝ v (Z ω)) : ℂ) * I)
      hcos_int.ofReal (hsin_int.ofReal.mul_const I),
    integral_mul_const, hcos_ofReal, hsin_ofReal]

private lemma charFun_prod_eq_mul_of_slicedRenyiCorr_eq_zero {D d : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ)
    (hSI : slicedRenyiCorr Z T μ = 0)
    (u : WithLp 2 (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin d))) :
    charFun (μ.map (fun ω ↦ WithLp.toLp 2 (Z ω, T ω))) u =
      charFun (μ.map Z) u.ofLp.1 * charFun (μ.map T) u.ofLp.2 := by
  set v : EuclideanSpace ℝ (Fin D) := u.ofLp.1
  set w : EuclideanSpace ℝ (Fin d) := u.ofLp.2
  have hZT_meas : AEMeasurable (fun ω ↦ WithLp.toLp 2 (Z ω, T ω)) μ := by
    fun_prop
  rw [charFun_apply, integral_map hZT_meas (by fun_prop),
    charFun_apply, integral_map hZ (by fun_prop),
    charFun_apply, integral_map hT (by fun_prop)]
  have hinner_prod : ∀ ω, inner ℝ (WithLp.toLp 2 (Z ω, T ω)) u =
      inner ℝ v (Z ω) + inner ℝ w (T ω) := by
    intro ω
    rw [WithLp.prod_inner_apply]
    simp only [v, w]
    rw [real_inner_comm (Z ω) u.ofLp.1, real_inner_comm (T ω) u.ofLp.2]
  have hinner_Z : ∀ ω, inner ℝ (Z ω) v = inner ℝ v (Z ω) := fun ω ↦ real_inner_comm _ _
  have hinner_T : ∀ ω, inner ℝ (T ω) w = inner ℝ w (T ω) := fun ω ↦ real_inner_comm _ _
  simp_rw [hinner_prod, hinner_Z, hinner_T]
  rw [integral_complex_exp_inner_eq hZ v, integral_complex_exp_inner_eq hT w]
  have hcc := integral_mul_eq_of_slicedRenyiCorr_eq_zero hZ hT hSI v w
    Real.measurable_cos Real.measurable_cos isNonconstant_cos isNonconstant_cos
    Real.abs_cos_le_one Real.abs_cos_le_one
  have hcs := integral_mul_eq_of_slicedRenyiCorr_eq_zero hZ hT hSI v w
    Real.measurable_cos Real.measurable_sin isNonconstant_cos isNonconstant_sin
    Real.abs_cos_le_one Real.abs_sin_le_one
  have hsc := integral_mul_eq_of_slicedRenyiCorr_eq_zero hZ hT hSI v w
    Real.measurable_sin Real.measurable_cos isNonconstant_sin isNonconstant_cos
    Real.abs_sin_le_one Real.abs_cos_le_one
  have hss := integral_mul_eq_of_slicedRenyiCorr_eq_zero hZ hT hSI v w
    Real.measurable_sin Real.measurable_sin isNonconstant_sin isNonconstant_sin
    Real.abs_sin_le_one Real.abs_sin_le_one
  have hcc_int : Integrable (fun ω ↦ Real.cos (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_cos Real.abs_cos_le_one).integrable_mul
      (memLp_comp_inner_of_bdd hT w Real.measurable_cos Real.abs_cos_le_one)
  have hss_int : Integrable (fun ω ↦ Real.sin (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_sin Real.abs_sin_le_one).integrable_mul
      (memLp_comp_inner_of_bdd hT w Real.measurable_sin Real.abs_sin_le_one)
  have hcs_int : Integrable (fun ω ↦ Real.cos (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_cos Real.abs_cos_le_one).integrable_mul
      (memLp_comp_inner_of_bdd hT w Real.measurable_sin Real.abs_sin_le_one)
  have hsc_int : Integrable (fun ω ↦ Real.sin (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω))) μ :=
    (memLp_comp_inner_of_bdd hZ v Real.measurable_sin Real.abs_sin_le_one).integrable_mul
      (memLp_comp_inner_of_bdd hT w Real.measurable_cos Real.abs_cos_le_one)
  have hexpand : (fun ω ↦ Complex.exp (((inner ℝ v (Z ω) + inner ℝ w (T ω) : ℝ) : ℂ) * I)) =
      fun ω ↦ (((Real.cos (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω)) -
        Real.sin (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω)) : ℝ) : ℂ) +
        ((Real.cos (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω)) +
          Real.sin (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω)) : ℝ) : ℂ) * I) := by
    ext ω
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
    simp [I_sq]
    ring
  have hre_ofReal : ∫ a,
      ((Real.cos (inner ℝ v (Z a)) * Real.cos (inner ℝ w (T a)) -
        Real.sin (inner ℝ v (Z a)) * Real.sin (inner ℝ w (T a)) : ℝ) : ℂ) ∂μ =
      (∫ a, (Real.cos (inner ℝ v (Z a)) * Real.cos (inner ℝ w (T a)) -
        Real.sin (inner ℝ v (Z a)) * Real.sin (inner ℝ w (T a))) ∂μ : ℝ) := integral_ofReal
  have him_ofReal : ∫ a,
      ((Real.cos (inner ℝ v (Z a)) * Real.sin (inner ℝ w (T a)) +
        Real.sin (inner ℝ v (Z a)) * Real.cos (inner ℝ w (T a)) : ℝ) : ℂ) ∂μ =
      (∫ a, (Real.cos (inner ℝ v (Z a)) * Real.sin (inner ℝ w (T a)) +
        Real.sin (inner ℝ v (Z a)) * Real.cos (inner ℝ w (T a))) ∂μ : ℝ) := integral_ofReal
  rw [hexpand,
    integral_add
      (f := fun ω ↦ ((Real.cos (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω)) -
        Real.sin (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω)) : ℝ) : ℂ))
      (g := fun ω ↦ ((Real.cos (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω)) +
        Real.sin (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω)) : ℝ) : ℂ) * I)
      (hcc_int.sub hss_int).ofReal ((hcs_int.add hsc_int).ofReal.mul_const I),
    integral_mul_const, hre_ofReal, him_ofReal,
    integral_sub (f := fun ω ↦ Real.cos (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω)))
      (g := fun ω ↦ Real.sin (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω))) hcc_int hss_int,
    integral_add (f := fun ω ↦ Real.cos (inner ℝ v (Z ω)) * Real.sin (inner ℝ w (T ω)))
      (g := fun ω ↦ Real.sin (inner ℝ v (Z ω)) * Real.cos (inner ℝ w (T ω))) hcs_int hsc_int,
    hcc, hss, hcs, hsc]
  push_cast
  ring_nf
  simp [I_sq]
  ring

end Helpers

/-! ### Main Equivalence Theorem (Theorem 1) and Corollaries -/

section MainTheorems

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Characterization of Statistical Independence via Sliced Rényi Correlation**:
For `AEMeasurable` Euclidean random vectors `Z : Ω → EuclideanSpace ℝ (Fin D)` and
`T : Ω → EuclideanSpace ℝ (Fin d)` under a probability measure `μ`, `Z` and `T` are
statistically independent (`Z ⟂ᵢ[μ] T`) if and only if `slicedRenyiCorr Z T μ = 0`. -/
theorem theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun {D d : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) :
    slicedRenyiCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T := by
  constructor
  · intro hSI
    rw [indepFun_iff_charFun_prod hZ hT]
    exact charFun_prod_eq_mul_of_slicedRenyiCorr_eq_zero hZ hT hSI
  · exact indepFun_slicedRenyiCorr_eq_zero

/-- **Characterization of Independence via Rényi's Maximal Correlation**:
For `AEMeasurable` Euclidean random vectors `Z` and `T` under a probability measure `μ`,
`renyiMaxCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T`. -/
theorem renyiMaxCorr_eq_zero_iff_indepFun {D d : ℕ} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ) :
    renyiMaxCorr Z T μ = 0 ↔ Z ⟂ᵢ[μ] T := by
  constructor
  · intro hR
    have hSI : slicedRenyiCorr Z T μ = 0 :=
      le_antisymm ((slicedRenyiCorr_le_renyiMaxCorr Z T).trans hR.le)
        (slicedRenyiCorr_nonneg Z T)
    exact (theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun hZ hT).mp hSI
  · exact indepFun_renyiMaxCorr_eq_zero

/-- **Downstream Post-Processing Uninformativeness**:
If `slicedRenyiCorr Z T μ = 0`, then for any measurable downstream map
`F_pred : EuclideanSpace ℝ (Fin D) → G`, the transformed variable `F_pred ∘ Z` is statistically
independent of `T` (`(F_pred ∘ Z) ⟂ᵢ[μ] T`). -/
theorem indepFun_comp_of_slicedRenyiCorr_eq_zero {D d : ℕ} {G : Type*} [MeasurableSpace G]
    [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ (Fin D)} {T : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : AEMeasurable Z μ) (hT : AEMeasurable T μ)
    (hSI : slicedRenyiCorr Z T μ = 0)
    {F_pred : EuclideanSpace ℝ (Fin D) → G} (hF : Measurable F_pred) :
    (F_pred ∘ Z) ⟂ᵢ[μ] T :=
  ((theorem_one_slicedRenyiCorr_eq_zero_iff_indepFun hZ hT).mp hSI).comp hF measurable_id

end MainTheorems

end Papers.arxiv_2302_10701
