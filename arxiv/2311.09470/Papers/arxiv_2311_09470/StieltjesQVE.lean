module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Clenet, François Massol, Jamal
   Najim, "Impact of a block structure on the Lotka-Volterra model", arXiv:2311.09470 (v4),
   https://arxiv.org/abs/2311.09470. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09470.Defs
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Measure.ResolventTransform.Atoms
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Stieltjes Transform Inversion and Community-Reduced Quadratic Vector Equation

Stieltjes transform upper-half-plane properties, empirical spectral resolvent trace formulas,
Stieltjes inversion for open intervals and point masses (together with probability-measure
counterexamples to the unscaled atom formula), block-constant lifting between the `n`-dimensional
and `b`-block Quadratic Vector Equations, and Banach contraction convergence of the iterative
solver on the upper half-plane above the spectral radius threshold.

## Main declarations
* `Papers.arxiv_2311_09470.im_stieltjesTransform_nonneg`,
  `Papers.arxiv_2311_09470.im_stieltjesTransform_pos`
* `Papers.arxiv_2311_09470.stieltjesTransform_spectralMeasure_of_im_pos`
* `Papers.arxiv_2311_09470.tendsto_stieltjesInversion_Ioo`,
  `Papers.arxiv_2311_09470.tendsto_mul_im_stieltjesTransform`
* `Papers.arxiv_2311_09470.not_tendsto_unrepaired_stieltjes_atom_dirac_zero`,
  `Papers.arxiv_2311_09470.not_tendsto_unrepaired_stieltjes_atom_gaussianReal`
* `Papers.arxiv_2311_09470.liftBlockQVE`,
  `Papers.arxiv_2311_09470.isQVESolution_liftBlockQVE_iff`
* `Papers.arxiv_2311_09470.qveStep`, `Papers.arxiv_2311_09470.qveIter`,
  `Papers.arxiv_2311_09470.existsUnique_isReducedBlockQVESolution`,
  `Papers.arxiv_2311_09470.tendsto_qveIter_of_im_gt`

## Source correspondence
* `arXiv:2311.09470v4` (`Review2_main_maths.tex`): `\label{app:stieljes}` (`L1147–1181`),
  `\label{rem:trace_resolvent}` (`L1161–1172`), `\label{prop:block_stielt_inv}` (`L1173–1180`),
  `\label{eq:QVE}` (`L409–429`), `\label{eq:m-special-form}` (`L1197–1228`),
  `\label{eq:b_block_QVE}` (`L1428–1437`).

## Formalization Notes
* In Proposition 4 (`\label{prop:block_stielt_inv}`, `L1178` of `arXiv:2311.09470v4`), the second
  displayed formula writes `\nu(\{x\}) = \pi^{-1} \lim_{y \to 0^+} \mathrm{Im}(g_\nu(x + i y))`
  with prefactor `1 / \pi` instead of `y`. This formula fails both for discrete probability
  measures (`ν = δ_0` at `x = 0`, where `\pi^{-1} \mathrm{Im}(g_\nu(i y)) = (\pi y)^{-1}`
  diverges to `+\infty` rather than `1`, proved in
  `not_tendsto_unrepaired_stieltjes_atom_dirac_zero`) and for absolutely continuous probability
  measures with positive density (`ν = \mathcal{N}(0, 1)` at `x = 0`, where `\nu(\{0\}) = 0`
  while `\pi^{-1} \mathrm{Im}(g_\nu(i y))` stays bounded away from `0` on `(0, 1]`, proved in
  `not_tendsto_unrepaired_stieltjes_atom_gaussianReal`). The exact point-mass recovery identity
  multiplies `\mathrm{Im}(g_\nu(x + i y))` by `y`:
  `\nu(\{x\}) = \lim_{y \to 0^+} y \, \mathrm{Im}(g_\nu(x + i y))`, established in
  `tendsto_mul_im_stieltjesTransform`.

All definitions and theorems in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_09470

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Matrix NNReal

/-! ### 1. Upper-Half-Plane Properties and Resolvent Trace Formula -/

/-- Integral representation of the imaginary part of the Stieltjes transform of a finite measure. -/
theorem im_stieltjesTransform (ν : Measure ℝ) [IsFiniteMeasure ν] (z : ℂ) :
    (stieltjesTransform ν z).im = ∫ lam : ℝ, z.im / ((lam - z.re) ^ 2 + z.im ^ 2) ∂ν := by
  rw [stieltjesTransform_apply, MeasureTheory.im_resolventTransform]

/-- For a finite real measure `ν` and `z` with `0 ≤ z.im`, `Im(g_ν(z)) ≥ 0`. -/
theorem im_stieltjesTransform_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (stieltjesTransform ν z).im := by
  rw [im_stieltjesTransform]
  exact integral_nonneg fun lam ↦ div_nonneg hz (by positivity)

/-- For any nonzero finite real measure `ν` and `z ∈ ℂ⁺` (`0 < z.im`), `Im(g_ν(z)) > 0`;
thus `g_ν` maps the open upper half-plane into itself. -/
theorem im_stieltjesTransform_pos {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    0 < (stieltjesTransform ν z).im := by
  rw [stieltjesTransform_apply]
  exact MeasureTheory.im_resolventTransform_pos hν hz

/-- Norm bound `‖g_ν(z)‖ ≤ |Im(z)|⁻¹ * ν(ℝ)` off the real axis. -/
theorem norm_stieltjesTransform_le (ν : Measure ℝ) [IsFiniteMeasure ν] {z : ℂ} (hz : z.im ≠ 0) :
    ‖stieltjesTransform ν z‖ ≤ |z.im|⁻¹ * ν.real Set.univ := by
  rw [stieltjesTransform_apply]
  exact MeasureTheory.norm_resolventTransform_le hz

/-- Norm bound `‖g_ν(z)‖ ≤ |Im(z)|⁻¹` for any probability measure `ν` on `ℝ` and `Im(z) ≠ 0`. -/
theorem norm_stieltjesTransform_prob_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℂ} (hz : z.im ≠ 0) :
    ‖stieltjesTransform ν z‖ ≤ |z.im|⁻¹ := by
  simpa [probReal_univ] using norm_stieltjesTransform_le ν hz

private lemma notMem_spectrum_hermitian_of_im_ne_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ spectrum ℂ X := by
  rw [hX.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, hzeq⟩
  exact hz (by simp [← hzeq])

/-- Eigenvalue average and normalized resolvent-trace formulas for the Stieltjes transform of the
empirical spectral measure of a Hermitian matrix on the upper half-plane. -/
theorem stieltjesTransform_spectralMeasure_of_im_pos {n : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    stieltjesTransform (X.spectralMeasure hX : Measure ℝ) z =
        (n : ℂ)⁻¹ * ∑ i : Fin n, ((hX.eigenvalues i : ℂ) - z)⁻¹ ∧
      stieltjesTransform (X.spectralMeasure hX : Measure ℝ) z =
        (n : ℂ)⁻¹ * (X - z • 1)⁻¹.trace := by
  refine ⟨?_, stieltjesTransform_spectralMeasure X hX
    (notMem_spectrum_hermitian_of_im_ne_zero hX hz.ne')⟩
  rw [stieltjesTransform_eq_integral, Matrix.integral_spectralMeasure, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-! ### 2. Stieltjes Inversion Formula and Atom-Recovery Counterexamples -/

private lemma continuous_stieltjesTransform_horizontal (ν : Measure ℝ) [IsFiniteMeasure ν]
    {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ ↦ stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  let C : ℝ := ν.real Set.univ / (|y| * |y|)
  have hC_nn : 0 ≤ C := div_nonneg measureReal_nonneg (by positivity)
  refine ⟨ε / (C + 1), div_pos hε (by positivity), fun x hx ↦ ?_⟩
  have hz_im : ∀ u : ℝ, (((u : ℂ) + (y : ℂ) * Complex.I)).im = y := fun u ↦ by simp
  have hsub := MeasureTheory.norm_resolventTransform_sub_le (μ := ν)
    (z := (x : ℂ) + (y : ℂ) * Complex.I) (w := (x₀ : ℂ) + (y : ℂ) * Complex.I)
    (by simp [hy]) (by simp [hy])
  have hdiff : ‖((x : ℂ) + (y : ℂ) * Complex.I) - ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ =
      dist x x₀ := by
    rw [add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, dist_eq_norm]
  rw [← stieltjesTransform_apply, ← stieltjesTransform_apply, hz_im, hz_im, hdiff] at hsub
  rw [dist_eq_norm]
  calc ‖stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I) -
        stieltjesTransform ν ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ dist x x₀ / (|y| * |y|) * ν.real Set.univ := hsub
    _ = dist x x₀ * C := by dsimp [C]; ring
    _ ≤ dist x x₀ * (C + 1) := by gcongr; linarith
    _ < (ε / (C + 1)) * (C + 1) := by gcongr
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Commutation of imaginary part and interval integration for `x ↦ g_ν(x + i y)` when `y ≠ 0`. -/
theorem im_intervalIntegral_stieltjesTransform (ν : Measure ℝ) [IsFiniteMeasure ν]
    (a b : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (∫ x in a..b, stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)).im =
      ∫ x in a..b, (stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)).im := by
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    (continuous_stieltjesTransform_horizontal ν hy).intervalIntegrable a b
  exact (Complex.imCLM.intervalIntegral_comp_comm hint).symm

/-- Stieltjes inversion formula on an open interval `(a, b)` (`a ≤ b`) at continuity endpoints
`ν {a} = 0` and `ν {b} = 0`, written with `Im (∫_a^b g_ν(x + i y) dx)`. -/
theorem tendsto_stieltjesInversion_Ioo (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (ha : ν {a} = 0) (hb : ν {b} = 0) :
    Tendsto (fun y : ℝ ↦
        Real.pi⁻¹ * (∫ x in a..b, stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (ν.real (Set.Ioo a b))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlim := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := ν) hlt
    have ha_real : ν.real {a} = 0 := by simp [measureReal_def, ha]
    have hb_real : ν.real {b} = 0 := by simp [measureReal_def, hb]
    rw [ha_real, hb_real] at hlim
    simp only [add_zero, zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [im_intervalIntegral_stieltjesTransform ν a b hy.ne']
    simp_rw [stieltjesTransform_apply]

/-- Stieltjes inversion formula on `(a, b)` (`a ≤ b`) at continuity endpoints, written with
`∫_a^b Im(g_ν(x + i y)) dx`. -/
theorem tendsto_intervalIntegral_im_stieltjesTransform_Ioo (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a ≤ b) (ha : ν {a} = 0) (hb : ν {b} = 0) :
    Tendsto (fun y : ℝ ↦
        Real.pi⁻¹ * ∫ x in a..b, (stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (ν.real (Set.Ioo a b))) := by
  refine (tendsto_stieltjesInversion_Ioo ν hab ha hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [im_intervalIntegral_stieltjesTransform ν a b hy.ne']

/-- Exact point-mass Stieltjes inversion formula `lim_{y → 0⁺} y * Im(g_ν(x + i y)) = ν({x})`
for any finite real measure `ν` and any `x ∈ ℝ`. -/
theorem tendsto_mul_im_stieltjesTransform (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    Tendsto (fun y : ℝ ↦ y * (stieltjesTransform ν ((x : ℂ) + (y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 (ν.real {x})) := by
  simpa only [stieltjesTransform_apply] using
    MeasureTheory.tendsto_mul_im_resolventTransform (μ := ν) x

/-- For the Dirac probability measure `δ_0` at `x = 0`, the unscaled quantity
`π⁻¹ * Im(g_{δ_0}(i y)) = (π y)⁻¹` diverges to `+∞` as `y → 0⁺`. -/
theorem tendsto_inv_pi_mul_im_stieltjesTransform_dirac_zero_atTop :
    Tendsto
      (fun y : ℝ ↦ Real.pi⁻¹ * (stieltjesTransform (Measure.dirac 0) ((y : ℂ) * Complex.I)).im)
      (𝓝[>] 0) atTop := by
  have heq : (fun y : ℝ ↦
        Real.pi⁻¹ * (stieltjesTransform (Measure.dirac 0) ((y : ℂ) * Complex.I)).im) =ᶠ[𝓝[>] 0]
      fun y : ℝ ↦ Real.pi⁻¹ * y⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [im_stieltjesTransform, integral_dirac]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.mul_re, sub_zero, zero_pow two_ne_zero, zero_add]
    congr 1
    field_simp [hy.ne']
  exact (Filter.Tendsto.const_mul_atTop (inv_pos.mpr Real.pi_pos) tendsto_inv_nhdsGT_zero).congr'
    heq.symm

/-- Counterexample for discrete probability measures: for `ν = δ_0` (`IsProbabilityMeasure ν`) at
`x = 0`, `π⁻¹ * Im(g_ν(0 + i y))` does not converge as `y → 0⁺` to `ν({0}) = 1`. -/
theorem not_tendsto_unrepaired_stieltjes_atom_dirac_zero :
    IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧
      ¬ Tendsto (fun y : ℝ ↦
          Real.pi⁻¹ *
            (stieltjesTransform (Measure.dirac 0) (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 ((Measure.dirac (0 : ℝ)).real {0})) := by
  refine ⟨inferInstance, fun hlim ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_add] at hlim
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_inv_pi_mul_im_stieltjesTransform_dirac_zero_atTop
    _ hlim

/-- Counterexample for absolutely continuous probability measures: for `ν = N(0, 1)` at `x = 0`,
`ν({0}) = 0`, whereas `π⁻¹ * Im(g_ν(0 + i y))` stays bounded below by a positive constant on
`(0, 1]` and therefore does not converge to `ν({0})` as `y → 0⁺`. -/
theorem not_tendsto_unrepaired_stieltjes_atom_gaussianReal :
    IsProbabilityMeasure (gaussianReal 0 1) ∧
      (gaussianReal 0 1).real {0} = 0 ∧
      ¬ Tendsto (fun y : ℝ ↦
          Real.pi⁻¹ *
            (stieltjesTransform (gaussianReal 0 1) (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).im)
        (𝓝[>] 0) (𝓝 ((gaussianReal 0 1).real {0})) := by
  have hatom : (gaussianReal 0 1).real {0} = 0 := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ Real.volume_singleton, ENNReal.toReal_zero]
  refine ⟨inferInstance, hatom, ?_⟩
  rw [hatom]
  intro hlim
  simp only [Complex.ofReal_zero, zero_add] at hlim
  let c₀ : ℝ := Real.pi⁻¹ * (2⁻¹ * gaussianPDFReal 0 1 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    exact mul_pos (inv_pos.mpr Real.pi_pos)
      (mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 1 one_ne_zero))
  have hlower : ∀ y : ℝ, 0 < y → y ≤ 1 →
      c₀ ≤ Real.pi⁻¹ * (stieltjesTransform (gaussianReal 0 1) ((y : ℂ) * Complex.I)).im := by
    intro y hy hy1
    have him : (stieltjesTransform (gaussianReal 0 1) ((y : ℂ) * Complex.I)).im =
        ∫ t : ℝ, (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t := by
      rw [im_stieltjesTransform, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_gaussianPDFReal 0 1).ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t), smul_eq_mul, mul_comm]
      simp
    rw [him]
    have hint : Integrable (fun t : ℝ ↦ (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t) volume := by
      have hbdd : ∀ t : ℝ, ‖(y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t‖ ≤
          y⁻¹ * gaussianPDFReal 0 1 t := fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hy.le (by positivity))
          (gaussianPDFReal_nonneg 0 1 t))]
        refine mul_le_mul_of_nonneg_right ?_ (gaussianPDFReal_nonneg 0 1 t)
        have hden : y ^ 2 ≤ t ^ 2 + y ^ 2 := le_add_of_nonneg_left (sq_nonneg t)
        calc y / (t ^ 2 + y ^ 2)
            ≤ y / y ^ 2 := div_le_div_of_nonneg_left hy.le (sq_pos_of_pos hy) hden
          _ = y⁻¹ := by field_simp [hy.ne']
      have hmeas : Measurable (fun t : ℝ ↦ (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t) :=
        (continuous_const.div ((continuous_pow 2).add continuous_const)
          fun t ↦ (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hy)).ne').measurable.mul
          (measurable_gaussianPDFReal 0 1)
      exact ((integrable_gaussianPDFReal 0 1).const_mul y⁻¹).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hbdd)
    have hsub : ∫ _ in Set.Icc 0 y, ((2 * y)⁻¹ * gaussianPDFReal 0 1 1) ≤
        ∫ t : ℝ, (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t := by
      calc ∫ _ in Set.Icc 0 y, ((2 * y)⁻¹ * gaussianPDFReal 0 1 1)
          ≤ ∫ t in Set.Icc 0 y, (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
              measurableSet_Icc fun t ht ↦ ?_
            have ht0 : 0 ≤ t := ht.1
            have hty : t ≤ y := ht.2
            have ht1 : t ≤ 1 := hty.trans hy1
            have hker : (2 * y)⁻¹ ≤ y / (t ^ 2 + y ^ 2) := by
              have htsq : t ^ 2 + y ^ 2 ≤ 2 * y ^ 2 := by nlinarith
              calc (2 * y)⁻¹ = y / (2 * y ^ 2) := by field_simp [hy.ne']
                _ ≤ y / (t ^ 2 + y ^ 2) :=
                  div_le_div_of_nonneg_left hy.le (by positivity) htsq
            have hpdf : gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 t := by
              simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hsq1 : t ^ 2 ≤ 1 := by nlinarith
              linarith
            exact mul_le_mul hker hpdf (gaussianPDFReal_nonneg 0 1 1) (by positivity)
        _ ≤ ∫ t : ℝ, (y / (t ^ 2 + y ^ 2)) * gaussianPDFReal 0 1 t :=
            setIntegral_le_integral hint (Filter.Eventually.of_forall fun t ↦
              mul_nonneg (div_nonneg hy.le (by positivity)) (gaussianPDFReal_nonneg 0 1 t))
    have hconst : ∫ _ in Set.Icc 0 y, ((2 * y)⁻¹ * gaussianPDFReal 0 1 1) =
        2⁻¹ * gaussianPDFReal 0 1 1 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hy.le, sub_zero, smul_eq_mul]
      field_simp [hy.ne']
    rw [hconst] at hsub
    exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr Real.pi_pos.le)
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Real.pi⁻¹ * (stieltjesTransform (gaussianReal 0 1) ((y : ℂ) * Complex.I)).im < c₀ :=
    hlim.eventually (gt_mem_nhds hc₀_pos)
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨y, hylt, hyIoo⟩ := (hev.and hIoo).exists
  exact (not_le_of_gt hylt) (hlower y hyIoo.1 hyIoo.2.le)

/-! ### 3. Block-Constant Lifting for the Quadratic Vector Equation -/

/-- Block-constant lifting `m_k = mRed_{c(k)}` of a `b`-community QVE vector to all `n` species. -/
def liftBlockQVE {b : ℕ} (blockSize : Fin b → ℕ) (mRed : Fin b → ℂ) :
    Fin (totalSpecies blockSize) → ℂ :=
  fun k ↦ mRed (communityOf blockSize k)

theorem liftBlockQVE_def {b : ℕ} (blockSize : Fin b → ℕ) (mRed : Fin b → ℂ) :
    liftBlockQVE blockSize mRed = fun k ↦ mRed (communityOf blockSize k) := by rfl

@[simp] theorem liftBlockQVE_apply {b : ℕ} (blockSize : Fin b → ℕ) (mRed : Fin b → ℂ)
    (k : Fin (totalSpecies blockSize)) :
    liftBlockQVE blockSize mRed k = mRed (communityOf blockSize k) := by rfl

/-- Exact matrix-vector sum reduction of `(S * m)_k` on block-constant vectors. -/
theorem sum_qveProfileMatrix_mul_liftBlockQVE {b : ℕ} (blockSize : Fin b → ℕ)
    (s : Matrix (Fin b) (Fin b) ℝ) (mRed : Fin b → ℂ) (k : Fin (totalSpecies blockSize)) :
    ∑ ℓ : Fin (totalSpecies blockSize),
        (qveProfileMatrix blockSize s k ℓ : ℂ) * liftBlockQVE blockSize mRed ℓ =
      ∑ j : Fin b,
        (((s (communityOf blockSize k) j ^ 2 + s j (communityOf blockSize k) ^ 2) *
          communityProportions blockSize j : ℝ) : ℂ) * mRed j := by
  rw [sum_univ_eq_sum_communityFinset blockSize]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ ℓ ∈ communityFinset blockSize j,
      (qveProfileMatrix blockSize s k ℓ : ℂ) * liftBlockQVE blockSize mRed ℓ =
        (((s (communityOf blockSize k) j ^ 2 + s j (communityOf blockSize k) ^ 2) /
          (totalSpecies blockSize : ℝ) : ℝ) : ℂ) * mRed j := fun ℓ hℓ ↦ by
    rw [mem_communityFinset_iff] at hℓ
    simp [qveProfileMatrix_apply, hℓ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_communityFinset, nsmul_eq_mul,
    communityProportions_apply]
  push_cast
  ring

/-- Any solution of the `b`-block reduced QVE lifts unconditionally to a solution of the
`n`-dimensional QVE for `qveProfileMatrix blockSize s`. -/
theorem IsReducedBlockQVESolution.isQVESolution_liftBlockQVE {b : ℕ} (blockSize : Fin b → ℕ)
    {s : Matrix (Fin b) (Fin b) ℝ} {z : ℂ} {mRed : Fin b → ℂ}
    (hm : IsReducedBlockQVESolution (communityProportions blockSize) s z mRed) :
    IsQVESolution (qveProfileMatrix blockSize s) z (liftBlockQVE blockSize mRed) := by
  rw [isReducedBlockQVESolution_iff] at hm
  rw [isQVESolution_iff]
  refine ⟨fun k ↦ hm.1 (communityOf blockSize k), fun k ↦ ?_⟩
  rw [liftBlockQVE_apply, sum_qveProfileMatrix_mul_liftBlockQVE, hm.2 (communityOf blockSize k)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- Equivalence between `IsQVESolution` on a block-constant vector and `IsReducedBlockQVESolution`
when every community is nonempty (`∀ i, 0 < blockSize i`). -/
theorem isQVESolution_liftBlockQVE_iff {b : ℕ} {blockSize : Fin b → ℕ}
    (hpos : ∀ i, 0 < blockSize i) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ) (mRed : Fin b → ℂ) :
    IsQVESolution (qveProfileMatrix blockSize s) z (liftBlockQVE blockSize mRed) ↔
      IsReducedBlockQVESolution (communityProportions blockSize) s z mRed := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isQVESolution_liftBlockQVE blockSize⟩
  rw [isQVESolution_iff] at h
  rw [isReducedBlockQVESolution_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · let k := blockSigmaEquiv blockSize ⟨i, ⟨0, hpos i⟩⟩
    simpa [k] using h.1 k
  · let k := blockSigmaEquiv blockSize ⟨i, ⟨0, hpos i⟩⟩
    have hk := h.2 k
    rw [liftBlockQVE_apply, sum_qveProfileMatrix_mul_liftBlockQVE] at hk
    simp only [k, communityOf_blockSigmaEquiv] at hk
    rw [hk]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rfl

/-- Normalized species average `n⁻¹ ∑_k m_k = ∑_i β_i mRed_i` of a block-constant QVE vector. -/
theorem avg_liftBlockQVE {b : ℕ} (blockSize : Fin b → ℕ) (mRed : Fin b → ℂ) :
    ((totalSpecies blockSize : ℂ))⁻¹ *
        ∑ k : Fin (totalSpecies blockSize), liftBlockQVE blockSize mRed k =
      ∑ i : Fin b, (communityProportions blockSize i : ℂ) * mRed i := by
  rcases Nat.eq_zero_or_pos (totalSpecies blockSize) with h0 | hpos
  · simp [h0, communityProportions_apply]
  · rw [sum_univ_eq_sum_communityFinset blockSize, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ k ∈ communityFinset blockSize i, liftBlockQVE blockSize mRed k = mRed i :=
      fun k hk ↦ by rw [mem_communityFinset_iff] at hk; simp [hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_communityFinset, nsmul_eq_mul,
      communityProportions_apply]
    push_cast
    ring

/-- Explicit two-community (`b = 2`) system characterization of `IsReducedBlockQVESolution`. -/
theorem isReducedBlockQVESolution_fin_two_iff (β : Fin 2 → ℝ) (s : Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ) (mRed : Fin 2 → ℂ) :
    IsReducedBlockQVESolution β s z mRed ↔
      (0 < (mRed 0).im ∧ 0 < (mRed 1).im) ∧
        -(mRed 0)⁻¹ = z + ((2 * β 0 * s 0 0 ^ 2 : ℝ) : ℂ) * mRed 0 +
            ((β 1 * (s 0 1 ^ 2 + s 1 0 ^ 2) : ℝ) : ℂ) * mRed 1 ∧
        -(mRed 1)⁻¹ = z + ((β 0 * (s 0 1 ^ 2 + s 1 0 ^ 2) : ℝ) : ℂ) * mRed 0 +
            ((2 * β 1 * s 1 1 ^ 2 : ℝ) : ℂ) * mRed 1 := by
  rw [isReducedBlockQVESolution_iff, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Fin.sum_univ_two]
  refine and_congr_right' (and_congr ?_ ?_)
  · constructor <;> intro h <;> rw [h] <;> push_cast <;> ring
  · constructor <;> intro h <;> rw [h] <;> push_cast <;> ring

/-- Two-community species average `n⁻¹ ∑_k m_k = β₁ m + β₂ m̌` for `twoBlockSizes n₁ n₂`. -/
theorem avg_liftBlockQVE_twoBlockSizes (n₁ n₂ : ℕ) (m₁ m₂ : ℂ) :
    (((n₁ + n₂ : ℕ) : ℂ))⁻¹ *
        ∑ k : Fin (totalSpecies (twoBlockSizes n₁ n₂)),
          liftBlockQVE (twoBlockSizes n₁ n₂) ![m₁, m₂] k =
      (communityProportions (twoBlockSizes n₁ n₂) 0 : ℂ) * m₁ +
        (communityProportions (twoBlockSizes n₁ n₂) 1 : ℂ) * m₂ := by
  simpa [Fin.sum_univ_two] using avg_liftBlockQVE (twoBlockSizes n₁ n₂) ![m₁, m₂]

/-! ### 4. Iterative QVE Scheme and Banach Contraction Convergence -/

/-- One-step fixed-point operator `m ↦ (-(z + ∑_j ((s_{ij}^2 + s_{ji}^2) β_j) m_j)⁻¹)_i` for the
community-reduced `b`-block Quadratic Vector Equation. -/
def qveStep {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ)
    (m : Fin b → ℂ) : Fin b → ℂ :=
  fun i ↦ -(z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j)⁻¹

theorem qveStep_def {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ)
    (m : Fin b → ℂ) :
    qveStep β s z m =
      fun i ↦ -(z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j)⁻¹ := by rfl

@[simp] theorem qveStep_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ)
    (m : Fin b → ℂ) (i : Fin b) :
    qveStep β s z m i =
      -(z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j)⁻¹ := by rfl

/-- Fixed-point sequence `m_0 = -z⁻¹`, `m_{p+1} = qveStep β s z m_p` for numerically and
analytically solving the community-reduced QVE. -/
def qveIter {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ) : ℕ → Fin b → ℂ
  | 0 => fun _ ↦ -z⁻¹
  | p + 1 => qveStep β s z (qveIter β s z p)

theorem qveIter_zero {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ) :
    qveIter β s z 0 = fun _ ↦ -z⁻¹ := by rfl

@[simp] theorem qveIter_zero_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (z : ℂ) (i : Fin b) :
    qveIter β s z 0 i = -z⁻¹ := by rfl

theorem qveIter_succ {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ) (z : ℂ) (p : ℕ) :
    qveIter β s z (p + 1) = qveStep β s z (qveIter β s z p) := by rfl

@[simp] theorem qveIter_succ_apply {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (z : ℂ) (p : ℕ) (i : Fin b) :
    qveIter β s z (p + 1) i =
      -(z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * qveIter β s z p j)⁻¹ := by
  rfl

/-- Explicit two-community (`b = 2`) recurrence for `qveIter`. -/
theorem qveIter_fin_two_succ (β : Fin 2 → ℝ) (s : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) (p : ℕ) :
    qveIter β s z (p + 1) 0 =
        -(z + ((2 * β 0 * s 0 0 ^ 2 : ℝ) : ℂ) * qveIter β s z p 0 +
          ((β 1 * (s 0 1 ^ 2 + s 1 0 ^ 2) : ℝ) : ℂ) * qveIter β s z p 1)⁻¹ ∧
      qveIter β s z (p + 1) 1 =
        -(z + ((β 0 * (s 0 1 ^ 2 + s 1 0 ^ 2) : ℝ) : ℂ) * qveIter β s z p 0 +
          ((2 * β 1 * s 1 1 ^ 2 : ℝ) : ℂ) * qveIter β s z p 1)⁻¹ := by
  refine ⟨?_, ?_⟩ <;> simp only [qveIter_succ_apply, Fin.sum_univ_two] <;> congr 2 <;>
    push_cast <;> ring

private lemma qveIter_eq_iterate {b : ℕ} (β : Fin b → ℝ) (s : Matrix (Fin b) (Fin b) ℝ)
    (z : ℂ) (p : ℕ) :
    qveIter β s z p = (qveStep β s z)^[p] (fun _ ↦ -z⁻¹) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [qveIter_succ, Function.iterate_succ_apply', ih]

private lemma rowSum_rightDiagBetaSymmSq_le {b : ℕ} {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (s : Matrix (Fin b) (Fin b) ℝ) (i : Fin b) :
    ∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * β j ≤ linftyMatNorm (rightDiagBetaSymmSq β s) := by
  have hle := (linftyMatNorm_le_iff (linftyMatNorm_nonneg (rightDiagBetaSymmSq β s))).mp le_rfl i
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans_le hle
  rw [rightDiagBetaSymmSq_apply, abs_of_nonneg (mul_nonneg (by positivity) (hβ j))]

private lemma qveDenom_im_gt_half {b : ℕ} {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (s : Matrix (Fin b) (Fin b) ℝ) {z : ℂ} (hz_im : 0 < z.im)
    (hz_rho : 2 * Real.sqrt (linftyMatNorm (rightDiagBetaSymmSq β s)) < z.im)
    {m : Fin b → ℂ} (hm : ∀ j, ‖m j‖ ≤ (z.im / 2)⁻¹) (i : Fin b) :
    z.im / 2 ≤
      (z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j).im := by
  let ρ : ℝ := linftyMatNorm (rightDiagBetaSymmSq β s)
  have hρ_nn : 0 ≤ ρ := linftyMatNorm_nonneg _
  have hhalf_pos : 0 < z.im / 2 := half_pos hz_im
  have hsqrt_lt : Real.sqrt ρ < z.im / 2 := by linarith
  have hρ_lt : ρ < (z.im / 2) ^ 2 := (Real.sqrt_lt hρ_nn hhalf_pos.le).mp hsqrt_lt
  let S : ℂ := ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j
  have hS_norm : ‖S‖ ≤ z.im / 2 := by
    calc ‖S‖
        ≤ ∑ j : Fin b, ‖(((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m j‖ := norm_sum_le _ _
      _ = ∑ j : Fin b, ((s i j ^ 2 + s j i ^ 2) * β j) * ‖m j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (by positivity) (hβ j))]
      _ ≤ ∑ j : Fin b, ((s i j ^ 2 + s j i ^ 2) * β j) * (z.im / 2)⁻¹ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hm j) (mul_nonneg (by positivity) (hβ j))
      _ = (∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * β j) * (z.im / 2)⁻¹ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ρ * (z.im / 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (rowSum_rightDiagBetaSymmSq_le hβ s i)
            (inv_nonneg.mpr hhalf_pos.le)
      _ ≤ (z.im / 2) ^ 2 * (z.im / 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hρ_lt.le (inv_nonneg.mpr hhalf_pos.le)
      _ = z.im / 2 := by field_simp [hhalf_pos.ne']
  have hSim : -(z.im / 2) ≤ S.im := by
    have habs : |S.im| ≤ z.im / 2 := (Complex.abs_im_le_norm S).trans hS_norm
    linarith [(abs_le.mp habs).1]
  change z.im / 2 ≤ (z + S).im
  rw [Complex.add_im]
  linarith

private lemma neg_inv_im_pos_and_norm_le {w : ℂ} {c : ℝ} (hc : 0 < c) (hw : c ≤ w.im) :
    0 < (-w⁻¹).im ∧ ‖-w⁻¹‖ ≤ c⁻¹ := by
  have hw_im_pos : 0 < w.im := lt_of_lt_of_le hc hw
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im_pos
  have hnsq_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
  have him : 0 < (-w⁻¹).im := by
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hw_im_pos hnsq_pos
  have hnorm_ge : c ≤ ‖w‖ :=
    hw.trans ((le_abs_self w.im).trans (Complex.abs_im_le_norm w))
  have hnorm : ‖-w⁻¹‖ ≤ c⁻¹ := by
    rw [norm_neg, norm_inv]
    exact inv_anti₀ hc hnorm_ge
  exact ⟨him, hnorm⟩

/-- **Convergence of `qveIter` and unique QVE solvability** in
`{m : Fin b → ℂ | (∀ i, 0 < (m i).im) ∧ ∀ i, ‖m i‖ ≤ (z.im / 2)⁻¹}` via Banach contraction
whenever `β ≥ 0`, `0 < z.im`, and `2 √(‖rightDiagBetaSymmSq β s‖_∞) < z.im`. -/
theorem tendsto_qveIter_of_im_gt {b : ℕ}
    {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j) (s : Matrix (Fin b) (Fin b) ℝ) {z : ℂ}
    (hz_im : 0 < z.im)
    (hz_rho : 2 * Real.sqrt (linftyMatNorm (rightDiagBetaSymmSq β s)) < z.im) :
    ∃ mStar : Fin b → ℂ,
      (∀ i, 0 < (mStar i).im) ∧ (∀ i, ‖mStar i‖ ≤ (z.im / 2)⁻¹) ∧
      IsReducedBlockQVESolution β s z mStar ∧
      Tendsto (qveIter β s z) atTop (𝓝 mStar) ∧
      ∀ m' : Fin b → ℂ,
        (∀ i, ‖m' i‖ ≤ (z.im / 2)⁻¹) → IsReducedBlockQVESolution β s z m' → m' = mStar := by
  let R : ℝ := (z.im / 2)⁻¹
  have hhalf_pos : 0 < z.im / 2 := half_pos hz_im
  have hR_pos : 0 < R := inv_pos.mpr hhalf_pos
  let ρ : ℝ := linftyMatNorm (rightDiagBetaSymmSq β s)
  have hρ_nn : 0 ≤ ρ := linftyMatNorm_nonneg _
  have hsqrt_lt : Real.sqrt ρ < z.im / 2 := by linarith
  have hρ_lt : ρ < (z.im / 2) ^ 2 := (Real.sqrt_lt hρ_nn hhalf_pos.le).mp hsqrt_lt
  let Kval : ℝ := ρ / (z.im / 2) ^ 2
  have hK_nn : 0 ≤ Kval := div_nonneg hρ_nn (by positivity)
  have hK_lt : Kval < 1 := (div_lt_one (by positivity)).mpr hρ_lt
  let K : ℝ≥0 := ⟨Kval, hK_nn⟩
  have hK_lt_one : K < 1 := by exact_mod_cast hK_lt
  let Bset : Set (Fin b → ℂ) := Metric.closedBall 0 R
  have hB_closed : IsClosed Bset := Metric.isClosed_closedBall
  have : CompleteSpace Bset := hB_closed.completeSpace_coe
  have mem_B_iff : ∀ m : Fin b → ℂ, m ∈ Bset ↔ ∀ i, ‖m i‖ ≤ R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
  let m₀_val : Fin b → ℂ := fun _ ↦ -z⁻¹
  have hm₀_mem : m₀_val ∈ Bset :=
    (mem_B_iff m₀_val).mpr fun _ ↦
      (neg_inv_im_pos_and_norm_le hhalf_pos (by linarith : z.im / 2 ≤ z.im)).2
  let m₀ : Bset := ⟨m₀_val, hm₀_mem⟩
  let _instNonempty : Nonempty Bset := ⟨m₀⟩
  have hstep_props : ∀ m : Fin b → ℂ, m ∈ Bset →
      (∀ i, 0 < (qveStep β s z m i).im) ∧ qveStep β s z m ∈ Bset := by
    intro m hm
    have hm' := (mem_B_iff m).mp hm
    have hall : ∀ i, 0 < (qveStep β s z m i).im ∧ ‖qveStep β s z m i‖ ≤ R := fun i ↦
      neg_inv_im_pos_and_norm_le hhalf_pos (qveDenom_im_gt_half hβ s hz_im hz_rho hm' i)
    exact ⟨fun i ↦ (hall i).1, (mem_B_iff _).mpr fun i ↦ (hall i).2⟩
  let T : Bset → Bset := fun m ↦ ⟨qveStep β s z m.1, (hstep_props m.1 m.2).2⟩
  have hT_contract : ContractingWith K T := by
    refine ⟨hK_lt_one, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro m₁ m₂
    rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    let w₁ : ℂ := z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m₁.1 j
    let w₂ : ℂ := z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m₂.1 j
    have hw₁_im : z.im / 2 ≤ w₁.im :=
      qveDenom_im_gt_half hβ s hz_im hz_rho ((mem_B_iff m₁.1).mp m₁.2) i
    have hw₂_im : z.im / 2 ≤ w₂.im :=
      qveDenom_im_gt_half hβ s hz_im hz_rho ((mem_B_iff m₂.1).mp m₂.2) i
    have hw₁_norm : z.im / 2 ≤ ‖w₁‖ :=
      hw₁_im.trans ((le_abs_self w₁.im).trans (Complex.abs_im_le_norm w₁))
    have hw₂_norm : z.im / 2 ≤ ‖w₂‖ :=
      hw₂_im.trans ((le_abs_self w₂.im).trans (Complex.abs_im_le_norm w₂))
    have hw₁_ne : w₁ ≠ 0 := fun h ↦ by simp [h] at hw₁_norm; linarith
    have hw₂_ne : w₂ ≠ 0 := fun h ↦ by simp [h] at hw₂_norm; linarith
    have hdiff_eq : (T m₁).1 i - (T m₂).1 i = (w₁ - w₂) / (w₁ * w₂) := by
      change -w₁⁻¹ - -w₂⁻¹ = (w₁ - w₂) / (w₁ * w₂)
      field_simp
      ring
    have hw_diff : ‖w₁ - w₂‖ ≤ ρ * dist m₁ m₂ := by
      have hsub : w₁ - w₂ =
          ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * (m₁.1 j - m₂.1 j) := by
        dsimp [w₁, w₂]
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
      rw [hsub]
      calc ‖∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * (m₁.1 j - m₂.1 j)‖
          ≤ ∑ j : Fin b, ‖(((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * (m₁.1 j - m₂.1 j)‖ :=
            norm_sum_le _ _
        _ = ∑ j : Fin b, ((s i j ^ 2 + s j i ^ 2) * β j) * ‖m₁.1 j - m₂.1 j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (by positivity) (hβ j))]
        _ ≤ ∑ j : Fin b, ((s i j ^ 2 + s j i ^ 2) * β j) * dist m₁ m₂ := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by positivity) (hβ j))
            rw [Subtype.dist_eq, dist_eq_norm]
            exact norm_le_pi_norm (m₁.1 - m₂.1) j
        _ = (∑ j : Fin b, (s i j ^ 2 + s j i ^ 2) * β j) * dist m₁ m₂ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ρ * dist m₁ m₂ :=
            mul_le_mul_of_nonneg_right (rowSum_rightDiagBetaSymmSq_le hβ s i) dist_nonneg
    rw [Pi.sub_apply, hdiff_eq, norm_div, norm_mul]
    calc ‖w₁ - w₂‖ / (‖w₁‖ * ‖w₂‖)
        ≤ (ρ * dist m₁ m₂) / ((z.im / 2) * (z.im / 2)) := by
          refine div_le_div₀ (mul_nonneg hρ_nn dist_nonneg) hw_diff (by positivity) ?_
          exact mul_le_mul hw₁_norm hw₂_norm hhalf_pos.le (by positivity)
      _ = (K : ℝ) * dist m₁ m₂ := by
          change (ρ * dist m₁ m₂) / ((z.im / 2) * (z.im / 2)) = (ρ / (z.im / 2) ^ 2) * dist m₁ m₂
          ring
  let mFix : Bset := ContractingWith.fixedPoint T hT_contract
  have hmFix_eq : T mFix = mFix := hT_contract.fixedPoint_isFixedPt
  have hmFix_step : qveStep β s z mFix.1 = mFix.1 := congrArg Subtype.val hmFix_eq
  have hmFix_im : ∀ i, 0 < (mFix.1 i).im := by
    rw [← hmFix_step]
    exact (hstep_props mFix.1 mFix.2).1
  have hmFix_qve : IsReducedBlockQVESolution β s z mFix.1 := by
    rw [isReducedBlockQVESolution_iff]
    refine ⟨hmFix_im, fun i ↦ ?_⟩
    let w : ℂ := z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * mFix.1 j
    have hw_im : z.im / 2 ≤ w.im :=
      qveDenom_im_gt_half hβ s hz_im hz_rho ((mem_B_iff mFix.1).mp mFix.2) i
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im; linarith
    have hi : mFix.1 i = -w⁻¹ := by
      have h1 := congrFun hmFix_step i
      simpa [qveStep_apply, w] using h1.symm
    rw [hi, neg_inv, neg_neg, inv_inv]
    dsimp [w]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rfl
  have htendsto : Tendsto (qveIter β s z) atTop (𝓝 mFix.1) := by
    have hsub : Tendsto (fun p ↦ T^[p] m₀) atTop (𝓝 mFix) :=
      hT_contract.tendsto_iterate_fixedPoint m₀
    have hval := continuous_subtype_val.continuousAt.tendsto.comp hsub
    refine hval.congr fun p ↦ ?_
    have hit : ((T^[p] m₀).1) = (qveStep β s z)^[p] m₀_val := by
      induction p with
      | zero => rfl
      | succ p ih => simp only [Function.iterate_succ_apply', T, ih]
    rw [Function.comp_apply, hit, ← qveIter_eq_iterate]
  refine ⟨mFix.1, hmFix_im, (mem_B_iff mFix.1).mp mFix.2, hmFix_qve, htendsto, ?_⟩
  intro m' hm'_norm hm'_qve
  have hm'_mem : m' ∈ Bset := (mem_B_iff m').mpr hm'_norm
  have hm'_fixed : T ⟨m', hm'_mem⟩ = ⟨m', hm'_mem⟩ := by
    ext i
    rw [isReducedBlockQVESolution_iff] at hm'_qve
    have heq := hm'_qve.2 i
    have hcast : (∑ j : Fin b, (((s i j) ^ 2 + (s j i) ^ 2) * β j : ℂ) * m' j) =
        ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m' j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      rfl
    rw [hcast] at heq
    change -(z + ∑ j : Fin b, (((s i j ^ 2 + s j i ^ 2) * β j : ℝ) : ℂ) * m' j)⁻¹ = m' i
    rw [← heq, neg_inv, neg_neg, inv_inv]
  exact congrArg Subtype.val (hT_contract.fixedPoint_unique hm'_fixed)

/-- **Unique solvability of `IsReducedBlockQVESolution`** in the bounded upper-half-plane domain
`{m : Fin b → ℂ | (∀ i, 0 < (m i).im) ∧ ∀ i, ‖m i‖ ≤ (z.im / 2)⁻¹}` whenever `β ≥ 0`, `0 < z.im`,
and `2 √(‖rightDiagBetaSymmSq β s‖_∞) < z.im`. -/
theorem existsUnique_isReducedBlockQVESolution {b : ℕ}
    {β : Fin b → ℝ} (hβ : ∀ j, 0 ≤ β j) (s : Matrix (Fin b) (Fin b) ℝ) {z : ℂ}
    (hz_im : 0 < z.im)
    (hz_rho : 2 * Real.sqrt (linftyMatNorm (rightDiagBetaSymmSq β s)) < z.im) :
    ∃! mStar : Fin b → ℂ,
      (∀ i, 0 < (mStar i).im) ∧ (∀ i, ‖mStar i‖ ≤ (z.im / 2)⁻¹) ∧
        IsReducedBlockQVESolution β s z mStar := by
  obtain ⟨mStar, him, hnorm, hqve, _, huniq⟩ :=
    tendsto_qveIter_of_im_gt hβ s hz_im hz_rho
  exact ⟨mStar, ⟨him, hnorm, hqve⟩, fun m' ⟨_, hm'_norm, hm'_qve⟩ ↦ huniq m' hm'_norm hm'_qve⟩

end

end Papers.arxiv_2311_09470

end
