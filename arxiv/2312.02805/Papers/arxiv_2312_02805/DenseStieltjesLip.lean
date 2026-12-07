module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.StieltjesTransform
public import TauCeti.Analysis.Normed.Group.LocallyBounded

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Vitali

/-!
# Dense Stieltjes Kernel in the Lipschitz Regime (`λ → ∞`)

Constructs the large-`λ` limit `denseStieltjesKernelLip` of `sparseStieltjesKernel` on the open
upper half-plane `ℂ⁺ = {z : ℂ | 0 < z.im}` for coordinate-Lipschitz kernels
`IsLipschitzIERKernel f`, proves its Herglotz positivity, continuity, integral equation
(Eq. `(2.5)`), and Stieltjes transform identification for `denseLSD` (`arXiv:2312.02805v1`,
Proposition 1.2(b) and Corollary 2.11 in the Lipschitz case), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».differentiableOn_integral_kernel_mul`: holomorphy of kernel-weighted
  resolvent integrals on `{z : ℂ | 0 < z.im}`.
* `Papers.«arxiv-2312.02805».denseStieltjesKernelLip`, `denseStieltjesKernelLip_def`:
  large-`λ` limit of `sparseStieltjesKernel` for `IsLipschitzIERKernel f`.
* `Papers.«arxiv-2312.02805».tendsto_nat_sparseStieltjesKernel_lip`,
  `norm_denseStieltjesKernelLip_le`, `im_denseStieltjesKernelLip_nonneg`,
  `tendsto_sparseStieltjesKernel_atTop_lip`, `denseStieltjesKernelLip_eq`,
  `im_denseStieltjesKernelLip_pos`, `continuousOn_denseStieltjesKernelLip`,
  `resolventTransform_denseLSD_eq_integral_lip`: Herglotz, holomorphy, integral equation, and
  `λ → ∞` convergence in the Lipschitz regime.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`):
* Section 2.1, Proposition 1.2(b) (`main.tex:319`, Eq. `(2.5)`): Lipschitz kernel
  existence, uniqueness, and Stieltjes representation.
* Section 2.2, Corollary 2.11: kernel convergence as
  `λ → ∞` on `ℂ⁺` via Vitali's theorem and fixed-point stability in `DenseStieltjesSpace`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

/-! ### Section 1: Integral, Herglotz, Vitali, and holomorphic-integral helpers -/

private lemma ae_nonneg_of_Iio_zero {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y :=
  ae_iff.mpr (by convert hμ using 2; ext y; simp)

private lemma integral_Ioi_exp_neg_mul {α : ℂ} (hα : 0 < α.re) :
    ∫ v in Set.Ioi (0 : ℝ), Complex.exp (-α * (v : ℂ)) = α⁻¹ := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hint : IntegrableOn (fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi (0 : ℝ) hα)
      ((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    rw [Complex.norm_exp]
    exact le_of_eq (congrArg Real.exp (by simp [Complex.mul_re]))
  have htend : Tendsto (fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_congr' ?_).mpr
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)))
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v _
    rw [Complex.norm_exp]
    exact congrArg Real.exp (by simp [Complex.mul_re])
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (f := fun v : ℝ ↦ -α⁻¹ * Complex.exp (-α * (v : ℂ)))
    (f' := fun v : ℝ ↦ Complex.exp (-α * (v : ℂ))) (m := 0)
    (fun v _ ↦ (((hasDerivAt_id v).ofReal_comp.const_mul (-α)).cexp.const_mul (-α⁻¹)).congr_deriv
      (by simp only [id_eq, Complex.ofReal_one, mul_one]; field_simp [hα0]))
    hint (by simpa using htend.const_mul (-α⁻¹))

private lemma integrableOn_pow_mul_exp_neg {η : ℝ} (hη : 0 < η) (k : ℕ) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-η * v)) (Set.Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hη) (by fun_prop)
    (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [Ici_mem_atTop (0 : ℝ), (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
    (η / 2) (half_pos hη)).eventually (gt_mem_nhds zero_lt_one)] with v hv hlt
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv k) (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    show v ^ k * Real.exp (-η * v) =
      (v ^ (k : ℝ) * Real.exp (-(η / 2) * v)) * Real.exp (-(η / 2) * v) by
      rw [Real.rpow_natCast, mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hlt.le

private lemma integral_Ioi_pow_mul_exp_neg_real {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ k * Real.exp (-η * v) = (k.factorial : ℝ) / η ^ (k + 1) := by
  have hint (n : ℕ) : IntegrableOn (fun v : ℝ ↦ v ^ n * Real.exp (-η * v)) (Set.Ioi 0) :=
    integrableOn_pow_mul_exp_neg hη n
  have htend (n : ℕ) : Tendsto (fun v : ℝ ↦ v ^ n * Real.exp (-η * v)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_congr' ?_).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n η hη)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hv.le n) (Real.exp_pos _).le),
      Real.rpow_natCast]
  induction k with
  | zero =>
    have h0 := congrArg Complex.re (integral_Ioi_exp_neg_mul (α := (η : ℂ)) (by simpa using hη))
    have hreal : (∫ v in Set.Ioi (0 : ℝ), Complex.exp (-(η : ℂ) * (v : ℂ))) =
        ((∫ v in Set.Ioi (0 : ℝ), Real.exp (-η * v) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by simp [Complex.ofReal_exp]
    rw [hreal, Complex.ofReal_re, ← Complex.ofReal_inv, Complex.ofReal_re] at h0
    simpa [one_div] using h0
  | succ k ih =>
    have hsub : (fun v : ℝ ↦ ((k + 1 : ℝ) * v ^ k - η * v ^ (k + 1)) * Real.exp (-η * v)) =
        fun v : ℝ ↦ (k + 1 : ℝ) * (v ^ k * Real.exp (-η * v)) -
          η * (v ^ (k + 1) * Real.exp (-η * v)) := by ext v; ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (f := fun v : ℝ ↦ v ^ (k + 1) * Real.exp (-η * v))
      (f' := fun v : ℝ ↦ ((k + 1 : ℝ) * v ^ k - η * v ^ (k + 1)) * Real.exp (-η * v)) (m := 0)
      (fun v _ ↦ (((hasDerivAt_pow (k + 1) v).mul
        (((hasDerivAt_id v).const_mul (-η)).exp)).congr_deriv (by simp; ring)))
      (by rw [hsub]; exact ((hint k).const_mul _).sub ((hint (k + 1)).const_mul _)) (htend (k + 1))
    simp only [zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at hftc
    rw [hsub, integral_sub ((hint k).const_mul _) ((hint (k + 1)).const_mul _),
      integral_const_mul, integral_const_mul, ih] at hftc
    have hres := congrArg (fun x ↦ η⁻¹ * x)
      (show η * (∫ v in Set.Ioi (0 : ℝ), v ^ (k + 1) * Real.exp (-η * v)) =
        (k + 1 : ℝ) * ((k.factorial : ℝ) / η ^ (k + 1)) by linear_combination -hftc)
    rw [inv_mul_cancel_left₀ hη.ne'] at hres
    rw [hres, Nat.factorial_succ]
    push_cast
    field_simp [hη.ne']
    ring

/-- Any family of upper-half-plane functions bounded by `(Im z)⁻¹` is locally bounded on `ℂ⁺`. -/
theorem isLocallyBoundedOn_im_inv {ι : Type*} {F : ι → ℂ → ℂ}
    (hF : ∀ i, ∀ z : ℂ, 0 < z.im → ‖F i z‖ ≤ z.im⁻¹) :
    TauCeti.IsLocallyBoundedOn F {z : ℂ | 0 < z.im} := by
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hKΩ hKcpt
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ h ↦ False.elim h⟩
  · obtain ⟨z₀, hz₀K, hz₀_min⟩ := hKcpt.exists_isMinOn hKne Complex.continuous_im.continuousOn
    have hz₀_pos : 0 < z₀.im := hKΩ hz₀K
    exact ⟨z₀.im⁻¹, fun i z hzK ↦ (hF i z (hKΩ hzK)).trans (inv_anti₀ hz₀_pos (hz₀_min hzK))⟩

/-- Imaginary-part lower bound for the denominator `z + ∫ f(x, y) H(y) dμ_w(y)`. -/
theorem dense_denom_im_ge {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (hf_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y)
    {H : ℝ → ℂ} (hH_im : ∀ y : ℝ, 0 ≤ y → 0 ≤ (H y).im) (z : ℂ) {x : ℝ} (hx : 0 ≤ x)
    (hint : Integrable (fun y ↦ (f x y : ℂ) * H y) (μ_w : Measure ℝ)) :
    z.im ≤ (z + ∫ y, (f x y : ℂ) * H y ∂(μ_w : Measure ℝ)).im := by
  rw [Complex.add_im, le_add_iff_nonneg_right, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
  simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]
  exact mul_nonneg (hf_nn hx hy) (hH_im y hy)

/-- Difference bound `‖-d₁⁻¹ - (-d₂⁻¹)‖ ≤ ‖d₁ - d₂‖ / η²` when `η ≤ Im d₁, Im d₂`. -/
theorem dense_inv_sub_le {η : ℝ} (hη : 0 < η) {d₁ d₂ : ℂ}
    (hd₁ : η ≤ d₁.im) (hd₂ : η ≤ d₂.im) : ‖-d₁⁻¹ - (-d₂⁻¹)‖ ≤ ‖d₁ - d₂‖ / η ^ 2 := by
  have hn₁ : η ≤ ‖d₁‖ := hd₁.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hn₂ : η ≤ ‖d₂‖ := hd₂.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hne₁ : d₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn₁; linarith
  have hne₂ : d₂ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn₂; linarith
  rw [show -d₁⁻¹ - (-d₂⁻¹) = (d₁ - d₂) / (d₁ * d₂) by field_simp [hne₁, hne₂]; ring,
    norm_div, norm_mul, sq]
  exact div_le_div₀ (norm_nonneg _) le_rfl (mul_pos hη hη)
    (mul_le_mul hn₁ hn₂ hη.le (hη.le.trans hn₁))

/-- Right-slice measurability of a kernel continuous on `[0, ∞)²` under `μ_w((-∞, 0)) = 0`. -/
theorem aestronglyMeasurable_kernel_right {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : AEStronglyMeasurable (fun y ↦ f x y) (μ_w : Measure ℝ) :=
  (hf_cont.comp_continuous (continuous_const.prodMk (continuous_const.max continuous_id))
    fun y ↦ ⟨hx, le_max_left 0 y⟩).aestronglyMeasurable.congr
    (by filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy; dsimp; rw [max_eq_right hy])

/-- Integrability of `(f x y : ℂ) * H y` under kernel bounds, measurability, and uniform bound
on `H`. -/
theorem integrable_kernel_mul_of_norm_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {C_f B : ℝ} (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    {H : ℝ → ℂ} (hH_meas : AEStronglyMeasurable H (μ_w : Measure ℝ))
    (hH_bnd : ∀ y : ℝ, 0 ≤ y → ‖H y‖ ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun y ↦ (f x y : ℂ) * H y) (μ_w : Measure ℝ) :=
  Integrable.mono' (integrable_const (C_f * B))
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_kernel_right hμ hf_cont hx)).mul hH_meas)
    (by filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd hx hy).1]
        exact mul_le_mul (hf_bdd hx hy).2 (hH_bnd y hy) (norm_nonneg _)
          (le_trans (hf_bdd hx hy).1 (hf_bdd hx hy).2))

/-- Holomorphy on `{z : ℂ | 0 < z.im}` of `z ↦ ∫ f(max 0 x, y) H(z, y) dμ_w(y)` for any
uniformly Herglotz-bounded holomorphic family `H`. -/
theorem differentiableOn_integral_kernel_mul {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {H : ℂ → ℝ → ℂ}
    (hH_diff : ∀ y : ℝ, 0 ≤ y → DifferentiableOn ℂ (fun z ↦ H z y) {z : ℂ | 0 < z.im})
    (hH_bnd : ∀ z : ℂ, 0 < z.im → ∀ y : ℝ, 0 ≤ y → ‖H z y‖ ≤ z.im⁻¹)
    (hH_meas : ∀ z : ℂ, 0 < z.im → AEStronglyMeasurable (H z) (μ_w : Measure ℝ)) (x : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ y, (f (max 0 x) y : ℂ) * H z y ∂(μ_w : Measure ℝ))
      {z : ℂ | 0 < z.im} := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.exists_pos_bound
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let r : ℝ := z₀.im / 4
  have hr_pos : 0 < r := by positivity
  have hball_im : ∀ c ∈ Metric.ball z₀ r, ∀ w ∈ Metric.ball c r, z₀.im / 2 < w.im := by
    intro c hc w hw
    have hdist : dist w z₀ < z₀.im / 2 :=
      (dist_triangle w c z₀).trans_lt (add_lt_add (mem_ball.mp hw) (mem_ball.mp hc) |>.trans_eq
        (by dsimp [r]; ring))
    have him : |z₀.im - w.im| < z₀.im / 2 :=
      ((Complex.abs_im_le_norm (z₀ - w)).trans_eq (by rw [← dist_eq_norm, dist_comm])).trans_lt
        hdist
    linarith [le_abs_self (z₀.im - w.im)]
  have hc_im : ∀ c ∈ Metric.ball z₀ r, 0 < c.im := fun c hc ↦
    lt_trans (by positivity) (hball_im c hc c (mem_ball_self hr_pos))
  have hderiv_bnd : ∀ y : ℝ, 0 ≤ y → ∀ c ∈ Metric.ball z₀ r,
      ‖deriv (fun z ↦ H z y) c‖ ≤ 16 / z₀.im ^ 2 := fun y hy c hc ↦ by
    have hsub : Metric.ball c r ⊆ Ω := fun w hw ↦ lt_trans (by positivity) (hball_im c hc w hw)
    have hmaps : MapsTo (fun z ↦ H z y) (Metric.ball c r) (Metric.closedBall (H c y) (4 / z₀.im)) :=
      fun w hw ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have hw_pos : 0 < w.im := hsub hw
        have hwi : w.im⁻¹ ≤ (z₀.im / 2)⁻¹ := inv_anti₀ (by positivity) (hball_im c hc w hw).le
        have hci : c.im⁻¹ ≤ (z₀.im / 2)⁻¹ :=
          inv_anti₀ (by positivity) (hball_im c hc c (mem_ball_self hr_pos)).le
        refine (norm_sub_le _ _).trans ((add_le_add (hH_bnd w hw_pos y hy)
          (hH_bnd c (hc_im c hc) y hy)).trans ((add_le_add hwi hci).trans_eq ?_))
        field_simp [hz₀_pos.ne']
        ring
    refine (Complex.norm_deriv_le_div_of_mapsTo_ball ((hH_diff y hy).mono hsub) hmaps hr_pos)
      |>.trans_eq ?_
    dsimp [r]
    field_simp [hz₀_pos.ne']
    ring
  have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ (f (max 0 x) y : ℂ)) (μ_w : Measure ℝ) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_kernel_right hμ hf.continuousOn (le_max_left 0 x))
  have hG_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun y : ℝ ↦ (f (max 0 x) y : ℂ) * H z y) (μ_w : Measure ℝ) := by
    filter_upwards [ball_mem_nhds z₀ hr_pos] with z hz
    exact hf_meas.mul (hH_meas z (hc_im z hz))
  have hG_int : Integrable (fun y : ℝ ↦ (f (max 0 x) y : ℂ) * H z₀ y) (μ_w : Measure ℝ) := by
    refine Integrable.mono' (integrable_const (C_f * z₀.im⁻¹))
      (hf_meas.mul (hH_meas z₀ hz₀_pos)) ?_
    filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg (le_max_left 0 x) hy)]
    exact mul_le_mul (hf_bdd (le_max_left 0 x) hy) (hH_bnd z₀ hz₀_pos y hy) (norm_nonneg _)
      (hf.nonneg (le_max_left 0 x) hy |>.trans (hf_bdd (le_max_left 0 x) hy))
  have hderiv_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ (f (max 0 x) y : ℂ) * deriv (fun z ↦ H z y) z₀) (μ_w : Measure ℝ) := by
    let w : ℕ → ℂ := fun n ↦ z₀ + (((n : ℝ) + 1 : ℝ)⁻¹ : ℂ)
    have hw_im (n : ℕ) : 0 < (w n).im := by simp [w, hz₀_pos]
    have hw_ne (n : ℕ) : w n ≠ z₀ := by
      intro h
      have h0 : (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹ = 0 := by
        have h' := congrArg (· - z₀) h
        dsimp only [w] at h'
        rwa [add_sub_cancel_left, sub_self] at h'
      have h1 : ((n : ℝ) + 1 : ℝ) = 0 := Complex.ofReal_eq_zero.mp (inv_eq_zero.mp h0)
      linarith
    have hw_lim : Tendsto w atTop (𝓝 z₀) := by
      have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ)⁻¹ : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hr
      simpa [w] using tendsto_const_nhds.add hinv
    have hd_meas : AEStronglyMeasurable (fun y : ℝ ↦ deriv (fun z ↦ H z y) z₀)
        (μ_w : Measure ℝ) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
        ((hH_meas (w n) (hw_im n)).sub (hH_meas z₀ hz₀_pos)).mul_const (((n : ℝ) + 1 : ℝ) : ℂ))
        ?_
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
      have hd := ((hH_diff y hy).differentiableAt (hΩ.mem_nhds hz₀)).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hcomp := hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim
        (Eventually.of_forall fun n ↦ hw_ne n))
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      simp [w, slope_def_module, mul_comm]
    exact hf_meas.mul hd_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y ↦ (f (max 0 x) y : ℂ) * H z y)
    (F' := fun z y ↦ (f (max 0 x) y : ℂ) * deriv (fun w ↦ H w y) z)
    (ball_mem_nhds z₀ hr_pos) hG_meas hG_int hderiv_meas ?_
    (integrable_const (C_f * (16 / z₀.im ^ 2))) ?_).2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy c hc
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.nonneg (le_max_left 0 x) hy)]
    exact mul_le_mul (hf_bdd (le_max_left 0 x) hy) (hderiv_bnd y hy c hc) (norm_nonneg _)
      (hf.nonneg (le_max_left 0 x) hy |>.trans (hf_bdd (le_max_left 0 x) hy))
  · filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy c hc
    exact (((hH_diff y hy).differentiableAt (hΩ.mem_nhds (hc_im c hc))).hasDerivAt).const_mul _

/-- Shared openness, inclusion, and accumulation-point package for Vitali's theorem on
`{z : ℂ | R < z.im} ⊆ {z : ℂ | 0 < z.im}` (`R ≥ 0`). -/
theorem upperHalfPlane_highIm_vitali_setup {R : ℝ} (hR : 0 ≤ R) :
    let Ω : Set ℂ := {z : ℂ | 0 < z.im}
    let A : Set ℂ := {z : ℂ | R < z.im}
    let z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
    IsOpen Ω ∧ IsOpen A ∧ A ⊆ Ω ∧ z₀ ∈ A ∧ z₀ ∈ Ω ∧ AccPt z₀ (𝓟 A) := by
  have hA : IsOpen {z : ℂ | R < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀_mem : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ {z : ℂ | R < z.im} := by simp
  have hfreq : ∀ᶠ w in 𝓝[≠] (((R + 1 : ℝ) : ℂ) * Complex.I), w ∈ {z : ℂ | R < z.im} :=
    mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hz₀_mem)
  refine ⟨isOpen_lt continuous_const Complex.continuous_im, hA,
    fun _ hw ↦ hR.trans_lt hw, hz₀_mem, hR.trans_lt (by simp),
    accPt_iff_frequently_nhdsNE.mpr hfreq.frequently⟩

/-! ### Section 2: Lipschitz case `denseStieltjesKernelLip` (`λ → ∞`) -/

private lemma norm_besselTransform_exp_sub_first_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.im) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) :
    ‖((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
        besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
          khorunzhyFixedPoint f μ_w lam z (Real.toNNReal y, Real.toNNReal (w / lam)))) u -
        (-Complex.I * (u : ℂ) * sparseStieltjesKernel f μ_w lam z y)‖ ≤
      u ^ 2 / z.im ^ 2 * Real.exp (u / z.im) := by
  let φ := khorunzhyFixedPoint f μ_w lam z
  let K : ℝ → ℂ := fun w ↦ Complex.exp (-((lam : ℂ) * (degreeFn f μ_w y : ℂ)) +
    (lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (w / lam)))
  have hK_meas : AEStronglyMeasurable K (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul
      (φ.continuous_toFun.comp (continuous_const.prodMk (continuous_real_toNNReal.comp
        (continuous_id.div_const lam))))))).aestronglyMeasurable
  have hK_bnd : ∀ w : ℝ, ‖K w‖ ≤ 1 := fun w ↦ by
    have hcl := norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one hf hμ hlam hz
      (Real.toNNReal y) (Real.toNNReal (w / lam))
    simpa only [K, Real.coe_toNNReal y hy] using hcl
  have hB_eq : ((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (w / lam)))) u = besselTransform z K u := by
    rw [besselTransform_def, besselTransform_def, mul_left_comm, ← integral_const_mul]
    refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_)
    dsimp [K]
    rw [Complex.exp_add, Complex.ofReal_exp]
    push_cast
    rw [neg_mul]
    ring
  rw [hB_eq, besselTransform_eq_tsum hz hK_meas (Eventually.of_forall hK_bnd) hu]
  let a : ℕ → ℂ := fun k ↦
    ((-1 : ℂ) ^ k * (u : ℂ) ^ (k + 1) / ((k.factorial : ℂ) * (k + 1).factorial)) *
      ∫ w in Set.Ioi (0 : ℝ), (w : ℂ) ^ k * Complex.exp (Complex.I * (w : ℂ) * z) * K w
  have ha0 : a 0 = -Complex.I * (u : ℂ) * sparseStieltjesKernel f μ_w lam z y := by
    simp only [a, pow_zero, zero_add, pow_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, one_mul, div_one]
    rw [sparseStieltjesKernel_def, max_eq_right hy]
    let J : ℂ := ∫ w in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (w : ℂ) * z) * K w
    have hK_eq : ∫ w in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (w : ℂ) * z) *
        Complex.exp (-((lam : ℂ) * (degreeFn f μ_w y : ℂ)) +
          (lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (w / lam))) = J := rfl
    rw [hK_eq]
    calc (u : ℂ) * J = (1 : ℂ) * ((u : ℂ) * J) := (one_mul _).symm
      _ = (-Complex.I * Complex.I) * ((u : ℂ) * J) := by simp
      _ = -Complex.I * (u : ℂ) * (Complex.I * J) := by ring
  have hint_norm (k : ℕ) :
      ‖∫ w in Set.Ioi (0 : ℝ), (w : ℂ) ^ k * Complex.exp (Complex.I * (w : ℂ) * z) * K w‖ ≤
        (k.factorial : ℝ) / z.im ^ (k + 1) := by
    have hle : ‖∫ w in Set.Ioi (0 : ℝ),
          (w : ℂ) ^ k * Complex.exp (Complex.I * (w : ℂ) * z) * K w‖ ≤
        ∫ w in Set.Ioi (0 : ℝ), w ^ k * Real.exp (-z.im * w) :=
      norm_integral_le_of_norm_le (integrableOn_pow_mul_exp_neg hz k) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hw.le, Complex.norm_exp,
          show (Complex.I * (w : ℂ) * z).re = -z.im * w by simp [Complex.mul_re]; ring]
        exact mul_le_of_le_one_right
          (mul_nonneg (pow_nonneg hw.le k) (Real.exp_pos _).le) (hK_bnd w))
    exact hle.trans_eq (integral_Ioi_pow_mul_exp_neg_real hz k)
  have htail_le (k : ℕ) :
      ‖a (k + 1)‖ ≤ (u ^ 2 / z.im ^ 2) * ((u / z.im) ^ k / (k.factorial : ℝ)) := by
    simp only [a, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hint_norm (k + 1)) (by positivity)).trans ?_
    have hk1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (by omega))
    calc u ^ (k + 1 + 1) / (((k + 1).factorial : ℝ) * (k + 2).factorial) *
          (((k + 1).factorial : ℝ) / z.im ^ (k + 1 + 1))
        = (u ^ 2 / z.im ^ 2) * ((u / z.im) ^ k / ((k + 2).factorial : ℝ)) := by
          rw [div_pow, show u ^ (k + 1 + 1) = u ^ 2 * u ^ k by rw [pow_add]; ring,
            show z.im ^ (k + 1 + 1) = z.im ^ 2 * z.im ^ k by rw [pow_add]; ring]
          field_simp [hk1, hk2, hz.ne']
      _ ≤ (u ^ 2 / z.im ^ 2) * ((u / z.im) ^ k / (k.factorial : ℝ)) := by gcongr
  have hsum_dom : HasSum (fun k : ℕ ↦ (u ^ 2 / z.im ^ 2) * ((u / z.im) ^ k / (k.factorial : ℝ)))
      (u ^ 2 / z.im ^ 2 * Real.exp (u / z.im)) := by
    have hexp : HasSum (fun k : ℕ ↦ (u / z.im) ^ k / (k.factorial : ℝ)) (Real.exp (u / z.im)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (u / z.im)
    exact hexp.mul_left (u ^ 2 / z.im ^ 2)
  have hsum_tail : Summable fun k : ℕ ↦ ‖a (k + 1)‖ :=
    hsum_dom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
  have hsum_all : Summable a := ((summable_nat_add_iff 1).mp hsum_tail).of_norm
  rw [hsum_all.tsum_eq_zero_add, ha0, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hsum_tail).trans
    ((Summable.tsum_le_tsum htail_le hsum_tail hsum_dom.summable).trans hsum_dom.tsum_eq.le)

private lemma norm_sparseStieltjesKernel_sub_inv_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {C_f lam : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {z : ℂ} (hz : 0 < z.im)
    (hlam_ge : 2 / z.im ^ 2 ≤ lam) {x : ℝ} (hx : 0 ≤ x) :
    ‖sparseStieltjesKernel f μ_w lam z x +
        (z + ∫ y, (f x y : ℂ) * sparseStieltjesKernel f μ_w lam z y ∂(μ_w : Measure ℝ))⁻¹‖ ≤
      16 * C_f / (lam * z.im ^ 5) := by
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hCf : 0 ≤ C_f := hf.isIERKernel.nonneg hx hx |>.trans (hf_bdd hx hx)
  let H := sparseStieltjesKernel f μ_w lam z
  let S : ℂ := ∫ y, (f x y : ℂ) * H y ∂(μ_w : Measure ℝ)
  have hS_im : 0 ≤ S.im := by
    have hH_meas : AEStronglyMeasurable H (μ_w : Measure ℝ) :=
      ((continuousOn_sparseStieltjesKernel hf hμ hlam hz).comp_continuous
        (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
        (by filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy; simp [H, max_eq_right hy])
    have hint := integrable_kernel_mul_of_norm_le hμ hf.isIERKernel.continuousOn
      (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩) hH_meas
      (fun y _ ↦ norm_sparseStieltjesKernel_le hf hμ hlam hz y) hx
    have h1 := dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ hf.isIERKernel.nonneg hx' hy')
      (fun y hy ↦ im_sparseStieltjesKernel_nonneg hf hμ hlam hz hy) z hx hint
    simpa [S, Complex.add_im] using h1
  have hd_im : z.im ≤ (z + S).im := by rw [Complex.add_im]; linarith
  have hinv_eq : -(z + S)⁻¹ =
      Complex.I * ∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp (Complex.I * (v : ℂ) * S) := by
    have hα : 0 < (-Complex.I * (z + S)).re := by
      simpa [Complex.mul_re] using lt_of_lt_of_le hz hd_im
    have hI := integral_Ioi_exp_neg_mul hα
    have hrew : (fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp (Complex.I * (v : ℂ) * S)) =
        fun v : ℝ ↦ Complex.exp (-(-Complex.I * (z + S)) * (v : ℂ)) := by
      ext v; rw [← Complex.exp_add]; congr 1; ring
    rw [hrew, hI]
    have hinv_I : (-Complex.I * (z + S))⁻¹ = (z + S)⁻¹ * Complex.I := by
      rw [mul_inv_rev, inv_neg, inv_I, neg_neg]
    rw [hinv_I, mul_left_comm, Complex.I_mul_I]
    ring
  let φ := khorunzhyFixedPoint f μ_w lam z
  let w₁ : ℝ → ℂ := fun v ↦ -((lam : ℂ) * (degreeFn f μ_w x : ℂ)) +
    (lam : ℂ) * φ (Real.toNNReal x, Real.toNNReal (v / lam))
  let w₂ : ℝ → ℂ := fun v ↦ Complex.I * (v : ℂ) * S
  have hint_w1 : IntegrableOn (fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z) *
      Complex.exp (w₁ v)) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi (0 : ℝ) hz)
      ((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z)).mul
        (Complex.continuous_exp.comp (continuous_const.add (continuous_const.mul
          (φ.continuous_toFun.comp (continuous_const.prodMk (continuous_real_toNNReal.comp
            (continuous_id.div_const lam)))))))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))] with v _
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
    have h1 := norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one hf hμ hlam hz
      (Real.toNNReal x) (Real.toNNReal (v / lam))
    rw [Real.coe_toNNReal x hx] at h1
    exact mul_le_of_le_one_right (Real.exp_pos _).le h1
  have hint_w2 : IntegrableOn (fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z) *
      Complex.exp (w₂ v)) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi (0 : ℝ) hz)
      ((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (Complex.I * (v : ℂ) * z) *
        Complex.exp (w₂ v)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with v hv
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
      show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring,
      show (w₂ v).re = -v * S.im by simp [w₂, Complex.mul_re]]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hS_im))
  have hsub_eq : H x + (z + S)⁻¹ = Complex.I * ∫ v in Set.Ioi (0 : ℝ),
      Complex.exp (Complex.I * (v : ℂ) * z) * (Complex.exp (w₁ v) - Complex.exp (w₂ v)) := by
    have hH_eq : H x = Complex.I * ∫ v in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp (w₁ v) := by
      simp [H, sparseStieltjesKernel_def, max_eq_right hx, w₁, φ]
    rw [show H x + (z + S)⁻¹ = H x - -(z + S)⁻¹ by ring, hH_eq, hinv_eq, ← mul_sub,
      ← integral_sub hint_w1 hint_w2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
  have hw_diff (v : ℝ) (hv : 0 < v) : ‖w₁ v - w₂ v‖ ≤
      (C_f / (lam * z.im ^ 2)) * (v ^ 2 * Real.exp (v / (lam * z.im))) := by
    let u : ℝ≥0 := Real.toNNReal (v / lam)
    have hu_coe : (u : ℝ) = v / lam := Real.coe_toNNReal _ (div_nonneg hv.le hlam.le)
    have hfix := congrArg (fun g : WeightedContSpace ↦ g (Real.toNNReal x, u))
      (khorunzhyOp_khorunzhyFixedPoint hf hμ hlam hz)
    rw [khorunzhyOp_apply hlam hz hμ hf.isIERKernel.continuousOn hCf
      (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩)] at hfix
    rw [Real.coe_toNNReal x hx] at hfix
    have hrew1 : w₁ v - w₂ v = -(lam : ℂ) * ∫ y, (f x y : ℂ) * (
        ((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
          besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
            φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) -
        (-Complex.I * ((u : ℝ) : ℂ) * H y)) ∂(μ_w : Measure ℝ) := by
      have hint1_base := integrable_constKhorunzhy_integrand hlam hz hμ
        hf.isIERKernel.continuousOn hCf
        (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩) φ u
      have hf_meas : AEStronglyMeasurable (fun y : ℝ ↦ (f x y : ℂ)) (μ_w : Measure ℝ) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          (aestronglyMeasurable_kernel_right hμ hf.isIERKernel.continuousOn hx)
      have hf_bnd_ae : ∀ᵐ y : ℝ ∂(μ_w : Measure ℝ), ‖(f x y : ℂ)‖ ≤ C_f := by
        filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
        rw [Complex.norm_real, Real.norm_of_nonneg (hf.isIERKernel.nonneg hx hy)]
        exact hf_bdd hx hy
      have hint1 : Integrable (fun y : ℝ ↦ (f x y : ℂ) *
          (((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
            besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
              φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ))) (μ_w : Measure ℝ) :=
        hint1_base.bdd_mul hf_meas hf_bnd_ae
      have hint2 : Integrable (fun y : ℝ ↦ (f x y : ℂ) * (-Complex.I * ((u : ℝ) : ℂ) * H y))
          (μ_w : Measure ℝ) := by
        have hH_meas : AEStronglyMeasurable (fun y : ℝ ↦ (-Complex.I * ((u : ℝ) : ℂ) * H y))
            (μ_w : Measure ℝ) := by
          refine (((continuous_const (y := -Complex.I * ((u : ℝ) : ℂ))).mul
            ((continuousOn_sparseStieltjesKernel hf hμ hlam hz).comp_continuous
              (continuous_const.max continuous_id)
              (fun _ ↦ le_max_left 0 _))).aestronglyMeasurable).congr ?_
          filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
          dsimp only [H, Pi.mul_apply, Function.comp_def, id_eq]; rw [max_eq_right hy]
        refine Integrable.mono' (integrable_const (C_f * ((u : ℝ) * z.im⁻¹)))
          (hf_meas.mul hH_meas) ?_
        filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hf.isIERKernel.nonneg hx hy), norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg u.coe_nonneg]
        have hnb := mul_le_mul_of_nonneg_left (norm_sparseStieltjesKernel_le hf hμ hlam hz y)
          u.coe_nonneg
        exact mul_le_mul (hf_bdd hx hy) hnb (by positivity) hCf
      have heq_sub : ∫ y, (f x y : ℂ) * (
          ((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
            besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
              φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) -
          (-Complex.I * ((u : ℝ) : ℂ) * H y)) ∂(μ_w : Measure ℝ) =
          (∫ y, ((f x y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
            besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
              φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ)) -
          (-Complex.I * ((u : ℝ) : ℂ) * S) := by
        have hmul_sub : (fun y : ℝ ↦ (f x y : ℂ) * (
            ((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
              besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
                φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) -
            (-Complex.I * ((u : ℝ) : ℂ) * H y))) =
            fun y : ℝ ↦ (f x y : ℂ) * (((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
              besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
                φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ)) -
              (-Complex.I * ((u : ℝ) : ℂ)) * ((f x y : ℂ) * H y) := by
          ext y; ring
        rw [hmul_sub, integral_sub hint1 (hint2.congr (ae_of_all _ fun y ↦ by ring)),
          integral_const_mul]
        refine congrArg (· - _) (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
        push_cast; ring
      rw [heq_sub]
      have hlam_u : (lam : ℂ) * ((u : ℝ) : ℂ) = (v : ℂ) := by
        rw [hu_coe]; norm_cast; field_simp [hlam.ne']
      have hsub_lam : (lam : ℂ) * φ (Real.toNNReal x, u) -
          (lam : ℂ) * (degreeFn f μ_w x : ℂ) =
          -(lam : ℂ) * ∫ y, ((f x y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
            besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
              φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ) := by
        rw [← hfix]
        ring
      dsimp only [w₁, w₂]
      calc -((lam : ℂ) * (degreeFn f μ_w x : ℂ)) + (lam : ℂ) * φ (Real.toNNReal x, u) -
            Complex.I * (v : ℂ) * S
          = ((lam : ℂ) * φ (Real.toNNReal x, u) - (lam : ℂ) * (degreeFn f μ_w x : ℂ)) -
            Complex.I * ((lam : ℂ) * ((u : ℝ) : ℂ)) * S := by rw [hlam_u]; ring
        _ = -(lam : ℂ) * ((∫ y, ((f x y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
              besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
                φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ)) -
            (-Complex.I * ((u : ℝ) : ℂ) * S)) := by rw [hsub_lam]; ring
    rw [hrew1, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    have hint_bd : ‖∫ y, (f x y : ℂ) * (
        ((Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
          besselTransform z (fun w ↦ Complex.exp ((lam : ℂ) *
            φ (Real.toNNReal y, Real.toNNReal (w / lam)))) (u : ℝ) -
        (-Complex.I * ((u : ℝ) : ℂ) * H y)) ∂(μ_w : Measure ℝ)‖ ≤
        C_f * ((u : ℝ) ^ 2 / z.im ^ 2 * Real.exp ((u : ℝ) / z.im)) := by
      refine (norm_integral_le_of_norm_le
        (integrable_const (C_f * ((u : ℝ) ^ 2 / z.im ^ 2 * Real.exp ((u : ℝ) / z.im))))
        ?_).trans_eq (by simp)
      filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf.isIERKernel.nonneg hx hy)]
      exact mul_le_mul (hf_bdd hx hy)
        (norm_besselTransform_exp_sub_first_le hf hμ hlam hz hy u.coe_nonneg)
        (norm_nonneg _) hCf
    refine (mul_le_mul_of_nonneg_left hint_bd hlam.le).trans_eq ?_
    rw [hu_coe, show v / lam / z.im = v / (lam * z.im) by ring, div_pow]
    field_simp [hlam.ne', hz.ne']
  have hrate : 1 / (lam * z.im) ≤ z.im / 2 := by
    rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hlam_ge (sq_nonneg z.im)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hz.ne')] at hmul
    nlinarith
  have hexp_pt : ∀ᵐ (v : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖Complex.exp (Complex.I * (v : ℂ) * z) * (Complex.exp (w₁ v) - Complex.exp (w₂ v))‖ ≤
        (C_f / (lam * z.im ^ 2)) * (v ^ 2 * Real.exp (-(z.im / 2) * v)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
      with v hv
    have hw1_re : (w₁ v).re ≤ 0 := by
      rw [← Real.exp_le_one_iff, ← Complex.norm_exp]
      have h1 := norm_exp_neg_lam_degreeFn_add_khorunzhyFixedPoint_le_one hf hμ hlam hz
        (Real.toNNReal x) (Real.toNNReal (v / lam))
      simpa only [w₁, Real.coe_toNNReal x hx] using h1
    have hw2_re : (w₂ v).re ≤ 0 := by
      rw [show (w₂ v).re = -v * S.im by simp [w₂, Complex.mul_re]]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hS_im
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (v : ℂ) * z).re = -z.im * v by simp [Complex.mul_re]; ring]
    refine (mul_le_mul_of_nonneg_left
      ((norm_exp_sub_exp_le_of_re_nonpos hw1_re hw2_re).trans (hw_diff v hv))
      (Real.exp_pos _).le).trans ?_
    have hexp_le : Real.exp (-z.im * v) * Real.exp (v / (lam * z.im)) ≤
        Real.exp (-(z.im / 2) * v) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : v / (lam * z.im) = (1 / (lam * z.im)) * v := by ring
      nlinarith [mul_le_mul_of_nonneg_right hrate hv.le]
    calc Real.exp (-z.im * v) * ((C_f / (lam * z.im ^ 2)) * (v ^ 2 * Real.exp (v / (lam * z.im))))
        = (C_f / (lam * z.im ^ 2)) * (v ^ 2 * (Real.exp (-z.im * v) * Real.exp (v / (lam * z.im))))
          := by ring
      _ ≤ (C_f / (lam * z.im ^ 2)) * (v ^ 2 * Real.exp (-(z.im / 2) * v)) := by gcongr
  rw [hsub_eq, norm_mul, Complex.norm_I, one_mul]
  have hint_res := norm_integral_le_of_norm_le
    ((integrableOn_pow_mul_exp_neg (half_pos hz) 2).const_mul (C_f / (lam * z.im ^ 2))) hexp_pt
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_real (half_pos hz) 2] at hint_res
  refine hint_res.trans_eq ?_
  norm_num [Nat.factorial]
  field_simp [hlam.ne', hz.ne']
  ring

private lemma tendsto_sparseStieltjesKernel_highIm {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {C_f : ℝ} (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → f x y ≤ C_f) {z : ℂ} (hz : Real.sqrt (2 * C_f) < z.im) :
    ∃ h : ℝ≥0 →ᵇ ℂ,
      (∀ x : ℝ≥0, 0 < (h x).im) ∧
      (∀ x : ℝ≥0, z * h x =
        -1 - h x * ∫ y, (f (x : ℝ) y : ℂ) * h (Real.toNNReal y) ∂(μ_w : Measure ℝ)) ∧
      ∀ x : ℝ, 0 ≤ x →
        Tendsto (fun lam : ℝ ↦ sparseStieltjesKernel f μ_w lam z x)
          atTop (𝓝 (h (Real.toNNReal x))) := by
  have hz_pos : 0 < z.im := (Real.sqrt_nonneg (2 * C_f)).trans_lt hz
  have hCf : 0 ≤ C_f := hf.isIERKernel.nonneg le_rfl le_rfl |>.trans (hf_bdd le_rfl le_rfl)
  obtain ⟨h, ⟨hh_im, hh_eq⟩, _⟩ := existsUnique_denseStieltjes_highIm hCf hμ
    hf.isIERKernel.continuousOn (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hz
  let hs : DenseStieltjesSpace := ⟨h, fun x ↦ (hh_im x).le⟩
  have hcontr := denseStieltjesOp_contractingWith hCf hμ hf.isIERKernel.continuousOn
    (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hz
  have hs_fix : denseStieltjesOp f μ_w z hs = hs := by
    ext x
    rw [denseStieltjesOp_apply hz_pos hμ hf.isIERKernel.continuousOn hCf
      (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hs x]
    set d : ℂ := z + ∫ y, (f (x : ℝ) y : ℂ) * h (Real.toNNReal y) ∂(μ_w : Measure ℝ)
    have hint : Integrable (fun y ↦ (f (x : ℝ) y : ℂ) * h (Real.toNNReal y)) (μ_w : Measure ℝ) :=
      integrable_kernel_mul_of_norm_le hμ hf.isIERKernel.continuousOn
        (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩)
        (h.continuous.comp continuous_real_toNNReal).aestronglyMeasurable
        (fun y _ ↦ h.norm_coe_le_norm (Real.toNNReal y)) x.coe_nonneg
    have hd_im : 0 < d.im := hz_pos.trans_le (dense_denom_im_ge hμ
      (fun _ _ hx hy ↦ hf.isIERKernel.nonneg hx hy) (fun y _ ↦ (hh_im _).le) z x.coe_nonneg
      hint)
    have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_im; linarith
    have hmul : d * h x = -1 := by linear_combination hh_eq x
    rw [← inv_mul_cancel_left₀ hd_ne (h x), hmul, mul_neg_one]
  have hbound : ∀ᶠ lam in atTop, ∀ x : ℝ≥0,
      ‖sparseStieltjesKernel f μ_w lam z (x : ℝ) - h x‖ ≤ 32 * C_f / (lam * z.im ^ 5) := by
    filter_upwards [eventually_ge_atTop (max 1 (2 / z.im ^ 2))] with lam hlam_ge
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam_ge)
    have hlam2 : 2 / z.im ^ 2 ≤ lam := (le_max_right _ _).trans hlam_ge
    let hlam_bcf : ℝ≥0 →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ≥0 ↦ sparseStieltjesKernel f μ_w lam z (x : ℝ))
      ((continuousOn_sparseStieltjesKernel hf hμ hlam hz_pos).comp_continuous
        NNReal.continuous_coe fun x ↦ x.coe_nonneg)
      z.im⁻¹ (fun x ↦ norm_sparseStieltjesKernel_le hf hμ hlam hz_pos (x : ℝ))
    let hlam_sp : DenseStieltjesSpace := ⟨hlam_bcf, fun x ↦
      im_sparseStieltjesKernel_nonneg hf hμ hlam hz_pos x.coe_nonneg⟩
    have hstep : dist hlam_sp (denseStieltjesOp f μ_w z hlam_sp) ≤
        16 * C_f / (lam * z.im ^ 5) := by
      rw [Subtype.dist_eq, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      rw [FunLike.coe_sub, Pi.sub_apply, denseStieltjesOp_apply hz_pos hμ
        hf.isIERKernel.continuousOn hCf
        (fun _ _ hx hy ↦ ⟨hf.isIERKernel.nonneg hx hy, hf_bdd hx hy⟩) hlam_sp x]
      have heq_int : ∫ y, (f (x : ℝ) y : ℂ) * hlam_sp.1 (Real.toNNReal y) ∂(μ_w : Measure ℝ) =
          ∫ y, (f (x : ℝ) y : ℂ) * sparseStieltjesKernel f μ_w lam z y ∂(μ_w : Measure ℝ) := by
        refine integral_congr_ae ((ae_nonneg_of_Iio_zero hμ).mono fun y hy ↦ ?_)
        change (f (x : ℝ) y : ℂ) * sparseStieltjesKernel f μ_w lam z ((Real.toNNReal y : ℝ)) = _
        rw [Real.coe_toNNReal y hy]
      rw [heq_int, sub_neg_eq_add]
      exact norm_sparseStieltjesKernel_sub_inv_le hf hμ hf_bdd hz_pos hlam2 x.coe_nonneg
    have hcontr_dist : dist (denseStieltjesOp f μ_w z hlam_sp) hs ≤
        (1 / 2 : ℝ) * dist hlam_sp hs := by
      nth_rw 1 [← hs_fix]
      simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        hcontr.2.dist_le_mul hlam_sp hs
    have htri := dist_triangle hlam_sp (denseStieltjesOp f μ_w z hlam_sp) hs
    have hdist_le : dist hlam_sp hs ≤ 32 * C_f / (lam * z.im ^ 5) := by
      linarith [show 2 * (16 * C_f / (lam * z.im ^ 5)) = 32 * C_f / (lam * z.im ^ 5) by ring]
    intro x
    exact ((hlam_sp.1 - h).norm_coe_le_norm x).trans (by rwa [Subtype.dist_eq, dist_eq_norm] at
      hdist_le)
  refine ⟨h, hh_im, hh_eq, fun x hx ↦ ?_⟩
  have h0 : Tendsto (fun lam : ℝ ↦ 32 * C_f / (lam * z.im ^ 5)) atTop (𝓝 0) := by
    have hdiv : (fun lam : ℝ ↦ 32 * C_f / (lam * z.im ^ 5)) =
        fun lam : ℝ ↦ (32 * C_f / z.im ^ 5) * lam⁻¹ := by ext lam; ring
    rw [hdiv, ← mul_zero (32 * C_f / z.im ^ 5)]
    exact tendsto_inv_atTop_zero.const_mul (32 * C_f / z.im ^ 5)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
  filter_upwards [hbound] with lam hlam_bd
  simpa only [Real.coe_toNNReal x hx] using hlam_bd (Real.toNNReal x)

/-- Large-`λ` limit `H(z, x) = lim_{λ → ∞} H^λ(z, x)` on `ℂ⁺ × [0, ∞)` for a Lipschitz
connectivity kernel `f`. -/
def denseStieltjesKernelLip (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    (z : ℂ) (x : ℝ) : ℂ :=
  let _ := Classical.propDecidable
  if IsLipschitzIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < z.im then
    limUnder atTop fun n : ℕ ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z (max 0 x)
  else 0

theorem denseStieltjesKernelLip_def (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ)
    (z : ℂ) (x : ℝ) :
    denseStieltjesKernelLip f μ_w z x =
      let _ := Classical.propDecidable
      if IsLipschitzIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧ 0 < z.im then
        limUnder atTop fun n : ℕ ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z (max 0 x)
      else 0 := by rfl

private lemma denseStieltjesKernelLip_eq_limUnder {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    denseStieltjesKernelLip f μ_w z x =
      limUnder atTop fun n : ℕ ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z (max 0 x) := by
  let _ := Classical.propDecidable
  rw [denseStieltjesKernelLip_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hf, hμ, hz⟩ h

/-- Holomorphy on `{z : ℂ | 0 < z.im}` and sequential `λ = n + 1 → ∞` convergence of
`sparseStieltjesKernel` to `denseStieltjesKernelLip`. -/
theorem tendsto_nat_sparseStieltjesKernel_lip {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) (x : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ denseStieltjesKernelLip f μ_w z x) {z : ℂ | 0 < z.im} ∧
      ∀ {z : ℂ}, 0 < z.im →
        Tendsto (fun n : ℕ ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z (max 0 x)) atTop
          (𝓝 (denseStieltjesKernelLip f μ_w z x)) := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨hΩ_open, _, hAΩ, hz₀_A, _, hz₀_acc⟩ :=
    upperHalfPlane_highIm_vitali_setup (Real.sqrt_nonneg (2 * C_f))
  let Ω : Set ℂ := {z : ℂ | 0 < z.im}
  let A : Set ℂ := {z : ℂ | Real.sqrt (2 * C_f) < z.im}
  let z₀ : ℂ := ((Real.sqrt (2 * C_f) + 1 : ℝ) : ℂ) * Complex.I
  let x₀ : ℝ := max 0 x
  have hx₀ : 0 ≤ x₀ := le_max_left 0 x
  let F : ℕ → ℂ → ℂ := fun n z ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z x₀
  have hF : ∀ n, DifferentiableOn ℂ (F n) Ω := fun n ↦
    differentiableOn_sparseStieltjesKernel hf hμ (by positivity) hx₀
  have hb : TauCeti.IsLocallyBoundedOn F Ω :=
    isLocallyBoundedOn_im_inv fun n z hz ↦ norm_sparseStieltjesKernel_le hf hμ (by positivity) hz x₀
  have hpoint : ∀ w ∈ A, ∃ l, Tendsto (fun n ↦ F n w) atTop (𝓝 l) := fun w hw ↦ by
    obtain ⟨h, _, _, ht⟩ := tendsto_sparseStieltjesKernel_highIm hf hμ hf_bdd hw
    exact ⟨h (Real.toNNReal x₀), (ht x₀ hx₀).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)⟩
  obtain ⟨g, hg_diff, hg_conv⟩ := TauCeti.vitali hΩ_open (convex_halfSpace_im_gt 0).isPreconnected
    hF hb hAΩ (hAΩ hz₀_A) hz₀_acc hpoint
  have hlim_eq : ∀ {z : ℂ}, 0 < z.im → denseStieltjesKernelLip f μ_w z x = g z := fun {z} hz ↦ by
    rw [denseStieltjesKernelLip_eq_limUnder hf hμ hz x]
    exact (hg_conv.tendsto_at hz).limUnder_eq
  refine ⟨hg_diff.congr fun z hz ↦ hlim_eq hz, fun {z} hz ↦ ?_⟩
  rw [hlim_eq hz]
  exact hg_conv.tendsto_at hz

/-- Uniform upper-half-plane norm bound `‖denseStieltjesKernelLip f μ_w z x‖ ≤ z.im⁻¹`. -/
theorem norm_denseStieltjesKernelLip_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    ‖denseStieltjesKernelLip f μ_w z x‖ ≤ z.im⁻¹ := by
  let _ := Classical.propDecidable
  by_cases hcond : IsLipschitzIERKernel f ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0
  · refine le_of_tendsto ((tendsto_nat_sparseStieltjesKernel_lip hcond.1 hcond.2 x).2 hz).norm
      (Eventually.of_forall fun n ↦ ?_)
    exact norm_sparseStieltjesKernel_le hcond.1 hcond.2 (by positivity) hz (max 0 x)
  · rw [denseStieltjesKernelLip_def, ite_eq_right_iff.mpr (fun h ↦ absurd ⟨h.1, h.2.1⟩ hcond),
      norm_zero]
    exact inv_nonneg.mpr hz.le

/-- Non-negativity of the imaginary part of `denseStieltjesKernelLip` on `ℂ⁺`. -/
theorem im_denseStieltjesKernelLip_nonneg {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) (x : ℝ) : 0 ≤ (denseStieltjesKernelLip f μ_w z x).im := by
  refine ge_of_tendsto (Complex.continuous_im.tendsto _ |>.comp
    ((tendsto_nat_sparseStieltjesKernel_lip hf hμ x).2 hz)) (Eventually.of_forall fun n ↦ ?_)
  exact im_sparseStieltjesKernel_nonneg hf hμ (by positivity) hz (le_max_left 0 x)

/-- Continuous `λ → ∞` convergence of `sparseStieltjesKernel` to `denseStieltjesKernelLip` on
all of `ℂ⁺ × [0, ∞)` in the Lipschitz regime. -/
theorem tendsto_sparseStieltjesKernel_atTop_lip {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun lam : ℝ ↦ sparseStieltjesKernel f μ_w lam z x) atTop
      (𝓝 (denseStieltjesKernelLip f μ_w z x)) := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨hΩ_open, hA_open, hAΩ, hz₀_A, _, hz₀_acc⟩ :=
    upperHalfPlane_highIm_vitali_setup (Real.sqrt_nonneg (2 * C_f))
  let Ω : Set ℂ := {w : ℂ | 0 < w.im}
  let A : Set ℂ := {w : ℂ | Real.sqrt (2 * C_f) < w.im}
  let z₀ : ℂ := ((Real.sqrt (2 * C_f) + 1 : ℝ) : ℂ) * Complex.I
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ lam : ℝ, max 1 (n : ℝ) ≤ lam ∧
      ε ≤ ‖sparseStieltjesKernel f μ_w lam z x - denseStieltjesKernelLip f μ_w z x‖ := fun n ↦ by
    obtain ⟨lam, hlam, hge⟩ := hno (max 1 (n : ℝ))
    exact ⟨lam, hlam, by simpa [dist_eq_norm] using hge⟩
  choose lams hlams_ge hlams_eps using hseq
  have hlams_pos : ∀ n : ℕ, 0 < lams n := fun n ↦
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 (n : ℝ)).trans (hlams_ge n))
  have hlams_top : Tendsto lams atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right 1 (n : ℝ)).trans (hlams_ge n))
      tendsto_natCast_atTop_atTop
  let G : ℕ → ℂ → ℂ := fun n w ↦ sparseStieltjesKernel f μ_w (lams n) w x
  let g : ℂ → ℂ := fun w ↦ denseStieltjesKernelLip f μ_w w x
  have hG : ∀ n, DifferentiableOn ℂ (G n) Ω := fun n ↦
    differentiableOn_sparseStieltjesKernel hf hμ (hlams_pos n) hx
  have hb : TauCeti.IsLocallyBoundedOn G Ω :=
    isLocallyBoundedOn_im_inv fun n w hw ↦ norm_sparseStieltjesKernel_le hf hμ (hlams_pos n) hw x
  have hpoint : ∀ w ∈ A, Tendsto (fun n ↦ G n w) atTop (𝓝 (g w)) := fun w hw ↦ by
    obtain ⟨h, _, _, ht⟩ := tendsto_sparseStieltjesKernel_highIm hf hμ hf_bdd hw
    have hnat : Tendsto (fun n : ℕ ↦ sparseStieltjesKernel f μ_w ((n : ℝ) + 1) w (max 0 x))
        atTop (𝓝 (h (Real.toNNReal x))) := by
      have hcomp := (ht x hx).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      simpa only [Function.comp_def, max_eq_right hx] using hcomp
    have hgw : g w = h (Real.toNNReal x) :=
      tendsto_nhds_unique ((tendsto_nat_sparseStieltjesKernel_lip hf hμ x).2 (hAΩ hw)) hnat
    rw [hgw]
    exact (ht x hx).comp hlams_top
  obtain ⟨q, hq_diff, hq_eqA, hq_conv⟩ := TauCeti.vitali_of_tendsto hΩ_open
    (convex_halfSpace_im_gt 0).isPreconnected hG hb hAΩ (hAΩ hz₀_A) hz₀_acc hpoint
  have hqg : q z = g z :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hq_diff.analyticOnNhd hΩ_open)
      ((tendsto_nat_sparseStieltjesKernel_lip hf hμ x).1.analyticOnNhd hΩ_open)
      (convex_halfSpace_im_gt 0).isPreconnected (hAΩ hz₀_A)
      (Filter.mem_of_superset (hA_open.mem_nhds hz₀_A) fun w hw ↦ hq_eqA hw) hz
  have ht_z : Tendsto (fun n ↦ G n z) atTop (𝓝 (g z)) := by
    rw [← hqg]; exact hq_conv.tendsto_at hz
  obtain ⟨n, hn⟩ := (ht_z.eventually (Metric.ball_mem_nhds _ hε)).exists
  rw [dist_eq_norm] at hn
  exact hn.not_ge (hlams_eps n)

/-- Integral equation `(2.5)` (`main.tex:322`) on `ℂ⁺ × [0, ∞)` for `denseStieltjesKernelLip`. -/
theorem denseStieltjesKernelLip_eq {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    z * denseStieltjesKernelLip f μ_w z x =
      -1 - denseStieltjesKernelLip f μ_w z x *
        ∫ y, (f x y : ℂ) * denseStieltjesKernelLip f μ_w z y ∂(μ_w : Measure ℝ) := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  obtain ⟨hΩ_open, hA_open, hAΩ, hz₀_A, _, _⟩ :=
    upperHalfPlane_highIm_vitali_setup (Real.sqrt_nonneg (2 * C_f))
  let Ω : Set ℂ := {w : ℂ | 0 < w.im}
  have hH_meas : ∀ w : ℂ, 0 < w.im →
      AEStronglyMeasurable (denseStieltjesKernelLip f μ_w w) (μ_w : Measure ℝ) := fun w hw ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuousOn_sparseStieltjesKernel hf hμ (by positivity : 0 < (n : ℝ) + 1)
        hw).comp_continuous (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ (tendsto_nat_sparseStieltjesKernel_lip hf hμ y).2 hw
  have hint_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernelLip f μ_w w y ∂(μ_w : Measure ℝ))
      Ω :=
    differentiableOn_integral_kernel_mul hf.isIERKernel hμ
      (fun y _ ↦ (tendsto_nat_sparseStieltjesKernel_lip hf hμ y).1)
      (fun w hw y _ ↦ norm_denseStieltjesKernelLip_le hw y) hH_meas x
  have hlhs_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w * denseStieltjesKernelLip f μ_w w x) Ω :=
    differentiableOn_id.mul (tendsto_nat_sparseStieltjesKernel_lip hf hμ x).1
  have hrhs_diff : DifferentiableOn ℂ (fun w : ℂ ↦
      -1 - denseStieltjesKernelLip f μ_w w x *
        ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernelLip f μ_w w y ∂(μ_w : Measure ℝ)) Ω :=
    (differentiableOn_const _).sub ((tendsto_nat_sparseStieltjesKernel_lip hf hμ x).1.mul hint_diff)
  have heq_on : Ω.EqOn (fun w : ℂ ↦ w * denseStieltjesKernelLip f μ_w w x)
      (fun w : ℂ ↦ -1 - denseStieltjesKernelLip f μ_w w x *
        ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernelLip f μ_w w y ∂(μ_w : Measure ℝ)) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hlhs_diff.analyticOnNhd hΩ_open) (hrhs_diff.analyticOnNhd hΩ_open)
      (convex_halfSpace_im_gt 0).isPreconnected (hAΩ hz₀_A) ?_
    filter_upwards [hA_open.mem_nhds hz₀_A] with w hw
    obtain ⟨h, _, hh_eq, ht⟩ := tendsto_sparseStieltjesKernel_highIm hf hμ hf_bdd hw
    have hHw_eq : ∀ y : ℝ, 0 ≤ y → denseStieltjesKernelLip f μ_w w y = h (Real.toNNReal y) :=
      fun y hy ↦ tendsto_nhds_unique (tendsto_sparseStieltjesKernel_atTop_lip hf hμ (hAΩ hw) hy)
        (ht y hy)
    have hint_eq : ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernelLip f μ_w w y ∂(μ_w : Measure ℝ) =
        ∫ y, (f (max 0 x) y : ℂ) * h (Real.toNNReal y) ∂(μ_w : Measure ℝ) := by
      refine integral_congr_ae ((ae_nonneg_of_Iio_zero hμ).mono fun y hy ↦ ?_)
      dsimp only
      rw [hHw_eq y hy]
    rw [hint_eq, max_eq_right hx, hHw_eq x hx]
    simpa [Real.coe_toNNReal x hx] using hh_eq (Real.toNNReal x)
  simpa only [max_eq_right hx] using heq_on hz

/-- Strict Herglotz positivity `0 < (denseStieltjesKernelLip f μ_w z x).im` on `ℂ⁺ × [0, ∞)`. -/
theorem im_denseStieltjesKernelLip_pos {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : 0 ≤ x) :
    0 < (denseStieltjesKernelLip f μ_w z x).im := by
  obtain ⟨C_f, _, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  have hH_meas : AEStronglyMeasurable (denseStieltjesKernelLip f μ_w z) (μ_w : Measure ℝ) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuousOn_sparseStieltjesKernel hf hμ (by positivity : 0 < (n : ℝ) + 1)
        hz).comp_continuous (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ (tendsto_nat_sparseStieltjesKernel_lip hf hμ y).2 hz
  have hint := integrable_kernel_mul_of_norm_le hμ hf.isIERKernel.continuousOn
    (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩) hH_meas
    (fun y _ ↦ norm_denseStieltjesKernelLip_le hz y) hx
  set d : ℂ := z + ∫ y, (f x y : ℂ) * denseStieltjesKernelLip f μ_w z y ∂(μ_w : Measure ℝ)
  have hd_im : z.im ≤ d.im := dense_denom_im_ge hμ
    (fun _ _ hx' hy' ↦ hf.isIERKernel.nonneg hx' hy')
    (fun y _ ↦ im_denseStieltjesKernelLip_nonneg hf hμ hz y) z hx hint
  have hd_pos : 0 < d.im := hz.trans_le hd_im
  have hd_ne : d ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hd_pos; linarith
  have hmul : d * denseStieltjesKernelLip f μ_w z x = -1 := by
    linear_combination denseStieltjesKernelLip_eq hf hμ hz hx
  have hinv : denseStieltjesKernelLip f μ_w z x = -d⁻¹ :=
    (inv_mul_cancel_left₀ hd_ne _).symm.trans (by rw [hmul, mul_neg_one])
  rw [hinv, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hd_pos (Complex.normSq_pos.mpr hd_ne)

/-- Continuity in `x ≥ 0` of `denseStieltjesKernelLip f μ_w z` for fixed `z ∈ ℂ⁺`. -/
theorem continuousOn_denseStieltjesKernelLip {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hf : IsLipschitzIERKernel f) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    {z : ℂ} (hz : 0 < z.im) :
    ContinuousOn (denseStieltjesKernelLip f μ_w z) (Set.Ici 0) := by
  obtain ⟨C_f, hCf, hf_bdd⟩ := hf.isIERKernel.exists_pos_bound
  have hH_meas : AEStronglyMeasurable (denseStieltjesKernelLip f μ_w z) (μ_w : Measure ℝ) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
      ((continuousOn_sparseStieltjesKernel hf hμ (by positivity : 0 < (n : ℝ) + 1)
        hz).comp_continuous (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y ↦ (tendsto_nat_sparseStieltjesKernel_lip hf hμ y).2 hz
  let d : ℝ → ℂ := fun x ↦
    z + ∫ y, (f (max 0 x) y : ℂ) * denseStieltjesKernelLip f μ_w z y ∂(μ_w : Measure ℝ)
  have hd_cont : Continuous d := by
    refine continuous_const.add (MeasureTheory.continuous_of_dominated (fun x ↦ ?_) (fun x ↦ ?_)
      (integrable_const (C_f * z.im⁻¹)) ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_kernel_right hμ hf.isIERKernel.continuousOn (le_max_left 0 x))).mul
        hH_meas
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hf.isIERKernel.nonneg (le_max_left 0 x) hy)]
      exact mul_le_mul (hf_bdd (le_max_left 0 x) hy) (norm_denseStieltjesKernelLip_le hz y)
        (norm_nonneg _) hCf.le
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with y hy
      exact (Complex.continuous_ofReal.comp (hf.isIERKernel.continuousOn.comp_continuous
        ((continuous_const.max continuous_id).prodMk continuous_const)
        fun x ↦ ⟨le_max_left 0 x, hy⟩)).mul continuous_const
  have hd_ne : ∀ x ∈ Set.Ici (0 : ℝ), d x ≠ 0 := fun x hx h0 ↦ by
    have hint := integrable_kernel_mul_of_norm_le hμ hf.isIERKernel.continuousOn
      (fun _ _ hx' hy' ↦ ⟨hf.isIERKernel.nonneg hx' hy', hf_bdd hx' hy'⟩) hH_meas
      (fun y _ ↦ norm_denseStieltjesKernelLip_le hz y) (le_max_left 0 x)
    have him := dense_denom_im_ge hμ (fun _ _ hx' hy' ↦ hf.isIERKernel.nonneg hx' hy')
      (fun y _ ↦ im_denseStieltjesKernelLip_nonneg hf hμ hz y) z (le_max_left 0 x) hint
    change z.im ≤ (d x).im at him
    rw [h0, Complex.zero_im] at him
    linarith
  have hinv_cont : ContinuousOn (fun x : ℝ ↦ -(d x)⁻¹) (Set.Ici 0) :=
    (hd_cont.continuousOn.inv₀ hd_ne).neg
  refine hinv_cont.congr fun x hx ↦ ?_
  have hmul : d x * denseStieltjesKernelLip f μ_w z x = -1 := by
    dsimp [d]
    rw [max_eq_right hx]
    linear_combination denseStieltjesKernelLip_eq hf hμ hz hx
  dsimp only
  calc denseStieltjesKernelLip f μ_w z x
      = (d x)⁻¹ * (d x * denseStieltjesKernelLip f μ_w z x) :=
        (inv_mul_cancel_left₀ (hd_ne x hx) _).symm
    _ = (d x)⁻¹ * (-1) := by rw [hmul]
    _ = -(d x)⁻¹ := by ring

/-- Stieltjes transform representation `St_{μ_f}(z) = ∫ H(z, x) dμ_w(x)` for
`IsLipschitzIERKernel f` on `ℂ⁺`. -/
theorem resolventTransform_denseLSD_eq_integral_lip {f : ℝ → ℝ → ℝ}
    {μ_w : ProbabilityMeasure ℝ} (hf : IsLipschitzIERKernel f)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0) {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (denseLSD f μ_w : Measure ℝ) z =
      ∫ x, denseStieltjesKernelLip f μ_w z x ∂(μ_w : Measure ℝ) := by
  have hlhs : Tendsto (fun n : ℕ ↦
      resolventTransform (sparseLSD f μ_w ((n : ℝ) + 1) : Measure ℝ) z) atTop
      (𝓝 (resolventTransform (denseLSD f μ_w : Measure ℝ) z)) :=
    ((ProbabilityMeasure.tendsto_resolventTransform_of_tendsto
      (tendsto_sparseLSD_atTop hf.isIERKernel hμ) hz.ne').comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hrhs_eq (n : ℕ) :
      resolventTransform (sparseLSD f μ_w ((n : ℝ) + 1) : Measure ℝ) z =
        ∫ x, sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z x ∂(μ_w : Measure ℝ) :=
    resolventTransform_sparseLSD_eq_integral hf hμ (by positivity) hz
  have hrhs : Tendsto (fun n : ℕ ↦
      ∫ x, sparseStieltjesKernel f μ_w ((n : ℝ) + 1) z x ∂(μ_w : Measure ℝ)) atTop
      (𝓝 (∫ x, denseStieltjesKernelLip f μ_w z x ∂(μ_w : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ z.im⁻¹) (fun n ↦ ?_)
      (integrable_const z.im⁻¹) (fun n ↦ Eventually.of_forall fun x ↦
        norm_sparseStieltjesKernel_le hf hμ (by positivity) hz x) ?_
    · exact ((continuousOn_sparseStieltjesKernel hf hμ (lam := (n : ℝ) + 1) (by positivity)
        hz).comp_continuous (continuous_const.max continuous_id)
        (fun _ ↦ le_max_left 0 _)).aestronglyMeasurable.congr
        (by filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
            dsimp only [Function.comp_apply, id_eq]; rw [max_eq_right hx])
    · filter_upwards [ae_nonneg_of_Iio_zero hμ] with x hx
      simpa only [max_eq_right hx] using (tendsto_nat_sparseStieltjesKernel_lip hf hμ x).2 hz
  simp_rw [hrhs_eq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

end Papers.arxiv_2312_02805

end
