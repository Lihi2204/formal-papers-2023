module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Explicit One-Dimensional Solutions and Sharpness of Global Regularity

Formalization of Section 5 part 4 (lines 1182–1290) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`), under standard Lean
axioms:

1. **1D-to-$\mathbb{T}^3$ periodic lifting**: `lift1DToTorus`, `lift1DToL2`, `lift1DToH1`, and
   `lift1DToZeroMean` lift $2\pi$-periodic $1$D functions of $x_3$ to $\mathbb{T}^3$.
2. **Explicit 1D solutions (`lemma:explicit_1d_sols`)**: `phi1D`, `phi1DInv`, and
   `lemma_explicit_1d_sols`.
3. **Sharpness of global regularity (`cor:sharp_reg`)**: `cor_sharp_reg` and
   `cor_sharp_reg_torus_grad` for $C^{1,1}$-not-$C^2$ solutions with $PV_e \equiv 0$.
4. **The "baseball cap" example (`example:sharp_reg`, `thm:wp` sharpness)**: `baseballM`,
   `baseballTheta`, `baseballP`, `example_sharp_reg`, and `exists_smooth_data_solution_C11_not_C2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. One-Dimensional-to-$\mathbb{T}^3$ Periodic Lifting Helpers -/

private lemma exists_lift1DToTorus (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    ∃ g : T3 → ℝ, Continuous g ∧ ∀ x : EuclideanSpace ℝ (Fin 3), g (toTorus x) = f (x 2) := by
  let G : (Fin 3 → ℝ) → ℝ := fun y ↦ f (2 * Real.pi * y 2)
  have hG : Continuous G := hf.comp (continuous_const.mul (continuous_apply 2))
  have hGper : ∀ m : Fin 3 → ℤ, Function.Periodic G fun i ↦ (m i : ℝ) := fun m y ↦ by
    dsimp only [G]
    rw [Pi.add_apply, mul_add, mul_comm (2 * Real.pi) (m 2 : ℝ), ← zsmul_eq_mul,
      hper.zsmul (m 2) (2 * Real.pi * y 2)]
  obtain ⟨g, hg_cont, hg_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG hGper
  refine ⟨g, hg_cont, fun x ↦ ?_⟩
  have hcoe := hg_eq (fun i ↦ x i / (2 * Real.pi))
  dsimp only [G] at hcoe
  rw [toTorus_def]; rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hcoe

/-- Lift a continuous $2\pi$-periodic $1$D function in $x_3$ to $C(\mathbb{T}^3, \mathbb{R})$. -/
def lift1DToTorus (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    C(T3, ℝ) :=
  ⟨(exists_lift1DToTorus f hf hper).choose, (exists_lift1DToTorus f hf hper).choose_spec.1⟩

/-- Pointwise evaluation of `lift1DToTorus` on `toTorus x`. -/
@[simp] theorem lift1DToTorus_toTorus (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (x : EuclideanSpace ℝ (Fin 3)) :
    lift1DToTorus f hf hper (toTorus x) = f (x 2) :=
  (exists_lift1DToTorus f hf hper).choose_spec.2 x

private lemma toTorus_surjective_oneD (z : T3) :
    ∃ x : EuclideanSpace ℝ (Fin 3), toTorus x = z := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  exact ⟨(2 * Real.pi) • WithLp.toLp 2 y, funext fun i ↦ by simp [toTorus_apply, mul_comm]⟩

private lemma memLp_lift1DToTorus (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    MemLp (lift1DToTorus f hf hper : T3 → ℝ) 2 torusMeasure :=
  (lift1DToTorus f hf hper).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)

/-- Lift a continuous $2\pi$-periodic $1$D function to $L^2(\mathbb{T}^3)$. -/
def lift1DToL2 (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    L2Torus :=
  (memLp_lift1DToTorus f hf hper).toLp (lift1DToTorus f hf hper : T3 → ℝ)

/-- Almost-everywhere representation of `lift1DToL2` on $\mathbb{T}^3$. -/
theorem lift1DToL2_ae (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) :
    (lift1DToL2 f hf hper : T3 → ℝ) =ᵐ[torusMeasure] lift1DToTorus f hf hper :=
  (memLp_lift1DToTorus f hf hper).coeFn_toLp

/-- Almost-everywhere evaluation of `liftTorus (lift1DToL2 f hf hper)`. -/
theorem lift1DToL2_liftTorus_ae (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    liftTorus (lift1DToL2 f hf hper) =ᵐ[volume] fun x ↦ f (x 2) :=
  (ae_liftTorus (lift1DToL2_ae f hf hper)).mono fun x hx ↦ by
    rw [liftTorus_apply, hx, lift1DToTorus_toTorus]

/-- Lifting the zero $1$D function yields `0 : L2Torus`. -/
theorem lift1DToL2_zero :
    lift1DToL2 (fun _ : ℝ ↦ (0 : ℝ)) continuous_const (fun _ ↦ rfl) = 0 := by
  apply Lp.ext
  filter_upwards [lift1DToL2_ae (fun _ : ℝ ↦ (0 : ℝ)) continuous_const (fun _ ↦ rfl),
    Lp.coeFn_zero ℝ 2 torusMeasure] with z hz1 hz2
  obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
  rw [hz1, hz2, Pi.zero_apply]
  exact lift1DToTorus_toTorus (fun _ : ℝ ↦ (0 : ℝ)) continuous_const (fun _ ↦ rfl) x

/-- Congruence of `lift1DToL2` under pointwise equality. -/
theorem lift1DToL2_congr {f₁ f₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hp₁ : Function.Periodic f₁ (2 * Real.pi))
    (hf₂ : Continuous f₂) (hp₂ : Function.Periodic f₂ (2 * Real.pi)) (h : ∀ x, f₁ x = f₂ x) :
    lift1DToL2 f₁ hf₁ hp₁ = lift1DToL2 f₂ hf₂ hp₂ := by
  apply Lp.ext
  filter_upwards [lift1DToL2_ae f₁ hf₁ hp₁, lift1DToL2_ae f₂ hf₂ hp₂] with z hz1 hz2
  obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
  rw [hz1, hz2, lift1DToTorus_toTorus, lift1DToTorus_toTorus, h]

/-- An antiderivative $x \mapsto \int_{-\pi}^x g$ of continuous $2\pi$-periodic zero-mean $g$ is
$2\pi$-periodic. -/
theorem periodic_integral_of_integral_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) (hmean : ∫ t in (-Real.pi)..Real.pi, g t = 0) :
    Function.Periodic (fun x ↦ ∫ t in (-Real.pi)..x, g t) (2 * Real.pi) := fun x ↦ by
  dsimp only
  rw [hper.intervalIntegral_add_eq_add (-Real.pi) x fun a b ↦ hg.intervalIntegrable a b,
    show (-Real.pi + 2 * Real.pi : ℝ) = Real.pi by ring, hmean, add_zero]

/-- An antiderivative $x \mapsto \int_a^x g$ of continuous $g$ is $C^1$. -/
theorem contDiff_one_integral {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    ContDiff ℝ 1 (fun x ↦ ∫ t in a..x, g t) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in a..y, g t) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  have hdeq : deriv (fun y ↦ ∫ t in a..y, g t) = g := funext fun x ↦ (hd x).deriv
  rw [contDiff_one_iff_deriv, hdeq]
  exact ⟨fun x ↦ (hd x).differentiableAt, hg⟩

/-- A function with continuous $2\pi$-periodic derivative $g$ everywhere is Lipschitz. -/
theorem lipschitzWith_of_periodic_hasDerivAt {f g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, Real.two_pi_pos.le⟩ hg_cont.abs.continuousOn
  let K : ℝ≥0 := ⟨|g x₀|, abs_nonneg _⟩
  refine ⟨K, lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ ?_⟩
  rw [(hderiv x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  obtain ⟨y, hy, hy_eq⟩ := hg_per.exists_mem_Ico₀ Real.two_pi_pos x
  rw [hy_eq]; exact hx₀ ⟨hy.1, hy.2.le⟩

private lemma complex_mFourierCoeff_ofReal_oneD (f : T3 → ℝ) (hf : Integrable f) (n : Fin 3 → ℤ) :
    mFourierCoeff (fun z ↦ (f z : ℂ)) n =
      ((torusCosCoeff f n : ℝ) : ℂ) + ((torusSinCoeff f n : ℝ) : ℂ) * I := by
  have hint (g : T3 → ℝ) (hg : Continuous g) (hb : ∀ z, |g z| ≤ 1) :=
    hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_re_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  have h2 := hint _ (by fun_prop) fun z ↦
    (Complex.abs_im_le_norm (mFourier (-n) z)).trans_eq (norm_mFourier_apply _ z)
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, torusCosCoeff_def, torusSinCoeff_def,
    show (fun z : T3 ↦ mFourier (-n) z • ((f z : ℝ) : ℂ)) = fun z ↦
      Complex.ofRealCLM ((mFourier (-n) z).re * f z) +
        Complex.ofRealCLM ((mFourier (-n) z).im * f z) * I from
      funext fun _ ↦ Complex.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul]),
    integral_add (Complex.ofRealCLM.integrable_comp h1)
      ((Complex.ofRealCLM.integrable_comp h2).mul_const I),
    integral_mul_const, Complex.ofRealCLM.integral_comp_comm h1,
    Complex.ofRealCLM.integral_comp_comm h2]
  simp [smul_eq_mul]

private lemma mFourierCoeff_deriv_real (fc gc : T3 → ℝ) (hfc : Continuous fc) (hgc : Continuous gc)
    (w : Fin 3 → ℝ)
    (hfg : ∀ z : T3, HasDerivAt
      (fun t : ℝ ↦ (fc (z + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) : ℂ)) (gc z : ℂ) 0)
    (k : Fin 3 → ℤ) :
    (-(2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * w i) * torusSinCoeff fc k = torusCosCoeff gc k) ∧
      ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * w i) * torusCosCoeff fc k =
        torusSinCoeff gc k) := by
  have hm := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
    (Complex.continuous_ofReal.comp hfc) (Complex.continuous_ofReal.comp hgc) hfg k
  rw [show (2 * ↑Real.pi * I * ∑ i : Fin 3, (k i : ℂ) * (w i : ℂ)) =
      ((2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * w i : ℝ) : ℂ) * I by push_cast; ring,
    smul_eq_mul] at hm
  dsimp only [Function.comp_def] at hm
  rw [complex_mFourierCoeff_ofReal_oneD fc
        (hfc.integrable_of_hasCompactSupport (.of_compactSpace _)) k,
      complex_mFourierCoeff_ofReal_oneD gc
        (hgc.integrable_of_hasCompactSupport (.of_compactSpace _)) k] at hm
  have hre := congrArg Complex.re hm; have him := congrArg Complex.im hm
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one] at hre him
  exact ⟨by linarith, by linarith⟩

private lemma fourierCoeff_lift1DToL2_relation {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) (j : Fin 3) (k : Fin 3 → ℤ) :
    (-(k j : ℝ) * torusSinCoeff (lift1DToL2 f hf_cont hf_per) k =
        if j = 2 then torusCosCoeff (lift1DToL2 g hg_cont hg_per) k else 0) ∧
      ((k j : ℝ) * torusCosCoeff (lift1DToL2 f hf_cont hf_per) k =
        if j = 2 then torusSinCoeff (lift1DToL2 g hg_cont hg_per) k else 0) := by
  let fc : T3 → ℝ := lift1DToTorus f hf_cont hf_per
  let w : Fin 3 → ℝ := (2 * Real.pi)⁻¹ • Pi.single j (1 : ℝ)
  have hfc_cont : Continuous fc := (lift1DToTorus f hf_cont hf_per).continuous
  have hsum_w : 2 * Real.pi * ∑ i : Fin 3, (k i : ℝ) * w i = (k j : ℝ) := by
    rw [Finset.sum_eq_single j (fun _ _ hi ↦ by simp [w, hi])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    simp only [w, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    field_simp [hpi]
  have hfn_eq (x : EuclideanSpace ℝ (Fin 3)) :
      (fun t : ℝ ↦ (fc (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) : ℂ)) =
        fun t ↦ (f (x 2 + if j = 2 then t else 0) : ℂ) := funext fun t ↦ by
    have hshift : (toTorus x + fun i ↦ ((t * w i : ℝ) : UnitAddCircle)) =
        toTorus (x + t • EuclideanSpace.single j (1 : ℝ)) := by
      rw [toTorus_add, toTorus_smul_single]; congr 1; funext i
      by_cases hi : i = j <;> simp [w, hi, mul_comm, div_eq_inv_mul]
    dsimp only [fc]
    rw [hshift, lift1DToTorus_toTorus, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    by_cases hj : j = 2 <;> simp [hj, eq_comm]
  have hf_ae : (lift1DToL2 f hf_cont hf_per : T3 → ℝ) =ᵐ[volume] fc :=
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (lift1DToL2_ae f hf_cont hf_per)
  rw [torusCosCoeff_congr_ae hf_ae, torusSinCoeff_congr_ae hf_ae]
  by_cases hj : j = 2
  · subst hj
    let gc : T3 → ℝ := lift1DToTorus g hg_cont hg_per
    have hrel := mFourierCoeff_deriv_real fc gc hfc_cont
      (lift1DToTorus g hg_cont hg_per).continuous w (fun z ↦ by
        obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
        rw [hfn_eq x]
        refine Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ?_
        have hd : HasDerivAt f (g (x 2)) (x 2 + 0) := by simpa using hderiv (x 2)
        simpa [gc, Function.comp_def] using hd.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x 2))) k
    have hg_ae : (lift1DToL2 g hg_cont hg_per : T3 → ℝ) =ᵐ[volume] gc :=
      (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (lift1DToL2_ae g hg_cont hg_per)
    rw [torusCosCoeff_congr_ae hg_ae, torusSinCoeff_congr_ae hg_ae]
    rw [hsum_w] at hrel; simpa using hrel
  · have hrel := mFourierCoeff_deriv_real fc (fun _ ↦ 0) hfc_cont continuous_const w (fun z ↦ by
      obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
      rw [hfn_eq x]
      refine Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ?_
      simp only [hj, ↓reduceIte, add_zero]
      exact (hasDerivAt_const (0 : ℝ) (f (x 2))).congr_deriv rfl) k
    rw [hsum_w, torusCosCoeff_const, torusSinCoeff_const] at hrel
    simpa [hj] using hrel

/-- A differentiable $2\pi$-periodic $1$D function $f$ with continuous $2\pi$-periodic derivative
$g$ belongs to $H^1(\mathbb{T}^3)$ after lifting along $x_3$. -/
theorem memPeriodicSobolev_lift1DToL2 {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    MemPeriodicSobolev (2 * Real.pi) 1 (lift1DToL2 f hf_cont hf_per) := by
  rw [memPeriodicSobolev_iff]
  have hsum (u : L2Torus) : Summable fun k : Fin 3 → ℤ ↦
      torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 := by
    simpa using (memPeriodicSobolev_iff _ _ _).1 (memPeriodicSobolev_zero_order Real.two_pi_pos u)
  refine ((hsum (lift1DToL2 f hf_cont hf_per)).add
    (hsum (lift1DToL2 g hg_cont hg_per))).congr fun k ↦ ?_
  have hsq (j : Fin 3) : (k j : ℝ) ^ 2 *
      (torusCosCoeff (lift1DToL2 f hf_cont hf_per) k ^ 2 +
        torusSinCoeff (lift1DToL2 f hf_cont hf_per) k ^ 2) =
      if j = 2 then torusCosCoeff (lift1DToL2 g hg_cont hg_per) k ^ 2 +
        torusSinCoeff (lift1DToL2 g hg_cont hg_per) k ^ 2 else 0 := by
    have hrel := fourierCoeff_lift1DToL2_relation hf_cont hf_per hg_cont hg_per hderiv j k
    have halg : (k j : ℝ) ^ 2 * (torusCosCoeff (lift1DToL2 f hf_cont hf_per) k ^ 2 +
        torusSinCoeff (lift1DToL2 f hf_cont hf_per) k ^ 2) =
        (-(k j : ℝ) * torusSinCoeff (lift1DToL2 f hf_cont hf_per) k) ^ 2 +
          ((k j : ℝ) * torusCosCoeff (lift1DToL2 f hf_cont hf_per) k) ^ 2 := by ring
    rw [halg, hrel.1, hrel.2]; by_cases hj : j = 2 <;> simp [hj]
  have h0 := hsq 0; have h1 := hsq 1; have h2 := hsq 2
  simp only [Fin.reduceEq, ↓reduceIte] at h0 h1 h2
  rw [pow_one, periodicFreqSq_def, Fin.sum_univ_three]
  simp only [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  rw [add_mul, add_mul, add_mul, h0, h1, h2]; ring

/-- Lift a differentiable $2\pi$-periodic $1$D function with continuous $2\pi$-periodic derivative
into $H^1(\mathbb{T}^3)$. -/
def lift1DToH1 {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) : H1Torus :=
  ⟨lift1DToL2 f hf_cont hf_per, memPeriodicSobolev_lift1DToL2 hf_cont hf_per hg_cont hg_per hderiv⟩

/-- Underlying $L^2(\mathbb{T}^3)$ function of `lift1DToH1`. -/
theorem toL2_lift1DToH1 {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    PeriodicSobolev.toL2 (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv) =
      lift1DToL2 f hf_cont hf_per := by rw [PeriodicSobolev.toL2_apply]; rfl

/-- Horizontal partial derivatives $\partial_0, \partial_1$ of `lift1DToH1` vanish. -/
theorem partialDeriv_horiz_lift1DToH1 {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) {j : Fin 3} (hj : j ≠ 2) :
    partialDeriv j (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv) = 0 := by
  have hval : (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv).val =
      lift1DToL2 f hf_cont hf_per := rfl
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_partialDeriv, hval, PeriodicSobolev.val_zero,
      torusCosCoeff_zero_periodic Real.two_pi_pos]
    simpa [hj] using (fourierCoeff_lift1DToL2_relation hf_cont hf_per hg_cont hg_per hderiv j k).1
  · rw [torusSinCoeff_partialDeriv, hval, PeriodicSobolev.val_zero,
      torusSinCoeff_zero_periodic Real.two_pi_pos]
    simpa [hj] using (fourierCoeff_lift1DToL2_relation hf_cont hf_per hg_cont hg_per hderiv j k).2

/-- Vertical derivative $\partial_3$ (`partialDeriv 2`) of `lift1DToH1` equals `lift1DToL2 g`. -/
theorem toL2_partialDeriv_two_lift1DToH1 {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    PeriodicSobolev.toL2 (partialDeriv 2 (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv)) =
      lift1DToL2 g hg_cont hg_per := by
  have hval : (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv).val =
      lift1DToL2 f hf_cont hf_per := rfl
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv, hval]
    simpa using (fourierCoeff_lift1DToL2_relation hf_cont hf_per hg_cont hg_per hderiv 2 k).1
  · rw [PeriodicSobolev.toL2_apply, torusSinCoeff_partialDeriv, hval]
    simpa using (fourierCoeff_lift1DToL2_relation hf_cont hf_per hg_cont hg_per hderiv 2 k).2

/-- Spatial mean of `lift1DToL2 f` on $\mathbb{T}^3$ equals
$(2\pi)^{-1} \int_{-\pi}^{\pi} f(t)\,dt$. -/
theorem periodicMean_lift1DToL2 (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    periodicMean (lift1DToL2 f hf hper) =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, f t := by
  rw [periodicMean_eq_inv_mul_integral Real.two_pi_pos]
  let Q : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-Real.pi) Real.pi
  let Q2 : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (-Real.pi) Real.pi
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have hint_t3 : ∫ z : T3, (lift1DToL2 f hf hper : T3 → ℝ) z ∂torusMeasure =
      ∫ x in periodicCube (fun _ : Fin 3 ↦ -Real.pi), f (x 2) := by
    rw [← setIntegral_cube_eq_torusMeasure (Lp.memLp _).aestronglyMeasurable
      (fun _ : Fin 3 ↦ -Real.pi)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (lift1DToL2_liftTorus_ae f hf hper)] with x hx
    simpa [liftTorus_apply] using hx
  have hQ_eq : periodicCube (fun _ : Fin 3 ↦ -Real.pi) =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Q := by
    ext x; simp [Q, periodicCube_def, show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hint_pi : ∫ x in periodicCube (fun _ : Fin 3 ↦ -Real.pi), f (x 2) =
      ∫ y in Q, f (y 2) := by
    rw [hQ_eq]
    exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding (fun y : Fin 3 → ℝ ↦ f (y 2)) Q
  have he_pre : e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ Q2) = Q := by
    ext y; simp only [e, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Q, Q2,
      MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun ⟨h1, h2⟩ i ↦ ?_, fun hy ↦ ⟨hy 2, fun j ↦ by fin_cases j <;> exact hy _⟩⟩
    fin_cases i <;> [exact h2 0; exact h2 1; exact h1]
  have hQ2_vol : volume.real Q2 = (2 * Real.pi) ^ 2 := by
    rw [measureReal_def]
    simpa [Q2, show Real.pi - -Real.pi = 2 * Real.pi by ring] using
      Real.volume_pi_Ioc_toReal (fun _ : Fin 2 ↦ (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi))
  have hint_prod : ∫ y in Q, f (y 2) =
      (2 * Real.pi) ^ 2 * ∫ t in (-Real.pi)..Real.pi, f t := by
    rw [← he_pre]
    have he_eq : (fun y : Fin 3 → ℝ ↦ f (y 2)) =
        fun y ↦ (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1) (e y) := funext fun y ↦ by simp [e]
    rw [he_eq, (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).setIntegral_preimage_emb
        e.measurableEmbedding (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1)
        (Set.Ioc (-Real.pi) Real.pi ×ˢ Q2),
      show (fun p : ℝ × (Fin 2 → ℝ) ↦ f p.1) =
        fun p ↦ f p.1 * (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) p.2 from funext fun _ ↦ (mul_one _).symm,
      Measure.volume_eq_prod,
      setIntegral_prod_mul f (fun _ : (Fin 2 → ℝ) ↦ (1 : ℝ)) (Set.Ioc (-Real.pi) Real.pi) Q2,
      setIntegral_const, smul_eq_mul, mul_one, hQ2_vol,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    ring
  rw [hint_t3, hint_pi, hint_prod]
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [hpi]

/-- Lift a differentiable $2\pi$-periodic $1$D function with continuous $2\pi$-periodic derivative
into $\mathring{H}^1(\mathbb{T}^3)$. -/
def lift1DToZeroMean {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) : ZeroMeanH1Dot :=
  h1ToZeroMean (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv)

/-- Horizontal derivatives $\partial_0, \partial_1$ of `lift1DToZeroMean` vanish. -/
theorem partialDeriv_horiz_lift1DToZeroMean {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) {j : Fin 3} (hj : j ≠ 2) :
    partialDeriv j (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1 = 0 := by
  rw [lift1DToZeroMean, partialDeriv_h1ToZeroMean, partialDeriv_horiz_lift1DToH1 _ _ _ _ _ hj]

/-- Vertical derivative of `lift1DToZeroMean` equals `lift1DToL2 g`. -/
theorem toL2_partialDeriv_two_lift1DToZeroMean {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    PeriodicSobolev.toL2
        (partialDeriv 2 (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1) =
      lift1DToL2 g hg_cont hg_per := by
  rw [lift1DToZeroMean, partialDeriv_h1ToZeroMean, toL2_partialDeriv_two_lift1DToH1]

/-- Congruence of `lift1DToZeroMean` under pointwise equality. -/
theorem lift1DToZeroMean_congr {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : Continuous f₁) (hpf₁ : Function.Periodic f₁ (2 * Real.pi))
    (hg₁ : Continuous g₁) (hpg₁ : Function.Periodic g₁ (2 * Real.pi))
    (hd₁ : ∀ x, HasDerivAt f₁ (g₁ x) x)
    (hf₂ : Continuous f₂) (hpf₂ : Function.Periodic f₂ (2 * Real.pi))
    (hg₂ : Continuous g₂) (hpg₂ : Function.Periodic g₂ (2 * Real.pi))
    (hd₂ : ∀ x, HasDerivAt f₂ (g₂ x) x) (hf : ∀ x, f₁ x = f₂ x) :
    lift1DToZeroMean hf₁ hpf₁ hg₁ hpg₁ hd₁ = lift1DToZeroMean hf₂ hpf₂ hg₂ hpg₂ hd₂ :=
  congrArg h1ToZeroMean (PeriodicSobolev.ext (lift1DToL2_congr hf₁ hpf₁ hf₂ hpf₂ hf))

/-- Underlying $L^2(\mathbb{T}^3)$ function of `lift1DToZeroMean`. -/
theorem toL2_lift1DToZeroMean {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    PeriodicSobolev.toL2 (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1 =
      lift1DToL2 (fun t ↦ f t - (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, f x)
        (hf_cont.sub continuous_const) (hf_per.sub (fun _ ↦ rfl)) := by
  let c : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, f x
  let fShift := lift1DToL2 (fun t ↦ f t - c) (hf_cont.sub continuous_const)
    (hf_per.sub (fun _ ↦ rfl))
  let cL2 := lift1DToL2 (fun _ : ℝ ↦ c) continuous_const (fun _ ↦ rfl)
  have hsub : fShift = lift1DToL2 f hf_cont hf_per - cL2 := by
    apply Lp.ext
    filter_upwards [lift1DToL2_ae (fun t ↦ f t - c) (hf_cont.sub continuous_const)
        (hf_per.sub (fun _ ↦ rfl)),
      lift1DToL2_ae f hf_cont hf_per,
      lift1DToL2_ae (fun _ : ℝ ↦ c) continuous_const (fun _ ↦ rfl),
      Lp.coeFn_sub (lift1DToL2 f hf_cont hf_per) cL2] with z h1 h2 h3 h4
    obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
    have h1' : (fShift : T3 → ℝ) (toTorus x) =
        lift1DToTorus (fun t ↦ f t - c) (hf_cont.sub continuous_const)
          (hf_per.sub (fun _ ↦ rfl)) (toTorus x) := h1
    have h3' : (cL2 : T3 → ℝ) (toTorus x) =
        lift1DToTorus (fun _ : ℝ ↦ c) continuous_const (fun _ ↦ rfl) (toTorus x) := h3
    have h1'' : lift1DToTorus (fun t ↦ f t - c) (hf_cont.sub continuous_const)
        (hf_per.sub (fun _ ↦ rfl)) (toTorus x) = f (x 2) - c :=
      lift1DToTorus_toTorus _ _ _ x
    have h2'' : lift1DToTorus f hf_cont hf_per (toTorus x) = f (x 2) :=
      lift1DToTorus_toTorus _ _ _ x
    have h3'' : lift1DToTorus (fun _ : ℝ ↦ c) continuous_const (fun _ ↦ rfl) (toTorus x) = c :=
      lift1DToTorus_toTorus _ _ _ x
    rw [h1', h4, Pi.sub_apply, h2, h3', h1'', h2'', h3'']
  have hshift_eq : lift1DToL2 (fun t ↦ f t - (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, f x)
      (hf_cont.sub continuous_const) (hf_per.sub (fun _ ↦ rfl)) = fShift :=
    lift1DToL2_congr _ _ _ _ fun _ ↦ rfl
  have hc_ae : (cL2 : T3 → ℝ) =ᵐ[volume] fun _ : T3 ↦ c := by
    filter_upwards [(ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (lift1DToL2_ae (fun _ : ℝ ↦ c) continuous_const (fun _ ↦ rfl))] with z hz
    obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
    exact hz.trans (lift1DToTorus_toTorus _ _ _ x)
  rw [hshift_eq]
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.toL2_apply, lift1DToZeroMean, h1ToZeroMean_toH1,
      torusCosCoeff_periodicFluctProj, show (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv).val =
        lift1DToL2 f hf_cont hf_per from rfl,
      hsub, torusCosCoeff_sub_periodic Real.two_pi_pos, torusCosCoeff_congr_ae hc_ae,
      torusCosCoeff_const]
    by_cases hk : k = 0
    · subst hk; rw [← periodicMean_def, periodicMean_lift1DToL2]; simp [c]
    · simp [hk]
  · rw [PeriodicSobolev.toL2_apply, lift1DToZeroMean, h1ToZeroMean_toH1,
      torusSinCoeff_periodicFluctProj, show (lift1DToH1 hf_cont hf_per hg_cont hg_per hderiv).val =
        lift1DToL2 f hf_cont hf_per from rfl,
      hsub, torusSinCoeff_sub_periodic Real.two_pi_pos, torusSinCoeff_congr_ae hc_ae,
      torusSinCoeff_const]
    by_cases hk : k = 0 <;> simp [hk]

/-- Euclidean lift of `gradH1 (lift1DToZeroMean ...).toH1` equals `x ↦ ![0, 0, g (x 2)]` a.e. -/
theorem liftTorusVec_gradH1_lift1DToZeroMean_ae {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_cont : Continuous g) (hg_per : Function.Periodic g (2 * Real.pi))
    (hderiv : ∀ x : ℝ, HasDerivAt f (g x) x) :
    liftTorusVec (gradH1 (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1)
      =ᵐ[volume] fun x ↦ WithLp.toLp 2 ![0, 0, g (x 2)] := by
  have hz (j : Fin 3) (hj : j ≠ 2) :
      (partialDeriv j (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1).val
        =ᵐ[torusMeasure] 0 := by
    rw [partialDeriv_horiz_lift1DToZeroMean _ _ _ _ _ hj, PeriodicSobolev.val_zero]
    exact Lp.coeFn_zero ℝ 2 torusMeasure
  have h2 : (partialDeriv 2 (lift1DToZeroMean hf_cont hf_per hg_cont hg_per hderiv).toH1).val
      =ᵐ[torusMeasure] lift1DToTorus g hg_cont hg_per := by
    rw [← PeriodicSobolev.toL2_apply, toL2_partialDeriv_two_lift1DToZeroMean]
    exact lift1DToL2_ae g hg_cont hg_per
  refine (ae_liftTorus ((hz 0 (by decide)).and ((hz 1 (by decide)).and h2))).mono
    fun x ⟨hx0, hx1, hx2⟩ ↦ ?_
  rw [liftTorusVec_apply]; ext i; fin_cases i <;>
    simp [gradH1_apply, hx0, hx1, hx2.trans (lift1DToTorus_toTorus g hg_cont hg_per x)]

/-! ### 2. The Inversion Map $\phi_m$ and Explicit 1D Solutions (`lemma:explicit_1d_sols`) -/

/-- Monotone flux map $\phi_m(x) := x + \frac{1}{2}\min_0(m - x)$. -/
def phi1D (m x : ℝ) : ℝ := x + (1 / 2 : ℝ) * min0 (m - x)
/-- Definitional unfolding of `phi1D`. -/
theorem phi1D_def (m : ℝ) : phi1D m = fun x ↦ x + (1 / 2 : ℝ) * min0 (m - x) := by rfl
/-- Evaluation of `phi1D`. -/
@[simp] theorem phi1D_apply (m x : ℝ) : phi1D m x = x + (1 / 2 : ℝ) * min0 (m - x) := by rfl

/-- Explicit inverse $\phi_m^{-1}(y) := y - \min_0(m - y)$ of `phi1D m`. -/
def phi1DInv (m y : ℝ) : ℝ := y - min0 (m - y)
/-- Definitional unfolding of `phi1DInv`. -/
theorem phi1DInv_def (m : ℝ) : phi1DInv m = fun y ↦ y - min0 (m - y) := by rfl
/-- Evaluation of `phi1DInv`. -/
@[simp] theorem phi1DInv_apply (m y : ℝ) : phi1DInv m y = y - min0 (m - y) := by rfl

/-- `phi1D m` is strictly increasing on $\mathbb{R}$. -/
theorem phi1D_strictMono (m : ℝ) : StrictMono (phi1D m) := fun x₁ x₂ hlt ↦ by
  rw [phi1D_apply, phi1D_apply, min0_apply, min0_apply]
  rcases le_or_gt x₁ m with h1 | h1 <;> rcases le_or_gt x₂ m with h2 | h2
  · rw [min_eq_right (sub_nonneg.2 h1), min_eq_right (sub_nonneg.2 h2)]; linarith
  · rw [min_eq_right (sub_nonneg.2 h1), min_eq_left (sub_neg.2 h2).le]; linarith
  · linarith
  · rw [min_eq_left (sub_neg.2 h1).le, min_eq_left (sub_neg.2 h2).le]; linarith

/-- Left inverse identity `phi1DInv m (phi1D m x) = x`. -/
theorem phi1D_leftInverse (m x : ℝ) : phi1DInv m (phi1D m x) = x := by
  rw [phi1DInv_apply, phi1D_apply, min0_apply, min0_apply]
  rcases le_or_gt x m with hx | hx
  · simp [sub_nonneg.2 hx]
  · rw [min_eq_left (sub_neg.2 hx).le, min_eq_left (by linarith : m - (x + 1/2 * (m - x)) ≤ 0)]
    ring

/-- Right inverse identity `phi1D m (phi1DInv m y) = y`. -/
theorem phi1D_rightInverse (m y : ℝ) : phi1D m (phi1DInv m y) = y := by
  rw [phi1D_apply, phi1DInv_apply, min0_apply, min0_apply]
  rcases le_or_gt y m with hy | hy
  · simp [sub_nonneg.2 hy]
  · rw [min_eq_left (sub_neg.2 hy).le, min_eq_left (by linarith : m - (y - (m - y)) ≤ 0)]
    ring

/-- `phi1D m` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem phi1D_lipschitz (m : ℝ) : LipschitzWith 1 (phi1D m) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, phi1D_apply, phi1D_apply,
    min0_apply, min0_apply]
  rcases le_or_gt x₁ m with h1 | h1 <;> rcases le_or_gt x₂ m with h2 | h2
  · simp [min_eq_right (sub_nonneg.2 h1), min_eq_right (sub_nonneg.2 h2)]
  · rw [min_eq_right (sub_nonneg.2 h1), min_eq_left (sub_neg.2 h2).le,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left (sub_neg.2 h1).le, min_eq_right (sub_nonneg.2 h2),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_left (sub_neg.2 h1).le, min_eq_left (sub_neg.2 h2).le,
      show x₁ + 1 / 2 * (m - x₁) - (x₂ + 1 / 2 * (m - x₂)) = (1 / 2 : ℝ) * (x₁ - x₂) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]
    linarith [abs_nonneg (x₁ - x₂)]

/-- `phi1DInv m` is $2$-Lipschitz on $\mathbb{R}$. -/
theorem phi1DInv_lipschitz (m : ℝ) : LipschitzWith 2 (phi1DInv m) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq, phi1DInv_apply, phi1DInv_apply]
  have hlip := lipschitzWith_min0.dist_le_mul (m - y₁) (m - y₂)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
    show m - y₁ - (m - y₂) = -(y₁ - y₂) by ring, abs_neg] at hlip
  calc |y₁ - min0 (m - y₁) - (y₂ - min0 (m - y₂))|
      = |(y₁ - y₂) - (min0 (m - y₁) - min0 (m - y₂))| := by ring_nf
    _ ≤ |y₁ - y₂| + |min0 (m - y₁) - min0 (m - y₂)| := abs_sub _ _
    _ ≤ 2 * |y₁ - y₂| := by linarith

/-- Shift equivariance `phi1D (m - c) (x - c) = phi1D m x - c`. -/
theorem phi1D_shift (m x c : ℝ) : phi1D (m - c) (x - c) = phi1D m x - c := by
  rw [phi1D_apply, phi1D_apply, show (m - c) - (x - c) = m - x by ring]; ring

/-- Explicit $1$D solutions (`lemma:explicit_1d_sols`, `JMFM_resubmission.tex:1193–1223`). -/
theorem lemma_explicit_1d_sols (PV M : ℝ → ℝ)
    (hPV_smooth : ContDiff ℝ (⊤ : ℕ∞) PV) (hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M)
    (hPV_per : Function.Periodic PV (2 * Real.pi)) (hM_per : Function.Periodic M (2 * Real.pi))
    (hPV_mean : ∫ x in (-Real.pi)..Real.pi, PV x = 0) :
    let A : ℝ → ℝ := fun x ↦ ∫ t in (-Real.pi)..x, PV t
    let Θt : ℝ → ℝ := fun x ↦ phi1DInv (M x) (A x)
    let c : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, Θt x
    let p1D : ℝ → ℝ := fun x ↦ ∫ t in (-Real.pi)..x, (Θt t - c)
    Function.Periodic p1D (2 * Real.pi) ∧ ContDiff ℝ 1 p1D ∧
    (∀ x : ℝ, HasDerivAt p1D (Θt x - c) x) ∧
    (∀ x : ℝ, deriv p1D x + (1 / 2 : ℝ) * min0 ((M x - c) - deriv p1D x) = A x - c) ∧
    (∀ x : ℝ, HasDerivAt
      (fun y ↦ deriv p1D y + (1 / 2 : ℝ) * min0 ((M y - c) - deriv p1D y)) (PV x) x) ∧
    ∃ (hΘt_cont : Continuous fun x ↦ Θt x - c)
      (hΘt_per : Function.Periodic (fun x ↦ Θt x - c) (2 * Real.pi))
      (hp_cont : Continuous p1D) (hp_per : Function.Periodic p1D (2 * Real.pi)),
      weakSolution
        (lift1DToL2 (fun x ↦ M x - c) (hM_smooth.continuous.sub continuous_const)
          (hM_per.sub (fun _ ↦ rfl)))
        (l2ToHMinus1 (lift1DToL2 PV hPV_smooth.continuous hPV_per))
        (lift1DToZeroMean hp_cont hp_per hΘt_cont hΘt_per
          (fun x ↦ intervalIntegral.integral_hasDerivAt_right
            (hΘt_cont.intervalIntegrable (-Real.pi) x)
            (hΘt_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hΘt_cont.continuousAt)) := by
  intro A Θt c p1D
  have hPV_cont := hPV_smooth.continuous; have hM_cont := hM_smooth.continuous
  have hA_deriv : ∀ x : ℝ, HasDerivAt A (PV x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hPV_cont.intervalIntegrable (-Real.pi) x)
      (hPV_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hPV_cont.continuousAt
  have hA_cont : Continuous A := continuous_iff_continuousAt.2 fun x ↦ (hA_deriv x).continuousAt
  have hA_per : Function.Periodic A (2 * Real.pi) :=
    periodic_integral_of_integral_eq_zero hPV_cont hPV_per hPV_mean
  have hΘt_cont : Continuous Θt :=
    hA_cont.sub (lipschitzWith_min0.continuous.comp (hM_cont.sub hA_cont))
  have hΘt_per : Function.Periodic Θt (2 * Real.pi) := fun x ↦ by simp [Θt, hM_per x, hA_per x]
  have hΘtc_cont : Continuous fun x ↦ Θt x - c := hΘt_cont.sub continuous_const
  have hΘtc_per : Function.Periodic (fun x ↦ Θt x - c) (2 * Real.pi) :=
    hΘt_per.sub (fun _ ↦ rfl)
  have hΘtc_mean : ∫ x in (-Real.pi)..Real.pi, (Θt x - c) = 0 := by
    rw [intervalIntegral.integral_sub (hΘt_cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring]
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'; dsimp only [c]; field_simp [hpi]; ring
  have hp_per := periodic_integral_of_integral_eq_zero hΘtc_cont hΘtc_per hΘtc_mean
  have hp_cd := contDiff_one_integral hΘtc_cont (-Real.pi)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p1D (Θt x - c) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hΘtc_cont.intervalIntegrable (-Real.pi) x)
      (hΘtc_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hΘtc_cont.continuousAt
  have hflux_eq : ∀ x : ℝ,
      deriv p1D x + (1 / 2 : ℝ) * min0 ((M x - c) - deriv p1D x) = A x - c := fun x ↦ by
    rw [(hp_deriv x).deriv, ← phi1D_apply (M x - c) (Θt x - c), phi1D_shift,
      show Θt x = phi1DInv (M x) (A x) from rfl, phi1D_rightInverse]
  refine ⟨hp_per, hp_cd, hp_deriv, hflux_eq,
    fun x ↦ ((hA_deriv x).sub_const c).congr_of_eventuallyEq (Eventually.of_forall hflux_eq),
    hΘtc_cont, hΘtc_per, hp_cd.continuous, hp_per, ?_⟩
  have hMc_cont : Continuous fun x ↦ M x - c := hM_cont.sub continuous_const
  have hMc_per : Function.Periodic (fun x ↦ M x - c) (2 * Real.pi) := hM_per.sub (fun _ ↦ rfl)
  have hAc_cont : Continuous fun x ↦ A x - c := hA_cont.sub continuous_const
  have hAc_per : Function.Periodic (fun x ↦ A x - c) (2 * Real.pi) := hA_per.sub (fun _ ↦ rfl)
  let pTorus := lift1DToZeroMean hp_cd.continuous hp_per hΘtc_cont hΘtc_per hp_deriv
  let MTorus := lift1DToL2 (fun x ↦ M x - c) hMc_cont hMc_per
  let AH1 := lift1DToH1 hAc_cont hAc_per hPV_cont hPV_per (fun x ↦ (hA_deriv x).sub_const c)
  rw [weakSolution_iff]; intro φ
  have hgrad_inner : ⟪pTorus, φ⟫_ℝ = ∫ z : T3,
      (partialDeriv 2 pTorus.toH1).val z * (partialDeriv 2 φ.toH1).val z ∂torusMeasure := by
    rw [ZeroMeanH1Dot.inner_eq_periodicGradInner, ← sum_inner_partialDeriv_eq_periodicGradInner,
      Fin.sum_univ_three]
    have hz (j : Fin 3) (hj : j ≠ 2) : ⟪PeriodicSobolev.toL2 (partialDeriv j pTorus.toH1),
        PeriodicSobolev.toL2 (partialDeriv j φ.toH1)⟫_ℝ = 0 := by
      rw [partialDeriv_horiz_lift1DToZeroMean _ _ _ _ _ hj, map_zero, inner_zero_left]
    rw [hz 0 (by decide), hz 1 (by decide), zero_add, zero_add,
      PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])
  have hint1 : Integrable (fun z : T3 ↦
      (partialDeriv 2 pTorus.toH1).val z * (partialDeriv 2 φ.toH1).val z) torusMeasure :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hint2 : Integrable (fun z : T3 ↦ (1 / 2 : ℝ) *
      (min0 (MTorus z - (partialDeriv 2 pTorus.toH1).val z) *
        (partialDeriv 2 φ.toH1).val z)) torusMeasure := by
    have hd : MemLp (fun z : T3 ↦ MTorus z - (partialDeriv 2 pTorus.toH1).val z) 2
        torusMeasure := (Lp.memLp _).sub (Lp.memLp _)
    exact ((MemLp.of_le_mul (c := 1) hd
      (lipschitzWith_min0.continuous.comp_aestronglyMeasurable hd.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, min0_apply]
        rcases le_total (MTorus z - (partialDeriv 2 pTorus.toH1).val z) 0 with h | h <;>
          simp [h])).integrable_mul (Lp.memLp _)).const_mul (1 / 2 : ℝ)
  have hdp2 : (partialDeriv 2 pTorus.toH1).val =ᵐ[torusMeasure]
      lift1DToTorus (fun x ↦ Θt x - c) hΘtc_cont hΘtc_per := by
    rw [← PeriodicSobolev.toL2_apply, toL2_partialDeriv_two_lift1DToZeroMean]
    exact lift1DToL2_ae _ _ _
  have hsum_eq : ⟪pTorus, φ⟫_ℝ + (1 / 2 : ℝ) * ∫ z : T3,
        min0 (MTorus z - (partialDeriv 2 pTorus.toH1).val z) *
          (partialDeriv 2 φ.toH1).val z ∂torusMeasure =
      ⟪PeriodicSobolev.toL2 AH1, PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)⟫_ℝ := by
    rw [hgrad_inner, ← integral_const_mul, ← integral_add hint1 hint2]
    have hpt : (fun z : T3 ↦
        (partialDeriv 2 pTorus.toH1).val z * (partialDeriv 2 φ.toH1).val z +
          (1 / 2 : ℝ) * (min0 (MTorus z - (partialDeriv 2 pTorus.toH1).val z) *
            (partialDeriv 2 φ.toH1).val z)) =ᵐ[torusMeasure]
        fun z : T3 ↦ AH1.val z * (partialDeriv 2 φ.toH1).val z := by
      filter_upwards [hdp2, (lift1DToL2_ae (fun x ↦ M x - c) hMc_cont hMc_per :
        (MTorus : T3 → ℝ) =ᵐ[torusMeasure] _), (lift1DToL2_ae (fun x ↦ A x - c) hAc_cont
        hAc_per : (AH1.val : T3 → ℝ) =ᵐ[torusMeasure] _)] with z hdz hMz hAz
      obtain ⟨x, rfl⟩ := toTorus_surjective_oneD z
      have hAz' : (AH1.val : T3 → ℝ) (toTorus x) =
          lift1DToTorus (fun x ↦ A x - c) hAc_cont hAc_per (toTorus x) := by
        simpa only [AH1, lift1DToH1] using hAz
      have hMz' : (MTorus : T3 → ℝ) (toTorus x) =
          lift1DToTorus (fun x ↦ M x - c) hMc_cont hMc_per (toTorus x) := hMz
      rw [hdz, hMz', hAz', lift1DToTorus_toTorus, lift1DToTorus_toTorus, lift1DToTorus_toTorus]
      have hid := hflux_eq (x 2); rw [(hp_deriv (x 2)).deriv] at hid
      linear_combination ((partialDeriv 2 φ.toH1).val (toTorus x)) * hid
    rw [integral_congr_ae hpt, PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [mul_comm])
  rw [hsum_eq, ← neg_neg ⟪PeriodicSobolev.toL2 AH1, PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)⟫_ℝ,
    ← inner_partialDeriv_left 2 AH1 φ.toH1, toL2_partialDeriv_two_lift1DToH1, l2ToHMinus1_apply]

/-! ### 3. Sharpness of Global Regularity (`cor:sharp_reg`) -/

private lemma sign_cond_at_zero {M : ℝ → ℝ} (hM_deriv0 : deriv M 0 ≠ 0)
    (hM_sign : ∀ x ∈ Ioo (-Real.pi) Real.pi, (M x < 0 ↔ x < 0) ∧ (0 < M x ↔ 0 < x)) :
    M 0 = 0 ∧ 0 < deriv M 0 := by
  have hM0 : M 0 = 0 := by
    have hs := hM_sign 0 ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
    linarith [not_lt.1 (mt hs.1.1 (lt_irrefl 0)), not_lt.1 (mt hs.2.1 (lt_irrefl 0))]
  refine ⟨hM0, lt_of_le_of_ne ?_ hM_deriv0.symm⟩
  have hdiff : DifferentiableAt ℝ M 0 := by
    by_contra hnd; exact hM_deriv0 (deriv_zero_of_not_differentiableAt hnd)
  have hlim : Tendsto (fun x : ℝ ↦ x⁻¹ * (M x - M 0)) (𝓝[>] 0) (𝓝 (deriv M 0)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
      (Eventually.of_forall fun x ↦ by simp [slope_def_field, div_eq_inv_mul])
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
  rw [hM0, sub_zero]
  exact mul_nonneg (inv_nonneg.2 hx.1.le)
    ((hM_sign x ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).2.2 hx.1).le

/-- Sharpness of global regularity (`cor:sharp_reg`, `JMFM_resubmission.tex:1229–1255`). -/
theorem cor_sharp_reg (M : ℝ → ℝ)
    (hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M) (hM_per : Function.Periodic M (2 * Real.pi))
    (hM_deriv0 : deriv M 0 ≠ 0)
    (hM_sign : ∀ x ∈ Ioo (-Real.pi) Real.pi, (M x < 0 ↔ x < 0) ∧ (0 < M x ↔ 0 < x)) :
    let c : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (M x)
    let Θ : ℝ → ℝ := fun x ↦ c - min0 (M x)
    let p1D : ℝ → ℝ := fun x ↦ ∫ t in (-Real.pi)..x, Θ t
    M 0 = 0 ∧ 0 < deriv M 0 ∧ Function.Periodic p1D (2 * Real.pi) ∧ ContDiff ℝ 1 p1D ∧
    (∀ x : ℝ, HasDerivAt p1D (Θ x) x) ∧
    (∀ x ∈ Ioo (-Real.pi) Real.pi, Θ x = c - if x < 0 then M x else 0) ∧
    (∃ K : ℝ≥0, LipschitzWith K Θ) ∧ ¬ DifferentiableAt ℝ Θ 0 ∧
    ∃ (hΘ_cont : Continuous Θ) (hΘ_per : Function.Periodic Θ (2 * Real.pi))
      (hp_cont : Continuous p1D) (hp_per : Function.Periodic p1D (2 * Real.pi)),
      weakSolution
        (lift1DToL2 (fun x ↦ M x + c) (hM_smooth.continuous.add continuous_const)
          (hM_per.add (fun _ ↦ rfl)))
        0
        (lift1DToZeroMean hp_cont hp_per hΘ_cont hΘ_per
          (fun x ↦ intervalIntegral.integral_hasDerivAt_right
            (hΘ_cont.intervalIntegrable (-Real.pi) x)
            (hΘ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hΘ_cont.continuousAt)) := by
  intro c Θ p1D
  have hM_cont := hM_smooth.continuous
  obtain ⟨hM0, hMd0⟩ := sign_cond_at_zero hM_deriv0 hM_sign
  have hlem := lemma_explicit_1d_sols (fun _ ↦ (0 : ℝ)) M contDiff_const hM_smooth
    (fun _ ↦ rfl) hM_per (by simp)
  dsimp only at hlem
  have hΘt (x : ℝ) : phi1DInv (M x) (∫ _t in (-Real.pi)..x, (0 : ℝ)) = -min0 (M x) := by
    simp [phi1DInv_apply]
  have hc_eq : (2 * Real.pi)⁻¹ *
      ∫ x in (-Real.pi)..Real.pi, phi1DInv (M x) (∫ _t in (-Real.pi)..x, (0 : ℝ)) = -c := by
    rw [intervalIntegral.integral_congr fun x _ ↦ hΘt x, intervalIntegral.integral_neg, mul_neg]
  have hsub_eq (x : ℝ) : phi1DInv (M x) (∫ _t in (-Real.pi)..x, (0 : ℝ)) -
      ((2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi,
        phi1DInv (M y) (∫ _t in (-Real.pi)..y, (0 : ℝ))) = Θ x := by
    rw [hΘt x, hc_eq]; dsimp only [Θ]; ring
  have hp_eq (x : ℝ) : p1D x = ∫ t in (-Real.pi)..x,
      (phi1DInv (M t) (∫ _s in (-Real.pi)..t, (0 : ℝ)) -
        (2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi,
          phi1DInv (M y) (∫ _s in (-Real.pi)..y, (0 : ℝ))) :=
    intervalIntegral.integral_congr fun t _ ↦ (hsub_eq t).symm
  obtain ⟨hp_per, hp_cd, hp_deriv, _, _, hΘtc_cont, hΘtc_per, hp_cont, _, hweak⟩ := hlem
  have hp_per' : Function.Periodic p1D (2 * Real.pi) := fun x ↦ by simpa only [hp_eq] using hp_per x
  have hp_cd' : ContDiff ℝ 1 p1D := (funext hp_eq) ▸ hp_cd
  have hp_deriv' : ∀ x : ℝ, HasDerivAt p1D (Θ x) x := fun x ↦
    ((hp_deriv x).congr_of_eventuallyEq (Eventually.of_forall hp_eq)).congr_deriv (hsub_eq x)
  have hΘ_piece : ∀ x ∈ Ioo (-Real.pi) Real.pi, Θ x = c - if x < 0 then M x else 0 := by
    intro x hx; dsimp only [Θ]
    by_cases hx0 : x < 0
    · simp [hx0, min0_apply, min_eq_left ((hM_sign x hx).1.2 hx0).le]
    · have hMx : 0 ≤ M x := by
        rcases eq_or_lt_of_le (not_lt.1 hx0) with rfl | hpos
        · exact hM0.symm.le
        · exact ((hM_sign x hx).2.2 hpos).le
      simp [hx0, min0_apply, min_eq_right hMx]
  have hΘ_lip : ∃ K : ℝ≥0, LipschitzWith K Θ := by
    have hM_c1 : ContDiff ℝ 1 M := hM_smooth.of_le (WithTop.coe_le_coe.2 le_top)
    have hM_diff := hM_c1.differentiable one_ne_zero
    have hM_deriv_per : Function.Periodic (deriv M) (2 * Real.pi) := fun x ↦ by
      have h1 : HasDerivAt (M ∘ fun y ↦ y + 2 * Real.pi) (deriv M (x + 2 * Real.pi)) x := by
        simpa using (hM_diff (x + 2 * Real.pi)).hasDerivAt.comp x
          ((hasDerivAt_id x).add_const (2 * Real.pi))
      have h2 : M ∘ (fun y ↦ y + 2 * Real.pi) = M := funext hM_per
      rw [h2] at h1; exact h1.deriv.symm
    obtain ⟨K, hK⟩ := lipschitzWith_of_periodic_hasDerivAt (hM_c1.continuous_deriv le_rfl)
      hM_deriv_per fun x ↦ (hM_diff x).hasDerivAt
    refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, show Θ x - Θ y = -(min0 (M x) - min0 (M y)) by dsimp only [Θ]; ring, abs_neg]
    have h1 := lipschitzWith_min0.dist_le_mul (M x) (M y)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    exact h1.trans (by simpa [Real.dist_eq] using hK.dist_le_mul x y)
  have hΘ_ndiff : ¬ DifferentiableAt ℝ Θ 0 := by
    intro hdiff
    have hΘ0 : Θ 0 = c := by simp [Θ, hM0, min0_apply]
    have hlim_r : Tendsto (fun x : ℝ ↦ x⁻¹ * (Θ x - Θ 0)) (𝓝[>] 0) (𝓝 (deriv Θ 0)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
        (Eventually.of_forall fun x ↦ by simp [slope_def_field, div_eq_inv_mul])
    have hderivΘ_zero : deriv Θ 0 = 0 := tendsto_nhds_unique hlim_r (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      rw [hΘ_piece x ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩,
        ite_eq_right_iff.2 (fun h ↦ absurd hx.1 (not_lt.2 h.le)), sub_zero, hΘ0, sub_self,
        mul_zero]))
    have hlim_l : Tendsto (fun x : ℝ ↦ x⁻¹ * (Θ x - Θ 0)) (𝓝[<] 0) (𝓝 (deriv Θ 0)) :=
      ((hasDerivAt_iff_tendsto_slope.1 hdiff.hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)).congr'
        (Eventually.of_forall fun x ↦ by simp [slope_def_field, div_eq_inv_mul])
    have hlim_M : Tendsto (fun x : ℝ ↦ -(x⁻¹ * (M x - M 0))) (𝓝[<] 0) (𝓝 (-deriv M 0)) :=
      (((hasDerivAt_iff_tendsto_slope.1
          ((hM_smooth.differentiable (by simp)) 0).hasDerivAt).mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)).neg).congr'
        (Eventually.of_forall fun x ↦ by simp [slope_def_field, div_eq_inv_mul])
    have heq_deriv : deriv Θ 0 = -deriv M 0 := tendsto_nhds_unique hlim_l (hlim_M.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with x hx
      rw [hΘ_piece x ⟨hx.1, by linarith [Real.pi_pos, hx.2]⟩,
        ite_eq_left_iff.2 (fun h ↦ absurd hx.2 h), hΘ0, hM0]; ring))
    rw [hderivΘ_zero] at heq_deriv; exact hM_deriv0 (by linarith)
  have hΘ_cont : Continuous Θ := continuous_const.sub (lipschitzWith_min0.continuous.comp hM_cont)
  have hΘ_per : Function.Periodic Θ (2 * Real.pi) := fun x ↦ by simp [Θ, hM_per x]
  refine ⟨hM0, hMd0, hp_per', hp_cd', hp_deriv', hΘ_piece, hΘ_lip, hΘ_ndiff,
    hΘ_cont, hΘ_per, hp_cd'.continuous, hp_per', ?_⟩
  rw [lift1DToL2_congr _ _
      (hM_smooth.continuous.add continuous_const : Continuous fun x ↦ M x + c)
      (hM_per.add (fun _ ↦ rfl) : Function.Periodic (fun x ↦ M x + c) (2 * Real.pi))
      (fun x ↦ by dsimp only [Pi.add_apply]; rw [hc_eq]; ring),
    lift1DToL2_zero, map_zero] at hweak
  rwa [lift1DToZeroMean_congr hp_cd'.continuous hp_per' hΘ_cont hΘ_per _
    hp_cont hp_per hΘtc_cont hΘtc_per _ hp_eq]

/-- Euclidean $C^{1,1}$-not-$C^2$ formulation of `cor_sharp_reg`. -/
theorem cor_sharp_reg_torus_grad (M : ℝ → ℝ)
    (hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M) (hM_per : Function.Periodic M (2 * Real.pi))
    (hM_deriv0 : deriv M 0 ≠ 0)
    (hM_sign : ∀ x ∈ Ioo (-Real.pi) Real.pi, (M x < 0 ↔ x < 0) ∧ (0 < M x ↔ 0 < x)) :
    let c : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (M x)
    let Θ : ℝ → ℝ := fun x ↦ c - min0 (M x)
    let p1D : ℝ → ℝ := fun x ↦ ∫ t in (-Real.pi)..x, Θ t
    let cp : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, p1D x
    let pLift : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ p1D (x 2) - cp
    ∃ (hΘ_cont : Continuous Θ) (hΘ_per : Function.Periodic Θ (2 * Real.pi))
      (hp_cont : Continuous p1D) (hp_per : Function.Periodic p1D (2 * Real.pi)),
      let pTorus := lift1DToZeroMean hp_cont hp_per hΘ_cont hΘ_per
        (fun x ↦ intervalIntegral.integral_hasDerivAt_right
          (hΘ_cont.intervalIntegrable (-Real.pi) x)
          (hΘ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hΘ_cont.continuousAt)
      weakSolution
        (lift1DToL2 (fun x ↦ M x + c) (hM_smooth.continuous.add continuous_const)
          (hM_per.add (fun _ ↦ rfl)))
        0 pTorus ∧
      ContDiff ℝ 1 pLift ∧
      liftTorus (PeriodicSobolev.toL2 pTorus.toH1) =ᵐ[volume] pLift ∧
      liftTorusVec (gradH1 pTorus.toH1) =ᵐ[volume] gradient pLift ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient pLift)) ∧
      ¬ DifferentiableAt ℝ (gradient pLift) 0 := by
  intro c Θ p1D cp pLift
  obtain ⟨_, _, hp_per, hp_cd, hp_deriv, _, ⟨K, hK⟩, hndiff,
    hΘ_cont, hΘ_per, hp_cont, _, hweak⟩ :=
    cor_sharp_reg M hM_smooth hM_per hM_deriv0 hM_sign
  have hpLift_cd : ContDiff ℝ 1 pLift :=
    (hp_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).sub contDiff_const
  have hgrad_pt (x : EuclideanSpace ℝ (Fin 3)) :
      gradient pLift x = WithLp.toLp 2 ![0, 0, Θ (x 2)] := by
    have hfderiv : HasFDerivAt pLift
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 ![0, 0, Θ (x 2)])) x := by
      have hc := ((hp_deriv (x 2)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).sub_const cp
      refine hc.congr_fderiv ?_; ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_three, Θ, c, min0_apply]
      ring
    rw [gradient, hfderiv.fderiv, LinearIsometryEquiv.symm_apply_apply]
  have hgrad_lip : LipschitzWith K (gradient pLift) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, hgrad_pt x, hgrad_pt y]
    have hdiff : WithLp.toLp 2 ![0, 0, Θ (x 2)] - WithLp.toLp 2 ![0, 0, Θ (y 2)] =
        (Θ (x 2) - Θ (y 2)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hdiff, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs]
    have hΘd := hK.dist_le_mul (x 2) (y 2); rw [Real.dist_eq] at hΘd
    have hcoord : |x 2 - y 2| ≤ dist x y := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (x - y) 2
    exact hΘd.trans (mul_le_mul_of_nonneg_left hcoord K.2)
  have hgrad_ndiff : ¬ DifferentiableAt ℝ (gradient pLift) 0 := by
    intro hdiff
    let ray : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    have hray_diff : DifferentiableAt ℝ ray 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).differentiableAt
    have hdiff' : DifferentiableAt ℝ (gradient pLift) (ray 0) := by simpa [ray] using hdiff
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (gradient pLift (ray t)) 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp 0 (hdiff'.comp 0 hray_diff)
    have hΘ_eq : (fun t : ℝ ↦ (gradient pLift (ray t)) 2) = fun x ↦ c - min0 (M x) :=
      funext fun t ↦ by rw [hgrad_pt]; simp [ray, EuclideanSpace.single, Θ]
    exact hndiff (hΘ_eq ▸ hcomp)
  refine ⟨hΘ_cont, hΘ_per, hp_cont, hp_per, hweak, hpLift_cd, ?_, ?_, ⟨K, hgrad_lip⟩, hgrad_ndiff⟩
  · rw [toL2_lift1DToZeroMean]; exact lift1DToL2_liftTorus_ae _ _ _
  · exact (liftTorusVec_gradH1_lift1DToZeroMean_ae hp_cont hp_per hΘ_cont hΘ_per _).mono
      fun x hx ↦ hx.trans (hgrad_pt x).symm

/-! ### 4. The "Baseball Cap" Example (`example:sharp_reg`, `thm:wp` Sharpness) -/

/-- Data $M(x_3) = \sin(x_3) - 1/\pi$ in the "baseball cap" sharpness example. -/
def baseballM (x : ℝ) : ℝ := Real.sin x - 1 / Real.pi
/-- Definitional unfolding of `baseballM`. -/
theorem baseballM_def : baseballM = fun x ↦ Real.sin x - 1 / Real.pi := by rfl
/-- Evaluation of `baseballM`. -/
@[simp] theorem baseballM_apply (x : ℝ) : baseballM x = Real.sin x - 1 / Real.pi := by rfl
/-- `baseballM` is smooth ($C^\infty$). -/
theorem contDiff_baseballM : ContDiff ℝ (⊤ : ℕ∞) baseballM :=
  (Real.contDiff_sin.of_le (WithTop.coe_le_coe.2 le_top)).sub contDiff_const
/-- `baseballM` is $2\pi$-periodic. -/
theorem baseballM_periodic : Function.Periodic baseballM (2 * Real.pi) :=
  Real.sin_periodic.sub (fun _ ↦ rfl)

/-- Gradient profile $\Theta(x_3) = -\min_0(\sin x_3) - 1/\pi$ in the "baseball cap" example. -/
def baseballTheta (x : ℝ) : ℝ := -min0 (Real.sin x) - 1 / Real.pi
/-- Definitional unfolding of `baseballTheta`. -/
theorem baseballTheta_def : baseballTheta = fun x ↦ -min0 (Real.sin x) - 1 / Real.pi := by rfl
/-- Evaluation of `baseballTheta`. -/
@[simp] theorem baseballTheta_apply (x : ℝ) :
    baseballTheta x = -min0 (Real.sin x) - 1 / Real.pi := by rfl
/-- `baseballTheta` is continuous on $\mathbb{R}$. -/
theorem continuous_baseballTheta : Continuous baseballTheta :=
  (lipschitzWith_min0.continuous.comp Real.continuous_sin).neg.sub continuous_const
/-- `baseballTheta` is $2\pi$-periodic. -/
theorem baseballTheta_periodic : Function.Periodic baseballTheta (2 * Real.pi) := fun x ↦ by
  simp [baseballTheta_apply, Real.sin_periodic x]

/-- Antiderivative $p(x_3) = \int_{-\pi}^{x_3} \Theta(t)\,dt$ in the "baseball cap" example. -/
def baseballP (x : ℝ) : ℝ := ∫ t in (-Real.pi)..x, baseballTheta t
/-- Definitional unfolding of `baseballP`. -/
theorem baseballP_def : baseballP = fun x ↦ ∫ t in (-Real.pi)..x, baseballTheta t := by rfl
/-- Evaluation of `baseballP`. -/
theorem baseballP_apply (x : ℝ) : baseballP x = ∫ t in (-Real.pi)..x, baseballTheta t := by rfl

/-- Exact integral $\int_{-\pi}^{\pi} \min_0(\sin x)\,dx = -2$. -/
theorem integral_min0_sin : ∫ x in (-Real.pi)..Real.pi, min0 (Real.sin x) = -2 := by
  have hint_l : ∫ x in (-Real.pi)..0, min0 (Real.sin x) = ∫ x in (-Real.pi)..0, Real.sin x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le (neg_nonpos.2 Real.pi_pos.le)] at hx
      have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 hx.2) (by linarith [hx.1])
      rw [Real.sin_neg] at hpos
      rw [min0_apply, min_eq_left (by linarith)]
  have hint_r : ∫ x in (0 : ℝ)..Real.pi, min0 (Real.sin x) = 0 :=
    calc ∫ x in (0 : ℝ)..Real.pi, min0 (Real.sin x)
        = ∫ _x in (0 : ℝ)..Real.pi, (0 : ℝ) := intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le Real.pi_pos.le] at hx
          simp [min_eq_right (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((lipschitzWith_min0.continuous.comp Real.continuous_sin).intervalIntegrable (μ := volume)
      (-Real.pi) 0)
    ((lipschitzWith_min0.continuous.comp Real.continuous_sin).intervalIntegrable (μ := volume)
      0 Real.pi)
  dsimp only [Function.comp_apply] at hsplit
  rw [← hsplit, hint_l, hint_r, add_zero, integral_sin, Real.cos_neg, Real.cos_pi, Real.cos_zero]
  norm_num

/-- `Real.sin` satisfies every hypothesis of `cor_sharp_reg`. -/
theorem sin_satisfies_cor_sharp_reg :
    ContDiff ℝ (⊤ : ℕ∞) Real.sin ∧ Function.Periodic Real.sin (2 * Real.pi) ∧
    deriv Real.sin 0 ≠ 0 ∧
    ∀ x ∈ Ioo (-Real.pi) Real.pi, (Real.sin x < 0 ↔ x < 0) ∧ (0 < Real.sin x ↔ 0 < x) := by
  refine ⟨Real.contDiff_sin.of_le (WithTop.coe_le_coe.2 le_top), Real.sin_periodic, ?_, ?_⟩
  · rw [Real.deriv_sin, Real.cos_zero]; norm_num
  · intro x hx
    refine ⟨⟨fun hsin ↦ by_contra fun hx0 ↦ ?_, fun hx0 ↦ ?_⟩,
      ⟨fun hsin ↦ by_contra fun hx0 ↦ ?_, fun hx0 ↦ Real.sin_pos_of_pos_of_lt_pi hx0 hx.2⟩⟩
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi (not_lt.1 hx0) hx.2.le]
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hx0) (by linarith [hx.1])
      rw [Real.sin_neg] at hpos; linarith
    · have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 (not_lt.1 hx0))
        (by linarith [hx.1])
      rw [Real.sin_neg] at hpos; linarith

/-- Explicit piecewise formula for `baseballP` on $[-\pi, \pi]$. -/
theorem baseballP_eq_explicit :
    ∀ x ∈ Icc (-Real.pi) Real.pi,
      baseballP x = -x / Real.pi + if x ≤ 0 then Real.cos x else 1 := by
  intro x hx
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hint_neg (y : ℝ) (hy : y ∈ Icc (-Real.pi) 0) : baseballP y = -y / Real.pi + Real.cos y := by
    rw [baseballP_apply]
    have hcongr : ∫ t in (-Real.pi)..y, baseballTheta t =
        ∫ t in (-Real.pi)..y, (-Real.sin t - 1 / Real.pi) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hy.1] at ht
        have hpos := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 (ht.2.trans hy.2))
          (by linarith [hy.1, ht.1])
        rw [Real.sin_neg] at hpos
        simp [baseballTheta_apply, min0_apply, min_eq_left (by linarith : Real.sin t ≤ 0)]
    have hc_sin : Continuous fun t ↦ -Real.sin t := continuous_neg.comp Real.continuous_sin
    rw [hcongr, intervalIntegral.integral_sub (hc_sin.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_neg, integral_sin,
      intervalIntegral.integral_const, smul_eq_mul, Real.cos_neg, Real.cos_pi]
    field_simp [hpi]; ring
  by_cases hx0 : x ≤ 0
  · simp only [hx0, ↓reduceIte]; exact hint_neg x ⟨hx.1, hx0⟩
  · have hx_pos : 0 < x := not_le.1 hx0
    simp only [hx0, ↓reduceIte]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (continuous_baseballTheta.intervalIntegrable (μ := volume) (-Real.pi) 0)
      (continuous_baseballTheta.intervalIntegrable (μ := volume) 0 x)
    have h0 : baseballP 0 = 1 := by simpa using hint_neg 0 ⟨neg_nonpos.2 Real.pi_pos.le, le_rfl⟩
    have hr : ∫ t in (0 : ℝ)..x, baseballTheta t = -x / Real.pi := by
      have hcongr : ∫ t in (0 : ℝ)..x, baseballTheta t =
          ∫ _t in (0 : ℝ)..x, (-(1 / Real.pi) : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le hx_pos.le] at ht
          simp [baseballTheta_apply, min0_apply,
            min_eq_right (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hx.2))]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    rw [baseballP_apply, ← hsplit, ← baseballP_apply, h0, hr]; ring

/-- `baseballP` is $2\pi$-periodic. -/
theorem baseballP_periodic : Function.Periodic baseballP (2 * Real.pi) := by
  refine periodic_integral_of_integral_eq_zero continuous_baseballTheta baseballTheta_periodic ?_
  have hpi_eq := baseballP_eq_explicit Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [baseballP_apply, ite_eq_right_iff.2 (fun h ↦ absurd h (not_le.2 Real.pi_pos)),
    neg_div, div_self Real.pi_pos.ne'] at hpi_eq
  linarith

/-- `baseballP` is continuously differentiable ($C^1$) on $\mathbb{R}$. -/
theorem contDiff_baseballP : ContDiff ℝ 1 baseballP :=
  contDiff_one_integral continuous_baseballTheta (-Real.pi)

/-- Pointwise derivative of `baseballP` equals `baseballTheta` everywhere. -/
theorem hasDerivAt_baseballP (x : ℝ) : HasDerivAt baseballP (baseballTheta x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_baseballTheta.intervalIntegrable (-Real.pi) x)
    (continuous_baseballTheta.stronglyMeasurableAtFilter volume (𝓝 x))
    continuous_baseballTheta.continuousAt

/-- `baseballTheta` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_baseballTheta : LipschitzWith 1 baseballTheta := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, show baseballTheta x - baseballTheta y =
      -(min0 (Real.sin x) - min0 (Real.sin y)) by simp [baseballTheta_apply]; ring, abs_neg]
  have h1 := lipschitzWith_min0.dist_le_mul (Real.sin x) (Real.sin y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
  exact h1.trans (Real.abs_sin_sub_sin_le x y)

/-- `baseballTheta` fails to be differentiable at $0$. -/
theorem not_differentiableAt_baseballTheta : ¬ DifferentiableAt ℝ baseballTheta 0 := by
  obtain ⟨_, _, _, _, _, _, _, hnd, _⟩ :=
    cor_sharp_reg Real.sin sin_satisfies_cor_sharp_reg.1 sin_satisfies_cor_sharp_reg.2.1
      sin_satisfies_cor_sharp_reg.2.2.1 sin_satisfies_cor_sharp_reg.2.2.2
  have hc : (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (Real.sin x) = -(1 / Real.pi) := by
    rw [integral_min0_sin]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
  have heq : (fun x : ℝ ↦ ((2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi, min0 (Real.sin y)) -
      min0 (Real.sin x)) = baseballTheta := funext fun x ↦ by
    rw [hc, baseballTheta_apply]; ring
  exact fun h ↦ hnd (heq ▸ h)

/-- Lifted data $M = \sin(x_3) - 1/\pi$ on $L^2(\mathbb{T}^3)$ in the "baseball cap" example. -/
def baseballMTorus : L2Torus :=
  lift1DToL2 baseballM contDiff_baseballM.continuous baseballM_periodic

/-- Lifted zero-mean solution `baseballP` in $\mathring{H}^1(\mathbb{T}^3)$. -/
def baseballPTorus : ZeroMeanH1Dot :=
  lift1DToZeroMean contDiff_baseballP.continuous baseballP_periodic
    continuous_baseballTheta baseballTheta_periodic hasDerivAt_baseballP

/-- "Baseball cap" example (`example:sharp_reg`, `JMFM_resubmission.tex:1259–1290`). -/
theorem example_sharp_reg :
    (∀ x ∈ Icc (-Real.pi) Real.pi,
      baseballP x = -x / Real.pi + if x ≤ 0 then Real.cos x else 1) ∧
    Function.Periodic baseballP (2 * Real.pi) ∧ ContDiff ℝ 1 baseballP ∧
    (∀ x : ℝ, HasDerivAt baseballP (baseballTheta x) x) ∧
    (∀ x : ℝ,
      deriv baseballP x + (1 / 2 : ℝ) * min0 (baseballM x - deriv baseballP x) =
        -(1 / Real.pi)) ∧
    weakSolution baseballMTorus 0 baseballPTorus ∧
    LipschitzWith 1 (deriv baseballP) ∧ ¬ DifferentiableAt ℝ (deriv baseballP) 0 := by
  have hderiv_eq : deriv baseballP = baseballTheta := funext fun x ↦ (hasDerivAt_baseballP x).deriv
  refine ⟨baseballP_eq_explicit, baseballP_periodic, contDiff_baseballP, hasDerivAt_baseballP,
    fun x ↦ ?_, ?_, hderiv_eq ▸ lipschitzWith_baseballTheta,
    hderiv_eq ▸ not_differentiableAt_baseballTheta⟩
  · rw [hderiv_eq, baseballM_apply, baseballTheta_apply, min0_apply, min0_apply]
    rcases le_or_gt (Real.sin x) 0 with hs | hs
    · rw [min_eq_left hs, min_eq_left (by linarith : Real.sin x - 1 / Real.pi -
        (-Real.sin x - 1 / Real.pi) ≤ 0)]; ring
    · rw [min_eq_right hs.le, min_eq_right (by linarith : 0 ≤ Real.sin x - 1 / Real.pi -
        (-0 - 1 / Real.pi))]; ring
  · obtain ⟨_, _, _, _, _, _, _, _, hΘ_cont, hΘ_per, hp_cont, hp_per, hweak⟩ :=
      cor_sharp_reg Real.sin sin_satisfies_cor_sharp_reg.1 sin_satisfies_cor_sharp_reg.2.1
        sin_satisfies_cor_sharp_reg.2.2.1 sin_satisfies_cor_sharp_reg.2.2.2
    have hc : (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (Real.sin x) =
        -(1 / Real.pi) := by
      rw [integral_min0_sin]; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
    have hp_eq (t : ℝ) : baseballP t = ∫ s in (-Real.pi)..t,
        (((2 * Real.pi)⁻¹ * ∫ y in (-Real.pi)..Real.pi, min0 (Real.sin y)) -
          min0 (Real.sin s)) := by
      rw [baseballP_apply]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hc, baseballTheta_apply]; ring
    rwa [lift1DToL2_congr _ _ contDiff_baseballM.continuous baseballM_periodic
        (fun x ↦ by rw [hc, baseballM_apply]; ring),
      lift1DToZeroMean_congr hp_cont hp_per hΘ_cont hΘ_per _
        contDiff_baseballP.continuous baseballP_periodic continuous_baseballTheta
        baseballTheta_periodic _ (fun t ↦ (hp_eq t).symm)] at hweak

/-- Sharpness witness for `thm:wp` (`JMFM_resubmission.tex:314–316`). -/
theorem exists_smooth_data_solution_C11_not_C2 :
    ∃ (M_fun PV_fun : ℝ → ℝ)
      (hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M_fun) (hM_per : Function.Periodic M_fun (2 * Real.pi))
      (hPV_smooth : ContDiff ℝ (⊤ : ℕ∞) PV_fun) (hPV_per : Function.Periodic PV_fun (2 * Real.pi))
      (pTorus : ZeroMeanH1Dot) (pLift : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ M_fun (x 2)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦ PV_fun (x 2)) ∧
      weakSolution
        (lift1DToL2 M_fun hM_smooth.continuous hM_per)
        (l2ToHMinus1 (lift1DToL2 PV_fun hPV_smooth.continuous hPV_per))
        pTorus ∧
      ContDiff ℝ 1 pLift ∧
      liftTorus (PeriodicSobolev.toL2 pTorus.toH1) =ᵐ[volume] pLift ∧
      liftTorusVec (gradH1 pTorus.toH1) =ᵐ[volume] gradient pLift ∧
      (∃ K : ℝ≥0, LipschitzWith K (gradient pLift)) ∧
      ¬ DifferentiableAt ℝ (gradient pLift) 0 := by
  obtain ⟨_, _, _, _, hweak, hpLift_cd, hval_ae, hgrad_ae, hlip, hndiff⟩ :=
    cor_sharp_reg_torus_grad Real.sin sin_satisfies_cor_sharp_reg.1
      sin_satisfies_cor_sharp_reg.2.1 sin_satisfies_cor_sharp_reg.2.2.1
      sin_satisfies_cor_sharp_reg.2.2.2
  let c : ℝ := (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, min0 (Real.sin x)
  let M_fun : ℝ → ℝ := fun x ↦ Real.sin x + c
  have hM_smooth : ContDiff ℝ (⊤ : ℕ∞) M_fun := sin_satisfies_cor_sharp_reg.1.add contDiff_const
  have hM_per : Function.Periodic M_fun (2 * Real.pi) :=
    sin_satisfies_cor_sharp_reg.2.1.add (fun _ ↦ rfl)
  refine ⟨M_fun, (fun _ ↦ 0), hM_smooth, hM_per, contDiff_const, (fun _ ↦ rfl),
    _, _, hM_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff,
    contDiff_const, ?_, hpLift_cd, hval_ae, hgrad_ae, hlip, hndiff⟩
  rwa [lift1DToL2_zero, map_zero]

end Papers.arxiv_2301_07611
