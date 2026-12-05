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

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.PeriodicLift

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Representation
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Finite Differences, Sobolev Difference Quotients, and Mollification of Lipschitz Functions

This module formalizes the finite-difference calculus and mollification convergence results from
Appendix B (`sec:tools_reg_th`, lines 1745–1798, 2110–2130) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`), under standard Lean
axioms:

1. **Torus translations and finite differences (`def:fin_diff`)**: `shiftVecTorus`,
   `translateTorusL2`, `translateTorusHm`, `translateTorusH1`, `translateTorusZeroMean`,
   `finDiffFun`, `finDiffL2`, `finDiffHm`, `finDiffH1`, and `finDiffZeroMean`.
2. **Properties of finite differences (`lemma:fin_diff`, items 1–6)**:
   * Adjoint identity (`inner_finDiffL2_left`, `integral_finDiffFun_mul`).
   * Commutation with spectral partial derivatives (`partialDeriv_finDiffHm`,
     `partialDeriv_finDiffH1`).
   * Chain rule for absolutely continuous / Lipschitz functions (`finDiff_chain_rule`,
     `finDiff_chain_rule_lipschitz`) and specialization to `min0` (`min0_sub_eq_integral`,
     `finDiff_min0_eq`).
   * Necessity in $H^1(\mathbb{T}^3)$ (`norm_finDiffL2_le_of_H1`) and $W^{1,p}(\Omega)$ for
     $1 \le p < \infty$ (`w1p_eLpNorm_finDiff_le`).
   * Sufficiency in $H^1(\mathbb{T}^3)$ (`memH1_of_forall_norm_finDiffL2_le`) and
     $W^{1,p}(\Omega)$ for $1 < p < \infty$ (`w1p_of_frequently_eLpNorm_finDiff_le`,
     `w1p_two_of_frequently_eLpNorm_finDiff_le`), together with both counterexamples recording
     Formalization Note #2 (`errata_finDiff_single_direction_counterexample`,
     `errata_finDiff_gradient_bound_counterexample`).
   * $H^{-1}$ bound (`norm_finDiffHMinus1_le`).
3. **Uniform convergence of mollified Lipschitz functions (`lemma:unif_conv_moll_Lip_func`)**:
   `integrable_abs_mul_mollifier` and `abs_sub_mollify_le`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Torus Translations and Finite-Difference Operators -/

/-- Coordinate shift vector $h e_i \pmod{2\pi\mathbb{Z}^3}$ on $\mathbb{T}^3$. -/
def shiftVecTorus (i : Fin 3) (h : ℝ) : T3 :=
  fun j ↦ if j = i then ((h / (2 * Real.pi) : ℝ) : UnitAddCircle) else 0
/-- Definitional unfolding of `shiftVecTorus`. -/
theorem shiftVecTorus_def (i : Fin 3) (h : ℝ) :
    shiftVecTorus i h = fun j ↦
      if j = i then ((h / (2 * Real.pi) : ℝ) : UnitAddCircle) else 0 := by rfl
/-- Coordinate evaluation of `shiftVecTorus`. -/
@[simp] theorem shiftVecTorus_apply (i : Fin 3) (h : ℝ) (j : Fin 3) :
    shiftVecTorus i h j =
      if j = i then ((h / (2 * Real.pi) : ℝ) : UnitAddCircle) else 0 := by rfl
/-- `shiftVecTorus i h` is the image of `h • e_i` under `toTorus`. -/
theorem shiftVecTorus_eq_toTorus (i : Fin 3) (h : ℝ) :
    shiftVecTorus i h = toTorus (h • EuclideanSpace.single i (1 : ℝ)) :=
  (toTorus_smul_single i h).symm
/-- `shiftVecTorus i 0 = 0`. -/
@[simp] theorem shiftVecTorus_zero (i : Fin 3) : shiftVecTorus i 0 = 0 := by
  ext j; simp [shiftVecTorus_apply]
/-- `shiftVecTorus i (-h) = -shiftVecTorus i h`. -/
@[simp] theorem shiftVecTorus_neg (i : Fin 3) (h : ℝ) :
    shiftVecTorus i (-h) = -shiftVecTorus i h := by
  ext j; by_cases hj : j = i <;> simp [hj, neg_div, QuotientAddGroup.mk_neg]
/-- `shiftVecTorus i (h₁ + h₂) = shiftVecTorus i h₁ + shiftVecTorus i h₂`. -/
theorem shiftVecTorus_add (i : Fin 3) (h₁ h₂ : ℝ) :
    shiftVecTorus i (h₁ + h₂) = shiftVecTorus i h₁ + shiftVecTorus i h₂ := by
  ext j; by_cases hj : j = i <;> simp [hj, add_div, QuotientAddGroup.mk_add]
/-- Fourier character evaluation at `shiftVecTorus i h`:
$\chi_k(h e_i) = \exp(\mathrm{i} k_i h)$. -/
theorem mFourier_shiftVecTorus (k : Fin 3 → ℤ) (i : Fin 3) (h : ℝ) :
    mFourier k (shiftVecTorus i h) = Complex.exp (((k i : ℝ) * h : ℝ) * I) := by
  let x : Fin 3 → ℝ := fun j ↦ if j = i then h / (2 * Real.pi) else 0
  have hcoe : shiftVecTorus i h = fun j ↦ (x j : UnitAddCircle) := funext fun j ↦ by
    by_cases hj : j = i <;> simp [x, hj]
  rw [hcoe, TauCeti.UnitAddTorus.mFourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hsum : (∑ j : Fin 3, (k j : ℂ) * (x j : ℂ)) = (k i : ℂ) * (h / (2 * Real.pi) : ℂ) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [x, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [x]
  rw [hsum]; congr 1; push_cast; field_simp [hpi]

/-- Right translation by any `v : T3` preserves `torusMeasure`. -/
theorem measurePreserving_add_right_torusMeasure (v : T3) :
    MeasurePreserving (· + v) torusMeasure torusMeasure := by
  change MeasurePreserving (· + v) (periodicBoxMeasure 3 (2 * Real.pi))
    (periodicBoxMeasure 3 (2 * Real.pi))
  rw [periodicBoxMeasure_def]
  exact (measurePreserving_add_right (volume : Measure T3) v).smul_measure _

/-- Right translation on $L^2(\mathbb{T}^3)$ by an arbitrary shift `v : T3`. -/
def translateTorusVecL2 (v : T3) : L2Torus ≃ₗᵢ[ℝ] L2Torus :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_add_right_torusMeasure v)
    (measurePreserving_add_right_torusMeasure (-v))
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))
/-- Almost everywhere evaluation of `translateTorusVecL2`. -/
theorem translateTorusVecL2_apply_ae (v : T3) (f : L2Torus) :
    (translateTorusVecL2 v f : T3 → ℝ) =ᵐ[torusMeasure] fun x ↦ f (x + v) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f
/-- Inverse of `translateTorusVecL2 v` is `translateTorusVecL2 (-v)`. -/
@[simp] theorem translateTorusVecL2_symm (v : T3) :
    (translateTorusVecL2 v).symm = translateTorusVecL2 (-v) := by
  refine LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2 (Lp.ext ?_)
  filter_upwards [translateTorusVecL2_apply_ae v (translateTorusVecL2 (-v) f),
    (measurePreserving_add_right_torusMeasure v).quasiMeasurePreserving.ae_eq_comp
      (translateTorusVecL2_apply_ae (-v) f)] with x h1 h2
  simp only [Function.comp_apply] at h2; rw [h1, h2, add_neg_cancel_right]

/-- Translation operator $u \mapsto u(\cdot + h e_i)$ on $L^2(\mathbb{T}^3)$. -/
def translateTorusL2 (i : Fin 3) (h : ℝ) : L2Torus →ₗᵢ[ℝ] L2Torus :=
  (translateTorusVecL2 (shiftVecTorus i h)).toLinearIsometry
/-- Definitional unfolding of `translateTorusL2`. -/
theorem translateTorusL2_def (i : Fin 3) (h : ℝ) :
    translateTorusL2 i h = (translateTorusVecL2 (shiftVecTorus i h)).toLinearIsometry := by rfl
/-- Almost everywhere evaluation of `translateTorusL2`. -/
theorem translateTorusL2_apply_ae (i : Fin 3) (h : ℝ) (f : L2Torus) :
    (translateTorusL2 i h f : T3 → ℝ) =ᵐ[torusMeasure] fun x ↦ f (x + shiftVecTorus i h) :=
  translateTorusVecL2_apply_ae (shiftVecTorus i h) f
/-- Translation norm preservation on $L^2(\mathbb{T}^3)$. -/
theorem norm_translateTorusL2 (i : Fin 3) (h : ℝ) (f : L2Torus) :
    ‖translateTorusL2 i h f‖ = ‖f‖ := (translateTorusL2 i h).norm_map f
/-- Translation composition law on $L^2(\mathbb{T}^3)$. -/
theorem translateTorusL2_add (i : Fin 3) (h₁ h₂ : ℝ) (f : L2Torus) :
    translateTorusL2 i (h₁ + h₂) f = translateTorusL2 i h₁ (translateTorusL2 i h₂ f) := by
  apply Lp.ext
  filter_upwards [translateTorusL2_apply_ae i (h₁ + h₂) f,
    translateTorusL2_apply_ae i h₁ (translateTorusL2 i h₂ f),
    (measurePreserving_add_right_torusMeasure
      (shiftVecTorus i h₁)).quasiMeasurePreserving.ae_eq_comp
      (translateTorusL2_apply_ae i h₂ f)] with x hx hy hz
  simp only [Function.comp_apply] at hz; rw [hx, hy, hz, shiftVecTorus_add, add_assoc]

private lemma integrable_L2Torus_vol (f : L2Torus) :
    Integrable (f : T3 → ℝ) (volume : Measure T3) :=
  ((Lp.memLp (periodicL2ToVolCLE 3 Real.two_pi_pos f)).integrable one_le_two).congr
    (coeFn_periodicL2ToVolCLE Real.two_pi_pos f)

private lemma complex_mFourierCoeff_ofReal_fd (f : T3 → ℝ) (hf : Integrable f) (n : Fin 3 → ℤ) :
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

private lemma complex_mFourierCoeff_translateTorusL2 (i : Fin 3) (h : ℝ) (f : L2Torus)
    (k : Fin 3 → ℤ) :
    ((torusCosCoeff (translateTorusL2 i h f) k : ℝ) : ℂ) +
        ((torusSinCoeff (translateTorusL2 i h f) k : ℝ) : ℂ) * I =
      ((Real.cos ((k i : ℝ) * h) : ℂ) + (Real.sin ((k i : ℝ) * h) : ℂ) * I) *
        (((torusCosCoeff f k : ℝ) : ℂ) + ((torusSinCoeff f k : ℝ) : ℂ) * I) := by
  let v := shiftVecTorus i h
  have hae : (translateTorusL2 i h f : T3 → ℝ) =ᵐ[volume] fun x ↦ f (x + v) :=
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 (translateTorusL2_apply_ae i h f)
  have htr_vol : Integrable (fun x : T3 ↦ f (x + v)) volume :=
    ((measurePreserving_add_right (volume : Measure T3) v).integrable_comp_emb
      (measurableEmbedding_addRight v)).2 (integrable_L2Torus_vol f)
  rw [torusCosCoeff_congr_ae hae, torusSinCoeff_congr_ae hae,
    ← complex_mFourierCoeff_ofReal_fd (fun x : T3 ↦ f (x + v)) htr_vol k,
    ← complex_mFourierCoeff_ofReal_fd (f : T3 → ℝ) (integrable_L2Torus_vol f) k]
  rw [UnitAddTorus.mFourierCoeff_comp_add (fun z : T3 ↦ (f z : ℂ)) v k, smul_eq_mul,
    mFourier_shiftVecTorus, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Cosine Fourier coefficient of `translateTorusL2 i h f`. -/
theorem torusCosCoeff_translateTorusL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusCosCoeff (translateTorusL2 i h f) k =
      Real.cos ((k i : ℝ) * h) * torusCosCoeff f k -
        Real.sin ((k i : ℝ) * h) * torusSinCoeff f k := by
  have hc := congrArg Complex.re (complex_mFourierCoeff_translateTorusL2 i h f k)
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hc
  ring_nf at hc ⊢; linarith

/-- Sine Fourier coefficient of `translateTorusL2 i h f`. -/
theorem torusSinCoeff_translateTorusL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusSinCoeff (translateTorusL2 i h f) k =
      Real.sin ((k i : ℝ) * h) * torusCosCoeff f k +
        Real.cos ((k i : ℝ) * h) * torusSinCoeff f k := by
  have hc := congrArg Complex.im (complex_mFourierCoeff_translateTorusL2 i h f k)
  simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at hc
  ring_nf at hc ⊢; linarith

/-- Translation leaves the squared Fourier amplitude `cos_k² + sin_k²` invariant. -/
theorem torusCoeff_sq_translateTorusL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusCosCoeff (translateTorusL2 i h f) k ^ 2 + torusSinCoeff (translateTorusL2 i h f) k ^ 2 =
      torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2 := by
  rw [torusCosCoeff_translateTorusL2, torusSinCoeff_translateTorusL2]
  calc _ = (Real.cos ((k i : ℝ) * h) ^ 2 + Real.sin ((k i : ℝ) * h) ^ 2) *
        (torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, one_mul]

private lemma memPeriodicSobolev_translateTorusL2 {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus m) :
    MemPeriodicSobolev (2 * Real.pi) m (translateTorusL2 i h u.val) := by
  rw [memPeriodicSobolev_iff]
  exact ((memPeriodicSobolev_iff _ _ _).1 u.mem).congr fun k ↦ by
    rw [torusCoeff_sq_translateTorusL2]

/-- Translation operator on $H^m(\mathbb{T}^3)$ as a linear isometry. -/
def translateTorusHm {m : ℕ} (i : Fin 3) (h : ℝ) : HmTorus m →ₗᵢ[ℝ] HmTorus m where
  toFun u := ⟨translateTorusL2 i h u.val, memPeriodicSobolev_translateTorusL2 i h u⟩
  map_add' _ _ := PeriodicSobolev.ext (by simp)
  map_smul' _ _ := PeriodicSobolev.ext (by simp)
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PeriodicSobolev.norm_sq_eq_tsum,
      PeriodicSobolev.norm_sq_eq_tsum]
    exact congrArg ((2 * Real.pi) ^ 3 * ·)
      (tsum_congr fun k ↦ congrArg _ (torusCoeff_sq_translateTorusL2 i h u.val k))
/-- Underlying $L^2$ value of `translateTorusHm`. -/
@[simp] theorem translateTorusHm_val {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus m) :
    (translateTorusHm i h u).val = translateTorusL2 i h u.val := by rfl
/-- `translateTorusHm` commutes with `PeriodicSobolev.toL2`. -/
theorem toL2_translateTorusHm {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus m) :
    PeriodicSobolev.toL2 (translateTorusHm i h u) =
      translateTorusL2 i h (PeriodicSobolev.toL2 u) := by
  simp only [PeriodicSobolev.toL2_apply, translateTorusHm_val]

/-- Translation operator on $H^1(\mathbb{T}^3)$ as a continuous linear map. -/
def translateTorusH1 (i : Fin 3) (h : ℝ) : H1Torus →L[ℝ] H1Torus :=
  (translateTorusHm (m := 1) i h).toContinuousLinearMap
/-- Definitional unfolding of `translateTorusH1`. -/
theorem translateTorusH1_def (i : Fin 3) (h : ℝ) :
    translateTorusH1 i h = (translateTorusHm (m := 1) i h).toContinuousLinearMap := by rfl
/-- Evaluation of `translateTorusH1`. -/
@[simp] theorem translateTorusH1_apply (i : Fin 3) (h : ℝ) (u : H1Torus) :
    translateTorusH1 i h u = translateTorusHm i h u := by rfl
/-- Translation commutes with `PeriodicSobolev.toL2` on $H^1(\mathbb{T}^3)$. -/
theorem toL2_translateTorusH1 (i : Fin 3) (h : ℝ) (u : H1Torus) :
    PeriodicSobolev.toL2 (translateTorusH1 i h u) =
      translateTorusL2 i h (PeriodicSobolev.toL2 u) := by
  rw [translateTorusH1_apply, toL2_translateTorusHm]

/-- Translation preserves zero mean on $L^2(\mathbb{T}^3)$. -/
theorem isPeriodicZeroMean_translateTorusL2 {f : L2Torus} (hf : IsPeriodicZeroMean f)
    (i : Fin 3) (h : ℝ) : IsPeriodicZeroMean (translateTorusL2 i h f) := by
  rw [isPeriodicZeroMean_iff] at hf ⊢; rw [torusCosCoeff_translateTorusL2, hf]; simp

/-- Translation operator on $\mathring{H}^1(\mathbb{T}^3)$ as a continuous linear map. -/
def translateTorusZeroMean (i : Fin 3) (h : ℝ) : ZeroMeanH1Dot →L[ℝ] ZeroMeanH1Dot :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨translateTorusH1 i h u.toH1, by
        rw [toL2_translateTorusH1]; exact isPeriodicZeroMean_translateTorusL2 u.zeroMean i h⟩
      map_add' := fun _ _ ↦ ZeroMeanH1Dot.ext (by simp)
      map_smul' := fun _ _ ↦ ZeroMeanH1Dot.ext (by simp) }
    1 (fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy, ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
        periodicGradEnergy_def, periodicGradEnergy_def]
      exact le_of_eq (tsum_congr fun k ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [translateTorusH1_apply, translateTorusHm_val, torusCoeff_sq_translateTorusL2]))
/-- Underlying $H^1$ element of `translateTorusZeroMean i h u`. -/
@[simp] theorem translateTorusZeroMean_toH1 (i : Fin 3) (h : ℝ) (u : ZeroMeanH1Dot) :
    (translateTorusZeroMean i h u).toH1 = translateTorusH1 i h u.toH1 := by rfl

/-- Pointwise finite difference $\Delta_h^i f(x) = f(x + h e_i) - f(x)$ on $\mathbb{T}^3$. -/
def finDiffFun (i : Fin 3) (h : ℝ) (f : T3 → ℝ) (x : T3) : ℝ := f (x + shiftVecTorus i h) - f x
/-- Definitional unfolding of `finDiffFun`. -/
theorem finDiffFun_def (i : Fin 3) (h : ℝ) (f : T3 → ℝ) :
    finDiffFun i h f = fun x ↦ f (x + shiftVecTorus i h) - f x := by rfl
/-- Pointwise evaluation of `finDiffFun`. -/
@[simp] theorem finDiffFun_apply (i : Fin 3) (h : ℝ) (f : T3 → ℝ) (x : T3) :
    finDiffFun i h f x = f (x + shiftVecTorus i h) - f x := by rfl
/-- Lifting `finDiffFun i h f` to $\mathbb{R}^3$ gives the Euclidean coordinate difference. -/
theorem liftTorus_finDiffFun (i : Fin 3) (h : ℝ) (f : T3 → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    liftTorus (finDiffFun i h f) x =
      liftTorus f (x + h • EuclideanSpace.single i (1 : ℝ)) - liftTorus f x := by
  simp [finDiffFun_apply, liftTorus_apply, toTorus_add, shiftVecTorus_eq_toTorus]

/-- Finite difference operator $\Delta_h^i$ on $L^2(\mathbb{T}^3)$. -/
def finDiffL2 (i : Fin 3) (h : ℝ) : L2Torus →L[ℝ] L2Torus :=
  (translateTorusL2 i h).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Torus
/-- Definitional unfolding of `finDiffL2`. -/
theorem finDiffL2_def (i : Fin 3) (h : ℝ) : finDiffL2 i h =
    (translateTorusL2 i h).toContinuousLinearMap - ContinuousLinearMap.id ℝ L2Torus := by rfl
/-- Evaluation of `finDiffL2`. -/
@[simp] theorem finDiffL2_apply (i : Fin 3) (h : ℝ) (f : L2Torus) :
    finDiffL2 i h f = translateTorusL2 i h f - f := by rfl
/-- Almost everywhere evaluation of `finDiffL2`. -/
theorem finDiffL2_apply_ae (i : Fin 3) (h : ℝ) (f : L2Torus) :
    (finDiffL2 i h f : T3 → ℝ) =ᵐ[torusMeasure] finDiffFun i h f := by
  filter_upwards [Lp.coeFn_sub (translateTorusL2 i h f) f,
    translateTorusL2_apply_ae i h f] with x h1 h2
  rw [finDiffL2_apply, h1, Pi.sub_apply, h2, finDiffFun_apply]
/-- Cosine Fourier coefficient of `finDiffL2 i h f`. -/
theorem torusCosCoeff_finDiffL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusCosCoeff (finDiffL2 i h f) k =
      (Real.cos ((k i : ℝ) * h) - 1) * torusCosCoeff f k -
        Real.sin ((k i : ℝ) * h) * torusSinCoeff f k := by
  rw [finDiffL2_apply, torusCosCoeff_sub_periodic Real.two_pi_pos, torusCosCoeff_translateTorusL2]
  ring
/-- Sine Fourier coefficient of `finDiffL2 i h f`. -/
theorem torusSinCoeff_finDiffL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusSinCoeff (finDiffL2 i h f) k =
      Real.sin ((k i : ℝ) * h) * torusCosCoeff f k +
        (Real.cos ((k i : ℝ) * h) - 1) * torusSinCoeff f k := by
  rw [finDiffL2_apply, torusSinCoeff_sub_periodic Real.two_pi_pos, torusSinCoeff_translateTorusL2]
  ring

private lemma cos_sub_one_sq_add_sin_sq (θ : ℝ) :
    (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  have hc := Real.cos_two_mul (θ / 2); have hs := Real.sin_two_mul (θ / 2)
  have hcs := Real.cos_sq_add_sin_sq (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hc hs
  have hs2 : Real.cos θ - 1 = -2 * Real.sin (θ / 2) ^ 2 := by linarith
  rw [hs2, hs]
  calc _ = 4 * Real.sin (θ / 2) ^ 2 * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by ring
    _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcs, mul_one]

/-- Squared Fourier amplitude of `finDiffL2 i h f`:
`4 * sin²(k_i h / 2) * (cos_k² + sin_k²)`. -/
theorem torusCoeff_sq_finDiffL2 (i : Fin 3) (h : ℝ) (f : L2Torus) (k : Fin 3 → ℤ) :
    torusCosCoeff (finDiffL2 i h f) k ^ 2 + torusSinCoeff (finDiffL2 i h f) k ^ 2 =
      4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 *
        (torusCosCoeff f k ^ 2 + torusSinCoeff f k ^ 2) := by
  rw [torusCosCoeff_finDiffL2, torusSinCoeff_finDiffL2, ← cos_sub_one_sq_add_sin_sq]; ring
/-- Every finite difference on $L^2(\mathbb{T}^3)$ has zero spatial mean. -/
theorem isPeriodicZeroMean_finDiffL2 (i : Fin 3) (h : ℝ) (f : L2Torus) :
    IsPeriodicZeroMean (finDiffL2 i h f) := by
  rw [isPeriodicZeroMean_iff, torusCosCoeff_finDiffL2]; simp
/-- Crude $L^2$ operator bound `‖finDiffL2 i h f‖ ≤ 2 * ‖f‖`. -/
theorem norm_finDiffL2_le (i : Fin 3) (h : ℝ) (f : L2Torus) : ‖finDiffL2 i h f‖ ≤ 2 * ‖f‖ := by
  rw [finDiffL2_apply]; exact (norm_sub_le _ _).trans (by rw [norm_translateTorusL2, two_mul])

/-- Finite difference operator $\Delta_h^i$ on $H^m(\mathbb{T}^3)$. -/
def finDiffHm {m : ℕ} (i : Fin 3) (h : ℝ) : HmTorus m →L[ℝ] HmTorus m :=
  (translateTorusHm i h).toContinuousLinearMap - ContinuousLinearMap.id ℝ (HmTorus m)
/-- Definitional unfolding of `finDiffHm`. -/
theorem finDiffHm_def {m : ℕ} (i : Fin 3) (h : ℝ) : finDiffHm (m := m) i h =
    (translateTorusHm i h).toContinuousLinearMap - ContinuousLinearMap.id ℝ (HmTorus m) := by rfl
/-- Evaluation of `finDiffHm`. -/
@[simp] theorem finDiffHm_apply {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus m) :
    finDiffHm i h u = translateTorusHm i h u - u := by rfl
/-- `finDiffHm` commutes with `PeriodicSobolev.toL2`. -/
theorem toL2_finDiffHm {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus m) :
    PeriodicSobolev.toL2 (finDiffHm i h u) = finDiffL2 i h (PeriodicSobolev.toL2 u) := by
  simp only [PeriodicSobolev.toL2_apply, finDiffHm_apply, PeriodicSobolev.val_sub,
    translateTorusHm_val, finDiffL2_apply]

/-- Finite difference operator $\Delta_h^i$ on $H^1(\mathbb{T}^3)$. -/
def finDiffH1 (i : Fin 3) (h : ℝ) : H1Torus →L[ℝ] H1Torus := finDiffHm i h
/-- Definitional unfolding of `finDiffH1`. -/
theorem finDiffH1_def (i : Fin 3) (h : ℝ) : finDiffH1 i h = finDiffHm i h := by rfl
/-- Evaluation of `finDiffH1`. -/
@[simp] theorem finDiffH1_apply (i : Fin 3) (h : ℝ) (u : H1Torus) :
    finDiffH1 i h u = translateTorusH1 i h u - u := by rfl
/-- `finDiffH1` commutes with `PeriodicSobolev.toL2`. -/
theorem toL2_finDiffH1 (i : Fin 3) (h : ℝ) (u : H1Torus) :
    PeriodicSobolev.toL2 (finDiffH1 i h u) = finDiffL2 i h (PeriodicSobolev.toL2 u) := by
  rw [finDiffH1_def, toL2_finDiffHm]

/-- Finite difference operator $\Delta_h^i$ on $\mathring{H}^1(\mathbb{T}^3)$. -/
def finDiffZeroMean (i : Fin 3) (h : ℝ) : ZeroMeanH1Dot →L[ℝ] ZeroMeanH1Dot :=
  translateTorusZeroMean i h - ContinuousLinearMap.id ℝ ZeroMeanH1Dot
/-- Definitional unfolding of `finDiffZeroMean`. -/
theorem finDiffZeroMean_def (i : Fin 3) (h : ℝ) : finDiffZeroMean i h =
    translateTorusZeroMean i h - ContinuousLinearMap.id ℝ ZeroMeanH1Dot := by rfl
/-- Evaluation of `finDiffZeroMean`. -/
@[simp] theorem finDiffZeroMean_apply (i : Fin 3) (h : ℝ) (u : ZeroMeanH1Dot) :
    finDiffZeroMean i h u = translateTorusZeroMean i h u - u := by rfl
/-- Underlying $H^1$ element of `finDiffZeroMean i h u`. -/
theorem finDiffZeroMean_toH1 (i : Fin 3) (h : ℝ) (u : ZeroMeanH1Dot) :
    (finDiffZeroMean i h u).toH1 = finDiffH1 i h u.toH1 := by rfl
/-- `finDiffZeroMean i h (h1ToZeroMean u)` has underlying $H^1$ element `finDiffH1 i h u`. -/
theorem finDiffZeroMean_h1ToZeroMean_toH1 (i : Fin 3) (h : ℝ) (u : H1Torus) :
    (finDiffZeroMean i h (h1ToZeroMean u)).toH1 = finDiffH1 i h u := by
  apply PeriodicSobolev.ext
  rw [finDiffZeroMean_toH1, ← PeriodicSobolev.toL2_apply, toL2_finDiffH1,
    ← PeriodicSobolev.toL2_apply, toL2_finDiffH1]
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_finDiffL2, torusSinCoeff_finDiffL2, PeriodicSobolev.toL2_apply,
        h1ToZeroMean_toH1, torusCosCoeff_periodicFluctProj, torusSinCoeff_periodicFluctProj]
      by_cases hk : k = 0 <;> simp [hk]

/-! ### 2. Properties of Finite Differences -/

/-! #### Adjoint Identity -/

/-- Adjoint of torus translation on $L^2(\mathbb{T}^3)$:
$\langle u(\cdot + h e_i), v \rangle_{L^2} = \langle u, v(\cdot - h e_i) \rangle_{L^2}$. -/
theorem inner_translateTorusL2_left (i : Fin 3) (h : ℝ) (f g : L2Torus) :
    ⟪translateTorusL2 i h f, g⟫_ℝ = ⟪f, translateTorusL2 i (-h) g⟫_ℝ := by
  let e := translateTorusVecL2 (shiftVecTorus i h)
  have hs : e (translateTorusL2 i (-h) g) = g := by
    change e (translateTorusVecL2 (shiftVecTorus i (-h)) g) = g
    rw [shiftVecTorus_neg, ← translateTorusVecL2_symm]; exact e.apply_symm_apply g
  calc ⟪e f, g⟫_ℝ = ⟪e f, e (translateTorusL2 i (-h) g)⟫_ℝ := by rw [hs]
    _ = ⟪f, translateTorusL2 i (-h) g⟫_ℝ := e.inner_map_map _ _

/-- Adjoint identity for finite differences on $L^2(\mathbb{T}^3)$:
$\langle \Delta_h^i f, g \rangle_{L^2} = \langle f, \Delta_{-h}^i g \rangle_{L^2}$. -/
theorem inner_finDiffL2_left (i : Fin 3) (h : ℝ) (f g : L2Torus) :
    ⟪finDiffL2 i h f, g⟫_ℝ = ⟪f, finDiffL2 i (-h) g⟫_ℝ := by
  rw [finDiffL2_apply, finDiffL2_apply, inner_sub_left, inner_sub_right,
    inner_translateTorusL2_left]

/-- Integral form of `inner_finDiffL2_left` on $L^2(\mathbb{T}^3)$. -/
theorem integral_finDiffL2_mul (i : Fin 3) (h : ℝ) (f g : L2Torus) :
    ∫ x : T3, (finDiffL2 i h f) x * g x ∂torusMeasure =
      ∫ x : T3, f x * (finDiffL2 i (-h) g) x ∂torusMeasure := by
  have heq (a b : L2Torus) : ⟪a, b⟫_ℝ = ∫ x : T3, a x * b x ∂torusMeasure := by
    rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [← heq, ← heq, inner_finDiffL2_left]

/-- Pointwise integral adjoint identity for `finDiffFun`. -/
theorem integral_finDiffFun_mul (i : Fin 3) (h : ℝ) {f g : T3 → ℝ}
    (hf : Integrable (fun x ↦ f (x + shiftVecTorus i h) * g x) torusMeasure)
    (hfg : Integrable (fun x ↦ f x * g x) torusMeasure) :
    ∫ x : T3, finDiffFun i h f x * g x ∂torusMeasure =
      ∫ x : T3, f x * finDiffFun i (-h) g x ∂torusMeasure := by
  have hshift : ∫ x : T3, f (x + shiftVecTorus i h) * g x ∂torusMeasure =
      ∫ x : T3, f x * g (x + shiftVecTorus i (-h)) ∂torusMeasure := by
    rw [← (measurePreserving_add_right_torusMeasure (shiftVecTorus i h)).integral_comp
      (measurableEmbedding_addRight (shiftVecTorus i h))
      (fun y : T3 ↦ f y * g (y + shiftVecTorus i (-h)))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [show x + shiftVecTorus i h + shiftVecTorus i (-h) = x by
        rw [shiftVecTorus_neg]; abel])
  have hf_shift : Integrable (fun x : T3 ↦ f x * g (x + shiftVecTorus i (-h))) torusMeasure :=
    (((measurePreserving_add_right_torusMeasure
      (shiftVecTorus i (-h))).integrable_comp_emb
      (measurableEmbedding_addRight (shiftVecTorus i (-h)))
      (g := fun y : T3 ↦ f (y + shiftVecTorus i h) * g y)).2 hf).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_def]; rw [shiftVecTorus_neg, neg_add_cancel_right])
  simp_rw [finDiffFun_apply, sub_mul, mul_sub]
  rw [integral_sub hf hfg, integral_sub hf_shift hfg, hshift]

/-! #### Commutation -/

/-- Spectral partial derivatives commute with torus translation on $H^{m+1}(\mathbb{T}^3)$. -/
theorem partialDeriv_translateTorusHm (j i : Fin 3) (h : ℝ) {m : ℕ} (u : HmTorus (m + 1)) :
    partialDeriv j (translateTorusHm i h u) = translateTorusHm i h (partialDeriv j u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_partialDeriv, translateTorusHm_val, torusSinCoeff_translateTorusL2,
      translateTorusHm_val, torusCosCoeff_translateTorusL2, torusCosCoeff_partialDeriv,
      torusSinCoeff_partialDeriv]; ring
  · rw [torusSinCoeff_partialDeriv, translateTorusHm_val, torusCosCoeff_translateTorusL2,
      translateTorusHm_val, torusSinCoeff_translateTorusL2, torusCosCoeff_partialDeriv,
      torusSinCoeff_partialDeriv]; ring

/-- Commutation of partial derivatives and finite differences on $H^{m+1}(\mathbb{T}^3)$. -/
theorem partialDeriv_finDiffHm (j i : Fin 3) (h : ℝ) {m : ℕ} (u : HmTorus (m + 1)) :
    partialDeriv j (finDiffHm i h u) = finDiffHm i h (partialDeriv j u) := by
  rw [finDiffHm_apply, finDiffHm_apply, map_sub, partialDeriv_translateTorusHm]

/-- Commutation of $\partial_j$ and $\Delta_h^i$ on $H^1(\mathbb{T}^3)$ in $L^2(\mathbb{T}^3)$. -/
theorem partialDeriv_finDiffH1 (j i : Fin 3) (h : ℝ) (u : H1Torus) :
    PeriodicSobolev.toL2 (partialDeriv j (finDiffH1 i h u)) =
      finDiffL2 i h (PeriodicSobolev.toL2 (partialDeriv j u)) := by
  rw [finDiffH1_def, partialDeriv_finDiffHm, toL2_finDiffHm]

/-- Commutation of finite differences in arbitrary directions on $L^2(\mathbb{T}^3)$. -/
theorem finDiffL2_comm (i₁ i₂ : Fin 3) (h₁ h₂ : ℝ) (f : L2Torus) :
    finDiffL2 i₁ h₁ (finDiffL2 i₂ h₂ f) = finDiffL2 i₂ h₂ (finDiffL2 i₁ h₁ f) := by
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    · simp only [torusCosCoeff_finDiffL2, torusSinCoeff_finDiffL2]; ring

/-- Adjoint identity for finite differences on $\mathring{H}^1(\mathbb{T}^3)$. -/
theorem inner_finDiffZeroMean_left (i : Fin 3) (h : ℝ) (u v : ZeroMeanH1Dot) :
    ⟪finDiffZeroMean i h u, v⟫_ℝ = ⟪u, finDiffZeroMean i (-h) v⟫_ℝ := by
  rw [ZeroMeanH1Dot.inner_eq_periodicGradInner, ZeroMeanH1Dot.inner_eq_periodicGradInner,
    ← sum_inner_partialDeriv_eq_periodicGradInner, ← sum_inner_partialDeriv_eq_periodicGradInner]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [finDiffZeroMean_toH1, partialDeriv_finDiffH1, inner_finDiffL2_left]

/-! #### Chain Rule and `min0` Specialization -/

private lemma intervalIntegral_comp_seg (g : ℝ → ℝ) (a b : ℝ) :
    (b - a) * ∫ θ in (0 : ℝ)..1, g (a + θ * (b - a)) = ∫ t in a..b, g t := by
  rcases eq_or_ne (b - a) 0 with hba | hba
  · rw [sub_eq_zero.1 hba]; simp
  have hc : (fun θ : ℝ ↦ g (a + θ * (b - a))) = fun θ ↦ g ((b - a) * θ + a) :=
    funext fun _ ↦ by ring_nf
  rw [hc, intervalIntegral.integral_comp_mul_add g hba a, smul_eq_mul]
  simp [← mul_assoc, mul_inv_cancel₀ hba]

private lemma sub_eq_mul_integral_deriv_of_ac {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, AbsolutelyContinuousOnInterval f a b) (a b : ℝ) :
    f b - f a = (b - a) * ∫ θ in (0 : ℝ)..1, deriv f (a + θ * (b - a)) := by
  rw [intervalIntegral_comp_seg]; exact (hf a b).integral_deriv_eq_sub.symm

/-- Fundamental theorem along segments for globally absolutely continuous real functions:
$f(b) - f(a) = (b - a) \int_0^1 f'(a + \theta (b - a))\,d\theta$. -/
theorem sub_eq_mul_integral_of_absolutelyContinuous {f f' : ℝ → ℝ}
    (hf : ∀ a b : ℝ, AbsolutelyContinuousOnInterval f a b)
    (hf' : ∀ᵐ s, HasDerivAt f (f' s) s) (a b : ℝ) :
    f b - f a = (b - a) * ∫ θ in (0 : ℝ)..1, f' (a + θ * (b - a)) := by
  rw [intervalIntegral_comp_seg,
    intervalIntegral.integral_congr_ae (hf'.mono fun _ ht _ ↦ ht.deriv.symm)]
  exact (hf a b).integral_deriv_eq_sub.symm

/-- Chain rule for finite differences using `deriv f` for globally absolutely continuous
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem finDiff_chain_rule_deriv {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, AbsolutelyContinuousOnInterval f a b)
    (i : Fin 3) (h : ℝ) (g : T3 → ℝ) (x : T3) :
    finDiffFun i h (f ∘ g) x =
      finDiffFun i h g x * ∫ θ in (0 : ℝ)..1, deriv f (g x + θ * finDiffFun i h g x) :=
  sub_eq_mul_integral_deriv_of_ac hf (g x) (g (x + shiftVecTorus i h))

/-- Chain rule for finite differences with a supplied a.e. derivative $f'$ for an absolutely
continuous function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem finDiff_chain_rule {f f' : ℝ → ℝ}
    (hf : ∀ a b : ℝ, AbsolutelyContinuousOnInterval f a b)
    (hf' : ∀ᵐ s, HasDerivAt f (f' s) s) (i : Fin 3) (h : ℝ) (g : T3 → ℝ) (x : T3) :
    finDiffFun i h (f ∘ g) x =
      finDiffFun i h g x * ∫ θ in (0 : ℝ)..1, f' (g x + θ * finDiffFun i h g x) :=
  sub_eq_mul_integral_of_absolutelyContinuous hf hf' (g x) (g (x + shiftVecTorus i h))

/-- Chain rule for finite differences specialized to globally Lipschitz functions. -/
theorem finDiff_chain_rule_lipschitz {K : ℝ≥0} {f f' : ℝ → ℝ} (hf : LipschitzWith K f)
    (hf' : ∀ᵐ s, HasDerivAt f (f' s) s) (i : Fin 3) (h : ℝ) (g : T3 → ℝ) (x : T3) :
    finDiffFun i h (f ∘ g) x =
      finDiffFun i h g x * ∫ θ in (0 : ℝ)..1, f' (g x + θ * finDiffFun i h g x) :=
  finDiff_chain_rule (fun _ _ ↦ hf.lipschitzOnWith.absolutelyContinuousOnInterval) hf' i h g x

/-- Pointwise derivative of `min0` away from zero. -/
theorem hasDerivAt_min0 {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt min0 (if s < 0 then (1 : ℝ) else 0) s := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hasDerivAt_id s).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt)
      fun _ ht ↦ by rw [min0_apply, min_eq_left ht.le, id_eq])
  · simp only [not_lt.2 hgt.le, ↓reduceIte]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Ioi_mem_nhds hgt) fun _ ht ↦ by rw [min0_apply, min_eq_right ht.le])

/-- Almost everywhere derivative of `min0`. -/
theorem ae_hasDerivAt_min0 :
    ∀ᵐ s : ℝ, HasDerivAt min0 (if s < 0 then (1 : ℝ) else 0) s := by
  have hne : ({s : ℝ | ¬ s ≠ 0} : Set ℝ) = {0} := by ext; simp
  filter_upwards [ae_iff.2 (hne ▸ measure_singleton (0 : ℝ))] with s hs
  exact hasDerivAt_min0 hs

/-- Exact segment integral formula for `min0`:
$\min_0(b) - \min_0(a) = (b - a) \int_0^1 \mathbf{1}_{a + \theta (b - a) < 0}\,d\theta$. -/
theorem min0_sub_eq_integral (a b : ℝ) : min0 b - min0 a =
    (b - a) * ∫ θ in (0 : ℝ)..1, (if a + θ * (b - a) < 0 then (1 : ℝ) else 0) :=
  sub_eq_mul_integral_of_absolutelyContinuous
    (fun _ _ ↦ lipschitzWith_min0.lipschitzOnWith.absolutelyContinuousOnInterval)
    ae_hasDerivAt_min0 a b

/-- Finite difference chain rule specialized to `min0`. -/
theorem finDiff_min0_eq (i : Fin 3) (h : ℝ) (g : T3 → ℝ) (x : T3) :
    finDiffFun i h (min0 ∘ g) x = finDiffFun i h g x *
      ∫ θ in (0 : ℝ)..1, (if g x + θ * finDiffFun i h g x < 0 then (1 : ℝ) else 0) :=
  finDiff_chain_rule_lipschitz lipschitzWith_min0 ae_hasDerivAt_min0 i h g x

/-- Segment integral of `heavisideUnsat` is nonnegative. -/
theorem integral_heavisideUnsat_nonneg (a b : ℝ) :
    0 ≤ ∫ θ in (0 : ℝ)..1, (if a + θ * (b - a) < 0 then (1 : ℝ) else 0) :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by split_ifs <;> norm_num

/-- Segment integral of `heavisideUnsat` is at most one. -/
theorem integral_heavisideUnsat_le_one (a b : ℝ) :
    ∫ θ in (0 : ℝ)..1, (if a + θ * (b - a) < 0 then (1 : ℝ) else 0) ≤ 1 := by
  have hp : MeasurableSet {θ : ℝ | a + θ * (b - a) < 0} :=
    measurableSet_lt (measurable_const.add (measurable_id.mul measurable_const)) measurable_const
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ if a + θ * (b - a) < 0 then (1 : ℝ) else 0) volume 0 1 := by
    rw [show (fun θ : ℝ ↦ if a + θ * (b - a) < 0 then (1 : ℝ) else 0) =
        {θ : ℝ | a + θ * (b - a) < 0}.indicator (fun _ ↦ (1 : ℝ)) from
        funext fun θ ↦ by by_cases h : a + θ * (b - a) < 0 <;> simp [h],
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).indicator hp
  simpa using intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    fun _ _ ↦ by split_ifs <;> norm_num

/-- Absolute bound `|∫ θ in 0..1, if a + θ * (b - a) < 0 then 1 else 0| ≤ 1`. -/
theorem abs_integral_heavisideUnsat_le_one (a b : ℝ) :
    |∫ θ in (0 : ℝ)..1, (if a + θ * (b - a) < 0 then (1 : ℝ) else 0)| ≤ 1 :=
  abs_le.2 ⟨by linarith [integral_heavisideUnsat_nonneg a b], integral_heavisideUnsat_le_one a b⟩

/-! #### Necessity in $H^1(\mathbb{T}^3)$ and $W^{1,p}(\Omega)$ -/

private lemma four_mul_sin_sq_half_le (θ : ℝ) : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

/-- $H^1$ necessity on $\mathbb{T}^3$:
$\|\Delta_h^i u\|_{L^2} \le |h| \, \|\partial_i u\|_{L^2}$. -/
theorem norm_finDiffL2_le_of_H1 (i : Fin 3) (h : ℝ) (u : H1Torus) :
    ‖finDiffL2 i h (PeriodicSobolev.toL2 u)‖ ≤
      |h| * ‖PeriodicSobolev.toL2 (partialDeriv i u)‖ := by
  have hsq : ‖finDiffL2 i h (PeriodicSobolev.toL2 u)‖ ^ 2 ≤
      (|h| * ‖PeriodicSobolev.toL2 (partialDeriv i u)‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos _)
      ((hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos
        (PeriodicSobolev.toL2 (partialDeriv i u))).mul_left (h ^ 2))
    simp_rw [PeriodicSobolev.toL2_apply]
    rw [torusCoeff_sq_finDiffL2, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (four_mul_sin_sq_half_le ((k i : ℝ) * h))
      (add_nonneg (sq_nonneg _) (sq_nonneg _) : 0 ≤ torusCosCoeff u.val k ^ 2 +
        torusSinCoeff u.val k ^ 2)) (pow_nonneg Real.two_pi_pos.le 3)
    exact h1.trans_eq (by ring)
  nlinarith [norm_nonneg (finDiffL2 i h (PeriodicSobolev.toL2 u)),
    mul_nonneg (abs_nonneg h) (norm_nonneg (PeriodicSobolev.toL2 (partialDeriv i u)))]

/-- Gradient norm bound for finite differences in $H^1(\mathbb{T}^3)$:
$\|\Delta_h^i u\|_{L^2} \le |h| \, \|\nabla u\|_{L^2}$. -/
theorem norm_finDiffL2_le_grad_of_H1 (i : Fin 3) (h : ℝ) (u : H1Torus) :
    ‖finDiffL2 i h (PeriodicSobolev.toL2 u)‖ ≤
      |h| * Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) u) := by
  have hle : ‖PeriodicSobolev.toL2 (partialDeriv i u)‖ ≤
      Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) u) := by
    rw [← sum_norm_sq_partialDeriv_eq_periodicGradEnergy]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j : Fin 3 ↦ ‖PeriodicSobolev.toL2 (partialDeriv j u)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact (norm_finDiffL2_le_of_H1 i h u).trans (mul_le_mul_of_nonneg_left hle (abs_nonneg h))

/-- Finite difference bound on $\mathring{H}^1(\mathbb{T}^3)$:
$\|\Delta_h^i u\|_{L^2} \le |h| \, \|u\|_{\mathring{H}^1}$. -/
theorem norm_finDiffL2_le_zeroMean (i : Fin 3) (h : ℝ) (u : ZeroMeanH1Dot) :
    ‖finDiffL2 i h (PeriodicSobolev.toL2 u.toH1)‖ ≤ |h| * ‖u‖ := by
  have hbd := norm_finDiffL2_le_grad_of_H1 i h u.toH1
  rwa [← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy, Real.sqrt_sq (norm_nonneg u)] at hbd

/-- Higher-order $H^m$ finite difference bound on $\mathbb{T}^3$. -/
theorem norm_finDiffHm_le {m : ℕ} (i : Fin 3) (h : ℝ) (u : HmTorus (m + 1)) :
    ‖finDiffHm i h (PeriodicSobolev.toLower (Nat.le_succ m) u)‖ ≤ |h| * ‖partialDeriv i u‖ := by
  have hsq : ‖finDiffHm i h (PeriodicSobolev.toLower (Nat.le_succ m) u)‖ ^ 2 ≤
      (|h| * ‖partialDeriv i u‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      ((PeriodicSobolev.hasSum_norm_sq (partialDeriv i u)).mul_left (h ^ 2))
    have hv1 :
        torusCosCoeff (finDiffHm i h (PeriodicSobolev.toLower (Nat.le_succ m) u)).val k ^ 2 +
          torusSinCoeff (finDiffHm i h (PeriodicSobolev.toLower (Nat.le_succ m) u)).val k ^ 2 =
          4 * Real.sin ((k i : ℝ) * h / 2) ^ 2 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      simpa only [← PeriodicSobolev.toL2_apply, toL2_finDiffHm,
        PeriodicSobolev.toL2_toLower] using torusCoeff_sq_finDiffL2 i h (PeriodicSobolev.toL2 u) k
    rw [hv1, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
    have hwt : 0 ≤ (2 * Real.pi) ^ 3 * (1 + periodicFreqSq (2 * Real.pi) k) ^ m :=
      mul_nonneg (pow_nonneg Real.two_pi_pos.le 3) (one_add_periodicFreqSq_pow_pos _ m k).le
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (four_mul_sin_sq_half_le ((k i : ℝ) * h))
      (add_nonneg (sq_nonneg _) (sq_nonneg _) : 0 ≤ torusCosCoeff u.val k ^ 2 +
        torusSinCoeff u.val k ^ 2)) hwt).trans_eq (by ring)
  nlinarith [norm_nonneg (finDiffHm i h (PeriodicSobolev.toLower (Nat.le_succ m) u)),
    mul_nonneg (abs_nonneg h) (norm_nonneg (partialDeriv i u))]

/-- $W^{1,p}$ necessity on open domains $\Omega \subseteq \mathbb{R}^3$ for $1 \le p < \infty$,
via `TauCeti.W1p.eLpNorm_value_comp_add_sub_le`. -/
theorem w1p_eLpNorm_finDiff_le {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : TauCeti.W1p volume Omega p)
    (i : Fin 3) (h : ℝ) {K T : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hTO : T ⊆ Omega)
    (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (h • EuclideanSpace.single i (1 : ℝ)) ∈ T) :
    eLpNorm (fun x ↦ TauCeti.W1p.value u (x + h • EuclideanSpace.single i (1 : ℝ)) -
        TauCeti.W1p.value u x) p (volume.restrict K) ≤
      ENNReal.ofReal |h| *
        eLpNorm (fun x ↦ TauCeti.W1p.gradient u x i) p (volume.restrict T) := by
  have hbase := TauCeti.W1p.eLpNorm_value_comp_add_sub_le hp u
    (h • EuclideanSpace.single i (1 : ℝ)) hK hTO hKT
  have heq : (fun x ↦ ⟪h • EuclideanSpace.single i (1 : ℝ), TauCeti.W1p.gradient u x⟫_ℝ) =
      h • fun x ↦ TauCeti.W1p.gradient u x i := by
    ext x; rw [real_inner_smul_left, PiLp.inner_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [EuclideanSpace.single, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [EuclideanSpace.single]
  rwa [heq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs] at hbase

/-- Full-gradient $W^{1,p}$ necessity bound on $\Omega \subseteq \mathbb{R}^3$ for
$1 \le p < \infty$. -/
theorem w1p_eLpNorm_finDiff_le_gradient
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : TauCeti.W1p volume Omega p)
    (i : Fin 3) (h : ℝ) {K T : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hTO : T ⊆ Omega)
    (hKT : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (h • EuclideanSpace.single i (1 : ℝ)) ∈ T) :
    eLpNorm (fun x ↦ TauCeti.W1p.value u (x + h • EuclideanSpace.single i (1 : ℝ)) -
        TauCeti.W1p.value u x) p (volume.restrict K) ≤
      ENNReal.ofReal |h| *
        eLpNorm (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
          p (volume.restrict T) := by
  refine (w1p_eLpNorm_finDiff_le hp u i h hK hTO hKT).trans ?_; gcongr
  exact eLpNorm_mono_ae ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).mono_measure
      (Measure.restrict_mono hTO le_rfl))) (Eventually.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u x) i)

/-! #### Sufficiency and Counterexamples -/

private lemma mFourier_toTorus_im_single (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    (mFourier (Pi.single j (1 : ℤ)) (toTorus x)).im = Real.sin (x j) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [toTorus_def]; dsimp only; rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
  have hsum : (2 * ↑Real.pi * I * ∑ i : Fin 3, ((Pi.single j (1 : ℤ) : Fin 3 → ℤ) i : ℂ) *
      ((x i / (2 * Real.pi) : ℝ) : ℂ)) = (x j : ℂ) * I := by
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [Pi.single_eq_same, Int.cast_one, one_mul]; push_cast; field_simp [hpi]
  rw [hsum, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

private def halfIntervalIndicatorFun (z : T3) : ℝ :=
  if 0 < (mFourier (Pi.single 1 (1 : ℤ)) z).im then 1 else 0

private lemma measurable_halfIntervalIndicatorFun : Measurable halfIntervalIndicatorFun :=
  Measurable.ite (measurableSet_lt measurable_const
    (Complex.continuous_im.comp (mFourier (Pi.single 1 (1 : ℤ))).continuous).measurable)
    measurable_const measurable_const

private lemma memLp_halfIntervalIndicatorFun : MemLp halfIntervalIndicatorFun 2 torusMeasure :=
  MemLp.of_bound measurable_halfIntervalIndicatorFun.aestronglyMeasurable 1 (Eventually.of_forall
    fun _ ↦ by dsimp only [halfIntervalIndicatorFun]; split_ifs <;> norm_num)

/-- Counterexample showing that bounding finite differences in only a single coordinate direction
does not imply membership in $H^1(\mathbb{T}^3)$: $u(x) = \mathbf{1}_{(0,\pi)}(x_2)$ satisfies
$\Delta_h^0 u = 0$, yet $u \notin H^1(\mathbb{T}^3)$. -/
theorem errata_finDiff_single_direction_counterexample :
    ∃ u : L2Torus,
      (∀ h : ℝ, ‖finDiffL2 0 h u‖ ≤ 1 * |h|) ∧ ¬ MemPeriodicSobolev (2 * Real.pi) 1 u := by
  let u : L2Torus := memLp_halfIntervalIndicatorFun.toLp halfIntervalIndicatorFun
  refine ⟨u, fun h ↦ ?_, fun huMem ↦ ?_⟩
  · have hzero : finDiffL2 0 h u = 0 := by
      apply Lp.ext
      filter_upwards [finDiffL2_apply_ae 0 h u, memLp_halfIntervalIndicatorFun.coeFn_toLp,
        (measurePreserving_add_right_torusMeasure
          (shiftVecTorus 0 h)).quasiMeasurePreserving.ae_eq_comp
          memLp_halfIntervalIndicatorFun.coeFn_toLp,
        Lp.coeFn_zero ℝ 2 torusMeasure] with z h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3
      rw [h1, finDiffFun_apply]; dsimp only [u]; rw [h3, h2, h4, Pi.zero_apply]
      have hm_eq : mFourier (Pi.single 1 (1 : ℤ)) (z + shiftVecTorus 0 h) =
          mFourier (Pi.single 1 (1 : ℤ)) z := by
        rw [mFourier_single, mFourier_single, Pi.add_apply, shiftVecTorus_apply]; simp
      simp only [halfIntervalIndicatorFun, hm_eq, sub_self]
    rw [hzero, norm_zero, one_mul]; exact abs_nonneg h
  · let U : H1Torus := ⟨u, huMem⟩
    have hbd (h : ℝ) : ‖finDiffL2 1 h u‖ ^ 2 ≤
        h ^ 2 * ‖PeriodicSobolev.toL2 (partialDeriv 1 U)‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_finDiffL2_le_of_H1 1 h U) 2
      rwa [PeriodicSobolev.toL2_apply, mul_pow, sq_abs] at hsq
    let C : ℝ := ‖PeriodicSobolev.toL2 (partialDeriv 1 U)‖ ^ 2
    let h : ℝ := min (Real.pi / 2) (2 * Real.pi ^ 2 / (C + 1))
    have hh_pos : 0 < h := lt_min (by linarith [Real.pi_pos]) (by positivity)
    have hh_le_half : h ≤ Real.pi / 2 := min_le_left _ _
    have hh_bd : h * (C + 1) ≤ 2 * Real.pi ^ 2 := (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    have hnorm_sq_lb : 4 * Real.pi ^ 2 * h ≤ ‖finDiffL2 1 h u‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae_sq : (fun z : T3 ↦ ‖(finDiffL2 1 h u) z‖ ^ 2) =ᵐ[torusMeasure]
          fun z ↦ (finDiffFun 1 h halfIntervalIndicatorFun z) ^ 2 := by
        filter_upwards [finDiffL2_apply_ae 1 h u, memLp_halfIntervalIndicatorFun.coeFn_toLp,
          (measurePreserving_add_right_torusMeasure
            (shiftVecTorus 1 h)).quasiMeasurePreserving.ae_eq_comp
            memLp_halfIntervalIndicatorFun.coeFn_toLp] with z h1 h2 h3
        dsimp only [u] at h1; dsimp only [Function.comp_apply] at h3
        rw [h1, Real.norm_eq_abs, sq_abs, finDiffFun_apply, finDiffFun_apply, h3, h2]
      have hmeas : AEStronglyMeasurable
          (fun z : T3 ↦ (finDiffFun 1 h halfIntervalIndicatorFun z) ^ 2) torusMeasure :=
        ((measurable_halfIntervalIndicatorFun.comp (continuous_add_const _).measurable).sub
          measurable_halfIntervalIndicatorFun).pow_const 2 |>.aestronglyMeasurable
      rw [integral_congr_ae hae_sq, ← setIntegral_cube_eq_torusMeasure hmeas (fun _ ↦ 0)]
      let Ij : Fin 3 → Set ℝ :=
        fun j ↦ if j = 1 then Set.Ioo (Real.pi - h) Real.pi else Set.Ioo 0 (2 * Real.pi)
      let B : Set (EuclideanSpace ℝ (Fin 3)) :=
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Set.univ.pi Ij
      have hB_meas : MeasurableSet B := (MeasurableSet.univ_pi fun _ ↦ by
        dsimp only [Ij]; split_ifs <;> exact measurableSet_Ioo).preimage
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
      have hB_sub : B ⊆ periodicCube (fun _ ↦ 0) := by
        intro x hx; rw [periodicCube_def]; intro j
        have hxj := hx j (Set.mem_univ j); simp only [Ij, MeasurableEquiv.toLp_symm_apply] at hxj
        rw [zero_add]; split_ifs at hxj
        · exact ⟨by linarith [hxj.1, hh_le_half, Real.pi_pos], by linarith [hxj.2, Real.pi_pos]⟩
        · exact ⟨hxj.1, hxj.2.le⟩
      have hB_one : ∀ x ∈ B, (finDiffFun 1 h halfIntervalIndicatorFun (toTorus x)) ^ 2 = 1 := by
        intro x hx; rw [finDiffFun_apply]
        have hx1 := hx 1 (Set.mem_univ 1)
        simp only [Ij, MeasurableEquiv.toLp_symm_apply, ↓reduceIte] at hx1
        have hsin1 : 0 < Real.sin (x 1) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hx1.1, hh_le_half, Real.pi_pos]) hx1.2
        have hsin2 : Real.sin (x 1 + h) < 0 := by
          have hpos : 0 < Real.sin (x 1 + h - Real.pi) := Real.sin_pos_of_pos_of_lt_pi
            (by linarith [hx1.1]) (by linarith [hx1.2, hh_le_half, Real.pi_pos])
          have hpi : Real.sin (x 1 + h) = -Real.sin (x 1 + h - Real.pi) := by
            rw [← Real.sin_add_pi (x 1 + h - Real.pi), sub_add_cancel]
          linarith
        have h2 : halfIntervalIndicatorFun (toTorus x + shiftVecTorus 1 h) = 0 := by
          rw [shiftVecTorus_eq_toTorus, ← toTorus_add]
          simp [halfIntervalIndicatorFun, mFourier_toTorus_im_single,
            EuclideanSpace.single, not_lt.2 hsin2.le]
        rw [h2]; simp [halfIntervalIndicatorFun, mFourier_toTorus_im_single, hsin1]
      have hint_cube : IntegrableOn
          (fun x ↦ (finDiffFun 1 h halfIntervalIndicatorFun (toTorus x)) ^ 2)
          (periodicCube (fun _ ↦ 0)) volume :=
        (integrableOn_cube_comp_toTorus_iff hmeas _).2 (.of_bound hmeas 4 (Eventually.of_forall
          fun _ ↦ by dsimp only [finDiffFun, halfIntervalIndicatorFun]; split_ifs <;> norm_num))
      have hle_int := setIntegral_mono_set hint_cube
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset
      have hB_vol : volume B = ENNReal.ofReal (4 * Real.pi ^ 2 * h) := by
        rw [show B = WithLp.ofLp ⁻¹' Set.univ.pi Ij from rfl,
          (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage (MeasurableSet.univ_pi fun _ ↦ by
            dsimp only [Ij]; split_ifs <;> exact measurableSet_Ioo).nullMeasurableSet,
          volume_pi, Measure.pi_pi, Fin.prod_univ_three]
        simp only [Ij, Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.volume_Ioo, sub_zero,
          sub_sub_cancel]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rwa [setIntegral_congr_fun hB_meas hB_one, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, hB_vol, ENNReal.toReal_ofReal (by positivity)] at hle_int
    have hcontra : 4 * Real.pi ^ 2 ≤ h * C :=
      le_of_mul_le_mul_right (by linarith [hnorm_sq_lb.trans (hbd h)]) hh_pos
    nlinarith [sq_nonneg Real.pi, Real.pi_pos]

private def sinSumFun (z : T3) : ℝ := ∑ j : Fin 3, (mFourier (Pi.single j (1 : ℤ)) z).im

private lemma continuous_sinSumFun : Continuous sinSumFun := by
  change Continuous fun z : T3 ↦ ∑ j : Fin 3, (mFourier (Pi.single j (1 : ℤ)) z).im
  simp only [Fin.sum_univ_three]; fun_prop

private lemma memLp_sinSumFun : MemLp sinSumFun 2 torusMeasure :=
  continuous_sinSumFun.memLp_of_hasCompactSupport (.of_compactSpace _)

private lemma torusCoeff_sinSumFun (k : Fin 3 → ℤ) :
    torusCosCoeff sinSumFun k = 0 ∧ torusSinCoeff sinSumFun k = ∑ j : Fin 3,
      ((if k = Pi.single j 1 then -(1 / 2 : ℝ) else 0) +
        (if k = -Pi.single j 1 then (1 / 2 : ℝ) else 0)) := by
  have hF_int : Integrable sinSumFun volume :=
    continuous_sinSumFun.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj_eq (j : Fin 3) :
      mFourierCoeff (fun z : T3 ↦ ((mFourier (Pi.single j (1 : ℤ)) z).im : ℂ)) k =
        (((if k = Pi.single j 1 then -(1 / 2 : ℝ) else 0) +
          (if k = -Pi.single j 1 then (1 / 2 : ℝ) else 0) : ℝ) : ℂ) * I := by
    have him : (fun z : T3 ↦ ((mFourier (Pi.single j (1 : ℤ)) z).im : ℂ)) =
        (-(1 / 2 : ℂ) * I) • (mFourier (Pi.single j (1 : ℤ)) : T3 → ℂ) +
        ((1 / 2 : ℂ) * I) • (mFourier (-Pi.single j (1 : ℤ)) : T3 → ℂ) := by
      funext z; simp only [Pi.add_apply, Pi.smul_apply, mFourier_neg, smul_eq_mul]
      apply Complex.ext <;> simp [Complex.I_re, Complex.I_im]; ring
    have hm (m : Fin 3 → ℤ) : Integrable (mFourier m : T3 → ℂ) volume :=
      (mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [him, mFourierCoeff_add ((hm _).smul _) ((hm _).smul _), mFourierCoeff_smul,
      mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, smul_eq_mul, smul_eq_mul]
    have hne : (Pi.single j (1 : ℤ) : Fin 3 → ℤ) ≠ -Pi.single j 1 := fun h ↦ by
      have := congrFun h j; simp at this
    rcases eq_or_ne k (Pi.single j 1) with rfl | ha
    · simp [hne]
    · rcases eq_or_ne k (-Pi.single j 1) with rfl | hb
      · simp [hne.symm]
      · simp [ha, hb]
  have hmc : mFourierCoeff (fun z ↦ (sinSumFun z : ℂ)) k =
      ((∑ j : Fin 3, ((if k = Pi.single j 1 then -(1 / 2 : ℝ) else 0) +
        (if k = -Pi.single j 1 then (1 / 2 : ℝ) else 0)) : ℝ) : ℂ) * I := by
    simp only [sinSumFun, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    rw [show (fun z : T3 ↦ mFourier (-k) z •
          ((∑ j : Fin 3, (mFourier (Pi.single j (1 : ℤ)) z).im : ℝ) : ℂ)) =
          fun z ↦ ∑ j : Fin 3, mFourier (-k) z • ((mFourier (Pi.single j (1 : ℤ)) z).im : ℂ) by
        funext z; push_cast; rw [smul_eq_mul, Finset.mul_sum]; rfl,
      integral_finsetSum Finset.univ fun _ _ ↦ Continuous.integrable_of_hasCompactSupport
        (by fun_prop) (.of_compactSpace _)]
    simp_rw [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hj_eq, Complex.ofReal_sum,
      Finset.sum_mul]
  rw [complex_mFourierCoeff_ofReal_fd sinSumFun hF_int k] at hmc
  exact ⟨by simpa using congrArg Complex.re hmc, by simpa using congrArg Complex.im hmc⟩

/-- Counterexample showing that the directional bound $\|\Delta_h^i u\|_{L^2} \le M |h|$ for all
$i$ does not imply $\|\nabla u\|_{L^2} \le M$: $u(x) = \sin x_1 + \sin x_2 + \sin x_3$ on
$\mathbb{T}^3$ satisfies $\|\Delta_h^i u\|_{L^2} \le M |h|$ with $M = (2\pi)^{3/2}/\sqrt{2}$, yet
$\|\nabla u\|_{L^2} = \sqrt{3} M > M$. -/
theorem errata_finDiff_gradient_bound_counterexample :
    ∃ (u : H1Torus) (M : ℝ), 0 < M ∧
      (liftTorus u.val =ᵐ[volume] fun x ↦ Real.sin (x 0) + Real.sin (x 1) + Real.sin (x 2)) ∧
      (∀ i : Fin 3, ∀ h : ℝ, ‖finDiffL2 i h (PeriodicSobolev.toL2 u)‖ ≤ M * |h|) ∧
      Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) u) = Real.sqrt 3 * M ∧
      M < Real.sqrt (periodicGradEnergy 3 (2 * Real.pi) u) := by
  let uL2 : L2Torus := memLp_sinSumFun.toLp sinSumFun
  have hae : (uL2 : T3 → ℝ) =ᵐ[volume] sinSumFun :=
    (ae_periodicBoxMeasure_iff Real.two_pi_pos).1 memLp_sinSumFun.coeFn_toLp
  have hcos (k) : torusCosCoeff uL2 k = 0 :=
    (torusCosCoeff_congr_ae hae k).trans (torusCoeff_sinSumFun k).1
  have hsin (k) : torusSinCoeff uL2 k = torusSinCoeff sinSumFun k := torusSinCoeff_congr_ae hae k
  have hu_mem : MemPeriodicSobolev (2 * Real.pi) 1 uL2 := by
    rw [memPeriodicSobolev_iff]
    refine summable_of_ne_finset_zero
      (s := Finset.univ.image (fun j : Fin 3 ↦ Pi.single j (1 : ℤ)) ∪
        Finset.univ.image (fun j : Fin 3 ↦ -Pi.single j (1 : ℤ))) fun k hk ↦ ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hk
    have hs : torusSinCoeff sinSumFun k = 0 := by
      rw [(torusCoeff_sinSumFun k).2]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [Ne.symm (hk.1 j), Ne.symm (hk.2 j), ↓reduceIte, add_zero]
    rw [hcos k, hsin k, hs]; simp
  let U : H1Torus := ⟨uL2, hu_mem⟩; let M : ℝ := Real.sqrt ((2 * Real.pi) ^ 3 / 2)
  have hM_pos : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hnorm_partial (i : Fin 3) :
      ‖PeriodicSobolev.toL2 (partialDeriv i U)‖ ^ 2 = (2 * Real.pi) ^ 3 / 2 := by
    let e : Fin 3 → ℤ := Pi.single i 1
    have hne : e ≠ -e := fun h ↦ by have := congrFun h i; simp [e] at this
    have hsum_zero : ∀ k ∉ ({e, -e} : Finset (Fin 3 → ℤ)), (2 * Real.pi) ^ 3 *
        (torusCosCoeff (PeriodicSobolev.toL2 (partialDeriv i U)) k ^ 2 +
          torusSinCoeff (PeriodicSobolev.toL2 (partialDeriv i U)) k ^ 2) = 0 := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv,
        hcos k, hsin k]
      have hterm : (k i : ℝ) * torusSinCoeff sinSumFun k = 0 := by
        rw [(torusCoeff_sinSumFun k).2, Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj; simp only [show k ≠ Pi.single j 1 from hk.1,
            show k ≠ -Pi.single j 1 from hk.2, ↓reduceIte, add_zero, mul_zero]
        · split_ifs with c1 c2 <;> simp [*, Ne.symm hj]
      rw [show (-(k i : ℝ) * torusSinCoeff sinSumFun k) ^ 2 =
          ((k i : ℝ) * torusSinCoeff sinSumFun k) ^ 2 by ring, hterm]; simp
    rw [← (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos
      (PeriodicSobolev.toL2 (partialDeriv i U))).tsum_eq, tsum_eq_sum hsum_zero,
      Finset.sum_pair hne]
    have hsin_e : torusSinCoeff sinSumFun e = -(1 / 2 : ℝ) := by
      rw [(torusCoeff_sinSumFun e).2, Finset.sum_eq_single i]
      · simp [e, hne]
      · intro j _ hj; have hij (s : ℤ) : e ≠ s • Pi.single j 1 := fun h ↦ by
          have := congrFun h i; simp [e, Ne.symm hj] at this
        simp [show e ≠ Pi.single j 1 from by simpa using hij 1,
          show e ≠ -Pi.single j 1 from by simpa using hij (-1)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsin_nege : torusSinCoeff sinSumFun (-e) = (1 / 2 : ℝ) := by
      rw [← hsin (-e), torusSinCoeff_neg, hsin e, hsin_e]; ring
    simp only [PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv,
      hcos, hsin, hsin_e, hsin_nege, show (U.val : L2Torus) = uL2 from rfl]
    rw [show (e i : ℝ) = 1 by simp [e], show ((-e) i : ℝ) = -1 by simp [e]]; ring
  have hM_eq (i : Fin 3) : ‖PeriodicSobolev.toL2 (partialDeriv i U)‖ = M := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hM_pos.le, hnorm_partial i, Real.sq_sqrt (by positivity)]
  have hgrad : periodicGradEnergy 3 (2 * Real.pi) U = 3 * M ^ 2 := by
    rw [← sum_norm_sq_partialDeriv_eq_periodicGradEnergy, Fin.sum_univ_three]
    simp_rw [hM_eq]; ring
  have hlift : liftTorus U.val =ᵐ[volume]
      fun x ↦ Real.sin (x 0) + Real.sin (x 1) + Real.sin (x 2) := by
    filter_upwards [ae_liftTorus memLp_sinSumFun.coeFn_toLp] with x hx
    rw [liftTorus_apply]; change uL2 (toTorus x) = _; rw [hx]; dsimp only [sinSumFun]
    simp only [Fin.sum_univ_three, mFourier_toTorus_im_single, add_assoc]
  refine ⟨U, M, hM_pos, hlift, fun i h ↦
    by simpa only [hM_eq i, mul_comm M |h|] using norm_finDiffL2_le_of_H1 i h U, ?_, ?_⟩
  · rw [hgrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_pos.le]
  · rw [hgrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_pos.le]
    have hsqrt3 : 1 < Real.sqrt 3 :=
      (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num))
    nlinarith

private lemma tendsto_two_mul_sin_half_div (c : ℝ) :
    Tendsto (fun h : ℝ ↦ 2 * Real.sin (c * h / 2) / h) (𝓝[≠] 0) (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp
  have hlin : HasDerivAt (fun h : ℝ ↦ c * h / 2) (c / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).div_const 2
  have hderiv : HasDerivAt (fun h : ℝ ↦ 2 * Real.sin (c * h / 2)) c 0 := by
    have hd := ((Real.hasDerivAt_sin (c * 0 / 2)).comp 0 hlin).const_mul 2
    rwa [mul_zero, zero_div, Real.cos_zero, one_mul, mul_div_cancel₀ c two_ne_zero] at hd
  refine (hasDerivAt_iff_tendsto_slope.1 hderiv).congr' (Eventually.of_forall fun h ↦ ?_)
  simp [slope_def_field, Real.sin_zero]

/-- Strong $L^2$ convergence of finite-difference quotients to the spectral partial derivative on
$H^1(\mathbb{T}^3)$. -/
theorem tendsto_finDiffL2_strong (i : Fin 3) (U : H1Torus) :
    Tendsto (fun h : ℝ ↦ h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 U)) (𝓝[≠] 0)
      (𝓝 (PeriodicSobolev.toL2 (partialDeriv i U))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun h : ℝ ↦
      ‖h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 U) -
        PeriodicSobolev.toL2 (partialDeriv i U)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    let term : ℝ → (Fin 3 → ℤ) → ℝ := fun h k ↦ (2 * Real.pi) ^ 3 *
      (((h⁻¹ * (Real.cos ((k i : ℝ) * h) - 1)) ^ 2 +
          (h⁻¹ * Real.sin ((k i : ℝ) * h) - (k i : ℝ)) ^ 2) *
        (torusCosCoeff U.val k ^ 2 + torusSinCoeff U.val k ^ 2))
    have hnorm_eq (h : ℝ) : ‖h⁻¹ • finDiffL2 i h (PeriodicSobolev.toL2 U) -
        PeriodicSobolev.toL2 (partialDeriv i U)‖ ^ 2 = ∑' k : Fin 3 → ℤ, term h k := by
      rw [← (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos _).tsum_eq]
      refine tsum_congr fun k ↦ ?_
      rw [torusCosCoeff_sub_periodic Real.two_pi_pos, torusSinCoeff_sub_periodic Real.two_pi_pos,
        torusCosCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_smul_periodic Real.two_pi_pos,
        PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply, torusCosCoeff_finDiffL2,
        torusSinCoeff_finDiffL2, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
      dsimp only [term]; ring
    simp_rw [hnorm_eq]
    let bound : (Fin 3 → ℤ) → ℝ := fun k ↦ (2 * Real.pi) ^ 3 *
      (8 * (k i : ℝ) ^ 2 * (torusCosCoeff U.val k ^ 2 + torusSinCoeff U.val k ^ 2))
    have hsum_bound : Summable bound := by
      have hsu : Summable fun k : Fin 3 → ℤ ↦ (1 + periodicFreqSq (2 * Real.pi) k) *
          (torusCosCoeff U.val k ^ 2 + torusSinCoeff U.val k ^ 2) := by
        simpa using (memPeriodicSobolev_iff _ _ _).1 U.mem
      refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        (hsu.mul_left ((2 * Real.pi) ^ 3 * 8))
      have hk_le : (k i : ℝ) ^ 2 ≤ 1 + periodicFreqSq (2 * Real.pi) k := by
        rw [periodicFreqSq_def]
        have h1 := Finset.single_le_sum
          (f := fun j : Fin 3 ↦ (2 * Real.pi * (k j : ℝ) / (2 * Real.pi)) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h1; linarith
      have hcs : 0 ≤ torusCosCoeff U.val k ^ 2 + torusSinCoeff U.val k ^ 2 := by positivity
      dsimp only [bound]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk_le (by norm_num : (0 : ℝ) ≤ 8)) hcs)
        (by positivity)).trans_eq (by ring)
    have hterm_tendsto (k : Fin 3 → ℤ) : Tendsto (fun h ↦ term h k) (𝓝[≠] 0) (𝓝 0) := by
      have hlin : HasDerivAt (fun h : ℝ ↦ (k i : ℝ) * h) (k i : ℝ) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (k i : ℝ)
      have hcos_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * (Real.cos ((k i : ℝ) * h) - 1))
          (𝓝[≠] 0) (𝓝 0) := by
        have ht := hasDerivAt_iff_tendsto_slope.1
          ((Real.hasDerivAt_cos ((k i : ℝ) * 0)).comp 0 hlin)
        rw [mul_zero, Real.sin_zero, neg_zero, zero_mul] at ht
        exact ht.congr' (Eventually.of_forall fun h ↦ by simp [slope_def_field, div_eq_inv_mul])
      have hsin_lim : Tendsto (fun h : ℝ ↦ h⁻¹ * Real.sin ((k i : ℝ) * h) - (k i : ℝ))
          (𝓝[≠] 0) (𝓝 0) := by
        have ht := (hasDerivAt_iff_tendsto_slope.1
          ((Real.hasDerivAt_sin ((k i : ℝ) * 0)).comp 0 hlin)).sub_const (k i : ℝ)
        rw [mul_zero, Real.cos_zero, one_mul, sub_self] at ht
        exact ht.congr' (Eventually.of_forall fun h ↦ by simp [slope_def_field, div_eq_inv_mul])
      simpa [term] using tendsto_const_nhds.mul
        (((hcos_lim.pow 2).add (hsin_lim.pow 2)).mul tendsto_const_nhds)
    have hterm_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ k : Fin 3 → ℤ, ‖term h k‖ ≤ bound k := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) k
      dsimp only [term, bound]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (h⁻¹ * (Real.cos ((k i : ℝ) * h) - 1)) ^ 2 ≤ (k i : ℝ) ^ 2 := by
        rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_ne_zero hh)]
        have h4 := cos_sub_one_sq_add_sin_sq ((k i : ℝ) * h)
        have h5 := four_mul_sin_sq_half_le ((k i : ℝ) * h)
        nlinarith [sq_nonneg (Real.sin ((k i : ℝ) * h)),
          show ((k i : ℝ) * h) ^ 2 = (k i : ℝ) ^ 2 * h ^ 2 from by ring]
      have h2 : (h⁻¹ * Real.sin ((k i : ℝ) * h)) ^ 2 ≤ (k i : ℝ) ^ 2 := by
        rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_ne_zero hh)]
        have hsq' : Real.sin ((k i : ℝ) * h) ^ 2 ≤ ((k i : ℝ) * h) ^ 2 := by
          rw [← sq_abs (Real.sin _), ← sq_abs ((k i : ℝ) * h)]
          exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
        nlinarith [show ((k i : ℝ) * h) ^ 2 = (k i : ℝ) ^ 2 * h ^ 2 from by ring]
      have h3 : (h⁻¹ * Real.sin ((k i : ℝ) * h) - (k i : ℝ)) ^ 2 ≤
          2 * ((h⁻¹ * Real.sin ((k i : ℝ) * h)) ^ 2 + (k i : ℝ) ^ 2) := by
        nlinarith [sq_nonneg (h⁻¹ * Real.sin ((k i : ℝ) * h) + (k i : ℝ))]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg (k i : ℝ)]) (by positivity)) (by positivity)
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hsum_bound hterm_tendsto hterm_bound
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- Repaired $H^1$ sufficiency on $\mathbb{T}^3$ under a frequent-as-$h \to 0$ hypothesis in all
three coordinate directions. -/
theorem memH1_of_frequently_norm_finDiffL2_le (u : L2Torus) (K : Fin 3 → ℝ)
    (hK : ∀ i : Fin 3, ∃ᶠ h in 𝓝[≠] (0 : ℝ), ‖finDiffL2 i h u‖ ≤ K i * |h|) :
    ∃ U : H1Torus,
      PeriodicSobolev.toL2 U = u ∧
      (∀ i : Fin 3, ‖PeriodicSobolev.toL2 (partialDeriv i U)‖ ≤ K i) ∧
      (∀ i : Fin 3, ∀ w : L2Torus,
        Tendsto (fun h : ℝ ↦ ⟪h⁻¹ • finDiffL2 i h u, w⟫_ℝ) (𝓝[≠] 0)
          (𝓝 ⟪PeriodicSobolev.toL2 (partialDeriv i U), w⟫_ℝ)) := by
  have hK0 (i : Fin 3) : 0 ≤ K i := by
    obtain ⟨h, hle, hh0⟩ := ((hK i).and_eventually self_mem_nhdsWithin).exists
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) (abs_pos.2 hh0)
  have hfin_sum (i : Fin 3) (S : Finset (Fin 3 → ℤ)) : ∑ k ∈ S, (2 * Real.pi) ^ 3 *
      ((k i : ℝ) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)) ≤ K i ^ 2 := by
    let F : ℝ → ℝ := fun h ↦ ∑ k ∈ S, (2 * Real.pi) ^ 3 * ((2 * Real.sin ((k i : ℝ) * h / 2) / h)
      ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2))
    have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (∑ k ∈ S, (2 * Real.pi) ^ 3 *
        ((k i : ℝ) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)))) :=
      tendsto_finsetSum S fun k _ ↦ tendsto_const_nhds.mul
        (((tendsto_two_mul_sin_half_div (k i : ℝ)).pow 2).mul tendsto_const_nhds)
    refine le_of_tendsto_of_frequently hlim
      (((hK i).and_eventually self_mem_nhdsWithin).mono fun h ⟨hle, (hh0 : h ≠ 0)⟩ ↦ ?_)
    have hcongr : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
        ((2 * Real.sin ((k i : ℝ) * h / 2) / h) ^ 2 *
          (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)))
        (h⁻¹ ^ 2 * ‖finDiffL2 i h u‖ ^ 2) :=
      ((hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos (finDiffL2 i h u)).mul_left
        (h⁻¹ ^ 2)).congr_fun fun k ↦ by rw [torusCoeff_sq_finDiffL2]; field_simp [hh0]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2; rw [mul_pow, sq_abs] at hsq
    exact ((hcongr.summable.sum_le_tsum S (fun _ _ ↦ by positivity)).trans_eq
      hcongr.tsum_eq).trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq
      (by field_simp [hh0]))
  have hsum_i (i : Fin 3) : Summable fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
      ((k i : ℝ) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)) :=
    summable_of_sum_le (fun _ ↦ by positivity) (hfin_sum i)
  have hu_mem : MemPeriodicSobolev (2 * Real.pi) 1 u := by
    rw [memPeriodicSobolev_iff]
    have hl2 : Summable fun k : Fin 3 → ℤ ↦ torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2 := by
      simpa using
        (memPeriodicSobolev_iff _ _ _).1 (memPeriodicSobolev_zero_order Real.two_pi_pos u)
    refine (hl2.add ((((hsum_i 0).add (hsum_i 1)).add (hsum_i 2)).mul_left
      ((2 * Real.pi) ^ 3)⁻¹)).congr fun k ↦ ?_
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    rw [pow_one, periodicFreqSq_def, Fin.sum_univ_three]
    simp only [mul_div_cancel_left₀ _ hpi]; field_simp [hpi]
  let U : H1Torus := ⟨u, hu_mem⟩
  refine ⟨U, PeriodicSobolev.toL2_apply U, fun i ↦ ?_, fun i w ↦ by
    simpa only [PeriodicSobolev.toL2_apply] using
      (tendsto_finDiffL2_strong i U).inner (tendsto_const_nhds (x := w))⟩
  have hcongr : HasSum (fun k : Fin 3 → ℤ ↦ (2 * Real.pi) ^ 3 *
      ((k i : ℝ) ^ 2 * (torusCosCoeff u k ^ 2 + torusSinCoeff u k ^ 2)))
      (‖PeriodicSobolev.toL2 (partialDeriv i U)‖ ^ 2) :=
    (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos
      (PeriodicSobolev.toL2 (partialDeriv i U))).congr_fun fun k ↦ by
      rw [PeriodicSobolev.toL2_apply, torusCosCoeff_partialDeriv, torusSinCoeff_partialDeriv]
      change _ = (2 * Real.pi) ^ 3 * ((-(k i : ℝ) * torusSinCoeff u k) ^ 2 +
        ((k i : ℝ) * torusCosCoeff u k) ^ 2); ring
  nlinarith [hcongr.tsum_eq ▸ (hsum_i i).tsum_le_of_sum_le (hfin_sum i),
    norm_nonneg (PeriodicSobolev.toL2 (partialDeriv i U)), hK0 i]

/-- Repaired $H^1$ sufficiency on $\mathbb{T}^3$: uniform $O(|h|)$ bounds in all three coordinate
directions imply $u \in H^1(\mathbb{T}^3)$, $\|\partial_i u\|_{L^2} \le K_i$, and $L^2$
convergence of the difference quotients. -/
theorem memH1_of_forall_norm_finDiffL2_le (u : L2Torus) (K : Fin 3 → ℝ)
    (hbd : ∀ i : Fin 3, ∀ h : ℝ, ‖finDiffL2 i h u‖ ≤ K i * |h|) :
    ∃ U : H1Torus,
      PeriodicSobolev.toL2 U = u ∧
      (∀ i : Fin 3, ‖PeriodicSobolev.toL2 (partialDeriv i U)‖ ≤ K i) ∧
      (∀ i : Fin 3, ∀ w : L2Torus,
        Tendsto (fun h : ℝ ↦ ⟪h⁻¹ • finDiffL2 i h u, w⟫_ℝ) (𝓝[≠] 0)
          (𝓝 ⟪PeriodicSobolev.toL2 (partialDeriv i U), w⟫_ℝ)) :=
  memH1_of_frequently_norm_finDiffL2_le u K fun i ↦
    Eventually.frequently (Eventually.of_forall fun h ↦ hbd i h)

/-- Directional $W^{1,p}$ difference-quotient sufficiency for $1 < p < \infty$ on any open domain:
if $u$ is locally integrable on $\Omega$ and its directional difference quotients are frequently
bounded in $L^p(S)$ by $C$ on every compact $S \subseteq \Omega$, then $u$ has a weak directional
derivative $g \in L^p(\Omega)$ with $\|g\|_{L^p(\Omega)} \le C$. -/
theorem exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le_of_lt_top
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]
    [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Omega : TopologicalSpace.Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u : E → ℝ} (hu : LocallyIntegrableOn u Omega μ) (v : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ S ⊆ (Omega : Set E), IsCompact S → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      eLpNorm (fun x ↦ t⁻¹ * (u (x + t • v) - u x)) p (μ.restrict S) ≤ ENNReal.ofReal C) :
    ∃ g : Lp ℝ p (μ.restrict Omega), ‖g‖ ≤ C ∧ TauCeti.HasWeakLineDerivOn μ Omega u g v := by
  let q : ℝ≥0∞ := p.conjExponent
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  have hq_ge : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hsf : SigmaFinite (μ.restrict (Omega : Set E)) := inferInstance
  refine TauCeti.exists_norm_le_hasWeakLineDerivOn_of_abs_integral_lineDeriv_mul_le_eLpNorm
    hq1 hq_top hu v hC fun φ ↦ ?_
  let S : Set E := tsupport (φ : E → ℝ); have hS : IsCompact S := φ.hasCompactSupport
  obtain ⟨w, hw, hwadd⟩ := hu.exists_integrable_eqOn_add_of_isCompact Omega.isOpen
    hS φ.tsupport_subset
  have hwS : EqOn w u S := fun x hx ↦ by simpa using hwadd.self_of_nhds x hx
  have hwt := (show Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) from by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v).eventually hwadd
  have hlim := (TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hu φ v).abs
  rw [abs_neg] at hlim
  refine le_of_tendsto_of_frequently hlim
    (((hbound S φ.tsupport_subset hS).and_eventually (nhdsWithin_le_nhds hwt)).mono
      fun t ⟨ht, htw⟩ ↦ ?_)
  let D : E → ℝ := fun x ↦ t⁻¹ * (w (x + t • v) - w x)
  have hD : ∀ x ∈ S, t⁻¹ * (u (x + t • v) - u x) = D x := fun x hx ↦ by
    simp only [D, htw x hx, hwS hx]
  have hDmeas : AEStronglyMeasurable D μ := aestronglyMeasurable_const.mul
    ((hw.comp_add_right (t • v)).aestronglyMeasurable.sub hw.aestronglyMeasurable)
  have hint : ∫ x, t⁻¹ * (u (x + t • v) - u x) * φ x ∂μ = ∫ x in S, D x * φ x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport hx]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [hD x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hHolder : ‖∫ x in S, D x * φ x ∂μ‖ₑ ≤ ENNReal.ofReal C * eLpNorm (φ : E → ℝ) q μ := by
    have hht : ENNReal.HolderTriple p q 1 := ⟨by rw [hpq.inv_add_inv_eq_one, inv_one]⟩
    calc ‖∫ x in S, D x * φ x ∂μ‖ₑ ≤ eLpNorm (fun x ↦ D x * φ x) 1 (μ.restrict S) :=
          (eNorm_integral_le_lintegral_eNorm _).trans_eq
            (eLpNorm_one_eq_lintegral_eNorm (hDmeas.restrict.mul φ.aestronglyMeasurable)).symm
      _ ≤ eLpNorm D p (μ.restrict S) * eLpNorm (φ : E → ℝ) q (μ.restrict S) := by
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1) (· * ·) 1
            continuous_mul hDmeas.restrict φ.aestronglyMeasurable
            (Eventually.of_forall fun _ ↦ by simp)
      _ ≤ ENNReal.ofReal C * eLpNorm (φ : E → ℝ) q μ := mul_le_mul'
          ((eLpNorm_congr_ae (ae_restrict_of_forall_mem hS.measurableSet hD)).symm.trans_le ht)
          (eLpNorm_restrict_le _ _ _ _)
  rw [hint, ← Real.norm_eq_abs, ← toReal_eNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).eLpNorm_ne_top) hHolder

private lemma inner_withLp_single (v : Fin 3 → ℝ) (i : Fin 3) :
    ⟪WithLp.toLp 2 v, (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i⟫_ℝ = v i := by
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [EuclideanSpace.single, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [EuclideanSpace.single]

private lemma w1p_assemble_from_coordinate_weakDeriv
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (K : Fin 3 → ℝ) (hK0 : ∀ i : Fin 3, 0 ≤ K i)
    (hg : ∀ i : Fin 3, ∃ g : Lp ℝ p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))),
      ‖g‖ ≤ K i ∧
        TauCeti.HasWeakLineDerivOn volume Omega u g (EuclideanSpace.single i (1 : ℝ))) :
    ∃ U : TauCeti.W1p volume Omega p,
      TauCeti.W1p.value U =ᵐ[volume.restrict Omega] u ∧
      (∀ i : Fin 3, eLpNorm (fun x ↦ TauCeti.W1p.gradient U x i) p (volume.restrict Omega) ≤
        ENNReal.ofReal (K i)) ∧
      ‖TauCeti.W1p.gradient U‖ ≤ ∑ i : Fin 3, K i := by
  choose g hg_norm hg_deriv using hg
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ g i x
  let D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x ↦ innerSL ℝ (G x)
  have hG_eq : G = fun x ↦ ∑ i : Fin 3, g i x • EuclideanSpace.single i (1 : ℝ) := by
    ext x j; rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [G, EuclideanSpace.single, PiLp.single_apply]
  have hterm_mem (i : Fin 3) : MemLp (fun x ↦ g i x • EuclideanSpace.single i (1 : ℝ)) p
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (Lp.memLp (g i)).of_le ((continuous_id.smul (continuous_const : Continuous fun _ : ℝ ↦
      EuclideanSpace.single i (1 : ℝ))).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (g i))) (Eventually.of_forall fun x ↦ by
        rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one])
  have hG_mem : MemLp G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [hG_eq]; exact memLp_finsetSum' Finset.univ fun i _ ↦ hterm_mem i
  have hD_mem : MemLp D p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
    hG_mem.of_le ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))).continuous.comp_aestronglyMeasurable
      hG_mem.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by simp [D])
  have hWeak : TauCeti.HasWeakFDerivOn volume Omega u D := by
    refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out))
      fun i ↦ ?_
    have heq : (fun x ↦ D x ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) = g i :=
      funext fun x ↦ (innerSL_apply_apply ℝ (G x) _).trans (inner_withLp_single _ i)
    rw [heq, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; exact hg_deriv i
  obtain ⟨U, hUval, hUgrad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hu hD_mem hWeak
  have hUgrad_G : TauCeti.W1p.gradient U =ᵐ[volume.restrict Omega] G := hUgrad.mono fun x hx ↦ by
    rw [hx]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm_apply_apply (G x)
  refine ⟨U, hUval, fun i ↦ ?_, ?_⟩
  · have hcoord : (fun x ↦ TauCeti.W1p.gradient U x i) =ᵐ[volume.restrict Omega] g i :=
      hUgrad_G.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [eLpNorm_congr_ae hcoord, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (g i)), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal (hg_norm i)
  · have hnorm_pt (x : EuclideanSpace ℝ (Fin 3)) : ‖G x‖ ≤ ∑ i : Fin 3, ‖g i x‖ := by
      rw [hG_eq]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one])
    have hgrad_le : eLpNorm (TauCeti.W1p.gradient U : _ → EuclideanSpace ℝ (Fin 3)) p
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) ≤
        ∑ i : Fin 3, ENNReal.ofReal ‖g i‖ := calc
      _ = eLpNorm G p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
          eLpNorm_congr_ae hUgrad_G
      _ ≤ eLpNorm (∑ i : Fin 3, fun x ↦ ‖g i x‖) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) :=
          eLpNorm_mono_ae hG_mem.aestronglyMeasurable (Eventually.of_forall fun x ↦
            (hnorm_pt x).trans_eq (Eq.symm (by rw [Finset.sum_apply, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)])))
      _ ≤ ∑ i : Fin 3, eLpNorm (fun x ↦ ‖g i x‖) p
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) := eLpNorm_sum_le Fact.out
      _ = ∑ i : Fin 3, ENNReal.ofReal ‖g i‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [eLpNorm_norm _ (Lp.aestronglyMeasurable (g i)),
            ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (g i)), ← Lp.norm_def]
    rw [Lp.norm_def, ← ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hK0 i)]
    refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgrad_le.trans ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hK0 i)]
    exact Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal (hg_norm i)

/-- $W^{1,p}$ sufficiency on open domains $\Omega \subseteq \mathbb{R}^3$ for $1 < p < \infty$:
frequent uniform $L^p$-bounds on all three coordinate difference quotients yield
$U \in W^{1,p}(\Omega)$ with $\|\partial_i U\|_{L^p(\Omega)} \le K_i$. -/
theorem w1p_of_frequently_eLpNorm_finDiff_le
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u p (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (K : Fin 3 → ℝ) (hK0 : ∀ i : Fin 3, 0 ≤ K i)
    (hbound : ∀ i : Fin 3, ∀ S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3))), IsCompact S →
      ∃ᶠ h in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x ↦ h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) p
          (volume.restrict S) ≤ ENNReal.ofReal (K i)) :
    ∃ U : TauCeti.W1p volume Omega p,
      TauCeti.W1p.value U =ᵐ[volume.restrict Omega] u ∧
      (∀ i : Fin 3, eLpNorm (fun x ↦ TauCeti.W1p.gradient U x i) p (volume.restrict Omega) ≤
        ENNReal.ofReal (K i)) := by
  have hu_loc : LocallyIntegrableOn u Omega volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable Fact.out)
  obtain ⟨U, hUval, hUcoord, _⟩ := w1p_assemble_from_coordinate_weakDeriv hu K hK0 fun i ↦
    exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le_of_lt_top
      hp1 hp_top hu_loc (EuclideanSpace.single i (1 : ℝ)) (hK0 i) (hbound i)
  exact ⟨U, hUval, hUcoord⟩

/-- $W^{1,2}$ ($H^1$) sufficiency on open domains $\Omega \subseteq \mathbb{R}^3$ via
`TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le`. -/
theorem w1p_two_of_frequently_eLpNorm_finDiff_le
    {Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemLp u 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
    (K : Fin 3 → ℝ) (hK0 : ∀ i : Fin 3, 0 ≤ K i)
    (hbound : ∀ i : Fin 3, ∀ S ⊆ (Omega : Set (EuclideanSpace ℝ (Fin 3))), IsCompact S →
      ∃ᶠ h in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x ↦ h⁻¹ * (u (x + h • EuclideanSpace.single i (1 : ℝ)) - u x)) 2
          (volume.restrict S) ≤ ENNReal.ofReal (K i)) :
    ∃ U : TauCeti.W1p volume Omega 2,
      TauCeti.W1p.value U =ᵐ[volume.restrict Omega] u ∧
      (∀ i : Fin 3, eLpNorm (fun x ↦ TauCeti.W1p.gradient U x i) 2 (volume.restrict Omega) ≤
        ENNReal.ofReal (K i)) ∧
      ‖TauCeti.W1p.gradient U‖ ≤ ∑ i : Fin 3, K i := by
  have hu_loc : LocallyIntegrableOn u Omega volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable (by norm_num))
  exact w1p_assemble_from_coordinate_weakDeriv hu K hK0 fun i ↦
    TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le
      hu_loc (EuclideanSpace.single i (1 : ℝ)) (hK0 i) (hbound i)

/-! #### $H^{-1}$ Estimate -/

/-- Pairing estimate for finite differences against $H^1(\mathbb{T}^3)$ test functions:
$|\langle \Delta_h^i f, \varphi \rangle_{L^2}| \le
|h| \, \|f\|_{L^2} \, \|\partial_i \varphi\|_{L^2}$. -/
theorem abs_inner_finDiffL2_le (i : Fin 3) (h : ℝ) (f : L2Torus) (φ : H1Torus) :
    |⟪finDiffL2 i h f, PeriodicSobolev.toL2 φ⟫_ℝ| ≤
      |h| * ‖f‖ * ‖PeriodicSobolev.toL2 (partialDeriv i φ)‖ := by
  rw [inner_finDiffL2_left]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_finDiffL2_le_of_H1 i (-h) φ) (norm_nonneg f)).trans_eq ?_)
  rw [abs_neg]; ring

/-- $H^{-1}$ estimate on $\mathbb{T}^3$: $\|\Delta_h^i f\|_{H^{-1}} \le |h| \, \|f\|_{L^2}$. -/
theorem norm_finDiffHMinus1_le (i : Fin 3) (h : ℝ) (f : L2Torus) :
    ‖l2ToHMinus1 (finDiffL2 i h f)‖ ≤ |h| * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg h) (norm_nonneg f))
    fun φ ↦ ?_
  rw [l2ToHMinus1_apply, Real.norm_eq_abs, inner_finDiffL2_left]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (norm_finDiffL2_le_zeroMean i (-h) φ) (norm_nonneg f)).trans_eq ?_)
  rw [abs_neg]; ring

/-! ### 3. Uniform Convergence of Mollification of Lipschitz Functions -/

/-- A standard mollifier is continuous on $\mathbb{R}$. -/
theorem IsStandardMollifier.continuous {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) :
    Continuous φ := (isStandardMollifier_iff φ).1 hφ |>.1.continuous

/-- A standard mollifier has compact support (contained in $[-1, 1]$). -/
theorem IsStandardMollifier.hasCompactSupport {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) :
    HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (((isStandardMollifier_iff φ).1 hφ).2.2.1.trans Ioo_subset_Icc_self)

/-- A standard mollifier is integrable on $\mathbb{R}$. -/
theorem IsStandardMollifier.integrable {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) : Integrable φ :=
  hφ.continuous.integrable_of_hasCompactSupport hφ.hasCompactSupport

/-- First moment integrability $\int_{\mathbb{R}} |y| \varphi(y)\,dy < \infty$ for any standard
mollifier. -/
theorem integrable_abs_mul_mollifier {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) :
    Integrable (fun y : ℝ ↦ |y| * φ y) :=
  (continuous_abs.mul hφ.continuous).integrable_of_hasCompactSupport hφ.hasCompactSupport.mul_left

/-- Nonnegativity of $C_\varphi := \int_{\mathbb{R}} |y| \varphi(y)\,dy$. -/
theorem integral_abs_mul_mollifier_nonneg {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) :
    0 ≤ ∫ y : ℝ, |y| * φ y :=
  integral_nonneg fun y ↦ mul_nonneg (abs_nonneg y) (((isStandardMollifier_iff φ).1 hφ).2.1 y)

/-- Upper bound $C_\varphi := \int_{\mathbb{R}} |y| \varphi(y)\,dy \le 1$. -/
theorem integral_abs_mul_mollifier_le_one {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) :
    ∫ y : ℝ, |y| * φ y ≤ 1 := by
  have hpt : ∀ y : ℝ, |y| * φ y ≤ φ y := fun y ↦ by
    by_cases hy : y ∈ Function.support φ
    · have hy_mem := ((isStandardMollifier_iff φ).1 hφ).2.2.1 hy
      exact mul_le_of_le_one_left (((isStandardMollifier_iff φ).1 hφ).2.1 y)
        (abs_le.2 ⟨hy_mem.1.le, hy_mem.2.le⟩)
    · rw [Function.notMem_support.1 hy, mul_zero]
  exact (integral_mono (integrable_abs_mul_mollifier hφ) hφ.integrable hpt).trans_eq
    ((isStandardMollifier_iff φ).1 hφ).2.2.2

/-- Compact support of the $\varepsilon$-scaled mollifier $\varphi_\varepsilon$. -/
theorem hasCompactSupport_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollifierScale φ ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) ?_
  intro y hy; rw [Function.mem_support, mollifierScale_apply, mul_ne_zero_iff] at hy
  have hmem : y / ε ∈ Ioo (-1 : ℝ) 1 :=
    ((isStandardMollifier_iff φ).1 hφ).2.2.1 (Function.mem_support.2 hy.2)
  exact ⟨by linarith [(lt_div_iff₀ hε).1 hmem.1], by linarith [(div_lt_iff₀ hε).1 hmem.2]⟩

private lemma continuous_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) (ε : ℝ) :
    Continuous (mollifierScale φ ε) := by
  rw [mollifierScale_def]
  exact continuous_const.mul (hφ.continuous.comp (continuous_id.div_const ε))

/-- Integrability of the $\varepsilon$-scaled mollifier $\varphi_\varepsilon$. -/
theorem integrable_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) : Integrable (mollifierScale φ ε) :=
  (continuous_mollifierScale hφ ε).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierScale hφ hε)

/-- Normalization of the $\varepsilon$-scaled mollifier:
$\int_{\mathbb{R}} \varphi_\varepsilon(y)\,dy = 1$ for $\varepsilon > 0$. -/
theorem integral_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) : ∫ y : ℝ, mollifierScale φ ε y = 1 := by
  simp_rw [mollifierScale_apply, div_eq_inv_mul]
  rw [integral_const_mul, Measure.integral_comp_mul_left φ ε⁻¹]
  simp only [abs_of_pos hε, inv_inv, smul_eq_mul,
    ((isStandardMollifier_iff φ).1 hφ).2.2.2, mul_one, inv_mul_cancel₀ hε.ne']

/-- Integrability of $y \mapsto f(x - y) \varphi_\varepsilon(y)$ for continuous $f$. -/
theorem integrable_comp_sub_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ f (x - y) * mollifierScale φ ε y) :=
  ((hf.comp (continuous_const.sub continuous_id)).mul
    (continuous_mollifierScale hφ ε)).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifierScale hφ hε).mul_left

/-- Uniform convergence of mollification of Lipschitz functions:
$|(f - f * \varphi_\varepsilon)(x)| \le \left(\int |y| \varphi(y)\,dy\right) \mathrm{Lip}(f) \,
\varepsilon$ for all $x \in \mathbb{R}$ and $\varepsilon > 0$. -/
theorem abs_sub_mollify_le {φ f : ℝ → ℝ} {K : ℝ≥0} (hφ : IsStandardMollifier φ)
    (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |f x - ∫ y : ℝ, f (x - y) * mollifierScale φ ε y| ≤
      (∫ y : ℝ, |y| * φ y) * (K : ℝ) * ε := by
  have hconst_int := (integrable_mollifierScale hφ hε).const_mul (f x)
  have hf_int := integrable_comp_sub_mul_mollifierScale hφ hf.continuous hε x
  have hdiff_eq : f x - ∫ y : ℝ, f (x - y) * mollifierScale φ ε y =
      ∫ y : ℝ, (f x - f (x - y)) * mollifierScale φ ε y := by
    rw [show f x - ∫ y : ℝ, f (x - y) * mollifierScale φ ε y =
        (∫ y : ℝ, f x * mollifierScale φ ε y) - ∫ y : ℝ, f (x - y) * mollifierScale φ ε y by
        rw [integral_const_mul, integral_mollifierScale hφ hε, mul_one],
      ← integral_sub hconst_int hf_int]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hbound_int : Integrable (fun y : ℝ ↦ (K : ℝ) * |y| * mollifierScale φ ε y) :=
    ((continuous_const.mul continuous_abs).mul
      (continuous_mollifierScale hφ ε)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hφ hε).mul_left
  have hpt (y : ℝ) : ‖(f x - f (x - y)) * mollifierScale φ ε y‖ ≤
      (K : ℝ) * |y| * mollifierScale φ ε y := by
    have hm_nn : 0 ≤ mollifierScale φ ε y := mollifierScale_apply φ ε y ▸
      mul_nonneg (inv_nonneg.2 hε.le) (((isStandardMollifier_iff φ).1 hφ).2.1 _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm_nn]
    refine mul_le_mul_of_nonneg_right ?_ hm_nn
    simpa [Real.dist_eq, sub_sub_cancel] using hf.dist_le_mul x (x - y)
  have hrescale : ∫ y : ℝ, (K : ℝ) * |y| * mollifierScale φ ε y =
      (∫ z : ℝ, |z| * φ z) * (K : ℝ) * ε := by
    simp_rw [mollifierScale_apply, div_eq_inv_mul]
    have hc : ∫ y : ℝ, |y| * φ (ε⁻¹ * y) = ε * (ε * ∫ z : ℝ, |z| * φ z) := by
      have hsub : (fun y : ℝ ↦ |y| * φ (ε⁻¹ * y)) = fun y ↦ |ε * (ε⁻¹ * y)| * φ (ε⁻¹ * y) :=
        funext fun y ↦ by rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
      rw [hsub, Measure.integral_comp_mul_left (fun z : ℝ ↦ |ε * z| * φ z) ε⁻¹]
      simp only [abs_of_pos hε, inv_inv, smul_eq_mul, abs_mul, mul_assoc, integral_const_mul]
    rw [show (fun y : ℝ ↦ (K : ℝ) * |y| * (ε⁻¹ * φ (ε⁻¹ * y))) =
        fun y ↦ ((K : ℝ) * ε⁻¹) * (|y| * φ (ε⁻¹ * y)) from funext fun _ ↦ by ring,
      integral_const_mul, hc, mul_assoc (K : ℝ) ε⁻¹, ← mul_assoc ε⁻¹ ε,
      inv_mul_cancel₀ hε.ne']; ring
  rw [hdiff_eq, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hconst_int.sub hf_int).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [Pi.sub_apply]; ring)).norm hbound_int hpt).trans_eq hrescale)

end Papers.arxiv_2301_07611
