module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import Papers.arxiv_2312_15775.SobolevGreen

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2312_15775.DomainDensity
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Free Momentum Operator, Green's Kernel, and Fourier Diagonalization

Formalization of the free momentum operator $\mathfrak{D} = i\,\mathrm{d}/\mathrm{d}x$ on
$H^1(\mathbb{R}) \subseteq L^2(\mathbb{R}; \mathbb{C})$ from Section 2 of `arXiv:2312.15775v1`:
Green's kernel $g_z(x)$, Young convolution resolvent, self-adjointness, Bochner–Plancherel unitary
equivalence with multiplication by $-\xi$, and purely absolutely continuous spectrum equal to
$\mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2312.15775».freeMomentum`, `Papers.«arxiv-2312.15775».freeGreen`,
  `Papers.«arxiv-2312.15775».freeGreenLp`, `Papers.«arxiv-2312.15775».freeResolventCLM`,
  `Papers.«arxiv-2312.15775».freeResolventCLM_realRep_zero`.
* `Papers.«arxiv-2312.15775».isSelfAdjoint_freeMomentum`,
  `Papers.«arxiv-2312.15775».freeMomentum_subInv_eq`,
  `Papers.«arxiv-2312.15775».unitaryConj_bochnerPlancherel_freeMomentum`,
  `Papers.«arxiv-2312.15775».spectrum_freeMomentum_eq_real`,
  `Papers.«arxiv-2312.15775».isPurelyAbsolutelyContinuousOn_realSpectralPVM_freeMomentum`.

## Source correspondence

* Formalizes `paper_DN_en_05.tex` (`arXiv:2312.15775v1`, Section 2,
  lines 110–131): equations `(2.1)`, `(2.2)`, and `(2.3)`.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Convolution ENNReal FourierTransform InnerProductSpace Interval Topology LinearPMap

private lemma star_cexp_neg_I_mul_ofReal (z : ℂ) (x : ℝ) :
    star (Complex.exp (-I * star z * (x : ℂ))) = Complex.exp (-I * z * ((-x : ℝ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, Complex.ofReal_neg]
  rw [← Complex.star_def, star_star]; ring

private lemma continuous_mul_cexp_neg_I (c z : ℂ) :
    Continuous fun t : ℝ ↦ c * Complex.exp (-I * z * (t : ℂ)) := by fun_prop

private lemma realSpectralPVM_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (h : A = B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    A.realSpectralPVM hA = B.realSpectralPVM hB := by subst h; rfl

/-! ### Free momentum operator `freeMomentum` and free Green's function `freeGreen` -/

section FreeMomentum

/-- The free momentum operator `D ψ = i ψ'` on `L²(ℝ; ℂ)` with domain `H¹(ℝ)`. -/
@[expose] def freeMomentum : L2Real →ₗ.[ℂ] L2Real := ⟨h1RealSubmodule, I • realWeakDeriv⟩

/-- Domain equality `freeMomentum.domain = h1RealSubmodule`. -/
theorem freeMomentum_domain_eq : freeMomentum.domain = h1RealSubmodule := by rfl

@[simp, grind =] theorem mem_freeMomentum_domain_iff {ψ : L2Real} :
    ψ ∈ freeMomentum.domain ↔ ψ ∈ h1RealSubmodule := Iff.rfl

@[simp, grind =] theorem freeMomentum_apply (ψ : freeMomentum.domain) :
    freeMomentum ψ = I • realWeakDeriv ψ := by rfl

/-- Evaluation of `freeMomentum` on an element of `h1RealSubmodule`. -/
theorem freeMomentum_apply_mk {ψ : L2Real} (h : ψ ∈ h1RealSubmodule) :
    freeMomentum ⟨ψ, h⟩ = I • realWeakDeriv ⟨ψ, h⟩ := by rfl

/-- The domain of `freeMomentum` is dense in `L²(ℝ; ℂ)`. -/
theorem dense_freeMomentum_domain : Dense (freeMomentum.domain : Set L2Real) :=
  dense_h1RealSubmodule

/-- `freeMomentum` is formally symmetric on `H¹(ℝ)`. -/
theorem isFormalAdjoint_freeMomentum : freeMomentum.IsFormalAdjoint freeMomentum := fun ψ φ ↦ by
  rw [freeMomentum_apply, freeMomentum_apply]; exact (sub_eq_zero.1 (greenFormulaReal φ ψ)).symm

/-- The free Green's function `g_z(x) = i sign(Im z) θ(-x Im z) exp(-i z x)` for `freeMomentum`,
totalized to `0` on `z.im = 0`. -/
@[expose] def freeGreen (z : ℂ) (x : ℝ) : ℂ :=
  if 0 < z.im then (if x < 0 then I * Complex.exp (-I * z * x) else 0)
  else if z.im < 0 then (if 0 < x then -I * Complex.exp (-I * z * x) else 0) else 0

/-- Definitional unfolding of `freeGreen`. -/
theorem freeGreen_def (z : ℂ) (x : ℝ) : freeGreen z x =
    if 0 < z.im then (if x < 0 then I * Complex.exp (-I * z * x) else 0)
    else if z.im < 0 then (if 0 < x then -I * Complex.exp (-I * z * x) else 0) else 0 := rfl

@[simp, grind =] theorem freeGreen_apply_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    freeGreen z x = if x < 0 then I * Complex.exp (-I * z * x) else 0 := by simp [freeGreen_def, hz]

@[simp, grind =] theorem freeGreen_apply_neg {z : ℂ} (hz : z.im < 0) (x : ℝ) :
    freeGreen z x = if 0 < x then -I * Complex.exp (-I * z * x) else 0 := by
  simp [freeGreen_def, hz, not_lt.2 hz.le]

@[simp, grind =] theorem freeGreen_apply_im_eq_zero {z : ℂ} (hz : z.im = 0) (x : ℝ) :
    freeGreen z x = 0 := by simp [freeGreen_def, hz]

private lemma measurable_freeGreen (z : ℂ) : Measurable (freeGreen z) := by
  unfold freeGreen; split_ifs; all_goals first
    | exact Measurable.ite (by measurability) (measurable_const.mul
        (Complex.continuous_exp.measurable.comp (by fun_prop))) measurable_const
    | exact measurable_const

private lemma integrable_freeGreen_norm_pow (z : ℂ) (n : ℕ) (hn : n = 1 ∨ n = 2) :
    Integrable (fun x : ℝ ↦ ‖freeGreen z x‖ ^ n) volume ∧
      ∫ x : ℝ, ‖freeGreen z x‖ ^ n = ((n : ℝ) * |z.im|)⁻¹ := by
  have hpos_n : (0 : ℝ) < n := by rcases hn with rfl | rfl <;> norm_num
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl <;> decide
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · have hfn : (fun x : ℝ ↦ ‖freeGreen z x‖ ^ n) =
        (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (((n : ℝ) * z.im) * x)) := funext fun x ↦ by
      rw [freeGreen_apply_neg hz]; by_cases hx : 0 < x
      · simp [hx, Complex.norm_exp, ← Real.exp_nat_mul]; ring_nf
      · simp [hx, zero_pow hn0]
    rw [hfn, abs_of_neg hz]; refine ⟨(integrableOn_exp_mul_Ioi
      (mul_neg_of_pos_of_neg hpos_n hz) 0).integrable_indicator measurableSet_Ioi, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Ioi,
      integral_exp_mul_Ioi (mul_neg_of_pos_of_neg hpos_n hz) 0, mul_zero, Real.exp_zero]
    have hnz : (n : ℝ) * z.im ≠ 0 := mul_ne_zero hpos_n.ne' hz.ne; field_simp [hnz]
  · rw [show (fun x : ℝ ↦ ‖freeGreen z x‖ ^ n) = 0 from funext fun x ↦ by
      simp [freeGreen_apply_im_eq_zero hz, zero_pow hn0], hz]
    exact ⟨integrable_zero _ _ _, by simp⟩
  · have hfn : (fun x : ℝ ↦ ‖freeGreen z x‖ ^ n) =
        (Iio (0 : ℝ)).indicator (fun x ↦ Real.exp (((n : ℝ) * z.im) * x)) := funext fun x ↦ by
      rw [freeGreen_apply_pos hz]; by_cases hx : x < 0
      · simp [hx, Complex.norm_exp, ← Real.exp_nat_mul]; ring_nf
      · simp [hx, zero_pow hn0]
    rw [hfn, abs_of_pos hz]; refine ⟨(integrableOn_exp_mul_Iic (mul_pos hpos_n hz) 0).mono_set
      Iio_subset_Iic_self |>.integrable_indicator measurableSet_Iio, ?_⟩
    rw [MeasureTheory.integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
      integral_exp_mul_Iic (mul_pos hpos_n hz) 0, mul_zero, Real.exp_zero, one_div]

private lemma eLpNorm_freeGreen_one (z : ℂ) : eLpNorm (freeGreen z) 1 volume =
    ENNReal.ofReal |z.im|⁻¹ := by
  have h1 := integrable_freeGreen_norm_pow z 1 (Or.inl rfl)
  simp only [pow_one, Nat.cast_one, one_mul] at h1
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_freeGreen z).aestronglyMeasurable]
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal h1.1 (.of_forall fun _ ↦ norm_nonneg _), h1.2]

/-- `freeGreen z` belongs to `L¹(ℝ; ℂ)` for every `z : ℂ` (vanishing when `z.im = 0`). -/
theorem integrable_freeGreen (z : ℂ) : Integrable (freeGreen z) volume :=
  (integrable_norm_iff (measurable_freeGreen z).aestronglyMeasurable).1 <| by
    simpa only [pow_one] using (integrable_freeGreen_norm_pow z 1 (Or.inl rfl)).1

/-- For every `z : ℂ`, `freeGreen z` belongs to `L²(ℝ; ℂ)` (vanishing when `z.im = 0`). -/
theorem memLp_freeGreen (z : ℂ) : MemLp (freeGreen z) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (measurable_freeGreen z).aestronglyMeasurable).2
    (integrable_freeGreen_norm_pow z 2 (Or.inr rfl)).1

/-- The free Green's function `g_z` viewed as an element of `L²(ℝ; ℂ)`. -/
def freeGreenLp (z : ℂ) : L2Real := (memLp_freeGreen z).toLp (freeGreen z)

/-- `freeGreenLp z` agrees almost everywhere with `freeGreen z`. -/
theorem coeFn_freeGreenLp (z : ℂ) : (freeGreenLp z : ℝ → ℂ) =ᵐ[volume] freeGreen z :=
  (memLp_freeGreen z).coeFn_toLp

/-- Exact `L²` norm of `freeGreenLp z`: `‖g_z‖_{L²} = 1 / √(2 |Im z|)` for nonreal `z`. -/
theorem norm_freeGreen_eq {z : ℂ} (hz : z.im ≠ 0) :
    ‖freeGreenLp z‖ = 1 / Real.sqrt (2 * |z.im|) := by
  have h1 : ((‖freeGreenLp z‖ ^ 2 : ℝ) : ℂ) = ∫ x : ℝ, ((‖freeGreen z x‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖freeGreenLp z‖ ^ 2 : ℝ) : ℂ) = ⟪freeGreenLp z, freeGreenLp z⟫_ℂ by
        simp [inner_self_eq_norm_sq_to_K], L2.inner_def]
    exact MeasureTheory.integral_congr_ae ((coeFn_freeGreenLp z).mono fun x hx ↦ by
      simp [hx, inner_self_eq_norm_sq_to_K])
  rw [integral_complex_ofReal] at h1
  have hsq : ∫ x : ℝ, ‖freeGreen z x‖ ^ 2 = (2 * |z.im|)⁻¹ := by
    rcases hz.lt_or_gt with hneg | hpos
    · have hfn : (fun x : ℝ ↦ ‖freeGreen z x‖ ^ 2) =
          (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp ((2 * z.im) * x)) := funext fun x ↦ by
        rw [freeGreen_apply_neg hneg]; by_cases hx : 0 < x
        · simp [hx, Complex.norm_exp, ← Real.exp_nat_mul]; ring_nf
        · simp [hx]
      rw [hfn, abs_of_neg hneg, MeasureTheory.integral_indicator measurableSet_Ioi,
        integral_exp_mul_Ioi (mul_neg_of_pos_of_neg two_pos hneg) 0, mul_zero, Real.exp_zero]
      have hnz : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero hneg.ne
      field_simp [hnz]
    · have hfn : (fun x : ℝ ↦ ‖freeGreen z x‖ ^ 2) =
          (Iio (0 : ℝ)).indicator (fun x ↦ Real.exp ((2 * z.im) * x)) := funext fun x ↦ by
        rw [freeGreen_apply_pos hpos]; by_cases hx : x < 0
        · simp [hx, Complex.norm_exp, ← Real.exp_nat_mul]; ring_nf
        · simp [hx]
      rw [hfn, abs_of_pos hpos, MeasureTheory.integral_indicator measurableSet_Iio,
        ← integral_Iic_eq_integral_Iio, integral_exp_mul_Iic (mul_pos two_pos hpos) 0, mul_zero,
        Real.exp_zero, one_div]
  rw [← Real.sqrt_sq (norm_nonneg _), (Complex.ofReal_inj.1 h1).trans hsq, one_div,
    Real.sqrt_inv]

/-- Left-hand limit of `freeGreen z` at `0`: `g_z(-0) = i θ(Im z)`. -/
theorem tendsto_freeGreen_nhdsLT_zero {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (freeGreen z) (𝓝[<] 0) (𝓝 (if 0 < z.im then I else 0)) := by
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, ↓reduceIte]; exact tendsto_const_nhds.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦ by
        simp [freeGreen_apply_neg hneg, not_lt.2 hx.le])
  · simp only [hpos, ↓reduceIte]
    have hlim : Tendsto (fun x : ℝ ↦ I * Complex.exp (-I * z * (x : ℂ))) (𝓝[<] 0) (𝓝 I) := by
      simpa using ((continuous_mul_cexp_neg_I I z).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦ by
      simp [freeGreen_apply_pos hpos, hx])

/-- Right-hand limit of `freeGreen z` at `0`: `g_z(+0) = -i θ(-Im z)`. -/
theorem tendsto_freeGreen_nhdsGT_zero {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (freeGreen z) (𝓝[>] 0) (𝓝 (if z.im < 0 then -I else 0)) := by
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [hneg, ↓reduceIte]
    have hlim : Tendsto (fun x : ℝ ↦ -I * Complex.exp (-I * z * (x : ℂ))) (𝓝[>] 0) (𝓝 (-I)) := by
      simpa using ((continuous_mul_cexp_neg_I (-I) z).tendsto 0).mono_left nhdsWithin_le_nhds
    exact hlim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
      simp [freeGreen_apply_neg hneg, hx])
  · simp only [not_lt.2 hpos.le, ↓reduceIte]; exact tendsto_const_nhds.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        simp [freeGreen_apply_pos hpos, not_lt.2 hx.le])

/-- Sum of one-sided traces of `freeGreen z` at `0`: `g_z(+0) + g_z(-0) = i sign(Im z)`. -/
theorem freeGreen_trace_sum {z : ℂ} (hz : z.im ≠ 0) :
    (if z.im < 0 then -I else 0) + (if 0 < z.im then I else 0) =
      I * (if 0 < z.im then 1 else -1) := by
  rcases hz.lt_or_gt with hneg | hpos
  · have h0 : ¬ 0 < z.im := not_lt.2 hneg.le; simp [hneg, h0]
  · have h0 : ¬ z.im < 0 := not_lt.2 hpos.le; simp [hpos, h0]

/-- Jump of `freeGreen z` across `0`: `g_z(+0) - g_z(-0) = -i`. -/
theorem freeGreen_trace_jump {z : ℂ} (hz : z.im ≠ 0) :
    (if z.im < 0 then -I else 0) - (if 0 < z.im then I else 0) = -I := by
  rcases hz.lt_or_gt with hneg | hpos
  · have h0 : ¬ 0 < z.im := not_lt.2 hneg.le; simp [hneg, h0]
  · have h0 : ¬ z.im < 0 := not_lt.2 hpos.le; simp [hpos, h0]

/-- Conjugate symmetry of `freeGreen`: `star (g_{star z}(x)) = g_z(-x)`. -/
theorem star_freeGreen_conj (z : ℂ) (x : ℝ) : star (freeGreen (star z) x) = freeGreen z (-x) := by
  rcases lt_trichotomy z.im 0 with hz | hz | hz
  · rw [freeGreen_apply_pos (by simp [hz] : 0 < (star z).im), freeGreen_apply_neg hz]
    by_cases hx : x < 0
    · simp only [hx, show 0 < -x by linarith, ↓reduceIte, star_mul, Complex.star_def]
      rw [Complex.conj_I, ← Complex.star_def, star_cexp_neg_I_mul_ofReal]; ring_nf
    · simp [hx, show ¬ 0 < -x by linarith]
  · simp [hz]
  · rw [freeGreen_apply_neg (by simp [hz] : (star z).im < 0), freeGreen_apply_pos hz]
    by_cases hx : 0 < x
    · simp only [hx, show -x < 0 by linarith, ↓reduceIte, star_mul, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg]; rw [← Complex.star_def, star_cexp_neg_I_mul_ofReal]; ring_nf
    · simp [hx, show ¬ -x < 0 by linarith]

/-- Sesquilinear pairing `⟪freeGreenLp (star z), h⟫_ℂ` as `∫ conj(g_{conj z}(y)) h(y) dy`. -/
theorem inner_freeGreenLp_star_eq (z : ℂ) (h : L2Real) :
    ⟪freeGreenLp (star z), h⟫_ℂ = ∫ y : ℝ, star (freeGreen (star z) y) * (h : ℝ → ℂ) y := by
  rw [← integral_mul_star_eq_inner]; exact integral_congr_ae ((coeFn_freeGreenLp (star z)).mono
    fun y hy ↦ by dsimp only; rw [hy, mul_comm])

private lemma freeGreen_hasDerivAt_off_zero {z : ℂ} (hz : z.im ≠ 0) :
    (∀ t ∈ (({0} : Set ℝ)ᶜ \ (∅ : Set ℝ)), HasDerivAt (freeGreen z) ((-I * z) * freeGreen z t) t) ∧
      ContinuousOn (freeGreen z) (Iio 0) ∧ ContinuousOn (freeGreen z) (Ioi 0) := by
  have hd (c : ℂ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * Complex.exp (-I * z * (s : ℂ)))
      ((-I * z) * (c * Complex.exp (-I * z * (t : ℂ)))) t := by
    have h0 : HasDerivAt (fun s : ℝ ↦ -I * z * (s : ℂ)) (-I * z) t :=
      ((hasDerivAt_id t).ofReal_comp.const_mul (-I * z)).congr_deriv (by simp)
    simpa [mul_left_comm, mul_comm] using h0.cexp.const_mul c
  refine ⟨fun t ⟨ht0, _⟩ ↦ ?_, ?_, ?_⟩
  · have ht0' : t ≠ 0 := mem_compl_singleton_iff.1 ht0
    rcases hz.lt_or_gt with hneg | hpos <;> rcases ht0'.lt_or_gt with hlt | hgt
    · simp only [freeGreen_apply_neg hneg, not_lt.2 hlt.le, ↓reduceIte, mul_zero]; exact
        (hasDerivAt_const t 0).congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hlt)
          fun s hs ↦ by simp [freeGreen_apply_neg hneg, not_lt.2 hs.le])
    · simp only [freeGreen_apply_neg hneg, hgt, ↓reduceIte]; exact (hd (-I) t).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ by
          simp [freeGreen_apply_neg hneg, hs])
    · simp only [freeGreen_apply_pos hpos, hlt, ↓reduceIte]; exact (hd I t).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ by
          simp [freeGreen_apply_pos hpos, hs])
    · simp only [freeGreen_apply_pos hpos, not_lt.2 hgt.le, ↓reduceIte, mul_zero]; exact
        (hasDerivAt_const t 0).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hgt)
          fun s hs ↦ by simp [freeGreen_apply_pos hpos, not_lt.2 hs.le])
  all_goals rcases hz.lt_or_gt with hneg | hpos
  · exact (continuousOn_const (c := 0)).congr fun x hx ↦ by
      simp [freeGreen_apply_neg hneg, not_lt.2 (mem_Iio.1 hx).le]
  · exact (continuous_mul_cexp_neg_I I z).continuousOn.congr fun x hx ↦ by
      simp [freeGreen_apply_pos hpos, mem_Iio.1 hx]
  · exact (continuous_mul_cexp_neg_I (-I) z).continuousOn.congr fun x hx ↦ by
      simp [freeGreen_apply_neg hneg, mem_Ioi.1 hx]
  · exact (continuousOn_const (c := 0)).congr fun x hx ↦ by
      simp [freeGreen_apply_pos hpos, not_lt.2 (mem_Ioi.1 hx).le]

/-- For nonreal `z`, `freeGreenLp z` belongs to `H¹(ℝ \ {0})`. -/
theorem freeGreenLp_mem_h1Split {z : ℂ} (hz : z.im ≠ 0) : freeGreenLp z ∈ h1SplitSubmodule :=
  let h := freeGreen_hasDerivAt_off_zero hz; isInH1Split_of_hasDerivAt_off_countable
    (memLp_freeGreen z) ((memLp_freeGreen z).const_mul (-I * z))
    h.2.1 h.2.2 countable_empty h.1

/-- Weak derivative of `freeGreenLp z` on `ℝ \ {0}`: `g_z' = (-i z) g_z`. -/
theorem splitWeakDeriv_freeGreenLp {z : ℂ} (hz : z.im ≠ 0) :
    splitWeakDeriv ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ = (-I * z) • freeGreenLp z := by
  have h := freeGreen_hasDerivAt_off_zero hz; refine (splitWeakDeriv_of_hasDerivAt_off_countable
    (memLp_freeGreen z) ((memLp_freeGreen z).const_mul (-I * z)) h.2.1 h.2.2
    countable_empty h.1).trans (Lp.ext ?_)
  filter_upwards [((memLp_freeGreen z).const_mul (-I * z)).coeFn_toLp,
    Lp.coeFn_smul (-I * z) (freeGreenLp z), coeFn_freeGreenLp z] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

/-- Left trace `g_z(-0) = i θ(Im z)` of `freeGreenLp z` in `H¹(ℝ \ {0})`. -/
theorem freeGreenLp_traceMinus {z : ℂ} (hz : z.im ≠ 0) :
    splitTraceMinus ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ = if 0 < z.im then I else 0 := by
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [not_lt.2 hneg.le, ↓reduceIte]
    refine splitTraceMinus_eq_of_continuousOn_ae_eq _ (f := fun _ ↦ (0 : ℂ)) continuousOn_const ?_
    filter_upwards [ae_restrict_of_ae (coeFn_freeGreenLp z), ae_restrict_mem measurableSet_Iio]
      with t ht (hlt : t < 0); simp [ht, freeGreen_apply_neg hneg, not_lt.2 hlt.le]
  · simp only [hpos, ↓reduceIte]; rw [← show I * Complex.exp (-I * z * ((0 : ℝ) : ℂ)) = I by simp]
    refine splitTraceMinus_eq_of_continuousOn_ae_eq _
      (continuous_mul_cexp_neg_I I z).continuousOn ?_
    filter_upwards [ae_restrict_of_ae (coeFn_freeGreenLp z), ae_restrict_mem measurableSet_Iio]
      with t ht (hlt : t < 0); simp [ht, freeGreen_apply_pos hpos, hlt]

/-- Right trace `g_z(+0) = -i θ(-Im z)` of `freeGreenLp z` in `H¹(ℝ \ {0})`. -/
theorem freeGreenLp_tracePlus {z : ℂ} (hz : z.im ≠ 0) :
    splitTracePlus ⟨freeGreenLp z, freeGreenLp_mem_h1Split hz⟩ = if z.im < 0 then -I else 0 := by
  rcases hz.lt_or_gt with hneg | hpos
  · simp only [hneg, ↓reduceIte]; rw [← show -I * Complex.exp (-I * z * ((0 : ℝ) : ℂ)) = -I by simp]
    refine splitTracePlus_eq_of_continuousOn_ae_eq _
      (continuous_mul_cexp_neg_I (-I) z).continuousOn ?_
    filter_upwards [ae_restrict_of_ae (coeFn_freeGreenLp z), ae_restrict_mem measurableSet_Ioi]
      with t ht (hgt : 0 < t); simp [ht, freeGreen_apply_neg hneg, hgt]
  · simp only [not_lt.2 hpos.le, ↓reduceIte]
    refine splitTracePlus_eq_of_continuousOn_ae_eq _ (f := fun _ ↦ (0 : ℂ)) continuousOn_const ?_
    filter_upwards [ae_restrict_of_ae (coeFn_freeGreenLp z), ae_restrict_mem measurableSet_Ioi]
      with t ht (hgt : 0 < t); simp [ht, freeGreen_apply_pos hpos, not_lt.2 hgt.le]

end FreeMomentum

/-! ### Free resolvent `freeResolventCLM`, self-adjointness, and Fourier unitary equivalence -/

section FreeResolvent

/-- Integrability of `y ↦ freeGreen z (x - y) * h y` for any `h ∈ L²(ℝ; ℂ)`. -/
theorem integrable_freeGreen_sub_mul (z : ℂ) (h : L2Real) (x : ℝ) :
    Integrable (fun y : ℝ ↦ freeGreen z (x - y) * (h : ℝ → ℂ) y) volume :=
  ((memLp_freeGreen z).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume x)).integrable_mul (Lp.memLp h)

private lemma freeConv_apply (z : ℂ) (h : L2Real) (x : ℝ) :
    (freeGreen z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (h : ℝ → ℂ)) x =
      ∫ y : ℝ, freeGreen z (x - y) * (h : ℝ → ℂ) y := by
  rw [MeasureTheory.convolution_def,
    ← integral_sub_left_eq_self (fun t ↦ freeGreen z (x - t) * (h : ℝ → ℂ) t) volume x]
  congr 1; ext t; simp [sub_sub_cancel]

private lemma eLpNorm_freeConv_le (z : ℂ) (h : L2Real) :
    eLpNorm (freeGreen z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (h : ℝ → ℂ)) 2 volume ≤
      ENNReal.ofReal |z.im|⁻¹ * eLpNorm (h : ℝ → ℂ) 2 volume := by
  have hn : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by simp
  calc _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (freeGreen z) 1 volume *
          eLpNorm (h : ℝ → ℂ) 2 volume := MeasureTheory.eLpNorm_convolution_le _
        (measurable_freeGreen z).aestronglyMeasurable (Lp.aestronglyMeasurable h) one_le_two
    _ ≤ 1 * ENNReal.ofReal |z.im|⁻¹ * eLpNorm (h : ℝ → ℂ) 2 volume := by
        rw [← eLpNorm_freeGreen_one z]; gcongr
    _ = ENNReal.ofReal |z.im|⁻¹ * eLpNorm (h : ℝ → ℂ) 2 volume := by rw [one_mul]

private lemma memLp_freeConv (z : ℂ) (h : L2Real) :
    MemLp (freeGreen z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (h : ℝ → ℂ)) 2 volume :=
  memLp_iff.2 ((eLpNorm_freeConv_le z h).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top h)))

private lemma norm_freeConv_le (z : ℂ) (h : L2Real) : ‖(memLp_freeConv z h).toLp
        (freeGreen z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (h : ℝ → ℂ))‖ ≤ |z.im|⁻¹ * ‖h‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h))
    (eLpNorm_freeConv_le z h)

/-- The bounded free resolvent `(freeMomentum - z I)⁻¹` on `L²(ℝ; ℂ)`, acting by convolution with
`freeGreen z` (totalized to `0` when `z.im = 0`). -/
def freeResolventCLM (z : ℂ) : L2Real →L[ℂ] L2Real := LinearMap.mkContinuous
  { toFun := fun h ↦ (memLp_freeConv z h).toLp
      (freeGreen z ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (h : ℝ → ℂ))
    map_add' := fun h₁ h₂ ↦ Lp.ext <| by
      filter_upwards [(memLp_freeConv z (h₁ + h₂)).coeFn_toLp,
        Lp.coeFn_add ((memLp_freeConv z h₁).toLp _) ((memLp_freeConv z h₂).toLp _),
        (memLp_freeConv z h₁).coeFn_toLp, (memLp_freeConv z h₂).coeFn_toLp] with x h12 hadd h1 h2
      rw [h12, hadd, Pi.add_apply, h1, h2, freeConv_apply, freeConv_apply, freeConv_apply,
        ← integral_add (integrable_freeGreen_sub_mul z h₁ x) (integrable_freeGreen_sub_mul z h₂ x)]
      exact integral_congr_ae ((Lp.coeFn_add h₁ h₂).mono fun y hy ↦ by
        dsimp only; rw [hy, Pi.add_apply, mul_add])
    map_smul' := fun c h ↦ Lp.ext <| by
      filter_upwards [(memLp_freeConv z (c • h)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_freeConv z h).toLp _), (memLp_freeConv z h).coeFn_toLp]
        with x h1 hsmul h2
      simp only [RingHom.id_apply] at hsmul ⊢; rw [h1, hsmul, Pi.smul_apply, smul_eq_mul, h2,
        freeConv_apply, freeConv_apply, ← MeasureTheory.integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c h).mono fun y hy ↦ by
        dsimp only; rw [hy, Pi.smul_apply, smul_eq_mul]; ring) } |z.im|⁻¹ (norm_freeConv_le z)

private def freeConvPointwise (z : ℂ) (h : L2Real) (x : ℝ) : ℂ :=
  ∫ y : ℝ, freeGreen z (x - y) * (h : ℝ → ℂ) y

/-- Almost-everywhere integral representation of `freeResolventCLM z`. -/
theorem freeResolventCLM_apply_ae (z : ℂ) (h : L2Real) :
    ((freeResolventCLM z h : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : ℝ, freeGreen z (x - y) * (h : ℝ → ℂ) y :=
  (memLp_freeConv z h).coeFn_toLp.mono fun x hx ↦ hx.trans (freeConv_apply z h x)

private lemma freeResolventCLM_ae_eq_freeConvPointwise (z : ℂ) (h : L2Real) :
    ((freeResolventCLM z h : L2Real) : ℝ → ℂ) =ᵐ[volume] freeConvPointwise z h :=
  freeResolventCLM_apply_ae z h

/-- Sharp `L²` operator-norm bound `‖freeResolventCLM z‖ ≤ |z.im|⁻¹` for nonreal `z`. -/
theorem norm_freeResolventCLM_le {z : ℂ} (hz : z.im ≠ 0) : ‖freeResolventCLM z‖ ≤ |z.im|⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_pos.mpr (abs_pos.mpr hz)).le (norm_freeConv_le z)

private lemma freeGreen_intervalIntegral_neg {z : ℂ} (hneg : z.im < 0) {a b y : ℝ}
    (hab : a ≤ b) (hya : y ≠ a) (hyb : y ≠ b) : I * (freeGreen z (b - y) - freeGreen z (a - y)) -
      z * ∫ t in a..b, freeGreen z (t - y) = if y ∈ Ioo a b then 1 else 0 := by
  have hznz : z ≠ 0 := fun h0 ↦ hneg.ne (by simp [h0])
  have hc (u v : ℝ) : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (-I * z * ((t : ℂ) - y))) volume u v :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-I * z * ((t : ℂ) - y))).intervalIntegrable u v
  have hzero (c d : ℝ) (hcd : c ≤ d) (hd : d ≤ y) : (∀ t ∈ Ι c d, freeGreen z (t - y) = 0) ∧
      ∫ t in c..d, freeGreen z (t - y) = 0 := by
    have hz0 : ∀ t ∈ Ι c d, freeGreen z (t - y) = 0 := fun t ht ↦ by
      rw [uIoc_of_le hcd] at ht
      simp [freeGreen_apply_neg hneg, not_lt.2 (sub_nonpos.2 (ht.2.trans hd))]
    exact ⟨hz0, (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℂ))
      (ae_of_all _ hz0)).trans (by simp)⟩
  have h_on (u v : ℝ) (huv : u ≤ v) (huy : y ≤ u) : ∫ t in u..v, freeGreen z (t - y) = -I *
      (Complex.exp (-I * z * ((v : ℂ) - y)) - Complex.exp (-I * z * ((u : ℂ) - y))) / (-I * z) := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (f := fun s : ℝ ↦ Complex.exp (-I * z * ((s : ℂ) - y)) / (-I * z)) (fun t _ ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ -I * z * ((s : ℂ) - y)) (-I * z) t := by
          simpa using (((hasDerivAt_id t).ofReal_comp.sub_const (y : ℂ)).const_mul
            (-I * z)).congr_deriv (by simp)
        refine (hd.cexp.div_const (-I * z)).congr_deriv ?_; field_simp [hznz, I_ne_zero]) (hc u v)
    rw [mul_div_assoc, sub_div, ← hint, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le huv] at ht; have ht' : 0 < t - y := by linarith [ht.1]
      simp [freeGreen_apply_neg hneg, ht'])
  by_cases hy_mem : y ∈ Ioo a b
  · simp only [hy_mem, ↓reduceIte]
    have hleft : IntervalIntegrable (fun t ↦ freeGreen z (t - y)) volume a y :=
      (intervalIntegrable_congr fun t ht ↦ ((hzero a y hy_mem.1.le le_rfl).1 t ht).symm).1
        (Continuous.intervalIntegrable continuous_zero a y)
    have hright : IntervalIntegrable (fun t ↦ freeGreen z (t - y)) volume y b :=
      (intervalIntegrable_congr fun t ht ↦ by
        rw [uIoc_of_le hy_mem.2.le] at ht; have ht' : 0 < t - y := by linarith [ht.1]
        simp [freeGreen_apply_neg hneg, ht']).1 ((hc y b).const_mul (-I))
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
      (hzero a y hy_mem.1.le le_rfl).2, zero_add, h_on y b hy_mem.2.le le_rfl]
    simp [freeGreen_apply_neg hneg, sub_pos.2 hy_mem.2, not_lt.2 (sub_nonpos.2 hy_mem.1.le)]
    field_simp [hznz, I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  · simp only [hy_mem, ↓reduceIte]; rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy_mem
    rcases hy_mem with hya' | hby'
    · have hya_lt : y < a := lt_of_le_of_ne hya' hya; rw [h_on a b hab hya_lt.le]
      simp [freeGreen_apply_neg hneg, sub_pos.2 (hya_lt.trans_le hab), sub_pos.2 hya_lt]
      field_simp [hznz, I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    · have hby_gt : b < y := lt_of_le_of_ne hby' hyb.symm; rw [(hzero a b hab hby_gt.le).2]
      simp [freeGreen_apply_neg hneg, not_lt.2 (sub_nonpos.2 hby_gt.le),
        not_lt.2 (sub_nonpos.2 (hab.trans hby_gt.le))]

private lemma freeGreen_intervalIntegral_eq {z : ℂ} (hz : z.im ≠ 0) {a b y : ℝ}
    (hab : a ≤ b) (hya : y ≠ a) (hyb : y ≠ b) : I * (freeGreen z (b - y) - freeGreen z (a - y)) -
      z * ∫ t in a..b, freeGreen z (t - y) = if y ∈ Ioo a b then 1 else 0 := by
  rcases hz.lt_or_gt with hneg | hpos
  · exact freeGreen_intervalIntegral_neg hneg hab hya hyb
  · have hneg_eq := congrArg star (freeGreen_intervalIntegral_neg (by simp [hpos] : (star z).im < 0)
      (neg_le_neg hab) (neg_injective.ne hyb) (neg_injective.ne hya))
    have hcomp : star (∫ t in (-b)..(-a), freeGreen (star z) (t - -y)) =
        ∫ t in a..b, freeGreen z (t - y) := by
      rw [show ∫ t in (-b)..(-a), freeGreen (star z) (t - -y) =
          ∫ t in a..b, freeGreen (star z) (-(t - y)) by
          rw [← intervalIntegral.integral_comp_neg (a := a) (b := b)
            (f := fun t ↦ freeGreen (star z) (t - -y))]
          exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring,
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, Complex.star_def,
        ← _root_.integral_conj, ← Complex.star_def]
      exact setIntegral_congr_fun (measurableSet_Ioc (a := a) (b := b)) fun t _ ↦ by
        rw [star_freeGreen_conj, neg_neg]
    have hrhs : star (if -y ∈ Ioo (-b) (-a) then (1 : ℂ) else 0) =
        if y ∈ Ioo a b then 1 else 0 := by
      by_cases hy : y ∈ Ioo a b
      · simp [hy, show -y ∈ Ioo (-b) (-a) from ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩]
      · simp [hy, show -y ∉ Ioo (-b) (-a) from fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩]
    simp only [star_sub, star_mul, show star I = -I from Complex.conj_I, star_star] at hneg_eq
    rw [hcomp, show star (freeGreen (star z) (-a - -y)) = freeGreen z (a - y) by
        rw [star_freeGreen_conj]; congr 1; ring,
      show star (freeGreen (star z) (-b - -y)) = freeGreen z (b - y) by
        rw [star_freeGreen_conj]; congr 1; ring] at hneg_eq; rw [← hrhs, ← hneg_eq]; ring

private lemma integrable_prod_freeGreen_mul {z : ℂ} (h : L2Real) {a b : ℝ} :
    Integrable (Function.uncurry fun t y : ℝ ↦ freeGreen z (t - y) * (h : ℝ → ℂ) y)
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry fun t y : ℝ ↦ freeGreen z (t - y) * (h : ℝ → ℂ) y)
      ((volume.restrict (Ioc a b)).prod volume) := ((measurable_freeGreen z).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun t ↦ integrable_freeGreen_sub_mul z h t,
    (integrable_const (Real.sqrt (∫ y : ℝ, ‖freeGreen z y‖ ^ 2) *
      Real.sqrt (∫ y : ℝ, ‖(h : ℝ → ℂ) y‖ ^ 2))).mono' hm.norm.integral_prod_right'
      (Eventually.of_forall fun t ↦ ?_)⟩
  change ‖∫ y : ℝ, ‖freeGreen z (t - y) * (h : ℝ → ℂ) y‖‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa [Function.comp_def] using ((memLp_freeGreen z).norm.comp_measurePreserving
      (Measure.measurePreserving_sub_left volume t))) (by simpa using (Lp.memLp h).norm)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  simpa only [norm_mul, integral_sub_left_eq_self (fun y ↦ ‖freeGreen z y‖ ^ 2) volume t] using hcs

private lemma freeConvPointwise_sub_eq_integral {z : ℂ} (hz : z.im ≠ 0) (h : L2Real)
    {a b : ℝ} (hab : a ≤ b) : freeConvPointwise z h b - freeConvPointwise z h a =
      ∫ t in a..b, (-I) * ((h : ℝ → ℂ) t + z * freeConvPointwise z h t) := by
  have hint_u : IntervalIntegrable (freeConvPointwise z h) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (integrable_prod_freeGreen_mul h (z := z) (a := a) (b := b)).integral_prod_left
  have hint_h : IntervalIntegrable (h : ℝ → ℂ) volume a b := ((Lp.memLp h).locallyIntegrable
    one_le_two).integrableOn_isCompact isCompact_uIcc |>.intervalIntegrable
  have hdiff : Integrable (fun y : ℝ ↦ (I * (freeGreen z (b - y) - freeGreen z (a - y))) *
      (h : ℝ → ℂ) y) volume := ((integrable_freeGreen_sub_mul z h b).sub
    (integrable_freeGreen_sub_mul z h a)).const_mul I |>.congr (.of_forall fun y ↦ by dsimp; ring)
  have hae : (fun y : ℝ ↦ (I * (freeGreen z (b - y) - freeGreen z (a - y))) * (h : ℝ → ℂ) y -
        (z * ∫ t in a..b, freeGreen z (t - y)) * (h : ℝ → ℂ) y) =ᵐ[volume]
      (Ioo a b).indicator (h : ℝ → ℂ) := by
    filter_upwards [volume.ae_ne a, volume.ae_ne b] with y hya hyb
    calc _ = (I * (freeGreen z (b - y) - freeGreen z (a - y)) -
              z * ∫ t in a..b, freeGreen z (t - y)) * (h : ℝ → ℂ) y := by ring
      _ = (if y ∈ Ioo a b then 1 else 0) * (h : ℝ → ℂ) y := by
            rw [freeGreen_intervalIntegral_eq hz hab hya hyb]
      _ = (Ioo a b).indicator (h : ℝ → ℂ) y := by rw [Set.indicator_apply]; split_ifs <;> simp
  have hmain : I * (freeConvPointwise z h b - freeConvPointwise z h a) -
      ∫ t in a..b, z * freeConvPointwise z h t = ∫ t in a..b, (h : ℝ → ℂ) t := by
    rw [show I * (freeConvPointwise z h b - freeConvPointwise z h a) =
        ∫ y : ℝ, (I * (freeGreen z (b - y) - freeGreen z (a - y))) * (h : ℝ → ℂ) y by
        rw [freeConvPointwise, freeConvPointwise,
          ← integral_sub (integrable_freeGreen_sub_mul z h b)
            (integrable_freeGreen_sub_mul z h a), ← MeasureTheory.integral_const_mul]
        exact integral_congr_ae (.of_forall fun y ↦ by ring),
      show ∫ t in a..b, z * freeConvPointwise z h t =
        ∫ y : ℝ, (z * ∫ t in a..b, freeGreen z (t - y)) * (h : ℝ → ℂ) y by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
        simp_rw [freeConvPointwise]; rw [integral_integral_swap (integrable_prod_freeGreen_mul h),
          ← MeasureTheory.integral_const_mul]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only; rw [MeasureTheory.integral_mul_const (r := (h : ℝ → ℂ) y)
          (f := fun x ↦ freeGreen z (x - y)), ← intervalIntegral.integral_of_le hab]; ring,
      ← integral_sub hdiff ((hdiff.sub (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1
        hint_h).integrable_indicator measurableSet_Ioo)).congr
        (hae.mono fun y hy ↦ by dsimp only [Pi.sub_apply] at hy ⊢; rw [← hy]; ring)),
      integral_congr_ae hae, MeasureTheory.integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hsub := congrArg (fun w : ℂ ↦ (-I) * w) hmain
  rw [mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul] at hsub
  have hadd := intervalIntegral.integral_add
    (hint_h.const_mul (-I)) ((hint_u.const_mul z).const_mul (-I))
  rw [show (fun t ↦ (-I) * (h : ℝ → ℂ) t + (-I) * (z * freeConvPointwise z h t)) =
      fun t ↦ (-I) * ((h : ℝ → ℂ) t + z * freeConvPointwise z h t) from funext fun _ ↦ by ring]
    at hadd; linear_combination hsub - hadd

private lemma freeConvPointwise_eq_zero_add {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) (x : ℝ) :
    freeConvPointwise z h x = freeConvPointwise z h 0 +
      ∫ t in (0 : ℝ)..x, (-I) * ((h : ℝ → ℂ) t + z * freeConvPointwise z h t) := by
  rcases le_total 0 x with hx | hx
  · rw [← freeConvPointwise_sub_eq_integral hz h hx, add_sub_cancel]
  · have h0 := freeConvPointwise_sub_eq_integral hz h hx; rw [intervalIntegral.integral_symm]
    linear_combination -h0

private lemma freeConv_w_ae {z : ℂ} (h : L2Real) :
    (((-I) • (h + z • freeResolventCLM z h) : L2Real) : ℝ → ℂ) =ᵐ[volume]
      fun t ↦ (-I) * ((h : ℝ → ℂ) t + z * freeConvPointwise z h t) := by
  filter_upwards [Lp.coeFn_smul (-I) (h + z • freeResolventCLM z h),
    Lp.coeFn_add h (z • freeResolventCLM z h), Lp.coeFn_smul z (freeResolventCLM z h),
    freeResolventCLM_ae_eq_freeConvPointwise z h] with t h1 h2 h3 h4
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4]

private lemma hasWeakLineDerivOn_freeResolventCLM {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⊤ (⇑(freeResolventCLM z h))
      (⇑((-I) • (h + z • freeResolventCLM z h))) 1 := by
  let V : ℕ → Opens ℝ := fun n ↦ ⟨Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1), isOpen_Ioo⟩
  rw [← show (⨆ n : ℕ, V n) = ⊤ from SetLike.coe_injective (by
      rw [Opens.coe_iSup, Opens.coe_top, eq_univ_iff_forall]; intro x
      obtain ⟨n, hn⟩ := exists_nat_gt |x|; have := abs_lt.1 (hn.trans (lt_add_one _))
      exact mem_iUnion.2 ⟨n, mem_Ioo.2 ⟨by linarith, by linarith⟩⟩),
    TauCeti.hasWeakLineDerivOn_iSup_iff]; intro n
  have hweak := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := V n) (v := (1 : ℝ))
    (freeConvPointwise z h 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral
      (((Lp.memLp ((-I) • (h + z • freeResolventCLM z h))).locallyIntegrable
        one_le_two).locallyIntegrableOn _)
      (⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [n.cast_nonneg (α := ℝ)]⟩ :
        (0 : ℝ) ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)))
  refine (hweak.congr_ae (ae_restrict_of_ae ?_)).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))
  filter_upwards [(freeResolventCLM_ae_eq_freeConvPointwise z h).symm] with t ht
  dsimp only [Pi.add_apply]; rw [← ht, show ∫ s in (0 : ℝ)..t, (((-I) •
      (h + z • freeResolventCLM z h) : L2Real) : ℝ → ℂ) s = ∫ s in (0 : ℝ)..t, (-I) *
    ((h : ℝ → ℂ) s + z * freeConvPointwise z h s) from intervalIntegral.integral_congr_ae
    ((freeConv_w_ae h).mono fun s hs _ ↦ hs), ← freeConvPointwise_eq_zero_add hz h t]

/-- For nonreal `z : ℂ` and `h : L2Real`, `freeResolventCLM z h` lies in `H¹(ℝ)`. -/
theorem freeResolventCLM_mem_domain {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) :
    freeResolventCLM z h ∈ freeMomentum.domain := by
  rw [freeMomentum_domain_eq, mem_h1RealSubmodule_iff, isInH1Real_iff]
  exact ⟨(-I) • (h + z • freeResolventCLM z h), hasWeakLineDerivOn_freeResolventCLM hz h⟩

/-- Right-inverse identity `(freeMomentum - z I) (freeResolventCLM z h) = h` for nonreal `z`. -/
theorem freeMomentum_apply_freeResolventCLM_sub {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) :
    freeMomentum ⟨freeResolventCLM z h, freeResolventCLM_mem_domain hz h⟩ -
        z • freeResolventCLM z h = h := by
  have hmem := mem_freeMomentum_domain_iff.1 (freeResolventCLM_mem_domain hz h)
  rw [freeMomentum_apply_mk hmem, realWeakDeriv_eq_of_hasWeakLineDerivOn
    (hasWeakLineDerivOn_freeResolventCLM hz h), smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul]; abel

/-- Evaluation at `0` of the canonical continuous representative of `freeResolventCLM z h`. -/
theorem freeResolventCLM_realRep_zero {z : ℂ} (hz : z.im ≠ 0) (h : L2Real) :
    realRep ⟨freeResolventCLM z h, freeResolventCLM_mem_domain hz h⟩ 0 =
      ∫ y : ℝ, freeGreen z (-y) * (h : ℝ → ℂ) y := by
  have hint (a b : ℝ) : IntervalIntegrable
      (fun t : ℝ ↦ (-I) * ((h : ℝ → ℂ) t + z * freeConvPointwise z h t)) volume a b :=
    (((Lp.memLp ((-I) • (h + z • freeResolventCLM z h))).ae_eq
      (freeConv_w_ae h)).locallyIntegrable one_le_two).integrableOn_isCompact
      isCompact_uIcc |>.intervalIntegrable
  simpa [freeConvPointwise] using realRep_eq_of_continuous_ae_eq
    ⟨freeResolventCLM z h, freeResolventCLM_mem_domain hz h⟩ ((continuous_const.add
      (intervalIntegral.continuous_primitive hint 0)).congr fun x ↦
      (freeConvPointwise_eq_zero_add hz h x).symm) (freeResolventCLM_ae_eq_freeConvPointwise z h) 0

/-- **Self-adjointness of `freeMomentum`**: `freeMomentum† = freeMomentum`. -/
theorem isSelfAdjoint_freeMomentum : IsSelfAdjoint freeMomentum :=
  isSelfAdjoint_of_surjective_sub_smul freeMomentum isFormalAdjoint_freeMomentum (z := I) (by simp)
    (fun h ↦ ⟨⟨freeResolventCLM I h, freeResolventCLM_mem_domain (by simp) h⟩,
      freeMomentum_apply_freeResolventCLM_sub (by simp) h⟩)
    (fun h ↦ ⟨⟨freeResolventCLM (star I) h, freeResolventCLM_mem_domain (by simp) h⟩,
      freeMomentum_apply_freeResolventCLM_sub (by simp) h⟩)

/-- For nonreal `z`, the shifted inverse `(freeMomentum - z I)⁻¹` equals `freeResolventCLM z`. -/
theorem freeMomentum_subInv_eq {z : ℂ} (hz : z.im ≠ 0) :
    freeMomentum.subInv z = freeResolventCLM z :=
  subInv_eq_of_rightInverse (isSelfAdjoint_freeMomentum.mem_resolventSet_of_im_ne_zero hz)
    (freeResolventCLM z) (freeResolventCLM_mem_domain hz)
    (freeMomentum_apply_freeResolventCLM_sub hz)

private lemma fourier_freeGreen_neg_I (ξ : ℝ) :
    𝓕 (freeGreen (-I)) ((2 * Real.pi)⁻¹ * ξ) = (-(-I - (-ξ : ℝ)))⁻¹ := by
  rw [Real.fourier_eq']; have hae : (fun x : ℝ ↦ Complex.exp
      (((-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ * ξ⟫_ℝ : ℝ) : ℂ) * I) • freeGreen (-I) x) =
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ (-I) * Complex.exp ((-(1 : ℂ) - I * (ξ : ℂ)) *
        (x : ℂ))) := by
    ext x; rw [freeGreen_apply_neg (by simp)]; by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, indicator_of_mem (mem_Ioi.2 hx), smul_eq_mul]
      have hexp : Complex.exp (((-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ * ξ⟫_ℝ : ℝ) : ℂ) * I) =
          Complex.exp (-I * (ξ : ℂ) * (x : ℂ)) := by
        congr 1; rw [RCLike.inner_apply, conj_trivial]; push_cast
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]
      rw [hexp, mul_comm, mul_assoc, show Complex.exp (-I * (-I) * (x : ℂ)) =
        Complex.exp (-(1 : ℂ) * (x : ℂ)) by congr 1; simp, ← Complex.exp_add]; congr 2; ring
    · simp [hx, indicator_of_notMem]
  rw [hae, MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp : (-(1 : ℂ) - Complex.I * (ξ : ℂ)).re < 0) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; rw [mul_div_assoc', ← one_div,
    div_eq_div_iff (fun h ↦ by simpa using congrArg Complex.re h)
      (fun h ↦ by simpa using congrArg Complex.im h)]
  push_cast; linear_combination Complex.I_mul_I

/-- **Fourier diagonalization of the free momentum operator**: conjugating `freeMomentum` by
`bochnerPlancherelEquivReal ℂ` yields multiplication by `-ξ` on `L²(ℝ; ℂ)`. -/
theorem unitaryConj_bochnerPlancherel_freeMomentum :
    LinearPMap.unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ) freeMomentum =
      MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ -ξ) := by
  let U := MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ
  let M := MeasureTheory.mulRealLp volume (fun ξ : ℝ ↦ -ξ)
  have hM := MeasureTheory.isSelfAdjoint_mulRealLp volume (fun ξ : ℝ ↦ -ξ)
    measurable_neg.aemeasurable
  refine eq_of_isSelfAdjoint_of_subInv_eq (LinearPMap.isSelfAdjoint_unitaryConj (U := U)
    isSelfAdjoint_freeMomentum) hM (z := -I) (by simp) ?_
  rw [LinearPMap.unitaryConj_subInv U freeMomentum (-I), freeMomentum_subInv_eq (by simp),
    LinearPMap.subInv_eq_neg_resolvent (hM.mem_resolventSet_of_im_ne_zero (by simp))]
  have hstep : ∀ y : L2Real, U (freeResolventCLM (-I) y) = (-M.resolvent (-I)) (U y) := fun y ↦ by
    refine (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun w : L2Real ↦ U (freeResolventCLM (-I) w) = (-M.resolvent (-I)) (U w)) y
      (isClosed_eq (U.continuous.comp (freeResolventCLM (-I)).continuous)
        ((-M.resolvent (-I)).continuous.comp U.continuous)) fun φ ↦ ?_
    have hconv_ae (x : ℝ) : freeConvPointwise (-I) (φ.toLp 2 volume) x =
        (freeGreen (-I) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : ℝ → ℂ)) x := by
      rw [freeConvPointwise, MeasureTheory.convolution_def]
      simp_rw [ContinuousLinearMap.mul_apply']; have hsub := integral_sub_left_eq_self
        (fun t ↦ freeGreen (-I) (x - t) * (φ : ℝ → ℂ) t) volume x
      simp only [sub_sub_cancel] at hsub; rw [hsub]
      exact integral_congr_ae ((φ.coeFn_toLp 2 volume).mono fun t ht ↦ by dsimp; rw [ht])
    have hconv_mem : MemLp (freeGreen (-I) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (φ : ℝ → ℂ)) 2
        volume := (memLp_freeConv (-I) (φ.toLp 2 volume)).ae_eq (Eventually.of_forall fun x ↦ by
      rw [freeConv_apply (-I) _ x]; exact hconv_ae x)
    have hci := (integrable_freeGreen (-I)).integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) φ.integrable
    have hres_eq : freeResolventCLM (-I) (φ.toLp 2 volume) = hconv_mem.toLp _ := Lp.ext (by
      filter_upwards [freeResolventCLM_ae_eq_freeConvPointwise (-I) (φ.toLp 2 volume),
        hconv_mem.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2, hconv_ae x])
    refine Lp.ext ?_; rw [SchwartzMap.toLpCLM_apply, hres_eq]
    filter_upwards [hci.coeFn_bochnerPlancherelEquiv_toLp hconv_mem,
      φ.integrable.coeFn_bochnerPlancherelEquiv_toLp (φ.memLp 2 volume),
      MeasureTheory.resolvent_mulRealLp_apply_ae_of_im_ne_zero volume (fun ξ : ℝ ↦ -ξ)
        measurable_neg.aemeasurable (by simp : (-I : ℂ).im ≠ 0) (U (φ.toLp 2 volume)),
      Lp.coeFn_neg (M.resolvent (-I) (U (φ.toLp 2 volume)))] with ξ hξ1 hξ2 hξ3 hnc
    rw [hξ1, _root_.neg_apply, hnc, Pi.neg_apply, hξ3, show φ.toLp 2 volume =
      (φ.memLp 2 volume).toLp (φ : ℝ → ℂ) from Lp.ext ((φ.coeFn_toLp 2 volume).trans
      (φ.memLp 2 volume).coeFn_toLp.symm), hξ2]
    change MeasureTheory.bochnerFourier (freeGreen (-I) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      (φ : ℝ → ℂ)) ξ = -((-I - (-ξ : ℝ))⁻¹ * MeasureTheory.bochnerFourier (φ : ℝ → ℂ) ξ)
    rw [MeasureTheory.bochnerFourier_eq_smul_fourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
      Real.fourier_mul_convolution_eq (integrable_freeGreen (-I)) φ.integrable]
    simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul, Complex.real_smul,
      fourier_freeGreen_neg_I ξ]
    field_simp [show (-I - ((-ξ : ℝ) : ℂ)) ≠ 0 from fun h ↦ by simpa using congrArg Complex.im h]
  ext1 g; simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.apply_symm_apply] using hstep (U.symm g)

/-- The spectrum of `freeMomentum` is the entire real line embedded in `ℂ`. -/
theorem spectrum_freeMomentum_eq_real : freeMomentum.spectrum = Complex.ofReal '' Set.univ := by
  rw [← LinearPMap.spectrum_unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ)
      freeMomentum, unitaryConj_bochnerPlancherel_freeMomentum,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume (fun ξ : ℝ ↦ -ξ)
      measurable_neg.aemeasurable, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
    MeasureTheory.essentialRange_restrict_volume_eq_closure_image isOpen_univ
      continuous_neg.continuousOn,
    show (fun ξ : ℝ ↦ -ξ) '' Set.univ = Set.univ from by ext ξ; exact ⟨fun _ ↦ mem_univ _,
      fun _ ↦ ⟨-ξ, mem_univ _, neg_neg ξ⟩⟩, closure_univ]

private lemma realSpectralPVM_freeMomentum_unitaryConj :
    (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum).unitaryConj
        (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ) =
      MeasureTheory.mulRealLpPVM volume (fun ξ : ℝ ↦ -ξ) measurable_neg := by
  have hM := MeasureTheory.isSelfAdjoint_mulRealLp volume (fun ξ : ℝ ↦ -ξ)
    measurable_neg.aemeasurable
  rw [← LinearPMap.realSpectralPVM_unitaryConj (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ)
      isSelfAdjoint_freeMomentum,
    realSpectralPVM_congr unitaryConj_bochnerPlancherel_freeMomentum _ hM]
  exact (LinearPMap.eq_realSpectralPVM_of_integral_resolvent hM (hz := by simp)
    (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM volume (fun ξ : ℝ ↦ -ξ)
      measurable_neg (by simp : (-I : ℂ).im ≠ 0)).symm).symm

private lemma ac_volume_map_neg : (volume : Measure ℝ).map (fun ξ : ℝ ↦ -ξ) ≪ volume := by
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]

/-- `freeMomentum` has trivial pure-point spectral subspace (`⊥`). -/
theorem purePointSubspace_realSpectralPVM_freeMomentum_eq_bot :
    (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum).purePointSubspace = ⊥ := by
  rw [← TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff
      (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum)
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ), realSpectralPVM_freeMomentum_unitaryConj]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot _ _ measurable_neg ac_volume_map_neg

/-- The absolutely continuous spectral subspace of `freeMomentum` is the whole Hilbert space. -/
theorem absolutelyContinuousSubspace_realSpectralPVM_freeMomentum_eq_top :
    (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum).absolutelyContinuousSubspace = ⊤ := by
  rw [← TauCeti.ProjValMeasure.absolutelyContinuousSubspace_unitaryConj_eq_top_iff
      (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum)
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ), realSpectralPVM_freeMomentum_unitaryConj]
  exact MeasureTheory.absolutelyContinuousSubspace_mulRealLpPVM_eq_top _ _ measurable_neg
    ac_volume_map_neg

/-- The spectral PVM of `freeMomentum` is purely absolutely continuous on every subset of `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_realSpectralPVM_freeMomentum (U : Set ℝ) :
    (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum).IsPurelyAbsolutelyContinuousOn U := by
  rw [← TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff
      (freeMomentum.realSpectralPVM isSelfAdjoint_freeMomentum)
      (MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ) U, realSpectralPVM_freeMomentum_unitaryConj]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM _ _ measurable_neg
    ac_volume_map_neg U

/-- `freeMomentum` has empty discrete spectrum (`σ_disc(freeMomentum) = ∅`). -/
theorem discreteSpectrum_freeMomentum_eq_empty :
    freeMomentum.discreteSpectrum = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨hz_spec, ⟨r, hr, hiso⟩, _, _⟩ := LinearPMap.mem_discreteSpectrum_iff.mp hz
  rw [spectrum_freeMomentum_eq_real] at hz_spec hiso
  rcases hz_spec with ⟨x, -, rfl⟩
  let y : ℝ := x + r / 2
  have hy_mem : (y : ℂ) ∈ Metric.ball (x : ℂ) r ∩ Complex.ofReal '' Set.univ := by
    refine ⟨?_, ⟨y, mem_univ y, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp [y]
    rw [show x + r / 2 - x = r / 2 by ring, abs_of_pos (half_pos hr)]
    linarith
  have hy_eq : (y : ℂ) = (x : ℂ) := Set.mem_singleton_iff.mp (hiso ▸ hy_mem)
  have hxy : y = x := Complex.ofReal_injective hy_eq
  dsimp [y] at hxy
  linarith

/-- The non-discrete (essential) spectrum of `freeMomentum` equals the entire real line `ℝ`. -/
theorem nonDiscreteSpectrum_freeMomentum_eq_real :
    freeMomentum.nonDiscreteSpectrum = Complex.ofReal '' Set.univ := by
  rw [LinearPMap.nonDiscreteSpectrum_def, discreteSpectrum_freeMomentum_eq_empty, Set.sdiff_empty,
    spectrum_freeMomentum_eq_real]

end FreeResolvent

end

end Papers.arxiv_2312_15775
