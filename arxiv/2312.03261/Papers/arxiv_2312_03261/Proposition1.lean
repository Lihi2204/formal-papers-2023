module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.IncompleteGamma.Basic
public import Papers.arxiv_2312_03261.Kernel

import PaperLib.Analysis.MellinTransform.Convolution
import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2312_03261.ContourAndGamma
import Papers.arxiv_2312_03261.IncompleteGamma.BoundsAndMellin

/-!
# Convolution Representation (Proposition 1)

Formalizes Proposition 1 of `arXiv:2312.03261v2`: when `b < 0`, the Mellin kernel
`mellinKernelLog a g s u` admits a multiplicative convolution representation with the upper
incomplete Gamma function against a reciprocal-symmetric analytic kernel `f`, using standard Lean
axioms.

## Main declarations

* `prop1MellinWeight`, `differentiableOn_prop1MellinWeight`, `prop1MellinWeight_neg`,
  `exists_norm_prop1MellinWeight_le_on_strip`
* `prop1KernelLogAt`, `prop1KernelLog`, `prop1Kernel`, `integrable_prop1KernelLogAt_integrand`,
  `prop1KernelLogAt_eq`
* `analyticOnNhd_prop1KernelLog`, `analyticOnNhd_prop1Kernel_slitPlane`,
  `analyticOnNhd_prop1Kernel`, `prop1KernelLog_neg`, `prop1Kernel_inv`,
  `exists_norm_prop1KernelLog_le`
* `hasMellin_prop1Kernel`, `hasMellin_prop1Kernel_of_ne_zero`, `hasMellin_prop1KernelLog`
* `proposition_1_log`, `proposition_1_slitPlane`, `proposition_1_ofReal`,
  `proposition_1_exists_log`, `proposition_1_exists`, `proposition_1_exists_of_neg_pi_le`

## Source correspondence

* `arXiv:2312.03261v2`, Section 2 (Proposition 1, eqs. (13)--(15)).

## Formalization notes

* None in Proposition 1.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology

namespace Papers.arxiv_2312_03261

/-! ### Elementary Helpers -/

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ by
      rw [abs_of_nonpos hy]; congr 1; ring) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)

private lemma exists_poly_exp_neg_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      (1 + |y|) ^ k * Real.exp (-δ * |y|) ≤ C * Real.exp (-(δ / 2) * |y|) := by
  cases k with
  | zero =>
    exact ⟨1, zero_lt_one, fun y ↦ by
      simpa using Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])⟩
  | succ m =>
    let r : ℝ := (m + 1 : ℕ); have hr : 0 < r := by positivity
    let ε : ℝ := δ / (2 * r); have hε : 0 < ε := by positivity
    let M : ℝ := max 1 (1 / ε)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M ^ (m + 1), pow_pos hMpos _, fun y ↦ ?_⟩
    have hεM : 1 ≤ M * ε := by
      have := (div_le_iff₀ hε).mp (le_max_right (1 : ℝ) (1 / ε)); linarith
    have hbase : 1 + |y| ≤ M * Real.exp (ε * |y|) :=
      (show 1 + |y| ≤ M * (1 + ε * |y|) by
        have := le_max_left (1 : ℝ) (1 / ε); nlinarith [abs_nonneg y]).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε * |y|)]) hMpos.le)
    have hpow : (1 + |y|) ^ (m + 1) ≤ M ^ (m + 1) * Real.exp ((δ / 2) * |y|) := by
      refine (pow_le_pow_left₀ (by positivity) hbase _).trans_eq ?_
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp only [ε, r]; field_simp [hr.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma mul_exp_neg_le_of_log_le {M c δ y : ℝ} (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ)
    (hy : (1 / c) * Real.log (M / δ) ≤ |y|) : M * Real.exp (-c * |y|) ≤ δ := by
  have hlog : Real.log (M / δ) ≤ c * |y| := by
    have : c * ((1 / c) * Real.log (M / δ)) = Real.log (M / δ) := by field_simp [hc.ne']
    nlinarith
  have hexp : Real.exp (-c * |y|) ≤ δ / M := by
    rw [← Real.exp_log (div_pos hδ hM), Real.exp_le_exp, Real.log_div hδ.ne' hM.ne']
    rw [Real.log_div hM.ne' hδ.ne'] at hlog; linarith
  exact (mul_le_mul_of_nonneg_left hexp hM.le).trans_eq (by field_simp [hM.ne'])

/-- Identity principle on a horizontal strip `{u : ℂ | |u.im| < R}` from agreement on `ℝ`. -/
lemma eqOn_strip_of_eq_ofReal {R : ℝ} (hR : 0 < R) {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {u : ℂ | |u.im| < R})
    (hG : AnalyticOnNhd ℂ G {u : ℂ | |u.im| < R})
    (hreal : ∀ r : ℝ, F (r : ℂ) = G (r : ℂ)) :
    ∀ u : ℂ, |u.im| < R → F u = G u := by
  let U : Set ℂ := {u : ℂ | |u.im| < R}
  have hU_conv : Convex ℝ U := fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hc12 ↦ by
    simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hu₁ hu₂ ⊢
    calc |c₁ * u₁.im + c₂ * u₂.im|
        ≤ c₁ * |u₁.im| + c₂ * |u₂.im| :=
          (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂])
      _ < c₁ * R + c₂ * R := by
          rcases eq_or_lt_of_le hc₁ with rfl | h1
          · obtain rfl : c₂ = 1 := by linarith
            simpa using hu₂
          · rcases eq_or_lt_of_le hc₂ with rfl | h2
            · obtain rfl : c₁ = 1 := by linarith
              simpa using hu₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hu₁ h1) (mul_lt_mul_of_pos_left hu₂ h2)
      _ = R := by rw [← add_mul, hc12, one_mul]
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using hR
  have hmem_clos : (0 : ℂ) ∈ closure ({u : ℂ | F u = G u} \ {0}) :=
    Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨((ε / 2 : ℝ) : ℂ),
      ⟨hreal (ε / 2), by simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; linarith⟩,
      by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  exact fun u hu ↦ hF.eqOn_of_preconnected_of_mem_closure hG hU_conv.isPreconnected h0U
    hmem_clos hu

/-- Principal logarithm of a positive real multiple of a nonzero complex number. -/
lemma log_ofReal_mul {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) :
    Complex.log ((r : ℂ) * x) = (Real.log r : ℂ) + Complex.log x := by
  apply Complex.ext
  · rw [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.log_re, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hx)]
  · rw [Complex.log_im, Complex.add_im, Complex.ofReal_im, zero_add, Complex.log_im,
      Complex.arg_real_mul x hr]

private lemma log_div_ofReal {x : ℂ} (hx : x ≠ 0) {v : ℝ} (hv : 0 < v) :
    Complex.log (x / (v : ℂ)) = Complex.log x - (Real.log v : ℂ) := by
  rw [show x / (v : ℂ) = ((v⁻¹ : ℝ) : ℂ) * x by rw [Complex.ofReal_inv, div_eq_inv_mul],
    log_ofReal_mul (inv_pos.mpr hv) hx, Real.log_inv, Complex.ofReal_neg]; ring

/-- Elements of `Complex.slitPlane` do not have argument `π`. -/
lemma arg_ne_pi_of_slitPlane {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    Complex.arg x ≠ Real.pi := by
  intro hpi; have h := Complex.arg_eq_pi_iff.mp hpi
  rcases Complex.mem_slitPlane_iff.mp hx with hre | him
  · linarith
  · exact him h.2

/-- Principal logarithm of the reciprocal on `Complex.slitPlane`. -/
lemma log_inv_of_slitPlane {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    Complex.log x⁻¹ = -Complex.log x := by
  apply Complex.ext
  · rw [Complex.log_re, Complex.neg_re, Complex.log_re, norm_inv, Real.log_inv]
  · rw [Complex.log_im, Complex.neg_im, Complex.log_im, Complex.arg_inv,
      ite_eq_right_iff.mpr fun h ↦ absurd h (arg_ne_pi_of_slitPlane hx)]

/-- A nonzero complex number with `|arg x| < π` lies in `Complex.slitPlane`. -/
lemma slitPlane_of_abs_arg_lt_pi {x : ℂ} (hx0 : x ≠ 0)
    (harg : |Complex.arg x| < Real.pi) : x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra h; push Not at h
  have hpi : Complex.arg x = Real.pi :=
    Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_ne h.1 fun heq ↦ hx0 (Complex.ext heq h.2), h.2⟩
  rw [hpi, abs_of_pos Real.pi_pos] at harg; exact lt_irrefl _ harg

/-- Congruence of `HasMellin` for functions agreeing on `(0, ∞)`. -/
lemma hasMellin_congr_Ioi {f g : ℝ → ℂ} {w m : ℂ} (hf : HasMellin f w m)
    (hfg : EqOn f g (Set.Ioi 0)) : HasMellin g w m :=
  ⟨hf.1.congr_fun (fun x hx ↦ by dsimp only; rw [hfg hx]) measurableSet_Ioi, by
    rw [← hf.2]; exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hfg hx]⟩

/-! ### Section 1: Proposition 1 -/

/-- The analytic removable-singularity extension of `w ↦ w * g (2 * w)` across `w = 0`, where
`g` is a Kuznetsov kernel with residue `1` at `0`. -/
def prop1MellinWeight (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 0 then (1 / 2 : ℂ) else w * g (2 * w)

/-- Unfolding lemma for `prop1MellinWeight`. -/
theorem prop1MellinWeight_def (g : ℂ → ℂ) (w : ℂ) :
    prop1MellinWeight g w = if w = 0 then (1 / 2 : ℂ) else w * g (2 * w) := by rfl

/-- Evaluation of `prop1MellinWeight` at `0`. -/
@[simp, grind =]
theorem prop1MellinWeight_zero (g : ℂ → ℂ) : prop1MellinWeight g 0 = (1 / 2 : ℂ) := by
  simp [prop1MellinWeight_def]

/-- Evaluation of `prop1MellinWeight` away from `0`. -/
@[simp, grind =]
theorem prop1MellinWeight_of_ne_zero (g : ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    prop1MellinWeight g w = w * g (2 * w) := by
  simp [prop1MellinWeight_def, hw]

/-- `prop1MellinWeight g` is holomorphic on the vertical strip `|Re w| < a / 2`. -/
theorem differentiableOn_prop1MellinWeight {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) :
    DifferentiableOn ℂ (prop1MellinWeight g) {w : ℂ | |w.re| < a / 2} := by
  let U : Set ℂ := {w : ℂ | |w.re| < a / 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using (by linarith [hg.ha] : (0 : ℝ) < a / 2)
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hU_open.mem_nhds h0U)]
  refine ⟨?_, ?_⟩
  · have hV_open : IsOpen ({z : ℂ | |z.re| < a} \ {0}) :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).sdiff
        isClosed_singleton
    have hU0_open : IsOpen (U \ {0}) := hU_open.sdiff isClosed_singleton
    intro w hw
    have h2w_mem : 2 * w ∈ {z : ℂ | |z.re| < a} \ {0} := by
      refine ⟨?_, mul_ne_zero two_ne_zero hw.2⟩
      have hre : (2 * w).re = 2 * w.re := by simp
      have h1 : |w.re| < a / 2 := hw.1
      rw [Set.mem_ofPred_eq, hre, abs_mul, abs_of_pos two_pos]; linarith
    have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ z * g (2 * z)) w :=
      differentiableAt_id.mul
        ((hg.differentiableOn.differentiableAt (hV_open.mem_nhds h2w_mem)).comp w
          (differentiableAt_id.const_mul 2))
    have heq : prop1MellinWeight g =ᶠ[𝓝 w] (fun z : ℂ ↦ z * g (2 * z)) := by
      filter_upwards [hU0_open.mem_nhds hw] with z hz
      exact prop1MellinWeight_of_ne_zero g hz.2
    exact (hmul.congr_of_eventuallyEq heq).differentiableWithinAt
  · have h2_tend : Tendsto (fun w : ℂ ↦ 2 * w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun _ hw ↦ mul_ne_zero two_ne_zero hw⟩
      have hc : Continuous (fun w : ℂ ↦ (2 : ℂ) * w) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (prop1MellinWeight g) (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
      have hbase : Tendsto (fun w : ℂ ↦ (1 / 2 : ℂ) * ((2 * w) * g (2 * w)))
          (𝓝[≠] (0 : ℂ)) (𝓝 (1 / 2 : ℂ)) := by
        simpa using (hg.residue_zero.comp h2_tend).const_mul (1 / 2 : ℂ)
      refine hbase.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [prop1MellinWeight_of_ne_zero g hw]; ring
    rw [ContinuousAt, prop1MellinWeight_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simpa using hε
    · exact h hw0 (Metric.mem_ball.mp hw)

/-- Evenness of `prop1MellinWeight g` on the vertical strip `|Re w| < a / 2`. -/
theorem prop1MellinWeight_neg {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {w : ℂ} (hw : |w.re| < a / 2) : prop1MellinWeight g (-w) = prop1MellinWeight g w := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · rw [prop1MellinWeight_of_ne_zero g (neg_ne_zero.mpr hw0), prop1MellinWeight_of_ne_zero g hw0]
    have h2w : |(2 * w).re| < a := by
      have hre : (2 * w).re = 2 * w.re := by simp
      rw [hre, abs_mul, abs_of_pos two_pos]; linarith
    rw [show 2 * -w = -(2 * w) by ring, hg.odd (2 * w) h2w]; ring

/-- Global strip bound for `prop1MellinWeight g` on any closed sub-strip `|Re w| ≤ c < a / 2`. -/
theorem exists_norm_prop1MellinWeight_le_on_strip {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {c : ℝ} (hc : c < a / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, |w.re| ≤ c →
      ‖prop1MellinWeight g w‖ ≤ C * (1 + |w.im|) * Real.exp (b * |w.im|) := by
  by_cases hc0 : c < 0
  · exact ⟨1, zero_lt_one, fun w hw ↦ absurd (hw.trans_lt hc0) (not_lt.mpr (abs_nonneg w.re))⟩
  replace hc0 : 0 ≤ c := not_lt.mp hc0
  obtain ⟨C₀, hC₀, hgrowth⟩ := hg.growth
  let K : Set ℂ := Set.Icc (-c) c ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_sub : K ⊆ {w : ℂ | |w.re| < a / 2} := fun w hw ↦ lt_of_le_of_lt (abs_le.mpr hw.1) hc
  obtain ⟨w₀, _, hmax⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    (⟨0, ⟨⟨by simp only [Complex.zero_re]; linarith, by simp only [Complex.zero_re]; exact hc0⟩,
      Set.mem_preimage.mpr (by rw [Complex.zero_im]; exact ⟨by norm_num, by norm_num⟩)⟩⟩ :
      K.Nonempty)
    ((differentiableOn_prop1MellinWeight hg).mono hK_sub).continuousOn.norm
  let C₁ : ℝ := max ‖prop1MellinWeight g w₀‖ 1 * Real.exp |b|
  have hC₁ : 0 < C₁ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  let C₂ : ℝ := C₀ * max c 1
  have hC₂ : 0 < C₂ := mul_pos hC₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun w hw ↦ ?_⟩
  by_cases him : 1 < |w.im|
  · have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at him; linarith
    rw [prop1MellinWeight_of_ne_zero g hw_ne, norm_mul]
    have h2re : |(2 * w).re| < a := by
      have : (2 * w).re = 2 * w.re := by simp
      rw [this, abs_mul, abs_of_pos two_pos]; linarith
    have him2 : |(2 * w).im| = 2 * |w.im| := by
      have : (2 * w).im = 2 * w.im := by simp
      rw [this, abs_mul, abs_of_pos two_pos]
    have hg_bd := hgrowth (2 * w) h2re (by linarith)
    rw [him2, show b * (2 * |w.im|) / 2 = b * |w.im| by ring] at hg_bd
    have hwnorm : ‖w‖ ≤ max c 1 * (1 + |w.im|) := by
      have := Complex.norm_le_abs_re_add_abs_im w
      have := le_max_left c 1; have := le_max_right c 1; nlinarith [abs_nonneg w.im]
    calc ‖w‖ * ‖g (2 * w)‖
        ≤ (max c 1 * (1 + |w.im|)) * (C₀ * Real.exp (b * |w.im|)) :=
          mul_le_mul hwnorm hg_bd.le (norm_nonneg _) (by positivity)
      _ = C₂ * (1 + |w.im|) * Real.exp (b * |w.im|) := by dsimp only [C₂]; ring
      _ ≤ max C₁ C₂ * (1 + |w.im|) * Real.exp (b * |w.im|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Real.exp_pos _).le
  · replace him : |w.im| ≤ 1 := not_lt.mp him
    have hexp_ge : Real.exp (-|b|) ≤ Real.exp (b * |w.im|) := Real.exp_le_exp.mpr <| by
      have := neg_abs_le b; have := mul_le_mul_of_nonneg_left him (abs_nonneg b)
      nlinarith [abs_nonneg w.im]
    calc ‖prop1MellinWeight g w‖
        ≤ max ‖prop1MellinWeight g w₀‖ 1 :=
          (hmax ⟨abs_le.mp hw, abs_le.mp him⟩).trans (le_max_left _ _)
      _ = C₁ * 1 * Real.exp (-|b|) := by
          dsimp only [C₁]; rw [mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
      _ ≤ C₁ * (1 + |w.im|) * Real.exp (b * |w.im|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg w.im]) hC₁.le)
            hexp_ge (Real.exp_pos _).le (by positivity)
      _ ≤ max C₁ C₂ * (1 + |w.im|) * Real.exp (b * |w.im|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le

/-- Inverse-Mellin integral defining the Proposition 1 kernel `f(e^u)` along `Re w = γ`. -/
def prop1KernelLogAt (g : ℂ → ℂ) (γ : ℝ) (u : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))

/-- Unfolding lemma for `prop1KernelLogAt`. -/
theorem prop1KernelLogAt_def (g : ℂ → ℂ) (γ : ℝ) (u : ℂ) :
    prop1KernelLogAt g γ u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u)) := by rfl

/-- The Proposition 1 kernel `f(e^u)` on the logarithmic covering strip `|Im u| < |b|`,
evaluated canonically on the imaginary axis `γ = 0`. -/
def prop1KernelLog (g : ℂ → ℂ) (u : ℂ) : ℂ :=
  prop1KernelLogAt g 0 u

/-- Unfolding lemma for `prop1KernelLog`. -/
theorem prop1KernelLog_def (g : ℂ → ℂ) (u : ℂ) :
    prop1KernelLog g u = prop1KernelLogAt g 0 u := by rfl

/-- The principal-branch Proposition 1 kernel `f(x) = prop1KernelLog g (Complex.log x)`. -/
def prop1Kernel (g : ℂ → ℂ) (x : ℂ) : ℂ :=
  prop1KernelLog g (Complex.log x)

/-- Unfolding lemma for `prop1Kernel`. -/
theorem prop1Kernel_def (g : ℂ → ℂ) (x : ℂ) :
    prop1Kernel g x = prop1KernelLog g (Complex.log x) := by rfl

private lemma norm_exp_neg_vertical_mul (x y : ℝ) (u : ℂ) :
    ‖Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) * u))‖ =
      Real.exp (-x * u.re + y * u.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

private lemma continuous_prop1MellinWeight_vertical {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {γ : ℝ} (hγ : |γ| < a / 2) :
    Continuous (fun y : ℝ ↦ prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hopen : IsOpen {w : ℂ | |w.re| < a / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hmem : (γ : ℂ) + (y : ℂ) * Complex.I ∈ {w : ℂ | |w.re| < a / 2} := by simpa using hγ
  have hca : ContinuousAt (fun t : ℝ ↦ (γ : ℂ) + (t : ℂ) * Complex.I) y :=
    (by fun_prop : Continuous fun t : ℝ ↦ (γ : ℂ) + (t : ℂ) * Complex.I).continuousAt
  exact ContinuousAt.comp (f := fun t : ℝ ↦ (γ : ℂ) + (t : ℂ) * Complex.I)
    ((differentiableOn_prop1MellinWeight hg).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    hca

private lemma exists_norm_prop1_integrand_le {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_neg : b < 0) {c δ : ℝ} (hc : c < a / 2) (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, |x| ≤ c → ∀ u : ℂ, |u.im| ≤ |b| - δ →
      ‖prop1MellinWeight g ((x : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
        M * Real.exp (-x * u.re) * Real.exp (-(δ / 2) * |y|) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_prop1MellinWeight_le_on_strip hg hc
  obtain ⟨C₁, hC₁, hpoly⟩ := exists_poly_exp_neg_le 1 hδ
  refine ⟨C * C₁, mul_pos hC hC₁, fun x y hx u hu ↦ ?_⟩
  have h1 := hbd ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hx)
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [him] at h1
  have hyu : y * u.im ≤ (|b| - δ) * |y| :=
    (le_abs_self _).trans <| by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hexp : Real.exp (b * |y|) * Real.exp (-x * u.re + y * u.im) ≤
      Real.exp (-x * u.re) * Real.exp (-δ * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by rw [abs_of_neg hb_neg] at hyu; linarith)
  have h2 := hpoly y; rw [pow_one] at h2
  rw [norm_mul, norm_exp_neg_vertical_mul]
  calc ‖prop1MellinWeight g ((x : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (-x * u.re + y * u.im)
      ≤ (C * (1 + |y|) * Real.exp (b * |y|)) * Real.exp (-x * u.re + y * u.im) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = C * (1 + |y|) * (Real.exp (b * |y|) * Real.exp (-x * u.re + y * u.im)) := by ring
    _ ≤ C * (1 + |y|) * (Real.exp (-x * u.re) * Real.exp (-δ * |y|)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C * Real.exp (-x * u.re) * ((1 + |y|) * Real.exp (-δ * |y|)) := by ring
    _ ≤ C * Real.exp (-x * u.re) * (C₁ * Real.exp (-(δ / 2) * |y|)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * C₁ * Real.exp (-x * u.re) * Real.exp (-(δ / 2) * |y|) := by ring

/-- Vertical integrability of the `prop1KernelLogAt` integrand when `b < 0`, `|γ| < a / 2`, and
`|Im u| < |b|`. -/
theorem integrable_prop1KernelLogAt_integrand {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_neg : b < 0) {γ : ℝ} (hγ : |γ| < a / 2)
    {u : ℂ} (hu : |u.im| < |b|) :
    Integrable (fun y : ℝ ↦ prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))) volume := by
  have hδ : 0 < |b| - |u.im| := sub_pos.mpr hu
  obtain ⟨M, _, hM⟩ := exists_norm_prop1_integrand_le hg hb_neg hγ hδ
  have hcont : Continuous (fun y : ℝ ↦ prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))) :=
    (continuous_prop1MellinWeight_vertical hg hγ).mul (by fun_prop)
  exact ((integrable_exp_neg_mul_abs (half_pos hδ)).const_mul (M * Real.exp (-γ * u.re))).mono'
    hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ hM γ y le_rfl u (by linarith))

/-- Contour independence: `prop1KernelLogAt g γ u = prop1KernelLog g u` for all `|γ| < a / 2`
and `|Im u| < |b|`. -/
theorem prop1KernelLogAt_eq {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {γ : ℝ} (hγ : |γ| < a / 2) {u : ℂ} (hu : |u.im| < |b|) :
    prop1KernelLogAt g γ u = prop1KernelLog g u := by
  rw [prop1KernelLog_def, prop1KernelLogAt_def, prop1KernelLogAt_def]; congr 1
  let c₁ : ℝ := min γ 0; let c₂ : ℝ := max γ 0
  have hc₁₂ : c₁ ≤ c₂ := le_trans (min_le_right _ _) (le_max_right _ _)
  let F : ℂ → ℂ := fun w ↦ prop1MellinWeight g w * Complex.exp (-(w * u))
  have hx_le : ∀ x ∈ Set.Icc c₁ c₂, |x| ≤ |γ| := fun x hx ↦
    abs_le.mpr ⟨le_trans (le_min (neg_abs_le γ) (neg_nonpos.mpr (abs_nonneg γ))) hx.1,
      le_trans hx.2 (max_le (le_abs_self γ) (abs_nonneg γ))⟩
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | w.re ∈ Set.Icc c₁ c₂} :=
    ((differentiableOn_prop1MellinWeight hg).mono fun w hw ↦
      lt_of_le_of_lt (hx_le w.re hw) hγ).mul
      (Complex.differentiable_exp.comp
        (differentiable_id.mul (differentiable_const u)).neg).differentiableOn
  have hF_int1 : Integrable (fun y : ℝ ↦ F ((c₁ : ℂ) + (y : ℂ) * Complex.I)) :=
    integrable_prop1KernelLogAt_integrand hg hb_neg
      (lt_of_le_of_lt (hx_le c₁ ⟨le_rfl, hc₁₂⟩) hγ) hu
  have hF_int2 : Integrable (fun y : ℝ ↦ F ((c₂ : ℂ) + (y : ℂ) * Complex.I)) :=
    integrable_prop1KernelLogAt_integrand hg hb_neg
      (lt_of_le_of_lt (hx_le c₂ ⟨hc₁₂, le_rfl⟩) hγ) hu
  have hδ : 0 < |b| - |u.im| := sub_pos.mpr hu
  obtain ⟨M, hM, hbd⟩ := exists_norm_prop1_integrand_le hg hb_neg hγ hδ
  have hF_vanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc c₁ c₂, ∀ y : ℝ, T₀ ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := fun ε hε ↦ by
    let B : ℝ := M * Real.exp (|γ| * |u.re|)
    have hB : 0 < B := by positivity
    refine ⟨(1 / ((|b| - |u.im|) / 2)) * Real.log (B / ε), fun x hx y hy ↦ ?_⟩
    have hxu : -x * u.re ≤ |γ| * |u.re| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (hx_le x hx) (abs_nonneg _)
    have h1 := hbd x y (hx_le x hx) u (by linarith)
    have h2 : ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        B * Real.exp (-((|b| - |u.im|) / 2) * |y|) :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxu) hM.le) (Real.exp_pos _).le)
    exact h2.trans (mul_exp_neg_le_of_log_le hB (half_pos hδ) hε hy)
  have heq := integral_vertical_eq_of_differentiableOn hc₁₂ hF_diff hF_int1 hF_int2 hF_vanish
  rcases le_total γ 0 with h | h
  · simpa [c₁, c₂, min_eq_left h, max_eq_right h, F] using heq
  · simpa [c₁, c₂, min_eq_right h, max_eq_left h, F] using heq.symm

/-- Analyticity of `prop1KernelLog g` on the horizontal strip `|Im u| < |b|`. -/
theorem analyticOnNhd_prop1KernelLog {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) : AnalyticOnNhd ℂ (prop1KernelLog g) {u : ℂ | |u.im| < |b|} := by
  have hopen : IsOpen {u : ℂ | |u.im| < |b|} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ ↦ ?_) hopen
  have hu₀_im : |u₀.im| < |b| := hu₀
  let δ : ℝ := (|b| - |u₀.im|) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hu₀_im)
  have h0a : |(0 : ℝ)| < a / 2 := by simp; linarith [hg.ha]
  obtain ⟨C, hC, hbd⟩ := exists_norm_prop1MellinWeight_le_on_strip hg (c := 0) (by linarith [hg.ha])
  obtain ⟨C₁, hC₁, hpoly⟩ := exists_poly_exp_neg_le 2 hδ
  let F : ℂ → ℝ → ℂ := fun u y ↦
    prop1MellinWeight g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * u))
  let F' : ℂ → ℝ → ℂ := fun u y ↦
    prop1MellinWeight g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      (Complex.exp (-((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * u)) *
        -(((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I))
  have hF_meas : ∀ᶠ u in 𝓝 u₀, AEStronglyMeasurable (F u) volume :=
    Filter.Eventually.of_forall fun u ↦
      ((continuous_prop1MellinWeight_vertical hg h0a).mul (by fun_prop)).aestronglyMeasurable
  have hF_int : Integrable (F u₀) volume :=
    integrable_prop1KernelLogAt_integrand hg hb_neg h0a hu₀_im
  have hF'_meas : AEStronglyMeasurable (F' u₀) volume :=
    ((continuous_prop1MellinWeight_vertical hg h0a).mul (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball u₀ δ,
      ‖F' u y‖ ≤ C * C₁ * Real.exp (-(δ / 2) * |y|) :=
    Filter.Eventually.of_forall fun y u hu ↦ by
      have him_diff : |u.im - u₀.im| < δ := by
        simpa [Complex.sub_im] using
          lt_of_le_of_lt (Complex.abs_im_le_norm _) (mem_ball_iff_norm.mp hu)
      have him : |u.im| ≤ |u₀.im| + δ := by
        have := abs_sub_abs_le_abs_sub u.im u₀.im; linarith
      have h1 := hbd (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) (by simp)
      have hwim : (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [hwim] at h1
      have hnorm_y : ‖-(((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ = |y| := by
        simp [Complex.norm_real]
      have hyu : y * u.im ≤ (|u₀.im| + δ) * |y| :=
        (le_abs_self _).trans <| by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right him (abs_nonneg _)
      have hexp : Real.exp (b * |y|) * Real.exp (y * u.im) ≤ Real.exp (-δ * |y|) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have habs : |b| = -b := abs_of_neg hb_neg
        dsimp only [δ] at hyu ⊢; nlinarith [abs_nonneg y]
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_exp_neg_vertical_mul, hnorm_y, neg_zero, zero_mul, zero_add]
      calc ‖prop1MellinWeight g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ *
            (Real.exp (y * u.im) * |y|)
          ≤ (C * (1 + |y|) * Real.exp (b * |y|)) * (Real.exp (y * u.im) * (1 + |y|)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = C * (1 + |y|) ^ 2 * (Real.exp (b * |y|) * Real.exp (y * u.im)) := by ring
        _ ≤ C * (1 + |y|) ^ 2 * Real.exp (-δ * |y|) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ C * (C₁ * Real.exp (-(δ / 2) * |y|)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpoly y) hC.le
        _ = C * C₁ * Real.exp (-(δ / 2) * |y|) := by ring
  have hdiff : ∀ᵐ y ∂volume, ∀ u ∈ Metric.ball u₀ δ, HasDerivAt (fun z ↦ F z y) (F' u y) u :=
    Filter.Eventually.of_forall fun y u _ ↦ by
      let w : ℂ := ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hlin : HasDerivAt (fun z : ℂ ↦ -(w * z)) (-w) u := by
        have h1 : HasDerivAt (fun z : ℂ ↦ -(w * z)) (-(w * 1)) u :=
          ((hasDerivAt_id u).const_mul w).neg
        simpa [mul_one] using h1
      exact (hlin.cexp).const_mul _
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ hδ)
    hF_meas hF_int hF'_meas hbound ((integrable_exp_neg_mul_abs (half_pos hδ)).const_mul (C * C₁))
    hdiff).2
  have heq : prop1KernelLog g = fun u ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F u y := rfl
  rw [heq]
  exact (hderiv.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹).differentiableAt.differentiableWithinAt

/-- Analyticity of `prop1Kernel g` on `{x ∈ Complex.slitPlane | |arg x| < |b|}`. -/
theorem analyticOnNhd_prop1Kernel_slitPlane {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) :
    AnalyticOnNhd ℂ (prop1Kernel g) {x : ℂ | x ∈ Complex.slitPlane ∧ |Complex.arg x| < |b|} :=
  fun x hx ↦ (analyticOnNhd_prop1KernelLog hg hb_neg (Complex.log x)
    (by simpa [Complex.log_im] using hx.2)).comp (analyticAt_clog hx.1)

/-- Analyticity of `prop1Kernel g` on `{x ≠ 0 | |arg x| < |b|}` when `-π ≤ b < 0`. -/
theorem analyticOnNhd_prop1Kernel {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) (hb_lo : -Real.pi ≤ b) :
    AnalyticOnNhd ℂ (prop1Kernel g) {x : ℂ | x ≠ 0 ∧ |Complex.arg x| < |b|} :=
  (analyticOnNhd_prop1Kernel_slitPlane hg hb_neg).mono fun x hx ↦
    ⟨slitPlane_of_abs_arg_lt_pi hx.1 (lt_of_lt_of_le hx.2 (by rw [abs_of_neg hb_neg]; linarith)),
      hx.2⟩

/-- Symmetry `prop1KernelLog g (-u) = prop1KernelLog g u` for all `u : ℂ`. -/
theorem prop1KernelLog_neg {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) (u : ℂ) :
    prop1KernelLog g (-u) = prop1KernelLog g u := by
  rw [prop1KernelLog_def, prop1KernelLog_def, prop1KernelLogAt_def, prop1KernelLogAt_def]
  congr 1
  rw [← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦
    prop1MellinWeight g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-((((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * (-u))))]
  congr 1; ext y
  have hneg : ((0 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
      -(((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
  have hw : |(((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I).re| < a / 2 := by simp; linarith [hg.ha]
  rw [hneg, prop1MellinWeight_neg hg hw]; congr 2; ring

/-- Reciprocal symmetry `f(x⁻¹) = f(x)` on `Complex.slitPlane`. -/
theorem prop1Kernel_inv {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    prop1Kernel g x⁻¹ = prop1Kernel g x := by
  rw [prop1Kernel_def, prop1Kernel_def, log_inv_of_slitPlane hx]
  exact prop1KernelLog_neg hg (Complex.log x)

/-- Two-sided exponential bounds (eq. (15) of `arXiv:2312.03261v2`) for `prop1KernelLog g` on
any closed sub-strip `|Im u| ≤ |b| - δ`. -/
theorem exists_norm_prop1KernelLog_le {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < a / 2) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, |u.im| ≤ |b| - δ →
      ‖prop1KernelLog g u‖ ≤ C * Real.exp ((a / 2 - ε) * u.re) ∧
      ‖prop1KernelLog g u‖ ≤ C * Real.exp (-(a / 2 - ε) * u.re) := by
  let γ : ℝ := a / 2 - ε
  have hγ_pos : 0 < γ := sub_pos.mpr hε
  have hγ_abs : |γ| < a / 2 := by rw [abs_of_pos hγ_pos]; dsimp only [γ]; linarith
  obtain ⟨M, hM, hbd⟩ := exists_norm_prop1_integrand_le hg hb_neg hγ_abs hδ0
  let I₀ : ℝ := ∫ y : ℝ, Real.exp (-(δ / 2) * |y|)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C : ℝ := (2 * Real.pi)⁻¹ * (M * I₀) + 1
  have hright : ∀ u : ℂ, |u.im| ≤ |b| - δ →
      ‖prop1KernelLog g u‖ ≤ C * Real.exp (-γ * u.re) := fun u hu ↦ by
    rw [← prop1KernelLogAt_eq hg hb_neg hγ_abs (by linarith), prop1KernelLogAt_def, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hnorm_le : ‖∫ y : ℝ, prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
        M * Real.exp (-γ * u.re) * I₀ := by
      rw [← integral_const_mul]
      exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_exp_neg_mul_abs (half_pos hδ0)).const_mul _)
        (Filter.Eventually.of_forall fun y ↦ hbd γ y le_rfl u hu))
    calc (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, prop1MellinWeight g ((γ : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖
        ≤ (2 * Real.pi)⁻¹ * (M * Real.exp (-γ * u.re) * I₀) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = ((2 * Real.pi)⁻¹ * (M * I₀)) * Real.exp (-γ * u.re) := by ring
      _ ≤ C * Real.exp (-γ * u.re) := by dsimp only [C]; nlinarith [Real.exp_pos (-γ * u.re)]
  refine ⟨C, by positivity, fun u hu ↦ ⟨?_, hright u hu⟩⟩
  have hneg := hright (-u) (by simpa [Complex.neg_im, abs_neg] using hu)
  rw [prop1KernelLog_neg hg u, Complex.neg_re] at hneg
  rwa [show -γ * -u.re = (a / 2 - ε) * u.re by dsimp only [γ]; ring] at hneg

/-- Forward Mellin transform of `prop1Kernel g` on `|Re w| < a / 2` (eq. (13) of
`arXiv:2312.03261v2`). -/
theorem hasMellin_prop1Kernel {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {w : ℂ} (hw : |w.re| < a / 2) :
    HasMellin (fun x : ℝ ↦ prop1Kernel g (x : ℂ)) w (prop1MellinWeight g w) := by
  have hinv : HasMellin (mellinInv 0 (prop1MellinWeight g)) w (prop1MellinWeight g w) := by
    refine hasMellin_mellinInv_of_strip (a := -a / 2) (b := a / 2) (c := 0)
      ⟨by linarith [hg.ha], by linarith [hg.ha]⟩
      (by linarith [(abs_lt.mp hw).1]) (by linarith [(abs_lt.mp hw).2])
      ((differentiableOn_prop1MellinWeight hg).mono fun z hz ↦ by
        rw [Set.mem_ofPred_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (fun σ hσ ↦ by
        have hσ_abs : |σ| < a / 2 := abs_lt.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        simpa [Complex.VerticalIntegrable] using
          integrable_prop1KernelLogAt_integrand hg hb_neg hσ_abs (u := 0)
            (by simpa [abs_of_neg hb_neg] using neg_pos.mpr hb_neg))
      (fun σ₁ σ₂ hσ₁ hσ₂ ε hε ↦ by
        by_cases h12 : σ₁ ≤ σ₂
        · let c : ℝ := max |σ₁| |σ₂|
          have hc : c < a / 2 := max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
            (abs_lt.mpr ⟨by linarith, by linarith⟩)
          have hb_pos : 0 < |b| := abs_pos.mpr hb_neg.ne
          obtain ⟨M, hM, hbd⟩ := exists_norm_prop1_integrand_le hg hb_neg hc hb_pos
          refine ⟨(1 / (|b| / 2)) * Real.log (M / ε), fun t ht σ hσ ↦ ?_⟩
          have hσ_le : |σ| ≤ c := abs_le.mpr ⟨by
            have := le_max_left |σ₁| |σ₂|; have := neg_abs_le σ₁; linarith [hσ.1], by
            have := le_max_right |σ₁| |σ₂|; have := le_abs_self σ₂; linarith [hσ.2]⟩
          have h1 : ‖prop1MellinWeight g ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              M * Real.exp (-(|b| / 2) * |t|) := by
            simpa using hbd σ t hσ_le 0 (by simp)
          exact h1.trans (mul_exp_neg_le_of_log_le hM (half_pos hb_pos) hε ht)
        · exact ⟨0, fun _ _ σ hσ ↦ absurd (hσ.1.trans hσ.2) h12⟩)
  refine hasMellin_congr_Ioi hinv fun x hx ↦ ?_
  have hx' : 0 < x := hx
  rw [← holomorphicMellinInv_ofReal_eq_mellinInv 0 (prop1MellinWeight g) hx',
    holomorphicMellinInv_apply, prop1Kernel_def, prop1KernelLog_def, prop1KernelLogAt_def]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; congr 1; ext y; rw [mul_comm]; congr 2; ring

/-- Mellin transform of `prop1Kernel g` for `w ≠ 0` in `|Re w| < a / 2`:
`∫_0^∞ f(x) x^{w - 1} dx = w g(2 w)`. -/
theorem hasMellin_prop1Kernel_of_ne_zero {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {w : ℂ} (hw : |w.re| < a / 2) (hw0 : w ≠ 0) :
    HasMellin (fun x : ℝ ↦ prop1Kernel g (x : ℂ)) w (w * g (2 * w)) := by
  simpa [prop1MellinWeight_of_ne_zero g hw0] using hasMellin_prop1Kernel hg hb_neg hw

/-- Logarithmic-coordinate version of `hasMellin_prop1Kernel`. -/
theorem hasMellin_prop1KernelLog {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {w : ℂ} (hw : |w.re| < a / 2) :
    HasMellin (fun x : ℝ ↦ prop1KernelLog g (Real.log x)) w (prop1MellinWeight g w) :=
  hasMellin_congr_Ioi (hasMellin_prop1Kernel hg hb_neg hw) fun x hx ↦ by
    rw [prop1Kernel_def, ← Complex.ofReal_log (Set.mem_Ioi.mp hx).le]

private lemma exists_norm_deriv_prop1KernelLog_le {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_neg : b < 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < a / 2)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, |u.im| ≤ |b| - δ →
      ‖deriv (prop1KernelLog g) u‖ ≤ C * Real.exp ((a / 2 - ε) * u.re) ∧
      ‖deriv (prop1KernelLog g) u‖ ≤ C * Real.exp (-(a / 2 - ε) * u.re) := by
  let r : ℝ := δ / 2; have hr : 0 < r := half_pos hδ0
  obtain ⟨C, hC, hbd⟩ :=
    exists_norm_prop1KernelLog_le hg hb_neg hε0 hε hr
  let γ : ℝ := a / 2 - ε; have hγ : 0 < γ := sub_pos.mpr hε
  let K : ℝ := 2 * C * Real.exp (γ * r) / r
  refine ⟨K, by positivity, fun u hu ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ (prop1KernelLog g) (Metric.ball u r) :=
    (analyticOnNhd_prop1KernelLog hg hb_neg).differentiableOn.mono fun w hw ↦ by
      have him : |w.im - u.im| < r := by
        simpa [Complex.sub_im] using
          lt_of_le_of_lt (Complex.abs_im_le_norm _) (mem_ball_iff_norm.mp hw)
      change |w.im| < |b|
      have := abs_sub_abs_le_abs_sub w.im u.im; dsimp only [r] at him; linarith
  have hdir : ∀ sgn : ℝ, |sgn| = 1 →
      ‖deriv (prop1KernelLog g) u‖ ≤ K * Real.exp (sgn * γ * u.re) := fun sgn hsgn ↦ by
    let M : ℝ := C * Real.exp (γ * r) * Real.exp (sgn * γ * u.re)
    have hstep : ∀ z : ℂ, |z.im| ≤ |b| - r →
        ‖prop1KernelLog g z‖ ≤ C * Real.exp (sgn * γ * z.re) := fun z hz ↦ by
      rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl
      · simpa [γ] using (hbd z hz).1
      · simpa [γ, neg_mul] using (hbd z hz).2
    have hmaps : MapsTo (prop1KernelLog g) (Metric.ball u r)
        (Metric.closedBall (prop1KernelLog g u) (2 * M)) := fun w hw ↦ by
      have hd : ‖w - u‖ < r := mem_ball_iff_norm.mp hw
      have hre : |w.re - u.re| < r := by
        simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd
      have him : |w.im - u.im| < r := by
        simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
      have hw_im : |w.im| ≤ |b| - r := by
        have := abs_sub_abs_le_abs_sub w.im u.im; dsimp only [r] at him ⊢; linarith
      have hw_bd : ‖prop1KernelLog g w‖ ≤ M := (hstep w hw_im).trans <| by
        dsimp only [M]; rw [mul_assoc C, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        have h1 : sgn * γ * (w.re - u.re) ≤ γ * r := (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hγ]
          exact mul_le_mul_of_nonneg_left hre.le hγ.le
        linarith
      have hu_bd : ‖prop1KernelLog g u‖ ≤ M := (hstep u (by dsimp only [r]; linarith)).trans <| by
        have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ γ * r)
        have : 0 ≤ C * Real.exp (sgn * γ * u.re) := by positivity
        dsimp only [M]; nlinarith
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
    exact (Complex.norm_deriv_le_div_of_mapsTo_ball hdiff hmaps hr).trans_eq
      (by dsimp only [K, M]; ring)
  exact ⟨by simpa [γ] using hdir 1 (by norm_num),
    by simpa [γ, neg_mul] using hdir (-1) (by norm_num)⟩

private lemma integrableOn_prop1_rhs_bound {α : ℝ} (hα : 0 < α) (C₁ C₂ : ℝ) :
    IntegrableOn (fun v : ℝ ↦ if v ≤ 1 then C₁ * v ^ (α - 1) else C₂ * Real.exp (-v / 2))
      (Set.Ioi (0 : ℝ)) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun v : ℝ ↦ C₁ * v ^ (α - 1)) (Set.Ioc (0 : ℝ) 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith : (-1 : ℝ) < α - 1)).1).const_mul C₁
    exact h1.congr_fun (fun v hv ↦ by dsimp only; simp [hv.2]) measurableSet_Ioc
  · have h2 : IntegrableOn (fun v : ℝ ↦ C₂ * Real.exp (-(1 / 2 : ℝ) * v)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) (1 : ℝ)).const_mul C₂
    exact h2.congr_fun (fun v hv ↦ by
      dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hv))]; congr 2; ring)
      measurableSet_Ioi

private lemma analyticOnNhd_prop1_conv_integral {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_neg : b < 0) {s : ℂ} (hs : -a < s.re) :
    AnalyticOnNhd ℂ
      (fun u : ℂ ↦ ∫ v in Set.Ioi (0 : ℝ),
        upperIncompleteGamma (s / 2) (v : ℂ) *
          prop1KernelLog g (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹)
      {u : ℂ | |u.im| < |b|} := by
  have hopen : IsOpen {u : ℂ | |u.im| < |b|} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.analyticOnNhd (fun u₀ hu₀ ↦ ?_) hopen
  have hu₀_im : |u₀.im| < |b| := hu₀
  let μ : ℝ := a / 2 + min 0 (s.re / 2)
  have hμ : 0 < μ := by
    dsimp only [μ]; rcases le_total 0 (s.re / 2) with h | h
    · rw [min_eq_left h]; linarith [hg.ha]
    · rw [min_eq_right h]; linarith
  let ε : ℝ := min (a / 4) (μ / 4)
  have hε0 : 0 < ε := lt_min (by linarith [hg.ha]) (by positivity)
  have hε : ε < a / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [hg.ha])
  let ε' : ℝ := μ / 4; have hε' : 0 < ε' := by positivity
  let α : ℝ := min 0 (s.re / 2) - ε' + (a / 2 - ε)
  have hα : 0 < α := by
    have : ε ≤ μ / 4 := min_le_right _ _; dsimp only [α, ε', μ] at this ⊢; linarith
  let δ : ℝ := (|b| - |u₀.im|) / 2
  have hδ0 : 0 < δ := half_pos (sub_pos.mpr hu₀_im)
  obtain ⟨C_f, hC_f, hbd_f⟩ := exists_norm_prop1KernelLog_le hg hb_neg hε0 hε hδ0
  obtain ⟨C_d, hC_d, hbd_d⟩ := exists_norm_deriv_prop1KernelLog_le hg hb_neg hε0 hε hδ0
  obtain ⟨C_o, hC_o, hbd_o⟩ := exists_norm_upperIncompleteGamma_ofReal_origin_le (s / 2) hε'
  obtain ⟨C_t, hC_t, hbd_t⟩ := exists_norm_upperIncompleteGamma_ofReal_tail_le (s / 2)
  let γ : ℝ := a / 2 - ε; have hγ : 0 < γ := sub_pos.mpr hε
  let F : ℂ → ℝ → ℂ := fun u v ↦
    upperIncompleteGamma (s / 2) (v : ℂ) * prop1KernelLog g (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹
  let F' : ℂ → ℝ → ℂ := fun u v ↦
    upperIncompleteGamma (s / 2) (v : ℂ) *
      deriv (prop1KernelLog g) (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹
  have hcont_Γ : ContinuousOn (fun v : ℝ ↦ upperIncompleteGamma (s / 2) (v : ℂ)) (Set.Ioi 0) :=
    fun v hv ↦ by
      have h1 : ContinuousAt (fun p : ℂ × ℂ ↦ upperIncompleteGamma p.1 p.2) (s / 2, (v : ℂ)) :=
        (analyticOnNhd_upperIncompleteGamma (s / 2, (v : ℂ))
          ⟨trivial, Complex.ofReal_mem_slitPlane.mpr hv⟩).continuousAt
      have h2 : ContinuousAt (fun t : ℝ ↦ (s / 2, (t : ℂ))) v :=
        continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt (x := v))
      exact (ContinuousAt.comp (f := fun t : ℝ ↦ (s / 2, (t : ℂ))) h1 h2).continuousWithinAt
  have hcont_inv : ContinuousOn (fun v : ℝ ↦ (v : ℂ)⁻¹) (Set.Ioi 0) := fun v hv ↦
    ((Complex.continuous_ofReal.continuousAt (x := v)).inv₀
      (Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hv).ne')).continuousWithinAt
  have hball_im : ∀ u ∈ Metric.ball u₀ δ,
      |u.im| ≤ |b| - δ ∧ |u.re| ≤ |u₀.re| + δ := fun u hu ↦ by
    have hd := mem_ball_iff_norm.mp hu
    have him : |u.im - u₀.im| < δ := by
      simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd
    have hre : |u.re - u₀.re| < δ := by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd
    exact ⟨by have := abs_sub_abs_le_abs_sub u.im u₀.im; dsimp only [δ] at him ⊢; linarith,
      by have := abs_sub_abs_le_abs_sub u.re u₀.re; linarith⟩
  have hcont_shift : ∀ {h : ℂ → ℂ}, ContinuousOn h {z : ℂ | |z.im| < |b|} →
      ∀ u : ℂ, |u.im| < |b| →
      ContinuousOn (fun v : ℝ ↦ h (u - (Real.log v : ℂ))) (Set.Ioi 0) := fun hh u hu v hv ↦ by
    have hv0 : 0 < v := hv
    have hmem : u - (Real.log v : ℂ) ∈ {z : ℂ | |z.im| < |b|} := by
      simpa [Complex.sub_im] using hu
    have hca : ContinuousAt (fun t : ℝ ↦ u - (Real.log t : ℂ)) v :=
      continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt (x := Real.log v)).comp
        (Real.continuousAt_log hv0.ne'))
    exact (ContinuousAt.comp (f := fun t : ℝ ↦ u - (Real.log t : ℂ))
      (hh.continuousAt (hopen.mem_nhds hmem)) hca).continuousWithinAt
  have hmeas_F : ∀ u ∈ Metric.ball u₀ δ,
      AEStronglyMeasurable (F u) (volume.restrict (Set.Ioi 0)) := fun u hu ↦
    ((hcont_Γ.mul (hcont_shift (analyticOnNhd_prop1KernelLog hg hb_neg).continuousOn u
      (by linarith [(hball_im u hu).1]))).mul hcont_inv).aestronglyMeasurable measurableSet_Ioi
  have hmeas_F' : AEStronglyMeasurable (F' u₀) (volume.restrict (Set.Ioi 0)) :=
    ((hcont_Γ.mul (hcont_shift (analyticOnNhd_prop1KernelLog hg hb_neg).deriv.continuousOn u₀
      hu₀_im)).mul hcont_inv).aestronglyMeasurable measurableSet_Ioi
  have hpt : ∀ {K : ℝ} (hK : 0 < K) {h : ℂ → ℂ}
      (hh : ∀ w : ℂ, |w.im| ≤ |b| - δ →
        ‖h w‖ ≤ K * Real.exp (γ * w.re) ∧ ‖h w‖ ≤ K * Real.exp (-γ * w.re))
      {u : ℂ} (hu : u ∈ Metric.ball u₀ δ) {v : ℝ} (hv : 0 < v),
      ‖upperIncompleteGamma (s / 2) (v : ℂ) * h (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹‖ ≤
        if v ≤ 1 then (C_o * K * Real.exp (γ * (|u₀.re| + δ))) * v ^ (α - 1)
        else (C_t * K * Real.exp (γ * (|u₀.re| + δ))) * Real.exp (-v / 2) := by
    intro K hK h hh u hu v hv
    have him : |(u - (Real.log v : ℂ)).im| ≤ |b| - δ := by
      simpa [Complex.sub_im] using (hball_im u hu).1
    have hre_u := (hball_im u hu).2
    have hre_sub : (u - (Real.log v : ℂ)).re = u.re - Real.log v := by simp
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le]
    split_ifs with hv1
    · have h2 := (hh (u - (Real.log v : ℂ)) him).2
      rw [hre_sub, show -γ * (u.re - Real.log v) = -γ * u.re + Real.log v * γ by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hv] at h2
      have hexp_u : Real.exp (-γ * u.re) ≤ Real.exp (γ * (|u₀.re| + δ)) :=
        Real.exp_le_exp.mpr (by have := neg_le_abs u.re; nlinarith)
      have hpow : v ^ (min 0 (s / 2).re - ε') * v ^ γ * v⁻¹ = v ^ (α - 1) := by
        rw [← Real.rpow_add hv, ← Real.rpow_neg_one, ← Real.rpow_add hv]
        congr 1; simp only [α, γ, Complex.div_ofNat_re]; ring
      calc ‖upperIncompleteGamma (s / 2) (v : ℂ)‖ * ‖h (u - (Real.log v : ℂ))‖ * v⁻¹
          ≤ (C_o * v ^ (min 0 (s / 2).re - ε')) *
              (K * (Real.exp (γ * (|u₀.re| + δ)) * v ^ γ)) * v⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hbd_o v hv hv1) (h2.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hexp_u (Real.rpow_nonneg hv.le _)) hK.le))
                (norm_nonneg _) (by positivity)) (by positivity)
        _ = (C_o * K * Real.exp (γ * (|u₀.re| + δ))) * v ^ (α - 1) := by rw [← hpow]; ring
    · replace hv1 : 1 ≤ v := (not_le.mp hv1).le
      have h2 := (hh (u - (Real.log v : ℂ)) him).1
      rw [hre_sub, show γ * (u.re - Real.log v) = γ * u.re + (-γ) * Real.log v by ring,
        Real.exp_add] at h2
      have hexp_v : Real.exp ((-γ) * Real.log v) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := Real.log_nonneg hv1; nlinarith)
      have hexp_u : Real.exp (γ * u.re) ≤ Real.exp (γ * (|u₀.re| + δ)) :=
        Real.exp_le_exp.mpr (by have := le_abs_self u.re; nlinarith)
      calc ‖upperIncompleteGamma (s / 2) (v : ℂ)‖ * ‖h (u - (Real.log v : ℂ))‖ * v⁻¹
          ≤ (C_t * Real.exp (-v / 2)) * (K * (Real.exp (γ * (|u₀.re| + δ)) * 1)) * 1 :=
            mul_le_mul (mul_le_mul (hbd_t v hv1) (h2.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_u hexp_v (Real.exp_pos _).le (Real.exp_pos _).le) hK.le))
              (norm_nonneg _) (by positivity)) (inv_le_one_of_one_le₀ hv1)
              (by positivity) (by positivity)
        _ = (C_t * K * Real.exp (γ * (|u₀.re| + δ))) * Real.exp (-v / 2) := by ring
  have hF_int : Integrable (F u₀) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_prop1_rhs_bound hα
      (C_o * C_f * Real.exp (γ * (|u₀.re| + δ)))
      (C_t * C_f * Real.exp (γ * (|u₀.re| + δ)))).mono'
      (hmeas_F u₀ (Metric.mem_ball_self hδ0))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          exact hpt hC_f hbd_f (Metric.mem_ball_self hδ0) hv)
  have hbound : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball u₀ δ,
      ‖F' u v‖ ≤ if v ≤ 1 then (C_o * C_d * Real.exp (γ * (|u₀.re| + δ))) * v ^ (α - 1)
        else (C_t * C_d * Real.exp (γ * (|u₀.re| + δ))) * Real.exp (-v / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv u hu
    exact hpt hC_d hbd_d hu hv
  have hdiff : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ u ∈ Metric.ball u₀ δ,
      HasDerivAt (fun z ↦ F z v) (F' u v) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ u hu
    have him : |(u - (Real.log v : ℂ)).im| < |b| := by
      simpa [Complex.sub_im] using lt_of_le_of_lt (hball_im u hu).1 (by linarith)
    have hda := ((analyticOnNhd_prop1KernelLog hg hb_neg).differentiableOn.differentiableAt
      (hopen.mem_nhds him)).hasDerivAt
    have hd1 : HasDerivAt (fun z : ℂ ↦ prop1KernelLog g (z - (Real.log v : ℂ)))
        (deriv (prop1KernelLog g) (u - (Real.log v : ℂ))) u := by
      have hc := hda.comp u ((hasDerivAt_id u).sub_const ((Real.log v : ℝ) : ℂ))
      simpa [Function.comp_def] using hc
    exact (hd1.const_mul _).mul_const _
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ hδ0)
    (Filter.Eventually.mono (Metric.ball_mem_nhds u₀ hδ0) hmeas_F) hF_int hmeas_F' hbound
    (integrableOn_prop1_rhs_bound hα
      (C_o * C_d * Real.exp (γ * (|u₀.re| + δ)))
      (C_t * C_d * Real.exp (γ * (|u₀.re| + δ))))
    hdiff).2).differentiableAt.differentiableWithinAt

/-- **Proposition 1** (`arXiv:2312.03261v2`, eq. (14)) on the universal logarithmic covering strip
`|Im u| < |b|` for `Re s > -a` and `b < 0`. -/
theorem proposition_1_log {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) (hb_neg : b < 0)
    {s u : ℂ} (hs : -a < s.re) (hu : |u.im| < |b|) :
    mellinKernelLog a g s u =
      Complex.exp (-s * u / 2) *
        ∫ v in Set.Ioi (0 : ℝ),
          upperIncompleteGamma (s / 2) (v : ℂ) *
            prop1KernelLog g (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹ := by
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (-s * z / 2) *
      ∫ v in Set.Ioi (0 : ℝ),
        upperIncompleteGamma (s / 2) (v : ℂ) *
          prop1KernelLog g (z - (Real.log v : ℂ)) * (v : ℂ)⁻¹
  have hF_an : AnalyticOnNhd ℂ F {z : ℂ | |z.im| < |b|} :=
    ((Complex.differentiable_exp.comp
      ((differentiable_id.const_mul (-s)).div_const 2)).differentiableOn.analyticOnNhd
      isOpen_univ |>.mono (Set.subset_univ _)).mul (analyticOnNhd_prop1_conv_integral hg hb_neg hs)
  have hK_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ mellinKernelLog a g s z) {z : ℂ | |z.im| < |b|} :=
    fun z hz ↦ (analyticOnNhd_mellinKernelLog hg (s, z) (mem_kuznetsovLogDomain.mpr
      ⟨hs, by
        have hz' : |z.im| < -b := by simpa [abs_of_neg hb_neg] using hz
        linarith [Real.pi_pos]⟩)).comp
      (analyticAt_const.prod analyticAt_id)
  let f₁ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-(s / 2)) * upperIncompleteGamma (s / 2) (t : ℂ)
  let f₂ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-(s / 2)) * prop1Kernel g (t : ℂ)
  let σ : ℝ := canonicalContour a s
  have hσ := canonicalContour_mem_Ioo (by linarith [hg.ha]) hs
  have hconv_eq : EqOn (mellinMulConv f₁ f₂) (fun x : ℝ ↦ F (Real.log x)) (Set.Ioi 0) := by
    intro x hx; dsimp only [F]
    have hx' : 0 < x := hx
    rw [mellinMulConv_comm f₁ f₂ hx', mellinMulConv_eq_integral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv' : 0 < v := hv; have hxv : 0 < x / v := div_pos hx' hv'
    dsimp only [f₁, f₂]
    have hcpow : ((x / v : ℝ) : ℂ) ^ (-(s / 2)) * (v : ℂ) ^ (-(s / 2)) =
        Complex.exp (-s * (Real.log x : ℂ) / 2) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxv.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv'.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hxv.le, ← Complex.ofReal_log hv'.le,
        Real.log_div hx'.ne' hv'.ne', Complex.ofReal_sub]; congr 1; ring
    have hker : prop1Kernel g ((x / v : ℝ) : ℂ) =
        prop1KernelLog g ((Real.log x : ℂ) - (Real.log v : ℂ)) := by
      rw [prop1Kernel_def, ← Complex.ofReal_log hxv.le, Real.log_div hx'.ne' hv'.ne',
        Complex.ofReal_sub]
    rw [hker, Complex.real_smul, Complex.ofReal_inv]
    calc (v : ℂ)⁻¹ * (((x / v : ℝ) : ℂ) ^ (-(s / 2)) *
          prop1KernelLog g ((Real.log x : ℂ) - (Real.log v : ℂ)) *
          ((v : ℂ) ^ (-(s / 2)) * upperIncompleteGamma (s / 2) (v : ℂ)))
        = (((x / v : ℝ) : ℂ) ^ (-(s / 2)) * (v : ℂ) ^ (-(s / 2))) *
            (upperIncompleteGamma (s / 2) (v : ℂ) *
              prop1KernelLog g ((Real.log x : ℂ) - (Real.log v : ℂ)) * (v : ℂ)⁻¹) := by ring
      _ = _ := by rw [hcpow]
  have hmel_F : ∀ y : ℝ, HasMellin (fun x : ℝ ↦ F (Real.log x)) ((σ : ℂ) + (y : ℂ) * Complex.I)
      (Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
        g (2 * ((σ : ℂ) + (y : ℂ) * Complex.I) - s)) := fun y ↦ by
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = σ := by simp [w]
    have hw_pos : 0 < w.re := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ max 0 s.re / 2)
      (hw_re ▸ hσ.1)
    have hws_pos : 0 < (w - s / 2).re := by
      rw [Complex.sub_re, Complex.div_ofNat_re, hw_re]
      have : s.re / 2 ≤ max 0 s.re / 2 :=
        div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two
      linarith [hσ.1]
    have hws_ne : w - s / 2 ≠ 0 := fun h0 ↦ by simp [h0] at hws_pos
    have hws_abs : |(w - s / 2).re| < a / 2 := by
      rw [abs_of_pos hws_pos, Complex.sub_re, Complex.div_ofNat_re, hw_re]; linarith [hσ.2]
    have hm1 := hasMellin_cpow_neg_mul_upperIncompleteGamma hw_pos hws_pos
    have hm2_base := hasMellin_prop1Kernel_of_ne_zero hg hb_neg hws_abs hws_ne
    have hm2 : HasMellin f₂ w ((w - s / 2) * g (2 * w - s)) := by
      refine ⟨by simpa [f₂, smul_eq_mul] using
        (MellinConvergent.cpow_smul (f := fun t : ℝ ↦ prop1Kernel g (t : ℂ))
          (s := w) (a := -(s / 2))).mpr (by simpa [sub_eq_add_neg] using hm2_base.1), ?_⟩
      have heq2 : mellin f₂ w = mellin (fun t : ℝ ↦ prop1Kernel g (t : ℂ)) (w + -(s / 2)) := by
        simpa [f₂, smul_eq_mul] using
          mellin_cpow_smul (fun t : ℝ ↦ prop1Kernel g (t : ℂ)) w (-(s / 2))
      rw [heq2, ← sub_eq_add_neg, hm2_base.2, show 2 * (w - s / 2) = 2 * w - s by ring]
    have hprod := hasMellin_mellinMulConv hm1.1 hm2.1
    rw [hm1.2, hm2.2, show Complex.Gamma w / (w - s / 2) * ((w - s / 2) * g (2 * w - s)) =
      Complex.Gamma w * g (2 * w - s) by rw [← mul_assoc, div_mul_cancel₀ _ hws_ne]] at hprod
    exact hasMellin_congr_Ioi hprod hconv_eq
  have hlog_maps : MapsTo (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) (Set.Ioi 0)
      {z : ℂ | |z.im| < |b|} := fun _ _ ↦ by
    simpa [Set.mem_ofPred_eq, Complex.ofReal_im] using abs_pos.mpr hb_neg.ne
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (mapsTo_univ _ _)
  have hK_cont : ContinuousOn (fun x : ℝ ↦ mellinKernelLog a g s (Real.log x)) (Set.Ioi 0) :=
    hK_an.continuousOn.comp hlog_cont hlog_maps
  have hF_cont : ContinuousOn (fun x : ℝ ↦ F (Real.log x)) (Set.Ioi 0) :=
    hF_an.continuousOn.comp hlog_cont hlog_maps
  have hIoi := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq (σ := σ)
    (hasMellin_mellinKernelLog hg hs (w := (σ : ℂ)) (by simpa [σ] using hσ.1)
      (by simpa [σ] using hσ.2)).1
    (by simpa using (hmel_F 0).1) hK_cont hF_cont fun y ↦ by
      have hL := (hasMellin_mellinKernelLog hg hs (w := (σ : ℂ) + (y : ℂ) * Complex.I)
        (by simpa [σ] using hσ.1) (by simpa [σ] using hσ.2)).2
      have hR := (hmel_F y).2
      exact hL.trans hR.symm
  exact eqOn_strip_of_eq_ofReal (abs_pos.mpr hb_neg.ne) hK_an hF_an
    (fun r ↦ by simpa [Real.log_exp] using hIoi (Real.exp_pos r)) u hu

/-- **Proposition 1** (`arXiv:2312.03261v2`, eq. (14)) in principal-branch coordinates on the
slit sector `x ∈ Complex.slitPlane`, `|arg x| < |b|`. -/
theorem proposition_1_slitPlane {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {s x : ℂ} (hs : -a < s.re) (hx : x ∈ Complex.slitPlane)
    (harg : |Complex.arg x| < |b|) :
    mellinKernel a g s x =
      x ^ (-s / 2) *
        ∫ v in Set.Ioi (0 : ℝ),
          upperIncompleteGamma (s / 2) (v : ℂ) *
            prop1Kernel g (x / (v : ℂ)) * (v : ℂ)⁻¹ := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [mellinKernel_def, proposition_1_log hg hb_neg hs (by simpa [Complex.log_im] using harg),
    Complex.cpow_def_of_ne_zero hx0, show Complex.log x * (-s / 2) = -s * Complex.log x / 2 by ring]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
    rw [prop1Kernel_def, log_div_ofReal hx0 hv]

/-- **Proposition 1** specialized to positive real arguments `x > 0`. -/
theorem proposition_1_ofReal {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) {s : ℂ} (hs : -a < s.re) {x : ℝ} (hx : 0 < x) :
    mellinKernel a g s (x : ℂ) =
      (x : ℂ) ^ (-s / 2) *
        ∫ v in Set.Ioi (0 : ℝ),
          upperIncompleteGamma (s / 2) (v : ℂ) *
            prop1Kernel g ((x / v : ℝ) : ℂ) * (v : ℂ)⁻¹ := by
  simpa [Complex.ofReal_div] using proposition_1_slitPlane hg hb_neg hs
    (Complex.ofReal_mem_slitPlane.mpr hx)
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; exact abs_pos.mpr hb_neg.ne)

/-- Existential statement of **Proposition 1** on the universal logarithmic covering strip
`|Im u| < |b|` (valid for all `b < 0`). -/
theorem proposition_1_exists_log {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) :
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {u : ℂ | |u.im| < |b|} ∧
      (∀ u : ℂ, |u.im| < |b| → f (-u) = f u) ∧
      (∀ w : ℂ, |w.re| < a / 2 → w ≠ 0 →
        HasMellin (fun x : ℝ ↦ f (Real.log x)) w (w * g (2 * w))) ∧
      (∀ s u : ℂ, -a < s.re → |u.im| < |b| →
        mellinKernelLog a g s u =
          Complex.exp (-s * u / 2) *
            ∫ v in Set.Ioi (0 : ℝ),
              upperIncompleteGamma (s / 2) (v : ℂ) * f (u - (Real.log v : ℂ)) * (v : ℂ)⁻¹) :=
  ⟨prop1KernelLog g, analyticOnNhd_prop1KernelLog hg hb_neg,
    fun u _ ↦ prop1KernelLog_neg hg u,
    fun w hw hw0 ↦ by
      simpa [prop1MellinWeight_of_ne_zero g hw0] using hasMellin_prop1KernelLog hg hb_neg hw,
    fun _ _ hs hu ↦ proposition_1_log hg hb_neg hs hu⟩

/-- Existential statement of **Proposition 1** (`arXiv:2312.03261v2`) in principal-branch
coordinates on `{x ∈ Complex.slitPlane | |arg x| < |b|}` (valid for all `b < 0`). -/
theorem proposition_1_exists {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) :
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {x : ℂ | x ∈ Complex.slitPlane ∧ |Complex.arg x| < |b|} ∧
      (∀ x : ℂ, x ∈ Complex.slitPlane → |Complex.arg x| < |b| → f x⁻¹ = f x) ∧
      (∀ w : ℂ, |w.re| < a / 2 → w ≠ 0 →
        HasMellin (fun x : ℝ ↦ f (x : ℂ)) w (w * g (2 * w))) ∧
      (∀ s x : ℂ, -a < s.re → x ∈ Complex.slitPlane → |Complex.arg x| < |b| →
        mellinKernel a g s x =
          x ^ (-s / 2) *
            ∫ v in Set.Ioi (0 : ℝ),
              upperIncompleteGamma (s / 2) (v : ℂ) * f (x / (v : ℂ)) * (v : ℂ)⁻¹) :=
  ⟨prop1Kernel g, analyticOnNhd_prop1Kernel_slitPlane hg hb_neg,
    fun _ hx _ ↦ prop1Kernel_inv hg hx,
    fun _ hw hw0 ↦ hasMellin_prop1Kernel_of_ne_zero hg hb_neg hw hw0,
    fun _ _ hs hx harg ↦ proposition_1_slitPlane hg hb_neg hs hx harg⟩

/-- Existential statement of **Proposition 1** on the literal sector `{x ≠ 0 | |arg x| < |b|}`
when `-π ≤ b < 0`. -/
theorem proposition_1_exists_of_neg_pi_le {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_neg : b < 0) (hb_lo : -Real.pi ≤ b) :
    ∃ f : ℂ → ℂ,
      AnalyticOnNhd ℂ f {x : ℂ | x ≠ 0 ∧ |Complex.arg x| < |b|} ∧
      (∀ x : ℂ, x ≠ 0 → |Complex.arg x| < |b| → f x⁻¹ = f x) ∧
      (∀ w : ℂ, |w.re| < a / 2 → w ≠ 0 →
        HasMellin (fun x : ℝ ↦ f (x : ℂ)) w (w * g (2 * w))) ∧
      (∀ s x : ℂ, -a < s.re → x ≠ 0 → |Complex.arg x| < |b| →
        mellinKernel a g s x =
          x ^ (-s / 2) *
            ∫ v in Set.Ioi (0 : ℝ),
              upperIncompleteGamma (s / 2) (v : ℂ) * f (x / (v : ℂ)) * (v : ℂ)⁻¹) := by
  have hslit : ∀ {x : ℂ}, x ≠ 0 → |Complex.arg x| < |b| → x ∈ Complex.slitPlane :=
    fun hx0 harg ↦ slitPlane_of_abs_arg_lt_pi hx0
      (lt_of_lt_of_le harg (by rw [abs_of_neg hb_neg]; linarith))
  exact ⟨prop1Kernel g, analyticOnNhd_prop1Kernel hg hb_neg hb_lo,
    fun _ hx0 harg ↦ prop1Kernel_inv hg (hslit hx0 harg),
    fun _ hw hw0 ↦ hasMellin_prop1Kernel_of_ne_zero hg hb_neg hw hw0,
    fun _ _ hs hx0 harg ↦ proposition_1_slitPlane hg hb_neg hs (hslit hx0 harg) harg⟩

end Papers.arxiv_2312_03261
