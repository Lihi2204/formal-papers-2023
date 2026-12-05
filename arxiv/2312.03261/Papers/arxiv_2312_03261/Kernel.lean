module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.NumberTheory.LSeries.RiemannXi.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Papers.arxiv_2312_03261.ContourAndGamma
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Mellin-Barnes Kernel Construction and Theorem 1

Constructs the canonical Mellin-Barnes kernel `mellinKernelLog` on `kuznetsovLogDomain` and its
principal branch `mellinKernel` on `kuznetsovDomain` for a Kuznetsov kernel `g`
(`IsKuznetsovKernel`), and proves Theorem 1(i) and Theorem 1(ii) of `arXiv:2312.03261v1`.

## Main declarations

* Domains & predicate: `kuznetsovLogDomain`, `kuznetsovDomain`, `IsKuznetsovKernel`.
* Kernel & contour: `canonicalContour`, `mellinKernelLogAt`, `mellinKernelLog`, `mellinKernel`,
  `integrable_mellinKernelLogAt_integrand`, `mellinKernelLogAt_eq_of_mem_Ioo`,
  `mellinKernelLog_eq_at`.
* Decay, analyticity & Mellin transform: `exists_norm_mellinKernelLog_le`,
  `exists_norm_mellinKernelLog_le_on_compact`, `analyticOnNhd_mellinKernelLog`,
  `analyticOnNhd_mellinKernel_slitPlane`, `analyticOnNhd_mellinKernel_of_neg_pi_div_two_le`,
  `hasMellin_mellinKernel`, `mellin_mellinKernel`, `eqOn_mellinKernelLog_of_hasMellin`.
* Series & Theorem 1: `summable_norm_mellinKernelLog_nat`, `summable_mellinKernelLog_nat`,
  `tendstoUniformlyOn_mellinKernelLog_compact`,
  `tendstoUniformlyOn_mellinKernelLog_one_sub_compact`, `theorem_1_part_i_log`,
  `theorem_1_part_i_slitPlane`, `theorem_1_part_i`, `theorem_1_part_ii_log`,
  `theorem_1_part_ii`, `theorem_1_part_ii_of_neg_pi_div_two_le`,
  `theorem_1_part_ii_zeta_log`, `theorem_1_part_ii_zeta`.

## Source correspondence

* Section 2, Theorem 1 (parts (i) and (ii)) of `arXiv:2312.03261v1`.

## Formalization notes

* In `arXiv:2312.03261v1`, Section 2, Theorem 1(ii), uniform convergence of the two infinite
  series holds on compact subsets of `1 - a < Re(s) < a` rather than uniformly across the entire
  open strip.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Elementary Exponential Decay Helpers -/

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-c * |y|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ by
      rw [abs_of_nonpos hy]; congr 1; ring) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)

private lemma exists_rpow_mul_exp_neg_le (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      (1 + |y|) ^ r * Real.exp (-δ * |y|) ≤ C * Real.exp (-(δ / 2) * |y|) := by
  by_cases hr : r ≤ 0
  · exact ⟨1, zero_lt_one, fun y ↦ mul_le_mul
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg y]) hr)
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg y])) (Real.exp_pos _).le zero_le_one⟩
  · replace hr : 0 < r := not_le.mp hr
    let ε : ℝ := δ / (2 * r); have hε : 0 < ε := by positivity
    let M : ℝ := max 1 (1 / ε)
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M ^ r, Real.rpow_pos_of_pos hMpos r, fun y ↦ ?_⟩
    have hεM : 1 ≤ M * ε := by
      have := (div_le_iff₀ hε).mp (le_max_right (1 : ℝ) (1 / ε)); linarith
    have hbase : 1 + |y| ≤ M * Real.exp (ε * |y|) :=
      (show 1 + |y| ≤ M * (1 + ε * |y|) by
        have := le_max_left (1 : ℝ) (1 / ε); nlinarith [abs_nonneg y]).trans
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ε * |y|)]) hMpos.le)
    have hpow : (1 + |y|) ^ r ≤ M ^ r * Real.exp ((δ / 2) * |y|) :=
      (Real.rpow_le_rpow (by positivity) hbase hr.le).trans_eq <| by
        rw [Real.mul_rpow hMpos.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; dsimp only [ε]; field_simp [hr.ne']
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma mul_abs_sub_le (b x y : ℝ) : b * |x - y| ≤ b * |x| + |b| * |y| := by
  have h1 : |(|x - y| - |x|)| ≤ |y| := by
    simpa [sub_eq_add_neg] using abs_abs_sub_abs_le_abs_sub (x - y) x
  have h2 : b * (|x - y| - |x|) ≤ |b| * |y| :=
    (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
  linarith

private lemma mul_abs_add_le (b x y : ℝ) : b * |x + y| ≤ b * |x| + |b| * |y| := by
  simpa [sub_neg_eq_add, abs_neg] using mul_abs_sub_le b x (-y)

private lemma mul_exp_neg_le_of_log_le {M c δ y : ℝ} (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ)
    (hy : (1 / c) * Real.log (M / δ) ≤ |y|) : M * Real.exp (-c * |y|) ≤ δ := by
  have hlog : Real.log (M / δ) ≤ c * |y| := by
    have : c * ((1 / c) * Real.log (M / δ)) = Real.log (M / δ) := by field_simp [hc.ne']
    nlinarith
  have hexp : Real.exp (-c * |y|) ≤ δ / M := by
    rw [← Real.exp_log (div_pos hδ hM), Real.exp_le_exp, Real.log_div hδ.ne' hM.ne']
    rw [Real.log_div hM.ne' hδ.ne'] at hlog; linarith
  exact (mul_le_mul_of_nonneg_left hexp hM.le).trans_eq (by field_simp [hM.ne'])

/-! ### Section 2: Domains and the Kuznetsov Kernel Predicate -/

/-- The universal logarithmic covering domain
`{(s, u) ∈ ℂ × ℂ | -a < Re s ∧ |Im u| < π / 2 - b}` of `kuznetsovDomain a b`, where `x = exp u`. -/
def kuznetsovLogDomain (a b : ℝ) : Set (ℂ × ℂ) :=
  {p | -a < p.1.re ∧ |p.2.im| < Real.pi / 2 - b}

/-- Definitional unfolding of `kuznetsovLogDomain`. -/
theorem kuznetsovLogDomain_def (a b : ℝ) : kuznetsovLogDomain a b =
    {p | -a < p.1.re ∧ |p.2.im| < Real.pi / 2 - b} := by rfl

/-- Membership characterization for `kuznetsovLogDomain`. -/
@[simp]
theorem mem_kuznetsovLogDomain {a b : ℝ} {p : ℂ × ℂ} :
    p ∈ kuznetsovLogDomain a b ↔ -a < p.1.re ∧ |p.2.im| < Real.pi / 2 - b := by exact Iff.rfl

/-- `kuznetsovLogDomain a b` is open in `ℂ × ℂ`. -/
theorem isOpen_kuznetsovLogDomain (a b : ℝ) : IsOpen (kuznetsovLogDomain a b) := by
  rw [kuznetsovLogDomain_def]
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const)

/-- The principal-branch domain
`{(s, x) ∈ ℂ × ℂ | -a < Re s ∧ x ≠ 0 ∧ |arg x| < π / 2 - b}` from `arXiv:2312.03261v1` (4). -/
def kuznetsovDomain (a b : ℝ) : Set (ℂ × ℂ) :=
  {p | -a < p.1.re ∧ p.2 ≠ 0 ∧ |Complex.arg p.2| < Real.pi / 2 - b}

/-- Definitional unfolding of `kuznetsovDomain`. -/
theorem kuznetsovDomain_def (a b : ℝ) : kuznetsovDomain a b =
    {p | -a < p.1.re ∧ p.2 ≠ 0 ∧ |Complex.arg p.2| < Real.pi / 2 - b} := by rfl

/-- Membership characterization for `kuznetsovDomain`. -/
@[simp]
theorem mem_kuznetsovDomain {a b : ℝ} {p : ℂ × ℂ} : p ∈ kuznetsovDomain a b ↔
    -a < p.1.re ∧ p.2 ≠ 0 ∧ |Complex.arg p.2| < Real.pi / 2 - b := by exact Iff.rfl

/-- The exact hypotheses of Theorem 1 in `arXiv:2312.03261v1` on a meromorphic odd kernel
function `g : ℂ → ℂ` in the strip `|Re z| < a` with parameters `a > 1 / 2` and `b < π / 2`. -/
structure IsKuznetsovKernel (a b : ℝ) (g : ℂ → ℂ) : Prop where
  ha : (1 / 2 : ℝ) < a
  hb : b < Real.pi / 2
  odd : ∀ z : ℂ, |z.re| < a → g (-z) = -g z
  differentiableOn : DifferentiableOn ℂ g ({z : ℂ | |z.re| < a} \ {0})
  residue_zero : Tendsto (fun z : ℂ ↦ z * g z) (𝓝[≠] 0) (𝓝 1)
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| < a → 1 < |z.im| →
    ‖g z‖ < C * Real.exp (b * |z.im| / 2)

/-- Constructor for `IsKuznetsovKernel` accepting a non-strict growth bound
`‖g z‖ ≤ C * Real.exp (b * |z.im| / 2)`. -/
theorem IsKuznetsovKernel.of_le_growth {a b : ℝ} {g : ℂ → ℂ}
    (ha : (1 / 2 : ℝ) < a) (hb : b < Real.pi / 2)
    (odd : ∀ z : ℂ, |z.re| < a → g (-z) = -g z)
    (differentiableOn : DifferentiableOn ℂ g ({z : ℂ | |z.re| < a} \ {0}))
    (residue_zero : Tendsto (fun z : ℂ ↦ z * g z) (𝓝[≠] 0) (𝓝 1))
    (growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| < a → 1 < |z.im| →
      ‖g z‖ ≤ C * Real.exp (b * |z.im| / 2)) :
    IsKuznetsovKernel a b g := by
  obtain ⟨C, _, hbd⟩ := growth
  exact ⟨ha, hb, odd, differentiableOn, residue_zero, ⟨C + 1, by linarith, fun z hre him ↦
    (hbd z hre him).trans_lt (by have := Real.exp_pos (b * |z.im| / 2); nlinarith)⟩⟩

/-- On any closed vertical sub-strip `0 < c₁ ≤ Re z ≤ c₂ < a`, a Kuznetsov kernel `g` satisfies
a global exponential bound `‖g z‖ ≤ C * exp (b * |Im z| / 2)` for all `Im z : ℝ`. -/
theorem IsKuznetsovKernel.growth_strip {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hc₂ : c₂ < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc c₁ c₂ →
      ‖g z‖ ≤ C * Real.exp (b * |z.im| / 2) := by
  obtain ⟨C₀, hC₀, hgrowth⟩ := hg.growth
  let K : Set ℂ := Set.Icc c₁ c₂ ×ℂ Set.Icc (-1 : ℝ) 1
  have hK_sub : K ⊆ {z : ℂ | |z.re| < a} \ {0} := fun z hz ↦ by
    have hpos : 0 < z.re := lt_of_lt_of_le hc₁ hz.1.1
    exact ⟨by rw [Set.mem_ofPred_eq, abs_of_pos hpos]; exact lt_of_le_of_lt hz.1.2 hc₂,
      fun hz0 ↦ by rw [Set.mem_singleton_iff] at hz0; simp [hz0] at hpos⟩
  obtain ⟨z₀, _, hmax⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
    (⟨(c₁ : ℂ), ⟨⟨le_rfl, hc⟩, by norm_num⟩⟩ : K.Nonempty)
    (hg.differentiableOn.mono hK_sub).continuousOn.norm
  let C₁ : ℝ := max ‖g z₀‖ 1 * Real.exp (|b| / 2)
  have hC₁ : 0 < C₁ := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (Real.exp_pos _)
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀ (le_max_left _ _), fun z hzre ↦ ?_⟩
  have hz_abs : |z.re| < a := by
    rw [abs_of_pos (lt_of_lt_of_le hc₁ hzre.1)]; exact lt_of_le_of_lt hzre.2 hc₂
  by_cases him : 1 < |z.im|
  · exact (hgrowth z hz_abs him).le.trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · replace him : |z.im| ≤ 1 := not_lt.mp him
    have hexp_ge : Real.exp (-(|b| / 2)) ≤ Real.exp (b * |z.im| / 2) := Real.exp_le_exp.mpr <| by
      have := neg_abs_le b; have := mul_le_mul_of_nonneg_left him (abs_nonneg b)
      nlinarith [abs_nonneg z.im]
    calc ‖g z‖ ≤ max ‖g z₀‖ 1 := (hmax ⟨hzre, abs_le.mp him⟩).trans (le_max_left _ _)
      _ = C₁ * Real.exp (-(|b| / 2)) := by
        dsimp only [C₁]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ max C₀ C₁ * Real.exp (b * |z.im| / 2) :=
        (mul_le_mul_of_nonneg_left hexp_ge hC₁.le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

private lemma isOpen_pos_strip (a : ℝ) : IsOpen {z : ℂ | 0 < z.re ∧ z.re < a} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma IsKuznetsovKernel.differentiableOn_pos_strip {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) : DifferentiableOn ℂ g {z : ℂ | 0 < z.re ∧ z.re < a} :=
  hg.differentiableOn.mono fun z hz ↦
    ⟨by rw [Set.mem_ofPred_eq, abs_of_pos hz.1]; exact hz.2,
      fun hz0 ↦ by rw [Set.mem_singleton_iff] at hz0; simp [hz0] at hz⟩

private lemma IsKuznetsovKernel.deriv_growth_strip {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hc₂ : c₂ < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc c₁ c₂ →
      ‖deriv g z‖ ≤ C * Real.exp (b * |z.im| / 2) := by
  let r : ℝ := min (c₁ / 2) ((a - c₂) / 2); have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ c₁ / 2 := min_le_left _ _; have hr2 : r ≤ (a - c₂) / 2 := min_le_right _ _
  obtain ⟨C, hC, hbd⟩ := hg.growth_strip (c₁ := c₁ - r) (c₂ := c₂ + r)
    (by linarith) (by linarith) (by linarith)
  refine ⟨2 * C * Real.exp (|b| * r / 2) / r, by positivity, fun z hzre ↦ ?_⟩
  have hball_sub : Metric.ball z r ⊆ {w : ℂ | 0 < w.re ∧ w.re < a} := fun w hw ↦ by
    have hre := abs_lt.mp <|
      lt_of_le_of_lt (Complex.abs_re_le_norm (w - z)) (mem_ball_iff_norm.mp hw)
    rw [Complex.sub_re] at hre; exact ⟨by linarith [hzre.1], by linarith [hzre.2]⟩
  let M : ℝ := C * Real.exp (|b| * r / 2) * Real.exp (b * |z.im| / 2)
  have hmaps : MapsTo g (Metric.ball z r) (Metric.closedBall (g z) (2 * M)) := fun w hw ↦ by
    have hdist : ‖w - z‖ < r := mem_ball_iff_norm.mp hw
    have hre := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (w - z)) hdist)
    have him : |w.im - z.im| < r := by
      simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm (w - z)) hdist
    rw [Complex.sub_re] at hre
    have hw_bd : ‖g w‖ ≤ M := (hbd w ⟨by linarith [hzre.1], by linarith [hzre.2]⟩).trans <| by
      dsimp only [M]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
      have hsub := mul_abs_add_le b z.im (w.im - z.im)
      rw [show z.im + (w.im - z.im) = w.im by ring] at hsub
      have := mul_le_mul_of_nonneg_left him.le (abs_nonneg b); linarith
    have hz_bd : ‖g z‖ ≤ M := (hbd z ⟨by linarith [hzre.1], by linarith [hzre.2]⟩).trans <| by
      have : 1 ≤ Real.exp (|b| * r / 2) := Real.one_le_exp (by positivity)
      have : 0 ≤ C * Real.exp (b * |z.im| / 2) := by positivity
      dsimp only [M]; nlinarith
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (norm_sub_le _ _).trans (by linarith)
  exact (Complex.norm_deriv_le_div_of_mapsTo_ball
    (hg.differentiableOn_pos_strip.mono hball_sub) hmaps hr).trans_eq (by dsimp only [M]; ring)

/-! ### Section 3: The Contour-Integral Kernel `mellinKernelLog` and `mellinKernel` -/

/-- The canonical vertical contour abscissa `(max 0 (Re s) / 2 + (a + Re s) / 2) / 2`, lying at
the midpoint of the strip `I_s = (max 0 (Re s) / 2, (a + Re s) / 2)`. -/
def canonicalContour (a : ℝ) (s : ℂ) : ℝ := (max 0 s.re / 2 + (a + s.re) / 2) / 2

/-- Definitional unfolding of `canonicalContour`. -/
theorem canonicalContour_def (a : ℝ) (s : ℂ) :
    canonicalContour a s = (max 0 s.re / 2 + (a + s.re) / 2) / 2 := by rfl

/-- For `a > 0` and `-a < Re s`, the canonical contour lies in `I_s`. -/
theorem canonicalContour_mem_Ioo {a : ℝ} {s : ℂ} (ha : 0 < a) (hs : -a < s.re) :
    canonicalContour a s ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) := by
  have := max_lt (by linarith : (0 : ℝ) < a + s.re) (by linarith : s.re < a + s.re)
  rw [canonicalContour_def]; exact ⟨by linarith, by linarith⟩

/-- Vertical Mellin-Barnes integral defining `h_γ(s, e^u)` along `Re w = γ`. -/
def mellinKernelLogAt (g : ℂ → ℂ) (γ : ℝ) (s u : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))

/-- Definitional unfolding of `mellinKernelLogAt`. -/
theorem mellinKernelLogAt_def (g : ℂ → ℂ) (γ : ℝ) (s u : ℂ) : mellinKernelLogAt g γ s u =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u)) := by rfl

/-- Canonical Mellin-Barnes kernel `h(s, e^u)` on `kuznetsovLogDomain a b`. -/
def mellinKernelLog (a : ℝ) (g : ℂ → ℂ) (s u : ℂ) : ℂ :=
  mellinKernelLogAt g (canonicalContour a s) s u

/-- Definitional unfolding of `mellinKernelLog`. -/
theorem mellinKernelLog_def (a : ℝ) (g : ℂ → ℂ) (s u : ℂ) :
    mellinKernelLog a g s u = mellinKernelLogAt g (canonicalContour a s) s u := by rfl

/-- Principal-branch Mellin-Barnes kernel `h(s, x) = mellinKernelLog a g s (Complex.log x)`. -/
def mellinKernel (a : ℝ) (g : ℂ → ℂ) (s x : ℂ) : ℂ := mellinKernelLog a g s (Complex.log x)

/-- Definitional unfolding of `mellinKernel`. -/
theorem mellinKernel_def (a : ℝ) (g : ℂ → ℂ) (s x : ℂ) :
    mellinKernel a g s x = mellinKernelLog a g s (Complex.log x) := by rfl

private lemma norm_exp_neg_vertical_mul (γ y : ℝ) (u : ℂ) :
    ‖Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ =
      Real.exp (-γ * u.re + y * u.im) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma exists_norm_gamma_mul_psi_exp_le {b γ₁ γ₂ c₁ c₂ M₁ ε r₀ Cψ : ℝ} {ψ : ℂ → ℂ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hε : 0 < ε) (hCψ : 0 < Cψ)
    (hψ : ∀ z : ℂ, z.re ∈ Set.Icc c₁ c₂ → ‖ψ z‖ ≤ Cψ * Real.exp (b * |z.im| / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ s : ℂ,
      (2 * γ - s.re) ∈ Set.Icc c₁ c₂ → |s.im| ≤ M₁ →
      ∀ u : ℂ, |u.im| ≤ Real.pi / 2 - b - ε → ∀ y : ℝ,
        ‖Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
          ψ (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ * (1 + |y|) ^ r₀ ≤
        C * Real.exp (-γ * u.re) * Real.exp (-(ε / 2) * |y|) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_vertical_le_of_pos hγ₁ hγ
  obtain ⟨Cexp, hCexp, hexp⟩ := exists_rpow_mul_exp_neg_le (γ₂ - 1 / 2 + r₀) hε
  refine ⟨CΓ * Cψ * Real.exp (|b| * M₁ / 2) * Cexp, by positivity,
    fun γ hγm s hre hs_im u hu_im y ↦ ?_⟩
  set w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
  have hwre : (2 * w - s).re = 2 * γ - s.re := by simp [w]
  have hwim : (2 * w - s).im = 2 * y - s.im := by simp [w]
  have h1 : ‖Complex.Gamma w‖ ≤ CΓ * (1 + |y|) ^ (γ₂ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) :=
    (hΓ γ hγm y).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith [hγm.2]))
      hCΓ.le) (Real.exp_pos _).le
  have h2 : ‖ψ (2 * w - s)‖ ≤ Cψ * Real.exp (|b| * M₁ / 2) * Real.exp (b * |y|) := by
    refine (hwim ▸ hψ (2 * w - s) (hwre.symm ▸ hre)).trans ?_
    rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCψ.le
    have hmul := mul_abs_sub_le b (2 * y) s.im
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmul
    have := mul_le_mul_of_nonneg_left hs_im (abs_nonneg b); linarith
  have h3 : ‖Complex.exp (-(w * u))‖ ≤
      Real.exp (-γ * u.re) * Real.exp ((Real.pi / 2 - b - ε) * |y|) := by
    rw [norm_exp_neg_vertical_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      ((le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])).trans
        (mul_le_mul_of_nonneg_right hu_im (abs_nonneg y))) (Real.exp_pos _).le
  have hrpow : (1 + |y|) ^ (γ₂ - 1 / 2) * (1 + |y|) ^ r₀ = (1 + |y|) ^ (γ₂ - 1 / 2 + r₀) :=
    (Real.rpow_add (by positivity : 0 < 1 + |y|) _ _).symm
  have hexp_comb : Real.exp (-(Real.pi * |y| / 2)) * Real.exp (b * |y|) *
      Real.exp ((Real.pi / 2 - b - ε) * |y|) = Real.exp (-ε * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hprod : ‖Complex.Gamma w * ψ (2 * w - s) * Complex.exp (-(w * u))‖ * (1 + |y|) ^ r₀ ≤
      (CΓ * Cψ * Real.exp (|b| * M₁ / 2)) * Real.exp (-γ * u.re) *
        ((1 + |y|) ^ (γ₂ - 1 / 2 + r₀) * Real.exp (-ε * |y|)) := by
    rw [norm_mul, norm_mul]
    calc ‖Complex.Gamma w‖ * ‖ψ (2 * w - s)‖ * ‖Complex.exp (-(w * u))‖ * (1 + |y|) ^ r₀
        ≤ (CΓ * (1 + |y|) ^ (γ₂ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2))) *
            (Cψ * Real.exp (|b| * M₁ / 2) * Real.exp (b * |y|)) *
            (Real.exp (-γ * u.re) * Real.exp ((Real.pi / 2 - b - ε) * |y|)) *
            (1 + |y|) ^ r₀ := by gcongr
      _ = _ := by rw [← hrpow, ← hexp_comb]; ring
  exact (hprod.trans (mul_le_mul_of_nonneg_left (hexp y) (by positivity))).trans_eq (by ring)

private lemma exists_norm_integrand_le_uniform {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {γ₁ γ₂ c₁ c₂ M₁ ε : ℝ} (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) (hc₂ : c₂ < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ ∈ Set.Icc γ₁ γ₂, ∀ s : ℂ,
      (2 * γ - s.re) ∈ Set.Icc c₁ c₂ → |s.im| ≤ M₁ →
      ∀ u : ℂ, |u.im| ≤ Real.pi / 2 - b - ε → ∀ y : ℝ,
        ‖Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
          g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
        C * Real.exp (-γ * u.re) * Real.exp (-(ε / 2) * |y|) := by
  obtain ⟨Cg, _, hgb⟩ := hg.growth_strip hc₁ hc hc₂
  obtain ⟨C, hC, hbd⟩ := exists_norm_gamma_mul_psi_exp_le (b := b) (M₁ := M₁) (r₀ := 0)
    hγ₁ hγ hε ‹_› hgb
  exact ⟨C, hC, fun γ hγm s hre him u hu y ↦ by simpa using hbd γ hγm s hre him u hu y⟩

private lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  refine Complex.differentiableAt_Gamma z fun m hm ↦ ?_
  have := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at this
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma continuous_Gamma_vertical {γ : ℝ} (hγ : 0 < γ) :
    Continuous (fun y : ℝ ↦ Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (differentiableAt_Gamma_of_re_pos (by simpa using hγ)).continuousAt.comp (by fun_prop)

private lemma continuous_pos_strip_comp {a : ℝ} {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ {z : ℂ | 0 < z.re ∧ z.re < a})
    {γ : ℝ} {s : ℂ} (hlo : 0 < 2 * γ - s.re) (hhi : 2 * γ - s.re < a) :
    Continuous (fun y : ℝ ↦ ψ (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s)) := by
  have hline : Continuous fun t : ℝ ↦ 2 * ((γ : ℂ) + (t : ℂ) * Complex.I) - s := by fun_prop
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  have hmem : 2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s ∈ {z : ℂ | 0 < z.re ∧ z.re < a} := by
    simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact ⟨hlo, hhi⟩
  exact ContinuousAt.comp (g := ψ) (f := fun t : ℝ ↦ 2 * ((γ : ℂ) + (t : ℂ) * Complex.I) - s)
    (hψ.differentiableAt ((isOpen_pos_strip a).mem_nhds hmem)).continuousAt hline.continuousAt

private lemma continuous_mellinKernelLogAt_integrand {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {γ : ℝ} {s u : ℂ}
    (hγ_pos : 0 < γ) (hre_pos : 0 < 2 * γ - s.re) (hre_lt : 2 * γ - s.re < a) :
    Continuous (fun y : ℝ ↦ Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))) :=
  ((continuous_Gamma_vertical hγ_pos).mul
    (continuous_pos_strip_comp hg.differentiableOn_pos_strip hre_pos hre_lt)).mul (by fun_prop)

/-- The Mellin-Barnes integrand defining `mellinKernelLogAt` is integrable on `ℝ` for every
`(s, u) ∈ kuznetsovLogDomain a b` and `γ ∈ I_s`. -/
theorem integrable_mellinKernelLogAt_integrand {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hp : (s, u) ∈ kuznetsovLogDomain a b) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) :
    Integrable (fun y : ℝ ↦ Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))) volume := by
  have hγ_pos : 0 < γ := by linarith [hγ.1, le_max_left (0 : ℝ) s.re]
  have hre_pos : 0 < 2 * γ - s.re := by linarith [hγ.1, le_max_right (0 : ℝ) s.re]
  have hre_lt : 2 * γ - s.re < a := by linarith [hγ.2]
  let ε : ℝ := Real.pi / 2 - b - |u.im|
  obtain ⟨C, _, hbd⟩ := exists_norm_integrand_le_uniform hg hγ_pos le_rfl hre_pos le_rfl hre_lt
    (sub_pos.mpr hp.2) (M₁ := |s.im|)
  refine ((integrable_exp_neg_mul_abs (by have : 0 < ε := sub_pos.mpr hp.2; positivity)).const_mul
    (C * Real.exp (-γ * u.re))).mono'
    (continuous_mellinKernelLogAt_integrand hg (u := u) hγ_pos hre_pos hre_lt).aestronglyMeasurable
    (.of_forall fun y ↦ hbd γ ⟨le_rfl, le_rfl⟩ s ⟨le_rfl, le_rfl⟩ le_rfl u
      (by dsimp only [ε]; linarith) y)

/-- Contour independence of `mellinKernelLogAt g γ s u` for `γ ∈ I_s`. -/
theorem mellinKernelLogAt_eq_of_mem_Ioo {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hp : (s, u) ∈ kuznetsovLogDomain a b) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2))
    (hγ₂ : γ₂ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) :
    mellinKernelLogAt g γ₁ s u = mellinKernelLogAt g γ₂ s u := by
  suffices hle : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ →
      c₁ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) →
      c₂ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) →
      mellinKernelLogAt g c₁ s u = mellinKernelLogAt g c₂ s u from
    (le_total γ₁ γ₂).elim (fun h ↦ hle h hγ₁ hγ₂) (fun h ↦ (hle h hγ₂ hγ₁).symm)
  intro c₁ c₂ hc hc₁ hc₂
  rw [mellinKernelLogAt_def, mellinKernelLogAt_def]; congr 1
  have hc₁_pos : 0 < c₁ := by linarith [hc₁.1, le_max_left (0 : ℝ) s.re]
  have hd₁ : 0 < 2 * c₁ - s.re := by linarith [hc₁.1, le_max_right (0 : ℝ) s.re]
  have hd₂ : 2 * c₂ - s.re < a := by linarith [hc₂.2]
  have hf_diff : DifferentiableOn ℂ
      (fun w ↦ Complex.Gamma w * g (2 * w - s) * Complex.exp (-(w * u)))
      {w : ℂ | w.re ∈ Set.Icc c₁ c₂} := fun w hw ↦ by
    have hmem : 2 * w - s ∈ {z : ℂ | 0 < z.re ∧ z.re < a} := by
      simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact (((differentiableAt_Gamma_of_re_pos (lt_of_lt_of_le hc₁_pos hw.1)).mul
      ((hg.differentiableOn_pos_strip.differentiableAt
        ((isOpen_pos_strip a).mem_nhds hmem)).comp w
        ((differentiableAt_id.const_mul 2).sub_const s))).mul
      ((differentiableAt_id.mul_const u).neg).cexp).differentiableWithinAt
  let ε : ℝ := Real.pi / 2 - b - |u.im|; have hε : 0 < ε := sub_pos.mpr hp.2
  obtain ⟨C, hC, hbd⟩ := exists_norm_integrand_le_uniform hg hc₁_pos hc hd₁ (by linarith) hd₂ hε
    (M₁ := |s.im|)
  refine integral_vertical_eq_of_differentiableOn hc hf_diff
    (integrable_mellinKernelLogAt_integrand hg hp hc₁)
    (integrable_mellinKernelLogAt_integrand hg hp hc₂) fun δ hδ ↦ ?_
  let M : ℝ := C * Real.exp (max (-c₁ * u.re) (-c₂ * u.re))
  refine ⟨(1 / (ε / 2)) * Real.log (M / δ), fun x hx y hy ↦ ?_⟩
  have hx_exp : Real.exp (-x * u.re) ≤ Real.exp (max (-c₁ * u.re) (-c₂ * u.re)) :=
    Real.exp_le_exp.mpr <| (le_total 0 u.re).elim
      (fun _ ↦ le_trans (by nlinarith [hx.1]) (le_max_left _ _))
      (fun _ ↦ le_trans (by nlinarith [hx.2]) (le_max_right _ _))
  exact ((hbd x hx s ⟨by linarith [hx.1], by linarith [hx.2]⟩ le_rfl u
    (by dsimp only [ε]; linarith) y).trans (by dsimp only [M]; gcongr)).trans
    (mul_exp_neg_le_of_log_le (by positivity) (by positivity) hδ hy)

/-- `mellinKernelLog a g s u` agrees with `mellinKernelLogAt g γ s u` for every `γ ∈ I_s`. -/
theorem mellinKernelLog_eq_at {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hp : (s, u) ∈ kuznetsovLogDomain a b) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) :
    mellinKernelLog a g s u = mellinKernelLogAt g γ s u :=
  mellinKernelLogAt_eq_of_mem_Ioo hg hp
    (canonicalContour_mem_Ioo (by linarith [hg.ha]) hp.1) hγ

/-- Uniform exponential decay of `mellinKernelLog a g s u` in `Re u` over compact sets of `s`
compatible with a fixed vertical contour `γ > 0`. -/
theorem exists_norm_mellinKernelLog_le_on_compact {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {γ : ℝ} (hγ : 0 < γ) {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : ∀ s ∈ K, 2 * γ - a < s.re ∧ s.re < 2 * γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ u : ℂ, |u.im| ≤ Real.pi / 2 - b - ε →
      ‖mellinKernelLog a g s u‖ ≤ C * Real.exp (-γ * u.re) := by
  by_cases hKne : K.Nonempty
  · obtain ⟨s₁, hs₁K, hs₁max⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
    obtain ⟨s₂, hs₂K, hs₂min⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨s₃, _, hs₃max⟩ := hK.exists_isMaxOn hKne
      (continuous_abs.comp Complex.continuous_im).continuousOn
    have hs21 : s₂.re ≤ s₁.re := hs₂min hs₁K
    obtain ⟨C₀, _, hbd⟩ := exists_norm_integrand_le_uniform hg (c₁ := 2 * γ - s₁.re)
      (c₂ := 2 * γ - s₂.re) hγ le_rfl (by linarith [(hK_sub s₁ hs₁K).2]) (by linarith)
      (by linarith [(hK_sub s₂ hs₂K).1]) hε (M₁ := |s₃.im|)
    let I0 : ℝ := ∫ y : ℝ, Real.exp (-(ε / 2) * |y|)
    have hI0_int := integrable_exp_neg_mul_abs (by positivity : 0 < ε / 2)
    have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    refine ⟨(2 * Real.pi)⁻¹ * C₀ * (I0 + 1), by positivity, fun s hsK u hu ↦ ?_⟩
    have hs_mem := hK_sub s hsK
    have hp : (s, u) ∈ kuznetsovLogDomain a b := ⟨by linarith, by linarith⟩
    have hγ_mem : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) :=
      ⟨by have := max_lt (by linarith : (0 : ℝ) < 2 * γ) hs_mem.2; linarith, by linarith⟩
    rw [mellinKernelLog_eq_at hg hp hγ_mem, mellinKernelLogAt_def, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_norm : ‖∫ y : ℝ, Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
        Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
        C₀ * Real.exp (-γ * u.re) * I0 := by
      refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (hI0_int.const_mul _) (.of_forall fun y ↦ ?_)
      have hs1 : s.re ≤ s₁.re := hs₁max hsK; have hs2 : s₂.re ≤ s.re := hs₂min hsK
      exact hbd γ ⟨le_rfl, le_rfl⟩ s ⟨by linarith, by linarith⟩ (hs₃max hsK) u hu y
    exact (mul_le_mul_of_nonneg_left hint_norm (by positivity)).trans <| by
      have : 0 ≤ (2 * Real.pi)⁻¹ * C₀ * Real.exp (-γ * u.re) := by positivity
      nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun s hs ↦ absurd (hKne ▸ hs) (Set.notMem_empty s)⟩

/-- Pointwise exponential decay of `mellinKernelLog a g s u` in `Re u` for any `γ ∈ I_s`
(`arXiv:2312.03261v1`, proof of Theorem 1(i)). -/
theorem exists_norm_mellinKernelLog_le {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s : ℂ} {γ : ℝ} (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, |u.im| ≤ Real.pi / 2 - b - ε →
      ‖mellinKernelLog a g s u‖ ≤ C * Real.exp (-γ * u.re) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_mellinKernelLog_le_on_compact hg (γ := γ)
    (by linarith [hγ.1, le_max_left (0 : ℝ) s.re]) isCompact_singleton (K := {s})
    (fun s' hs' ↦ by
      rw [Set.mem_singleton_iff.mp hs']
      exact ⟨by linarith [hγ.2], by linarith [hγ.1, le_max_right (0 : ℝ) s.re]⟩) hε
  exact ⟨C, hC, fun u hu ↦ hbd s (Set.mem_singleton s) u hu⟩

/-! ### Section 4: Joint Analyticity and Mellin Inversion (Theorem 1(i)) -/

private lemma differentiableOn_mellinKernelLogAt {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ mellinKernelLogAt g γ p.1 p.2)
      {p : ℂ × ℂ | 2 * γ - a < p.1.re ∧ p.1.re < 2 * γ ∧ |p.2.im| < Real.pi / 2 - b} := by
  intro ⟨s₀, u₀⟩ hp₀; simp only [Set.mem_ofPred_eq] at hp₀
  let r : ℝ := min (min ((s₀.re - (2 * γ - a)) / 2) ((2 * γ - s₀.re) / 2))
    ((Real.pi / 2 - b - |u₀.im|) / 2)
  have hr : 0 < r := lt_min (lt_min (by linarith [hp₀.1]) (by linarith [hp₀.2.1]))
    (by linarith [hp₀.2.2])
  have hr1 : r ≤ (s₀.re - (2 * γ - a)) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (2 * γ - s₀.re) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ (Real.pi / 2 - b - |u₀.im|) / 2 := min_le_right _ _
  let c₁ : ℝ := 2 * γ - s₀.re - r; let c₂ : ℝ := 2 * γ - s₀.re + r
  let ε : ℝ := Real.pi / 2 - b - |u₀.im| - r
  have hc₁ : 0 < c₁ := by dsimp only [c₁]; linarith
  have hc : c₁ ≤ c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂ : c₂ < a := by dsimp only [c₂]; linarith
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let M₁ : ℝ := |s₀.im| + r; let M₂ : ℝ := |u₀.re| + r
  obtain ⟨Cg, _, hgb⟩ := hg.growth_strip hc₁ hc hc₂
  obtain ⟨Cd, _, hdb⟩ := hg.deriv_growth_strip hc₁ hc hc₂
  obtain ⟨B₁, _, hbd₁⟩ := exists_norm_gamma_mul_psi_exp_le (b := b) (M₁ := M₁) (r₀ := 0)
    hγ le_rfl hε (by positivity) hdb
  obtain ⟨B₂, _, hbd₂⟩ := exists_norm_gamma_mul_psi_exp_le (b := b) (M₁ := M₁) (r₀ := 1)
    hγ le_rfl hε (by positivity) hgb
  let F : (ℂ × ℂ) → ℝ → ℂ := fun p y ↦ Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
    g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - p.1) *
    Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * p.2))
  let F' : (ℂ × ℂ) → ℝ → ((ℂ × ℂ) →L[ℂ] ℂ) := fun p y ↦
    let w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
    (-(Complex.Gamma w * deriv g (2 * w - p.1) * Complex.exp (-(w * p.2)))) •
        ContinuousLinearMap.fst ℂ ℂ ℂ +
      (-(Complex.Gamma w * g (2 * w - p.1) * Complex.exp (-(w * p.2)) * w)) •
        ContinuousLinearMap.snd ℂ ℂ ℂ
  have hball_mem : ∀ p ∈ Metric.ball (s₀, u₀) r, (2 * γ - p.1.re) ∈ Set.Icc c₁ c₂ ∧
      |p.1.im| ≤ M₁ ∧ |p.2.re| ≤ M₂ ∧ |p.2.im| ≤ Real.pi / 2 - b - ε := fun p hp ↦ by
    have hd : ‖p - (s₀, u₀)‖ < r := mem_ball_iff_norm.mp hp
    have hd1 : ‖p.1 - s₀‖ < r := lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : ‖p.2 - u₀‖ < r := lt_of_le_of_lt (le_max_right _ _) hd
    have hre1 := abs_lt.mp <| by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd1
    have him1 : |p.1.im - s₀.im| < r := by
      simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd1
    have hre2 : |p.2.re - u₀.re| < r := by
      simpa [Complex.sub_re] using lt_of_le_of_lt (Complex.abs_re_le_norm _) hd2
    have him2 : |p.2.im - u₀.im| < r := by
      simpa [Complex.sub_im] using lt_of_le_of_lt (Complex.abs_im_le_norm _) hd2
    exact ⟨⟨by dsimp only [c₁]; linarith, by dsimp only [c₂]; linarith⟩,
      by have := abs_sub_abs_le_abs_sub p.1.im s₀.im; dsimp only [M₁]; linarith,
      by have := abs_sub_abs_le_abs_sub p.2.re u₀.re; dsimp only [M₂]; linarith,
      by have := abs_sub_abs_le_abs_sub p.2.im u₀.im; dsimp only [ε]; linarith⟩
  have hF_meas : ∀ᶠ p in 𝓝 (s₀, u₀), AEStronglyMeasurable (F p) volume := by
    filter_upwards [Metric.ball_mem_nhds (s₀, u₀) hr] with p hp; have hm := hball_mem p hp
    exact (continuous_mellinKernelLogAt_integrand hg hγ
      (lt_of_lt_of_le hc₁ hm.1.1) (lt_of_le_of_lt hm.1.2 hc₂)).aestronglyMeasurable
  have hF_int : Integrable (F (s₀, u₀)) volume :=
    integrable_mellinKernelLogAt_integrand hg ⟨by linarith [hp₀.1], hp₀.2.2⟩
      ⟨by have := max_lt (by linarith : (0 : ℝ) < 2 * γ) hp₀.2.1; linarith, by linarith [hp₀.1]⟩
  have hF'_meas : AEStronglyMeasurable (F' (s₀, u₀)) volume := by
    have hΓ := continuous_Gamma_vertical hγ
    have hexp : Continuous fun y : ℝ ↦
        Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u₀)) := by fun_prop
    have hw : Continuous fun y : ℝ ↦ (γ : ℂ) + (y : ℂ) * Complex.I := by fun_prop
    have hd_cont := continuous_pos_strip_comp (hg.differentiableOn_pos_strip.deriv
      (isOpen_pos_strip a)) (γ := γ) (s := s₀) (by linarith [hp₀.2.1]) (by linarith [hp₀.1])
    have hg_cont := continuous_pos_strip_comp hg.differentiableOn_pos_strip
      (γ := γ) (s := s₀) (by linarith [hp₀.2.1]) (by linarith [hp₀.1])
    exact ((((hΓ.mul hd_cont).mul hexp).neg.smul continuous_const).add
      ((((hΓ.mul hg_cont).mul hexp).mul hw).neg.smul continuous_const)).aestronglyMeasurable
  let B : ℝ := (B₁ + (γ + 1) * B₂) * Real.exp (γ * M₂)
  have hB_bound : ∀ᵐ y ∂volume, ∀ p ∈ Metric.ball (s₀, u₀) r,
      ‖F' p y‖ ≤ B * Real.exp (-(ε / 2) * |y|) := .of_forall fun y p hp ↦ by
    have hm := hball_mem p hp; set w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
    set v : ℂ := Complex.Gamma w * g (2 * w - p.1) * Complex.exp (-(w * p.2))
    have hfst : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simp [Prod.norm_def]
    have hsnd : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by simp [Prod.norm_def]
    have hwnorm : ‖w‖ ≤ (γ + 1) * (1 + |y|) := (norm_add_le _ _).trans <| by
      rw [Complex.norm_real, Real.norm_of_nonneg hγ.le, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_I, mul_one]; nlinarith [abs_nonneg y]
    have hre_exp : Real.exp (-γ * p.2.re) ≤ Real.exp (γ * M₂) :=
      Real.exp_le_exp.mpr (by have := neg_abs_le p.2.re; nlinarith [hm.2.2.1])
    have ht1 : ‖Complex.Gamma w * deriv g (2 * w - p.1) * Complex.exp (-(w * p.2))‖ ≤
        B₁ * Real.exp (γ * M₂) * Real.exp (-(ε / 2) * |y|) := by
      have h := hbd₁ γ ⟨le_rfl, le_rfl⟩ p.1 hm.1 hm.2.1 p.2 hm.2.2.2 y
      simp only [Real.rpow_zero, mul_one] at h; exact h.trans (by gcongr)
    have ht2 : ‖v * w‖ ≤ (γ + 1) * B₂ * Real.exp (γ * M₂) * Real.exp (-(ε / 2) * |y|) := by
      have h := hbd₂ γ ⟨le_rfl, le_rfl⟩ p.1 hm.1 hm.2.1 p.2 hm.2.2.2 y
      rw [Real.rpow_one] at h; rw [norm_mul]
      calc ‖v‖ * ‖w‖ ≤ (γ + 1) * (‖v‖ * (1 + |y|)) := by
            have := mul_le_mul_of_nonneg_left hwnorm (norm_nonneg v); linarith
        _ ≤ (γ + 1) * (B₂ * Real.exp (γ * M₂) * Real.exp (-(ε / 2) * |y|)) :=
            mul_le_mul_of_nonneg_left (h.trans (by gcongr)) (by linarith)
        _ = _ := by ring
    dsimp only [F']
    have ha1 := (mul_le_of_le_one_right (norm_nonneg _) hfst).trans ht1
    have ha2 := (mul_le_of_le_one_right (norm_nonneg _) hsnd).trans ht2
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, norm_smul, norm_neg]; dsimp only [B]; linarith
  have hdiff : ∀ᵐ y ∂volume, ∀ p ∈ Metric.ball (s₀, u₀) r, HasFDerivAt (F · y) (F' p y) p :=
    .of_forall fun y p hp ↦ by
      have hm := hball_mem p hp; set w : ℂ := (γ : ℂ) + (y : ℂ) * Complex.I
      have hmem : 2 * w - p.1 ∈ {z : ℂ | 0 < z.re ∧ z.re < a} := by
        have hwre : (2 * w - p.1).re = 2 * γ - p.1.re := by simp [w]
        exact ⟨by rw [hwre]; exact lt_of_lt_of_le hc₁ hm.1.1,
          by rw [hwre]; exact lt_of_le_of_lt hm.1.2 hc₂⟩
      have hdg := (hg.differentiableOn_pos_strip.differentiableAt
        ((isOpen_pos_strip a).mem_nhds hmem)).hasDerivAt
      have h1 : HasFDerivAt (fun q : ℂ × ℂ ↦ 2 * w - q.1) (-ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
        ((hasFDerivAt_const (2 * w) p).sub (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).congr_fderiv
          (by ext <;> simp)
      have h3 : HasFDerivAt (fun q : ℂ × ℂ ↦ -(w * q.2))
          (-(w • ContinuousLinearMap.snd ℂ ℂ ℂ)) p :=
        ((-(w • ContinuousLinearMap.snd ℂ ℂ ℂ)).hasFDerivAt (x := p)).congr_of_eventuallyEq
          (.of_forall fun q ↦ by simp [smul_eq_mul])
      refine (((hdg.comp_hasFDerivAt p h1).const_mul (Complex.Gamma w)).mul
        ((Complex.hasDerivAt_exp (-(w * p.2))).comp_hasFDerivAt p h3)).congr_fderiv ?_
      ext <;> simp [F', smul_eq_mul] <;> ring
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds (s₀, u₀) hr) hF_meas hF_int hF'_meas hB_bound
    ((integrable_exp_neg_mul_abs (by positivity)).const_mul B) hdiff
  exact (show DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F p y)
    (s₀, u₀) from hfderiv.differentiableAt.const_mul _).differentiableWithinAt

/-- Joint complex analyticity of `(s, u) ↦ mellinKernelLog a g s u` on the universal logarithmic
covering domain `kuznetsovLogDomain a b`. -/
theorem analyticOnNhd_mellinKernelLog {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ mellinKernelLog a g p.1 p.2) (kuznetsovLogDomain a b) := by
  intro p₀ hp₀; let γ : ℝ := canonicalContour a p₀.1
  have hγ_mem := canonicalContour_mem_Ioo (by linarith [hg.ha]) hp₀.1
  have hγ_pos : 0 < γ := by linarith [hγ_mem.1, le_max_left (0 : ℝ) p₀.1.re]
  let U : Set (ℂ × ℂ) :=
    {p : ℂ × ℂ | 2 * γ - a < p.1.re ∧ p.1.re < 2 * γ ∧ |p.2.im| < Real.pi / 2 - b}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter <|
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
          continuous_const)
  have hp₀U : p₀ ∈ U :=
    ⟨by linarith [hγ_mem.2], by linarith [hγ_mem.1, le_max_right (0 : ℝ) p₀.1.re], hp₀.2⟩
  refine ((differentiableOn_mellinKernelLogAt hg hγ_pos).analyticAt_of_finiteDimensional
    (hU_open.mem_nhds hp₀U)).congr ?_
  filter_upwards [hU_open.mem_nhds hp₀U] with p hp
  exact (mellinKernelLog_eq_at hg ⟨by linarith [hp.1], hp.2.2⟩
    ⟨by have := max_lt (by linarith : (0 : ℝ) < 2 * γ) hp.2.1; linarith, by linarith [hp.1]⟩).symm

/-- Joint complex analyticity of the principal branch `(s, x) ↦ mellinKernel a g s x` on
`{p ∈ kuznetsovDomain a b | p.2 ∈ Complex.slitPlane}`. -/
theorem analyticOnNhd_mellinKernel_slitPlane {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ mellinKernel a g p.1 p.2)
      {p ∈ kuznetsovDomain a b | p.2 ∈ Complex.slitPlane} := fun p₀ hp₀ ↦ by
  have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1, Complex.log p.2)) p₀ :=
    (analyticAt_fst (𝕜 := ℂ)).prod ((analyticAt_clog hp₀.2).comp (analyticAt_snd (𝕜 := ℂ)))
  have han : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ mellinKernelLog a g p.1 p.2) (p₀.1, Complex.log p₀.2) :=
    analyticOnNhd_mellinKernelLog hg _ ⟨hp₀.1.1, by simpa [Complex.log_im] using hp₀.1.2.2⟩
  simpa only [Function.comp_def, mellinKernel_def] using
    AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ mellinKernelLog a g p.1 p.2)
      (f := fun p : ℂ × ℂ ↦ (p.1, Complex.log p.2)) han hmap

/-- When `-π / 2 ≤ b`, `|arg x| < π / 2 - b` automatically implies `x ∈ Complex.slitPlane`, so
the principal branch `mellinKernel a g` is jointly analytic on `kuznetsovDomain a b`. -/
theorem analyticOnNhd_mellinKernel_of_neg_pi_div_two_le {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_lo : -(Real.pi / 2) ≤ b) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ mellinKernel a g p.1 p.2) (kuznetsovDomain a b) :=
  (analyticOnNhd_mellinKernel_slitPlane hg).mono fun p hp ↦
    ⟨hp, Complex.mem_slitPlane_iff_arg.mpr ⟨fun hpi ↦ by
      have := hp.2.2; rw [hpi, abs_of_pos Real.pi_pos] at this; linarith, hp.2.1⟩⟩

private lemma mellinKernel_ofReal_eq_mellinInv {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {s : ℂ} (hs : -a < s.re) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) {x : ℝ} (hx : 0 < x) :
    mellinKernel a g s (x : ℂ) =
      mellinInv γ (fun w : ℂ ↦ Complex.Gamma w * g (2 * w - s)) x := by
  have hp : (s, Complex.log (x : ℂ)) ∈ kuznetsovLogDomain a b :=
    ⟨hs, by rw [← Complex.ofReal_log hx.le, Complex.ofReal_im, abs_zero]; linarith [hg.hb]⟩
  rw [mellinKernel_def, mellinKernelLog_eq_at hg hp hγ, mellinKernelLogAt_def,
    ← MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv γ
      (fun w : ℂ ↦ Complex.Gamma w * g (2 * w - s)) hx,
    MeasureTheory.holomorphicMellinInv_apply]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1; exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [← neg_mul]; ring)

/-- Forward Mellin transform of `x ↦ mellinKernel a g s x` (`arXiv:2312.03261v1`, Theorem 1(i)):
for `-a < Re s` and `max 0 (Re s) / 2 < Re w < (a + Re s) / 2`, the Mellin transform equals
`Γ(w) g(2w - s)`. -/
theorem hasMellin_mellinKernel {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s w : ℂ} (hs : -a < s.re) (hw_lo : max 0 s.re / 2 < w.re) (hw_hi : w.re < (a + s.re) / 2) :
    HasMellin (fun x : ℝ ↦ mellinKernel a g s (x : ℂ)) w (Complex.Gamma w * g (2 * w - s)) := by
  let α : ℝ := max 0 s.re / 2; let β : ℝ := (a + s.re) / 2; let γ : ℝ := canonicalContour a s
  have hγ : γ ∈ Set.Ioo α β := canonicalContour_mem_Ioo (by linarith [hg.ha]) hs
  let φ : ℂ → ℂ := fun z ↦ Complex.Gamma z * g (2 * z - s)
  have hdiff : DifferentiableOn ℂ φ {z : ℂ | α < z.re ∧ z.re < β} := fun z hz ↦ by
    have hz1 : max 0 s.re / 2 < z.re := hz.1; have hz2 : z.re < (a + s.re) / 2 := hz.2
    have hmem : 2 * z - s ∈ {ζ : ℂ | 0 < ζ.re ∧ ζ.re < a} := by
      simp only [Set.mem_ofPred_eq, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
      exact ⟨by linarith [le_max_right (0 : ℝ) s.re], by linarith⟩
    exact ((differentiableAt_Gamma_of_re_pos (by linarith [le_max_left (0 : ℝ) s.re])).mul
      ((hg.differentiableOn_pos_strip.differentiableAt
        ((isOpen_pos_strip a).mem_nhds hmem)).comp z
        ((differentiableAt_id.const_mul 2).sub_const s))).differentiableWithinAt
  have hint : ∀ σ ∈ Set.Ioo α β, Complex.VerticalIntegrable φ σ := fun σ hσ ↦ by
    simpa [Complex.VerticalIntegrable, φ] using integrable_mellinKernelLogAt_integrand hg
      (u := 0) ⟨hs, by simp; linarith [hg.hb]⟩ hσ
  have hdecay : ∀ σ₁ σ₂, α < σ₁ → σ₂ < β → ∀ ε > 0, ∃ T₀ : ℝ,
      ∀ t : ℝ, T₀ ≤ |t| → ∀ σ ∈ Set.Icc σ₁ σ₂, ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
    intro σ₁ σ₂ hσ₁ hσ₂ ε hε; rcases le_or_gt σ₁ σ₂ with hle | hgt
    · let δ : ℝ := Real.pi / 2 - b; have hδ : 0 < δ := sub_pos.mpr hg.hb
      have hσ₁' : max 0 s.re / 2 < σ₁ := hσ₁; have hσ₂' : σ₂ < (a + s.re) / 2 := hσ₂
      obtain ⟨C, hC, hbd⟩ := exists_norm_integrand_le_uniform hg (c₁ := 2 * σ₁ - s.re)
        (c₂ := 2 * σ₂ - s.re) (by linarith [le_max_left (0 : ℝ) s.re]) hle
        (by linarith [le_max_right (0 : ℝ) s.re]) (by linarith) (by linarith) hδ (M₁ := |s.im|)
      refine ⟨(1 / (δ / 2)) * Real.log (C / ε), fun t ht σ hσ ↦ ?_⟩
      have hbound := hbd σ hσ s ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ le_rfl 0
        (by dsimp only [δ]; simp) t
      simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one, Complex.zero_re, Real.exp_zero]
        at hbound
      exact hbound.trans (mul_exp_neg_le_of_log_le hC (by positivity) hε ht)
    · exact ⟨0, fun _ _ σ hσ ↦ absurd (hσ.1.trans hσ.2) (not_le_of_gt hgt)⟩
  have hmain := MeasureTheory.hasMellin_mellinInv_of_strip hγ hw_lo hw_hi hdiff hint hdecay
  refine ⟨hmain.1.congr_fun (fun x hx ↦
      congrArg (((x : ℂ) ^ (w - 1)) • ·) (mellinKernel_ofReal_eq_mellinInv hg hs hγ hx).symm)
      measurableSet_Ioi, ?_⟩
  change mellin (fun x : ℝ ↦ mellinKernel a g s (x : ℂ)) w = φ w; rw [← hmain.2]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    congrArg (((x : ℂ) ^ (w - 1)) • ·) (mellinKernel_ofReal_eq_mellinInv hg hs hγ hx)

/-- Equality form of `hasMellin_mellinKernel`. -/
theorem mellin_mellinKernel {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s w : ℂ} (hs : -a < s.re) (hw_lo : max 0 s.re / 2 < w.re) (hw_hi : w.re < (a + s.re) / 2) :
    mellin (fun x : ℝ ↦ mellinKernel a g s (x : ℂ)) w = Complex.Gamma w * g (2 * w - s) :=
  (hasMellin_mellinKernel hg hs hw_lo hw_hi).2

/-- Logarithmic-variable form of `hasMellin_mellinKernel`. -/
theorem hasMellin_mellinKernelLog {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s w : ℂ} (hs : -a < s.re) (hw_lo : max 0 s.re / 2 < w.re) (hw_hi : w.re < (a + s.re) / 2) :
    HasMellin (fun x : ℝ ↦ mellinKernelLog a g s (Real.log x)) w
      (Complex.Gamma w * g (2 * w - s)) := by
  have h := hasMellin_mellinKernel hg hs hw_lo hw_hi
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), mellinKernelLog a g s (Real.log x) =
      mellinKernel a g s (x : ℂ) := fun x hx ↦ by
    rw [mellinKernel_def, Complex.ofReal_log (Set.mem_Ioi.mp hx).le]
  exact ⟨h.1.congr_fun (fun x hx ↦ congrArg (((x : ℂ) ^ (w - 1)) • ·) (heq x hx).symm)
      measurableSet_Ioi,
    h.2 ▸ setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      congrArg (((x : ℂ) ^ (w - 1)) • ·) (heq x hx)⟩

/-- Uniqueness of the logarithmic kernel `mellinKernelLog a g s` from its Mellin transform along
a single vertical line `Re w = γ ∈ I_s` and analyticity on `|Im u| < π / 2 - b`. -/
theorem eqOn_mellinKernelLog_of_hasMellin {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s : ℂ} (hs : -a < s.re) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) {F : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F {u : ℂ | |u.im| < Real.pi / 2 - b})
    (hF_mel : ∀ y : ℝ, HasMellin (fun x : ℝ ↦ F (Real.log x)) ((γ : ℂ) + (y : ℂ) * Complex.I)
      (Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        g (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s))) :
    ∀ u : ℂ, |u.im| < Real.pi / 2 - b → F u = mellinKernelLog a g s u := by
  let U : Set ℂ := {u : ℂ | |u.im| < Real.pi / 2 - b}
  have hK_an : AnalyticOnNhd ℂ (fun u : ℂ ↦ mellinKernelLog a g s u) U := fun u hu ↦
    (analyticOnNhd_mellinKernelLog hg (s, u) ⟨hs, hu⟩).comp (analyticAt_const.prod analyticAt_id)
  have hlog_maps : MapsTo (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) (Set.Ioi 0) U := fun _ _ ↦ by
    simp only [U, Set.mem_ofPred_eq, Complex.ofReal_im, abs_zero]; linarith [hg.hb]
  have hlog_cont : ContinuousOn (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.comp
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)) (mapsTo_univ _ _)
  have hF_cont : ContinuousOn (fun x : ℝ ↦ F (Real.log x)) (Set.Ioi 0) :=
    hF_an.continuousOn.comp (f := fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) hlog_cont hlog_maps
  have hK_cont : ContinuousOn (fun x : ℝ ↦ mellinKernelLog a g s (Real.log x)) (Set.Ioi 0) :=
    hK_an.continuousOn.comp (f := fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) hlog_cont hlog_maps
  have hIoi := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq (by simpa using (hF_mel 0).1)
    (hasMellin_mellinKernelLog hg hs (by simpa using hγ.1) (by simpa using hγ.2)).1
    hF_cont hK_cont fun y ↦ by
      rw [(hF_mel y).2, (hasMellin_mellinKernelLog hg hs
        (by simpa using hγ.1) (by simpa using hγ.2)).2]
  have hreal : ∀ t : ℝ, F (t : ℂ) = mellinKernelLog a g s (t : ℂ) := fun t ↦ by
    simpa [Real.log_exp] using hIoi (Real.exp_pos t)
  have hU_conv : Convex ℝ U := fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hc12 ↦ by
    simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hu₁ hu₂ ⊢
    calc |c₁ * u₁.im + c₂ * u₂.im| ≤ c₁ * |u₁.im| + c₂ * |u₂.im| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂])
      _ < c₁ * (Real.pi / 2 - b) + c₂ * (Real.pi / 2 - b) := by
          rcases eq_or_lt_of_le hc₁ with rfl | h1
          · obtain rfl : c₂ = 1 := by linarith
            simpa using hu₂
          · rcases eq_or_lt_of_le hc₂ with rfl | h2
            · obtain rfl : c₁ = 1 := by linarith
              simpa using hu₁
            · exact add_lt_add (mul_lt_mul_of_pos_left hu₁ h1) (mul_lt_mul_of_pos_left hu₂ h2)
      _ = Real.pi / 2 - b := by rw [← add_mul, hc12, one_mul]
  have h0U : (0 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.zero_im, abs_zero]; linarith [hg.hb]
  have hmem_clos : (0 : ℂ) ∈ closure ({u : ℂ | F u = mellinKernelLog a g s u} \ {0}) :=
    Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨((ε / 2 : ℝ) : ℂ),
      ⟨hreal (ε / 2), by simp only [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; linarith⟩,
      by rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith⟩
  exact fun u hu ↦ hF_an.eqOn_of_preconnected_of_mem_closure hK_an hU_conv.isPreconnected h0U
    hmem_clos hu

/-- **Theorem 1(i)** of `arXiv:2312.03261v1` on the universal logarithmic covering domain
`kuznetsovLogDomain a b` (valid for all `b < π / 2`, including `b < -π / 2`). -/
theorem theorem_1_part_i_log {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) :
    ∃ h : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h p.1 p.2) (kuznetsovLogDomain a b) ∧
      ∀ s w : ℂ, -a < s.re → max 0 s.re / 2 < w.re → w.re < (a + s.re) / 2 →
        HasMellin (fun x : ℝ ↦ h s (Real.log x)) w (Complex.Gamma w * g (2 * w - s)) :=
  ⟨mellinKernelLog a g, analyticOnNhd_mellinKernelLog hg,
    fun _ _ hs hw_lo hw_hi ↦ hasMellin_mellinKernelLog hg hs hw_lo hw_hi⟩

/-- **Theorem 1(i)** of `arXiv:2312.03261v1` on the slit-plane principal branch
`{p ∈ kuznetsovDomain a b | p.2 ∈ Complex.slitPlane}`. -/
theorem theorem_1_part_i_slitPlane {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g) :
    ∃ h : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h p.1 p.2)
        {p ∈ kuznetsovDomain a b | p.2 ∈ Complex.slitPlane} ∧
      ∀ s w : ℂ, -a < s.re → max 0 s.re / 2 < w.re → w.re < (a + s.re) / 2 →
        HasMellin (fun x : ℝ ↦ h s (x : ℂ)) w (Complex.Gamma w * g (2 * w - s)) :=
  ⟨mellinKernel a g, analyticOnNhd_mellinKernel_slitPlane hg,
    fun _ _ hs hw_lo hw_hi ↦ hasMellin_mellinKernel hg hs hw_lo hw_hi⟩

/-- **Theorem 1(i)** of `arXiv:2312.03261v1` on the full principal-branch domain
`kuznetsovDomain a b` when `-π / 2 ≤ b`. -/
theorem theorem_1_part_i {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    (hb_lo : -(Real.pi / 2) ≤ b) :
    ∃ h : ℂ → ℂ → ℂ,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ h p.1 p.2) (kuznetsovDomain a b) ∧
      ∀ s w : ℂ, -a < s.re → max 0 s.re / 2 < w.re → w.re < (a + s.re) / 2 →
        HasMellin (fun x : ℝ ↦ h s (x : ℂ)) w (Complex.Gamma w * g (2 * w - s)) :=
  ⟨mellinKernel a g, analyticOnNhd_mellinKernel_of_neg_pi_div_two_le hg hb_lo,
    fun _ _ hs hw_lo hw_hi ↦ hasMellin_mellinKernel hg hs hw_lo hw_hi⟩

/-! ### Section 5: Series Convergence and Theorem 1(ii) -/

private lemma log_pi_add_u_re_im (u : ℂ) (n : ℕ) :
    (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).re =
      Real.log Real.pi + u.re + 2 * Real.log (n + 1 : ℝ) ∧
    (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).im = u.im := by
  have hpi : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hn : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
  rw [hpi, hn]; simp

private lemma exp_neg_mul_log_pi_add_u (γ : ℝ) (u : ℂ) (n : ℕ) :
    Real.exp (-γ * (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)).re) =
      Real.exp (-γ * (Real.log Real.pi + u.re)) * ((n + 1 : ℝ) ^ (2 * γ))⁻¹ := by
  rw [(log_pi_add_u_re_im u n).1,
    show -γ * (Real.log Real.pi + u.re + 2 * Real.log (n + 1 : ℝ)) =
      -γ * (Real.log Real.pi + u.re) + (-(2 * γ) * Real.log (n + 1 : ℝ)) by ring, Real.exp_add]
  congr 1; rw [neg_mul, Real.exp_neg, mul_comm (2 * γ),
    ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]

private lemma summable_nat_add_one_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ p)⁻¹) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)

/-- Absolute convergence of the Kuznetsov series for every `s` with `1 - a < Re s` and `u` with
`|Im u| < π / 2 - b`. -/
theorem summable_norm_mellinKernelLog_nat {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hs : 1 - a < s.re) (hu : |u.im| < Real.pi / 2 - b) :
    Summable (fun n : ℕ ↦ ‖mellinKernelLog a g s
      (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))‖) := by
  let γ : ℝ := (max (1 / 2 : ℝ) (s.re / 2) + (a + s.re) / 2) / 2
  have hmax_lt : max (1 / 2 : ℝ) (s.re / 2) < (a + s.re) / 2 :=
    max_lt (by linarith) (by linarith [hg.ha])
  have hγ_half : (1 / 2 : ℝ) < γ := by
    have := le_max_left (1 / 2 : ℝ) (s.re / 2); dsimp only [γ]; linarith
  have hγ_mem : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) := by
    have h1 : max 0 s.re / 2 ≤ max (1 / 2 : ℝ) (s.re / 2) :=
      (le_total 0 s.re).elim (fun h ↦ by rw [max_eq_right h]; exact le_max_right _ _)
        (fun h ↦ by rw [max_eq_left h]; exact le_trans (by norm_num) (le_max_left _ _))
    exact ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith⟩
  let ε : ℝ := (Real.pi / 2 - b - |u.im|) / 2
  obtain ⟨C, _, hbd⟩ :=
    exists_norm_mellinKernelLog_le hg hγ_mem (ε := ε) (by dsimp only [ε]; linarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_nat_add_one_rpow_inv (by linarith : 1 < 2 * γ)).mul_left
      (C * Real.exp (-γ * (Real.log Real.pi + u.re))))
  have h := hbd _ (by rw [(log_pi_add_u_re_im u n).2]; dsimp only [ε]; linarith)
  rw [exp_neg_mul_log_pi_add_u, ← mul_assoc] at h; exact h

/-- Convergence of the Kuznetsov series for every `s` with `1 - a < Re s` and `u` with
`|Im u| < π / 2 - b`. -/
theorem summable_mellinKernelLog_nat {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hs : 1 - a < s.re) (hu : |u.im| < Real.pi / 2 - b) :
    Summable (fun n : ℕ ↦ mellinKernelLog a g s
      (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) :=
  (summable_norm_mellinKernelLog_nat hg hs hu).of_norm

private lemma tendstoUniformlyOn_union {α β : Type*} [PseudoMetricSpace β]
    {F : ℕ → α → β} {G : α → β} {s t : Set α}
    (hs : TendstoUniformlyOn F G atTop s) (ht : TendstoUniformlyOn F G atTop t) :
    TendstoUniformlyOn F G atTop (s ∪ t) := fun v hv ↦ by
  filter_upwards [hs v hv, ht v hv] with n hns hnt x hx; exact hx.elim (hns x) (hnt x)

/-- Uniform convergence of the Kuznetsov series on compact subsets `K ⊆ {s | 1 - a < Re s}`
for any fixed `u` with `|Im u| < π / 2 - b`. -/
theorem tendstoUniformlyOn_mellinKernelLog_compact {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {u : ℂ} (hu : |u.im| < Real.pi / 2 - b)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : ∀ s ∈ K, 1 - a < s.re) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦ ∑ n ∈ Finset.range N,
        mellinKernelLog a g s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      (fun s : ℂ ↦ ∑' n : ℕ,
        mellinKernelLog a g s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      atTop K := by
  let ε : ℝ := (Real.pi / 2 - b - |u.im|) / 2; have hε : 0 < ε := by dsimp only [ε]; linarith
  let term : ℕ → ℂ → ℂ := fun n s ↦
    mellinKernelLog a g s (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))
  have hloc : ∀ s₀ ∈ K, ∃ r > 0, TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, term n s) (fun s ↦ ∑' n, term n s) atTop
      (Metric.ball s₀ r) := fun s₀ hs₀ ↦ by
    have hs₀_lo : 1 - a < s₀.re := hK_sub s₀ hs₀
    let γ : ℝ := (max (1 / 2 : ℝ) (s₀.re / 2) + (a + s₀.re) / 2) / 2
    have hmax_lt : max (1 / 2 : ℝ) (s₀.re / 2) < (a + s₀.re) / 2 :=
      max_lt (by linarith) (by linarith [hg.ha])
    have hγ_half : (1 / 2 : ℝ) < γ := by
      have := le_max_left (1 / 2 : ℝ) (s₀.re / 2); dsimp only [γ]; linarith
    have hs₀_lo' : 2 * γ - a < s₀.re := by dsimp only [γ]; linarith
    have hs₀_hi' : s₀.re < 2 * γ := by
      have := le_max_right (1 / 2 : ℝ) (s₀.re / 2); dsimp only [γ]; linarith
    let r : ℝ := min ((s₀.re - (2 * γ - a)) / 2) ((2 * γ - s₀.re) / 2)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have hcb : ∀ s ∈ Metric.closedBall s₀ r, 2 * γ - a < s.re ∧ s.re < 2 * γ := fun s hs ↦ by
      have hre := abs_le.mp <|
        (Complex.abs_re_le_norm (s - s₀)).trans (mem_closedBall_iff_norm.mp hs)
      rw [Complex.sub_re] at hre
      exact ⟨by linarith [min_le_left ((s₀.re - (2 * γ - a)) / 2) ((2 * γ - s₀.re) / 2)],
        by linarith [min_le_right ((s₀.re - (2 * γ - a)) / 2) ((2 * γ - s₀.re) / 2)]⟩
    obtain ⟨C, _, hbd⟩ := exists_norm_mellinKernelLog_le_on_compact hg (by linarith)
      (isCompact_closedBall s₀ r) hcb hε
    refine ⟨r, hr, (tendstoUniformlyOn_tsum_nat
      ((summable_nat_add_one_rpow_inv (by linarith : 1 < 2 * γ)).mul_left
        (C * Real.exp (-γ * (Real.log Real.pi + u.re)))) fun n s hs ↦ ?_).mono
      Metric.ball_subset_closedBall⟩
    have h := hbd s hs _ (by rw [(log_pi_add_u_re_im u n).2]; dsimp only [ε]; linarith)
    rw [exp_neg_mul_log_pi_add_u, ← mul_assoc] at h; exact h
  choose r hr_pos hr_unif using fun s : K ↦ hloc s.1 s.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun s : K ↦ Metric.ball s.1 (r s))
    (fun _ ↦ Metric.isOpen_ball)
    (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_pos ⟨s, hs⟩)⟩)
  have hunion : ∀ t' : Finset ↑K, TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, term n s) (fun s ↦ ∑' n, term n s) atTop
      (⋃ s ∈ t', Metric.ball s.1 (r s)) := fun t' ↦ by
    classical
    induction t' using Finset.induction_on with
    | empty => simp [tendstoUniformlyOn_empty]
    | @insert x s _ ih =>
      rw [Finset.set_biUnion_insert]; exact tendstoUniformlyOn_union (hr_unif x) ih
  exact (hunion t).mono ht

/-- Uniform convergence of the dual Kuznetsov series `h(1 - s, π e^{-u} n^2)` on compact subsets
`K ⊆ {s | Re s < a}` for any fixed `u` with `|Im u| < π / 2 - b`. -/
theorem tendstoUniformlyOn_mellinKernelLog_one_sub_compact {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) {u : ℂ} (hu : |u.im| < Real.pi / 2 - b)
    {K : Set ℂ} (hK : IsCompact K) (hK_sub : ∀ s ∈ K, s.re < a) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦ ∑ n ∈ Finset.range N,
        mellinKernelLog a g (1 - s)
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      (fun s : ℂ ↦ ∑' n : ℕ,
        mellinKernelLog a g (1 - s)
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)))
      atTop K := by
  have h := tendstoUniformlyOn_mellinKernelLog_compact hg (u := -u) (by simpa using hu)
    (hK.image (by fun_prop : Continuous fun s : ℂ ↦ 1 - s)) fun _ ⟨s, hs, hEq⟩ ↦ by
      rw [← hEq, Complex.sub_re, Complex.one_re]; linarith [hK_sub s hs]
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (h.comp (fun s : ℂ ↦ 1 - s)).mono (Set.subset_preimage_image _ _)

private lemma completedRiemannZeta_residue_zero :
    Tendsto (fun w : ℂ ↦ w * completedRiemannZeta w) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hcont : Continuous fun w : ℂ ↦ 1 - w := by fun_prop
  have hmap : Tendsto (fun w : ℂ ↦ 1 - w) (𝓝[≠] 0) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw h; exact hw (sub_eq_self.mp h))
  exact (completedRiemannZeta_residue_one.comp hmap).neg.congr fun w ↦ by
    simp only [Function.comp_def, completedRiemannZeta_one_sub]; ring

private lemma completedZeta_eq_tsum_add_one {w : ℂ} (hw : 1 < w.re) :
    completedRiemannZeta w = (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) *
      ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ w := by
  rw [completedZeta_eq_tsum_of_one_lt_re hw]; congr 1
  rw [(Complex.summable_one_div_nat_cpow.mpr hw).tsum_eq_zero_add]
  simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hw)]

private lemma exists_norm_zeta_integrand_le {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hu : |u.im| < Real.pi / 2 - b) {c : ℝ} (hc_lt : c < a) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-c) c → |s.im| + 2 ≤ |z.im| →
      ‖completedRiemannZeta (s + z) * g z * Complex.exp (-(z * u / 2))‖ ≤
        C * Real.exp (-η * |z.im|) := by
  let α : ℝ := b / 2 + |u.im| / 2
  have hmax : max 0 α < Real.pi / 4 := max_lt (by positivity) (by dsimp only [α]; linarith)
  let δ : ℝ := (max 0 α + Real.pi / 4) / 2
  have hδ_pos : 0 < δ := by
    have := le_max_left (0 : ℝ) α; dsimp only [δ]; linarith [Real.pi_pos]
  let η : ℝ := δ - α
  have hη : 0 < η := by have := le_max_right (0 : ℝ) α; dsimp only [η, δ]; linarith
  obtain ⟨C₁, hC₁, hxi⟩ := exists_norm_riemannXi_le_exp_neg_mul
    (a := s.re - c) (b := s.re + c) (by dsimp only [δ]; linarith : δ < Real.pi / 4)
  obtain ⟨Cg, hCg, hgrowth⟩ := hg.growth
  let Ctot : ℝ := 2 * C₁ * Real.exp (δ * |s.im|) * Cg * Real.exp (c * |u.re| / 2)
  refine ⟨Ctot, η, by positivity, hη, fun z hzre hzim ↦ ?_⟩
  have hsz_im : 2 ≤ |(s + z).im| := by
    have := abs_sub_abs_le_abs_sub z.im (-s.im)
    rw [sub_neg_eq_add, abs_neg, add_comm] at this; rw [Complex.add_im]; linarith
  have hsz0 : s + z ≠ 0 := fun h ↦ by rw [h, Complex.zero_im, abs_zero] at hsz_im; linarith
  have hsz1 : s + z ≠ 1 := fun h ↦ by rw [h, Complex.one_im, abs_zero] at hsz_im; linarith
  have hZ_eq : completedRiemannZeta (s + z) =
      2 * riemannXi (s + z) / ((s + z) * ((s + z) - 1)) := by
    have h := riemannXi_eq_mul_completedRiemannZeta hsz0 hsz1
    have hden : (s + z) * ((s + z) - 1) ≠ 0 := mul_ne_zero hsz0 (sub_ne_zero.mpr hsz1)
    field_simp [hden]; linear_combination -2 * h
  have hZ_bd : ‖completedRiemannZeta (s + z)‖ ≤
      2 * C₁ * Real.exp (δ * |s.im|) * Real.exp (-δ * |z.im|) := by
    rw [hZ_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hden : 1 ≤ ‖s + z‖ * ‖(s + z) - 1‖ := one_le_mul_of_one_le_of_one_le
      (by linarith [Complex.abs_im_le_norm (s + z)])
      (by have := Complex.abs_im_le_norm ((s + z) - 1)
          rw [Complex.sub_im, Complex.one_im, sub_zero] at this; linarith)
    have hxi_bd := hxi (s + z) (by simp; linarith [hzre.1]) (by simp; linarith [hzre.2])
    have hexp_im : Real.exp (-δ * |(s + z).im|) ≤
        Real.exp (δ * |s.im|) * Real.exp (-δ * |z.im|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 : |z.im| - |s.im| ≤ |(s + z).im| := by
        simpa [sub_neg_eq_add, abs_neg, add_comm] using abs_sub_abs_le_abs_sub z.im (-s.im)
      nlinarith
    exact (div_le_self (by positivity) hden).trans <| (mul_le_mul_of_nonneg_left
      (hxi_bd.trans (mul_le_mul_of_nonneg_left hexp_im hC₁.le)) zero_le_two).trans_eq (by ring)
  have hg_bd : ‖g z‖ ≤ Cg * Real.exp (b * |z.im| / 2) :=
    (hgrowth z (lt_of_le_of_lt (abs_le.mpr hzre) hc_lt) (by linarith [abs_nonneg s.im])).le
  have hexp_bd : ‖Complex.exp (-(z * u / 2))‖ ≤
      Real.exp (c * |u.re| / 2) * Real.exp (|u.im| * |z.im| / 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    rw [show (-(z * u / 2)).re = (-z.re * u.re + z.im * u.im) / 2 by
      simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re]; ring]
    have h1 : -z.re * u.re ≤ c * |u.re| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (abs_le.mpr hzre) (abs_nonneg u.re)
    have h2 : z.im * u.im ≤ |u.im| * |z.im| := (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
    linarith
  rw [norm_mul, norm_mul]
  calc ‖completedRiemannZeta (s + z)‖ * ‖g z‖ * ‖Complex.exp (-(z * u / 2))‖
      ≤ (2 * C₁ * Real.exp (δ * |s.im|) * Real.exp (-δ * |z.im|)) *
          (Cg * Real.exp (b * |z.im| / 2)) *
          (Real.exp (c * |u.re| / 2) * Real.exp (|u.im| * |z.im| / 2)) := by gcongr
    _ = Ctot * Real.exp (-η * |z.im|) := by
      have : Real.exp (-δ * |z.im|) * Real.exp (b * |z.im| / 2) * Real.exp (|u.im| * |z.im| / 2) =
          Real.exp (-η * |z.im|) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [η, α]; ring
      rw [← this]; dsimp only [Ctot]; ring

private lemma vertical_integral_right_eq_tsum {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {s u : ℂ} (hu : |u.im| < Real.pi / 2 - b) {c : ℝ}
    (hc_pos : 0 < c) (hc_lt : c < a) (hre : 1 < s.re + c) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y : ℝ, completedRiemannZeta (s + ((c : ℂ) + (y : ℂ) * Complex.I)) *
          g ((c : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((c : ℂ) + (y : ℂ) * Complex.I) * u / 2))) =
      2 * Complex.exp (s * u / 2) * ∑' n : ℕ,
        mellinKernelLog a g s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)) := by
  let c₁ : ℝ := (c + s.re) / 2
  have hc₁_mem : c₁ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2) := by
    have := max_lt (by linarith : (0 : ℝ) < c + s.re) (by linarith : s.re < c + s.re)
    exact ⟨by dsimp only [c₁]; linarith, by dsimp only [c₁]; linarith⟩
  let base : ℝ → ℂ := fun y ↦ let z : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    (Real.pi : ℂ) ^ (-(s + z) / 2) * Complex.Gamma ((s + z) / 2) * g z * Complex.exp (-(z * u / 2))
  let F : ℕ → ℝ → ℂ := fun n y ↦
    base y * (1 / ((n + 1 : ℕ) : ℂ) ^ (s + ((c : ℂ) + (y : ℂ) * Complex.I)))
  have hshift_base : ∀ t : ℝ, base (2 * t - s.im) = Complex.exp (s * u / 2) *
      (Complex.Gamma ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
        g (2 * ((c₁ : ℂ) + (t : ℂ) * Complex.I) - s) *
        Complex.exp (-(((c₁ : ℂ) + (t : ℂ) * Complex.I) * (Complex.log (Real.pi : ℂ) + u)))) := by
    intro t; set w : ℂ := (c₁ : ℂ) + (t : ℂ) * Complex.I
    set z : ℂ := (c : ℂ) + ((2 * t - s.im : ℝ) : ℂ) * Complex.I
    have hzw : (s + z) / 2 = w := by apply Complex.ext <;> [simp [w, z, c₁]; simp [w, z]]; ring
    have hz_eq : z = 2 * w - s := by linear_combination 2 * hzw
    have hpi_pow : (Real.pi : ℂ) ^ (-w) = Complex.exp (-(w * Complex.log (Real.pi : ℂ))) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]; congr 1; ring
    dsimp only [base]; change (Real.pi : ℂ) ^ (-(s + z) / 2) * Complex.Gamma ((s + z) / 2) *
      g z * Complex.exp (-(z * u / 2)) = _
    rw [show -(s + z) / 2 = -((s + z) / 2) by ring, hzw, hz_eq, hpi_pow]
    have hexp_eq : Complex.exp (-(w * Complex.log (Real.pi : ℂ))) *
        Complex.exp (-((2 * w - s) * u / 2)) =
        Complex.exp (s * u / 2) * Complex.exp (-(w * (Complex.log (Real.pi : ℂ) + u))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (Complex.Gamma w * g (2 * w - s)) * hexp_eq
  have hbase_int : Integrable base volume := by
    have hp_dom : (s, Complex.log (Real.pi : ℂ) + u) ∈ kuznetsovLogDomain a b :=
      ⟨by linarith, by rw [← Complex.ofReal_log Real.pi_pos.le]; simpa using hu⟩
    have hint_t : Integrable (fun t : ℝ ↦ base (2 * t - s.im)) volume := by
      simp_rw [hshift_base]
      exact (integrable_mellinKernelLogAt_integrand hg hp_dom hc₁_mem).const_mul _
    have hint_sub : Integrable (fun y : ℝ ↦ base (y - s.im)) volume :=
      (hint_t.comp_mul_left' (show (1 / 2 : ℝ) ≠ 0 by norm_num)).congr
        (.of_forall fun y ↦ by dsimp only; congr 1; ring)
    exact (hint_sub.comp_add_right s.im).congr (.of_forall fun y ↦ by dsimp only; congr 1; ring)
  have hnorm_F : ∀ n : ℕ, ∀ y : ℝ, ‖F n y‖ = ((n + 1 : ℝ) ^ (s.re + c))⁻¹ * ‖base y‖ := fun n y ↦ by
    dsimp only [F]; rw [norm_mul, one_div, norm_inv]
    have hcast : ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ))]
    simp [mul_comm]
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦
    (hbase_int.norm.const_mul ((n + 1 : ℝ) ^ (s.re + c))⁻¹).mono'
      (hbase_int.aestronglyMeasurable.mul
        (continuous_const.div (Continuous.cpow continuous_const (by fun_prop) fun _ ↦
          Or.inl (by simp only [Nat.cast_add, Nat.cast_one, Complex.add_re, Complex.natCast_re,
            Complex.one_re]; positivity)) fun _ ↦ by
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
            exact Complex.exp_ne_zero _).aestronglyMeasurable)
      (.of_forall fun y ↦ le_of_eq (hnorm_F n y))
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ y : ℝ, ‖F n y‖) := by
    simp_rw [hnorm_F, integral_const_mul]
    exact (summable_nat_add_one_rpow_inv hre).mul_right _
  have hswap : (∫ y : ℝ, completedRiemannZeta (s + ((c : ℂ) + (y : ℂ) * Complex.I)) *
      g ((c : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(((c : ℂ) + (y : ℂ) * Complex.I) * u / 2))) = ∑' n : ℕ, ∫ y : ℝ, F n y := by
    have hpoint : ∀ y : ℝ, completedRiemannZeta (s + ((c : ℂ) + (y : ℂ) * Complex.I)) *
          g ((c : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((c : ℂ) + (y : ℂ) * Complex.I) * u / 2)) = ∑' n : ℕ, F n y := fun y ↦ by
      rw [completedZeta_eq_tsum_add_one (by simpa using hre)]
      dsimp only [F, base]; rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
      congr 1; ext n; ring
    simp_rw [hpoint]; exact (integral_tsum_of_summable_integral_norm hF_int hsum_norm).symm
  rw [hswap, ← tsum_mul_left, ← tsum_mul_left]; congr 1; ext n
  have hsub_var : (∫ y : ℝ, F n y) = (2 : ℂ) * ∫ t : ℝ, F n (2 * t - s.im) := by
    have h1 := (MeasureTheory.integral_sub_right_eq_self (μ := volume) (F n) s.im).symm
    have h2 : (∫ t : ℝ, F n (2 * t - s.im)) = (2 : ℝ)⁻¹ • ∫ y : ℝ, F n (y - s.im) := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        Measure.integral_comp_mul_left (fun y : ℝ ↦ F n (y - s.im)) (2 : ℝ)
    rw [h1, h2, Complex.real_smul]; push_cast; ring
  have hterm : ∀ t : ℝ, F n (2 * t - s.im) = Complex.exp (s * u / 2) *
      (Complex.Gamma ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
        g (2 * ((c₁ : ℂ) + (t : ℂ) * Complex.I) - s) *
        Complex.exp (-(((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))))) := fun t ↦ by
    set w : ℂ := (c₁ : ℂ) + (t : ℂ) * Complex.I
    set z : ℂ := (c : ℂ) + ((2 * t - s.im : ℝ) : ℂ) * Complex.I
    have hsz : s + z = 2 * w := by apply Complex.ext <;> [simp [w, z, c₁]; simp [w, z]]; ring
    have hn_pow : 1 / ((n + 1 : ℕ) : ℂ) ^ (2 * w) =
        Complex.exp (-(w * (2 * Complex.log ((n + 1 : ℕ) : ℂ)))) := by
      rw [one_div, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
        ← Complex.exp_neg]; congr 1; ring
    dsimp only [F]; change base (2 * t - s.im) * (1 / ((n + 1 : ℕ) : ℂ) ^ (s + z)) = _
    rw [hshift_base t, hsz, hn_pow]
    have hexp_eq : Complex.exp (-(w * (Complex.log (Real.pi : ℂ) + u))) *
        Complex.exp (-(w * (2 * Complex.log ((n + 1 : ℕ) : ℂ)))) =
        Complex.exp (-(w * (Complex.log (Real.pi : ℂ) + u +
          2 * Complex.log ((n + 1 : ℕ) : ℂ)))) := by rw [← Complex.exp_add]; congr 1; ring
    linear_combination (Complex.exp (s * u / 2) * (Complex.Gamma w * g (2 * w - s))) * hexp_eq
  have hp_n : (s, Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ)) ∈
      kuznetsovLogDomain a b := ⟨by linarith, by rw [(log_pi_add_u_re_im u n).2]; exact hu⟩
  rw [hsub_var]; simp_rw [hterm]
  rw [integral_const_mul, mellinKernelLog_eq_at hg hp_n hc₁_mem, mellinKernelLogAt_def]; ring

private lemma tendsto_const_add_nhdsWithin (s p : ℂ) :
    Tendsto (fun z : ℂ ↦ s + z) (𝓝[≠] p) (𝓝[≠] (s + p)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((by fun_prop : Continuous fun z : ℂ ↦ s + z).continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with z hz h; exact hz (add_left_cancel h))

/-- **Theorem 1(ii)** of `arXiv:2312.03261v1` in logarithmic coordinates (`τ = exp u`), valid
across the full covering sector `|Im u| < π / 2 - b` (including when `b < -π / 2`) and for all
`s ∈ ℂ \ {0, 1}` in the open vertical strip `1 - a < Re s < a`. -/
theorem theorem_1_part_ii_log {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {u s : ℂ} (hu : |u.im| < Real.pi / 2 - b) (hs_lo : 1 - a < s.re) (hs_hi : s.re < a)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      Complex.exp (s * u / 2) * (-g s + 2 * ∑' n : ℕ,
        mellinKernelLog a g s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-g (1 - s) + 2 * ∑' n : ℕ,
        mellinKernelLog a g (1 - s)
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
  let c : ℝ := (max |s.re| |1 - s.re| + a) / 2
  have hs_abs : |s.re| < a := abs_lt.mpr ⟨by linarith, hs_hi⟩
  have h1s_abs : |1 - s.re| < a := abs_lt.mpr ⟨by linarith [hg.ha], by linarith⟩
  have hmax_lt : max |s.re| |1 - s.re| < a := max_lt hs_abs h1s_abs
  have hc_pos : 0 < c := by
    have := le_trans (abs_nonneg s.re) (le_max_left |s.re| |1 - s.re|)
    dsimp only [c]; linarith [hg.ha]
  have hc_lt : c < a := by dsimp only [c]; linarith
  have hs_lt_c : |s.re| < c := by have := le_max_left |s.re| |1 - s.re|; dsimp only [c]; linarith
  have h1s_lt_c : |1 - s.re| < c := by
    have := le_max_right |s.re| |1 - s.re|; dsimp only [c]; linarith
  let f : ℂ → ℂ := fun z ↦ completedRiemannZeta (s + z) * g z * Complex.exp (-(z * u / 2))
  classical
  let P : Finset ℂ := {0, -s, 1 - s}
  let res : ℂ → ℂ := fun p ↦ if p = 0 then completedRiemannZeta s
    else if p = -s then Complex.exp (s * u / 2) * g s else Complex.exp ((s - 1) * u / 2) * g (1 - s)
  have hP_strip : ∀ p ∈ P, p.re ∈ Set.Ioo (-c) c := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by simp [hc_pos], by simp [hc_pos]⟩
    · have := abs_lt.mp hs_lt_c; exact ⟨by simp; linarith, by simp; linarith⟩
    · have := abs_lt.mp h1s_lt_c; exact ⟨by simp; linarith, by simp; linarith⟩
  have hopen_strip : IsOpen ({z : ℂ | |z.re| < a} \ {0}) :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).sdiff
      isClosed_singleton
  have hf_at : ∀ z : ℂ, |z.re| < a → z ∉ P → DifferentiableAt ℂ f z := fun z hz_abs hzP ↦ by
    have hz0 : z ≠ 0 := fun h ↦ hzP (by simp [P, h])
    have hsz0 : s + z ≠ 0 := fun h ↦ hzP (by
      have : z = -s := eq_neg_of_add_eq_zero_right h; simp [P, this])
    have hsz1 : s + z ≠ 1 := fun h ↦ hzP (by
      have : z = 1 - s := eq_sub_of_add_eq' h; simp [P, this])
    exact (((differentiableAt_completedZeta hsz0 hsz1).comp z (differentiableAt_id.const_add s)).mul
      (hg.differentiableOn.differentiableAt (hopen_strip.mem_nhds ⟨hz_abs, hz0⟩))).mul
      ((((differentiableAt_id.mul_const u).div_const 2).neg).cexp)
  have hf_diff : DifferentiableOn ℂ f ({z : ℂ | z.re ∈ Set.Icc (-c) c} \ (P : Set ℂ)) :=
    fun z hz ↦ (hf_at z (lt_of_le_of_lt (abs_le.mpr hz.1) hc_lt)
      (by simpa using hz.2)).differentiableWithinAt
  have hne0 : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hne1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hne2 : 1 - s ≠ -s := fun h ↦ one_ne_zero (by linear_combination h : (1 : ℂ) = 0)
  have hf_res : ∀ p ∈ P, Tendsto (fun z : ℂ ↦ (z - p) * f z) (𝓝[≠] p) (𝓝 (res p)) := fun p hp ↦ by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    have hadd : Continuous fun z : ℂ ↦ s + z := by fun_prop
    rcases hp with rfl | rfl | rfl
    · rw [show res 0 = completedRiemannZeta s by simp [res]]
      have hZ_cont : ContinuousAt (fun z : ℂ ↦ completedRiemannZeta (s + z)) 0 :=
        (show ContinuousAt completedRiemannZeta (s + 0) by
          simpa using (differentiableAt_completedZeta hs0 hs1).continuousAt).comp hadd.continuousAt
      have hexp : ContinuousAt (fun z ↦ Complex.exp (-(z * u / 2))) 0 := by fun_prop
      have hprod := hg.residue_zero.mul ((hZ_cont.mul hexp).tendsto.mono_left nhdsWithin_le_nhds)
      simp only [Pi.mul_apply, add_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero, mul_one,
        one_mul] at hprod
      exact hprod.congr fun z ↦ by dsimp only [f]; ring
    · rw [show res (-s) = Complex.exp (s * u / 2) * g s by simp [res, hne0]]
      have hZ_lim := completedRiemannZeta_residue_zero.comp
        (by simpa using tendsto_const_add_nhdsWithin s (-s))
      have hg_cont : ContinuousAt g (-s) := (hg.differentiableOn.differentiableAt
        (hopen_strip.mem_nhds ⟨by simpa using hs_abs, hne0⟩)).continuousAt
      have hexp : ContinuousAt (fun z ↦ Complex.exp (-(z * u / 2))) (-s) := by fun_prop
      have hval : (-1 : ℂ) * (g (-s) * Complex.exp (-(-s * u / 2))) =
          Complex.exp (s * u / 2) * g s := by
        rw [hg.odd s hs_abs]; simp only [neg_mul, neg_div, neg_neg]; ring
      rw [← hval]
      exact (hZ_lim.mul ((hg_cont.mul hexp).tendsto.mono_left nhdsWithin_le_nhds)).congr
        fun z ↦ by dsimp only [f, Function.comp_def, Pi.mul_apply]; ring
    · rw [show res (1 - s) = Complex.exp ((s - 1) * u / 2) * g (1 - s) by simp [res, hne1, hne2]]
      have hZ_lim := completedRiemannZeta_residue_one.comp
        (by simpa [add_sub_cancel] using tendsto_const_add_nhdsWithin s (1 - s))
      have hg_cont : ContinuousAt g (1 - s) := (hg.differentiableOn.differentiableAt
        (hopen_strip.mem_nhds ⟨by simpa using h1s_abs, hne1⟩)).continuousAt
      have hexp : ContinuousAt (fun z ↦ Complex.exp (-(z * u / 2))) (1 - s) := by fun_prop
      have hval : (1 : ℂ) * (g (1 - s) * Complex.exp (-((1 - s) * u / 2))) =
          Complex.exp ((s - 1) * u / 2) * g (1 - s) := by
        rw [show -((1 - s) * u / 2) = (s - 1) * u / 2 by ring]; ring
      rw [← hval]
      exact (hZ_lim.mul ((hg_cont.mul hexp).tendsto.mono_left nhdsWithin_le_nhds)).congr
        fun z ↦ by dsimp only [f, Function.comp_def, Pi.mul_apply]; ring
  obtain ⟨C₀, η, hC₀, hη, hdecay_strip⟩ := exists_norm_zeta_integrand_le hg hu hc_lt
  have hline_int : ∀ σ : ℝ, σ = -c ∨ σ = c →
      Integrable (fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * Complex.I)) volume := fun σ hσ ↦ by
    have hσ_mem : σ ∈ Set.Icc (-c) c := hσ.elim (fun h ↦ by subst h; exact ⟨le_rfl, by linarith⟩)
      (fun h ↦ by subst h; exact ⟨by linarith, le_rfl⟩)
    have hcont : Continuous (fun y : ℝ ↦ f ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hnotP : (σ : ℂ) + (y : ℂ) * Complex.I ∉ P := fun hmem ↦ by
          have hre := hP_strip _ hmem; simp at hre
          rcases hσ with rfl | rfl <;> linarith [hre.1, hre.2]
        exact ContinuousAt.comp (g := f) (f := fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I)
          (hf_at _ (by simpa using lt_of_le_of_lt (abs_le.mpr hσ_mem) hc_lt) hnotP).continuousAt
          (by fun_prop : Continuous fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I).continuousAt
    let R : ℝ := |s.im| + 2
    have hR_ne : (Set.Icc (-R) R).Nonempty := ⟨0, by dsimp only [R]; linarith [abs_nonneg s.im],
      by dsimp only [R]; linarith [abs_nonneg s.im]⟩
    obtain ⟨y₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hR_ne hcont.norm.continuousOn
    let M : ℝ := max (‖f ((σ : ℂ) + (y₀ : ℂ) * Complex.I)‖ * Real.exp (η * R)) C₀
    refine ((integrable_exp_neg_mul_abs hη).const_mul M).mono' hcont.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    by_cases hy : R ≤ |y|
    · have hdec := hdecay_strip ((σ : ℂ) + (y : ℂ) * Complex.I) (by simpa using hσ_mem)
        (by simpa [R] using hy)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add] at hdec
      exact hdec.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · replace hy : |y| ≤ R := (not_le.mp hy).le
      calc ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ‖f ((σ : ℂ) + (y₀ : ℂ) * Complex.I)‖ :=
            hmax (abs_le.mp hy)
        _ = (‖f ((σ : ℂ) + (y₀ : ℂ) * Complex.I)‖ * Real.exp (η * R)) * Real.exp (-(η * R)) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ M * Real.exp (-η * |y|) := mul_le_mul (le_max_left _ _)
            (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (le_trans (by positivity) (le_max_left _ _))
  have hf_vanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc (-c) c, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := fun ε hε ↦
    ⟨max (|s.im| + 2) ((1 / η) * Real.log (C₀ / ε)), fun x hx y hy ↦ by
      have hdec := hdecay_strip ((x : ℂ) + (y : ℂ) * Complex.I) (by simpa using hx)
        (by simpa using le_trans (le_max_left _ _) hy)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add] at hdec
      exact hdec.trans (mul_exp_neg_le_of_log_le hC₀ hη hε (le_trans (le_max_right _ _) hy))⟩
  have hshift := integral_vertical_sub_eq_two_pi_mul_sum_residues (by linarith : -c < c)
    hP_strip hf_diff hf_res (hline_int (-c) (Or.inl rfl)) (hline_int c (Or.inr rfl)) hf_vanish
  have hsum_res : ∑ p ∈ P, res p = completedRiemannZeta s + Complex.exp (s * u / 2) * g s +
      Complex.exp ((s - 1) * u / 2) * g (1 - s) := by
    have h01 : (0 : ℂ) ∉ ({-s, 1 - s} : Finset ℂ) := by simp [hne0.symm, hne1.symm]
    have h12 : -s ∉ ({1 - s} : Finset ℂ) := by simp [hne2.symm]
    dsimp only [P]; rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
    simp only [res, ↓reduceIte, hne0, hne1, hne2]; ring
  have hleft_sym : -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ, f (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, completedRiemannZeta ((1 - s) + ((c : ℂ) + (y : ℂ) * Complex.I)) *
          g ((c : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((c : ℂ) + (y : ℂ) * Complex.I) * (-u) / 2)) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun y : ℝ ↦ f (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)),
      neg_mul, ← mul_neg, ← integral_neg]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    set w : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    have hneg_w : ((-c : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I = -w := by
      simp only [w, Complex.ofReal_neg]; ring
    dsimp only [f]
    rw [hneg_w, hg.odd w (by simp [w, abs_of_pos hc_pos, hc_lt]),
      ← completedRiemannZeta_one_sub (s + -w),
      show 1 - (s + -w) = (1 - s) + w by ring, show -(-w * u / 2) = -(w * -u / 2) by ring]; ring
  have hright := vertical_integral_right_eq_tsum hg hu hc_pos hc_lt
    (by have := (abs_lt.mp h1s_lt_c).2; linarith)
  have hleft_val := vertical_integral_right_eq_tsum hg (s := 1 - s) (u := -u) (by simpa using hu)
    hc_pos hc_lt (by have := (abs_lt.mp hs_lt_c).2; simp; linarith)
  rw [hsum_res, mul_sub, sub_eq_add_neg, ← neg_mul, hleft_sym, hright, hleft_val] at hshift
  rw [show (1 - s) * -u / 2 = (s - 1) * u / 2 by ring] at hshift
  simp only [← sub_eq_add_neg] at hshift; linear_combination -hshift

private lemma log_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    Complex.log ((r : ℂ) * z) = Complex.log (r : ℂ) + Complex.log z := by
  have hlogr : Complex.log (r : ℂ) = ((Real.log r : ℝ) : ℂ) := (Complex.ofReal_log hr.le).symm
  apply Complex.ext
  · simp only [Complex.log_re, hlogr, Complex.add_re, Complex.ofReal_re, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz)
  · simp only [Complex.log_im, hlogr, Complex.add_im, Complex.ofReal_im, zero_add]
    exact Complex.arg_real_mul z hr

private lemma log_pi_mul_tau_mul_sq {τ : ℂ} (hτ : τ ≠ 0) (n : ℕ) :
    Complex.log ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) =
      Complex.log (Real.pi : ℂ) + Complex.log τ + 2 * Complex.log ((n + 1 : ℕ) : ℂ) := by
  have hpos : (0 : ℝ) < Real.pi * (n + 1 : ℝ) ^ 2 := by positivity
  rw [show (Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2 =
      ((Real.pi * (n + 1 : ℝ) ^ 2 : ℝ) : ℂ) * τ by push_cast; ring, log_pos_mul hpos hτ]
  have hlogn : Complex.log ((n + 1 : ℕ) : ℂ) = ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one] using (Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
  rw [← Complex.ofReal_log hpos.le, ← Complex.ofReal_log Real.pi_pos.le, hlogn,
    Real.log_mul Real.pi_ne_zero (by positivity), Real.log_pow]
  push_cast; ring

/-- **Theorem 1(ii)** of `arXiv:2312.03261v1` in principal-branch coordinates for
`τ ∈ Complex.slitPlane` with `|arg τ| < π / 2 - b` and `s ∈ ℂ \ {0, 1}` in `1 - a < Re s < a`. -/
theorem theorem_1_part_ii {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {τ s : ℂ} (hτ_slit : τ ∈ Complex.slitPlane) (hτ_arg : |Complex.arg τ| < Real.pi / 2 - b)
    (hs_lo : 1 - a < s.re) (hs_hi : s.re < a) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      τ ^ (s / 2) * (-g s + 2 * ∑' n : ℕ,
        mellinKernel a g s ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) +
      τ ^ ((s - 1) / 2) * (-g (1 - s) + 2 * ∑' n : ℕ,
        mellinKernel a g (1 - s) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2)) := by
  have ⟨harg_ne, hτ0⟩ := Complex.mem_slitPlane_iff_arg.mp hτ_slit
  have hlog := theorem_1_part_ii_log hg (u := Complex.log τ)
    (by simpa [Complex.log_im] using hτ_arg) hs_lo hs_hi hs0 hs1
  have hpow1 : Complex.exp (s * Complex.log τ / 2) = τ ^ (s / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0]; congr 1; ring
  have hpow2 : Complex.exp ((s - 1) * Complex.log τ / 2) = τ ^ ((s - 1) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hτ0]; congr 1; ring
  have hterm1 : ∀ n : ℕ, mellinKernelLog a g s (Complex.log (Real.pi : ℂ) + Complex.log τ +
      2 * Complex.log ((n + 1 : ℕ) : ℂ)) =
      mellinKernel a g s ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2) := fun n ↦ by
    rw [mellinKernel_def, log_pi_mul_tau_mul_sq hτ0 n]
  have hterm2 : ∀ n : ℕ, mellinKernelLog a g (1 - s) (Complex.log (Real.pi : ℂ) - Complex.log τ +
      2 * Complex.log ((n + 1 : ℕ) : ℂ)) =
      mellinKernel a g (1 - s) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2) := fun n ↦ by
    rw [mellinKernel_def, log_pi_mul_tau_mul_sq (inv_ne_zero hτ0) n, Complex.log_inv τ harg_ne,
      show Complex.log (Real.pi : ℂ) + -Complex.log τ = Complex.log (Real.pi : ℂ) - Complex.log τ
        by ring]
  simpa only [hpow1, hpow2, hterm1, hterm2] using hlog

/-- Principal-branch **Theorem 1(ii)** when `-π / 2 ≤ b`, where `τ ≠ 0` and
`|arg τ| < π / 2 - b` automatically imply `τ ∈ Complex.slitPlane`. -/
theorem theorem_1_part_ii_of_neg_pi_div_two_le {a b : ℝ} {g : ℂ → ℂ}
    (hg : IsKuznetsovKernel a b g) (hb_lo : -(Real.pi / 2) ≤ b)
    {τ s : ℂ} (hτ0 : τ ≠ 0) (hτ_arg : |Complex.arg τ| < Real.pi / 2 - b)
    (hs_lo : 1 - a < s.re) (hs_hi : s.re < a) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      τ ^ (s / 2) * (-g s + 2 * ∑' n : ℕ,
        mellinKernel a g s ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) +
      τ ^ ((s - 1) / 2) * (-g (1 - s) + 2 * ∑' n : ℕ,
        mellinKernel a g (1 - s) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2)) :=
  theorem_1_part_ii hg (Complex.mem_slitPlane_iff_arg.mpr ⟨fun hpi ↦ by
    rw [hpi, abs_of_pos Real.pi_pos] at hτ_arg; linarith, hτ0⟩) hτ_arg hs_lo hs_hi hs0 hs1

private lemma completedRiemannZeta_eq_pi_mul_Gamma_mul_zeta {s : ℂ} (hs0 : s ≠ 0)
    (hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s = completedRiemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, Complex.Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have hΓ : Complex.Gamma (s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hs_even k (by linear_combination 2 * hk)
  exact mul_div_cancel₀ _ (mul_ne_zero hpi hΓ)

/-- **Theorem 1(ii)** of `arXiv:2312.03261v1` written explicitly with
`π^{-s/2} Γ(s/2) ζ(s)` on the left-hand side (logarithmic coordinates). -/
theorem theorem_1_part_ii_zeta_log {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {u s : ℂ} (hu : |u.im| < Real.pi / 2 - b) (hs_lo : 1 - a < s.re) (hs_hi : s.re < a)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      Complex.exp (s * u / 2) * (-g s + 2 * ∑' n : ℕ,
        mellinKernelLog a g s
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-g (1 - s) + 2 * ∑' n : ℕ,
        mellinKernelLog a g (1 - s)
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((n + 1 : ℕ) : ℂ))) := by
  rw [completedRiemannZeta_eq_pi_mul_Gamma_mul_zeta hs0 hs_even]
  exact theorem_1_part_ii_log hg hu hs_lo hs_hi hs0 hs1

/-- **Theorem 1(ii)** of `arXiv:2312.03261v1` written explicitly with
`π^{-s/2} Γ(s/2) ζ(s)` on the left-hand side (principal-branch coordinates on `slitPlane`). -/
theorem theorem_1_part_ii_zeta {a b : ℝ} {g : ℂ → ℂ} (hg : IsKuznetsovKernel a b g)
    {τ s : ℂ} (hτ_slit : τ ∈ Complex.slitPlane) (hτ_arg : |Complex.arg τ| < Real.pi / 2 - b)
    (hs_lo : 1 - a < s.re) (hs_hi : s.re < a) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hs_even : ∀ k : ℕ, s ≠ -2 * (k : ℂ)) :
    (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s =
      τ ^ (s / 2) * (-g s + 2 * ∑' n : ℕ,
        mellinKernel a g s ((Real.pi : ℂ) * τ * ((n + 1 : ℕ) : ℂ) ^ 2)) +
      τ ^ ((s - 1) / 2) * (-g (1 - s) + 2 * ∑' n : ℕ,
        mellinKernel a g (1 - s) ((Real.pi : ℂ) * τ⁻¹ * ((n + 1 : ℕ) : ℂ) ^ 2)) := by
  rw [completedRiemannZeta_eq_pi_mul_Gamma_mul_zeta hs0 hs_even]
  exact theorem_1_part_ii hg hτ_slit hτ_arg hs_lo hs_hi hs0 hs1

end Papers.arxiv_2312_03261
