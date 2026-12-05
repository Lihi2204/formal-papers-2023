module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.GreensInitialData

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Green's Function Unit Mass, Space-Time Weak Solution, and Section 6 Steady States

Unit total probability mass for arbitrary source `a : ℝ` (`\eqref{GV}`, `\eqref{GVD}`), full
space-time distributional weak solution identities for `G(t, x; a)` and `G_D(t, x; a)`, and
Section 6 steady-state verification (`\eqref{6.C}`) with the sinusoidal sojourn time
(`\eqref{6.2}`) from Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous
sojourn time* (`arXiv:2302.06275v1`). All results are proved under standard Lean axioms.
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2302_06275

/-! ### Elementary Gaussian Atoms and Branch Decompositions -/

private def gaussAtom (A c d t x : ℝ) : ℝ :=
  (A / Real.sqrt t) * Real.exp (-((c * x + d) ^ 2) / (4 * t))
private def gaussAtomDx (A c d t x : ℝ) : ℝ :=
  -(A * c * (c * x + d) / (2 * t * Real.sqrt t)) * Real.exp (-((c * x + d) ^ 2) / (4 * t))
private def gaussAtomDt (A c d t x : ℝ) : ℝ :=
  (A / Real.sqrt t) * (-1 / (2 * t) + (c * x + d) ^ 2 / (4 * t ^ 2)) *
    Real.exp (-((c * x + d) ^ 2) / (4 * t))
private def g3 (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (A₁ c₁ d₁ A₂ c₂ d₂ d₃ : ℝ) (f : Bool) (t x : ℝ) : ℝ :=
  F A₁ c₁ d₁ t x + if f then F A₂ c₂ d₂ t x - F A₂ c₂ d₃ t x else 0

private abbrev cA₀ : ℝ := (Real.sqrt 2 - 1) / Real.sqrt Real.pi
private abbrev cA₁ : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
private abbrev cA₂ : ℝ := 1 / (2 * Real.sqrt Real.pi)
private abbrev cDa (a : ℝ) : ℝ := |a| / Real.sqrt (gammaDiff a)
private abbrev gWP (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ :=
  g3 F cA₀ (Real.sqrt 2) (cDa a) cA₁ (Real.sqrt 2) (-a * Real.sqrt 2) (a * Real.sqrt 2)
    (decide (0 < a)) t x
private abbrev gWN (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a t x : ℝ) : ℝ :=
  g3 F cA₀ (-1) (cDa a) cA₂ 1 (-a) a (decide (a < 0)) t x

private lemma integrable_exp_neg_sq : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) volume := by
  simpa using integrable_exp_neg_mul_sq one_pos
private lemma integrable_gaussAtom {A c d t : ℝ} (hc : c ≠ 0) (ht : 0 < t) :
    Integrable (fun x ↦ gaussAtom A c d t x) volume :=
  (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * t))).comp_mul_left' hc)
    |>.comp_add_right (d / c) |>.const_mul (A / Real.sqrt t)).congr
      (Eventually.of_forall fun x ↦ by unfold gaussAtom; dsimp; congr 2; field_simp [hc])
private lemma integral_Ioi_gaussAtom {A c d t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), gaussAtom A c d t x) =
      (2 * A / c) * ∫ v in Ioi (d / (2 * Real.sqrt t)), Real.exp (-v ^ 2) := by
  have ht_s : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let φ : ℝ → ℝ := fun x ↦ (c * x + d) / (2 * Real.sqrt t)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (c / (2 * Real.sqrt t)) (Ioi 0) x :=
    fun x _ ↦ ((((hasDerivAt_id x).const_mul c).add_const d).div_const _
      ).hasDerivWithinAt.congr_deriv (by ring)
  have hinj : InjOn φ (Ioi 0) := fun x₁ _ x₂ _ h ↦ mul_left_cancel₀ hc.ne'
    (by linarith [(div_left_inj₀ (by positivity : 2 * Real.sqrt t ≠ 0)).mp h])
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun v ↦ Real.exp (-v ^ 2))
  rw [show φ '' Ioi (0 : ℝ) = Ioi (d / (2 * Real.sqrt t)) by
      ext v; simp only [mem_image, mem_Ioi, φ]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ div_lt_div_of_pos_right (by nlinarith) (by positivity),
        fun hv ↦ ⟨(2 * Real.sqrt t * v - d) / c, div_pos (by linarith
          [(div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt t)).mp hv]) hc,
          by field_simp [hc.ne', ht_s.ne']; ring⟩⟩,
    show (fun x : ℝ ↦ |c / (2 * Real.sqrt t)| • Real.exp (-φ x ^ 2)) = fun x ↦ (c / (2 *
      Real.sqrt t)) * Real.exp (-φ x ^ 2) by ext x; simp [abs_of_pos (by positivity : 0 < c /
        (2 * Real.sqrt t))], MeasureTheory.integral_const_mul] at hjac
  rw [show (fun x : ℝ ↦ gaussAtom A c d t x) = fun x ↦ (A / Real.sqrt t) * Real.exp (-φ x ^ 2) by
    ext x; unfold gaussAtom; dsimp [φ]; rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; congr 2; ring,
    MeasureTheory.integral_const_mul, hjac]; field_simp [hc.ne', ht_s.ne']
private lemma integral_Iio_gaussAtom_neg_one {A d t : ℝ} (ht : 0 < t) :
    (∫ x in Iio (0 : ℝ), gaussAtom A (-1) d t x) =
      (2 * A) * ∫ v in Ioi (d / (2 * Real.sqrt t)), Real.exp (-v ^ 2) := by
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic,
    show (∫ x in Iic (0 : ℝ), gaussAtom A (-1) d t x) = ∫ u in Ioi (0 : ℝ), gaussAtom A 1 d t u by
      have h := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ gaussAtom A (-1) d t x)
      rw [neg_zero] at h; rw [← h]; congr 1; ext u; unfold gaussAtom; ring_nf,
    integral_Ioi_gaussAtom one_pos ht, div_one]
private lemma hasDerivAt_gaussAtom_space {A c d t x : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ gaussAtom A c d t u) (gaussAtomDx A c d t x) x := by
  unfold gaussAtom gaussAtomDx
  have h1 : HasDerivAt (fun u ↦ c * u + d) (c * 1) x := ((hasDerivAt_id x).const_mul c).add_const d
  have h2 : HasDerivAt (fun u ↦ -((c * u + d) ^ 2) / (4 * t))
      (-(2 * (c * x + d) ^ 1 * (c * 1)) / (4 * t)) x := ((h1.pow 2).neg).div_const (4 * t)
  refine ((h2.exp).const_mul (A / Real.sqrt t)).congr_deriv ?_
  field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; ring
private lemma hasDerivAt_gaussAtom_time {A c d t x : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ gaussAtom A c d s x) (gaussAtomDt A c d t x) t := by
  unfold gaussAtom gaussAtomDt
  have hpre : HasDerivAt (fun s ↦ A / Real.sqrt s) (A * (-(1 / (2 * Real.sqrt t)) /
      Real.sqrt t ^ 2)) t := ((((hasDerivAt_id t).sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
    ).const_mul A).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
  have hexp : HasDerivAt (fun s ↦ -((c * x + d) ^ 2) / (4 * s)) (-((c * x + d) ^ 2) * (-(4 * 1) /
      (4 * t) ^ 2)) t := ((((hasDerivAt_id t).const_mul 4).inv (by positivity : 4 * t ≠ 0)
    ).const_mul (-((c * x + d) ^ 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])
  refine (hpre.mul hexp.exp).congr_deriv ?_
  field_simp [ht.ne', (Real.sqrt_pos.mpr ht).ne']; rw [Real.sq_sqrt ht.le]; ring
private lemma hasDerivAt_g3 {F F' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {A₁ c₁ d₁ A₂ c₂ d₂ d₃ : ℝ}
    {f : Bool} {φ : ℝ → ℝ × ℝ} {s : ℝ}
    (hF : ∀ A c d, HasDerivAt (fun r ↦ F A c d (φ r).1 (φ r).2) (F' A c d (φ s).1 (φ s).2) s) :
    HasDerivAt (fun r ↦ g3 F A₁ c₁ d₁ A₂ c₂ d₂ d₃ f (φ r).1 (φ r).2)
      (g3 F' A₁ c₁ d₁ A₂ c₂ d₂ d₃ f (φ s).1 (φ s).2) s := by
  unfold g3; refine (hF A₁ c₁ d₁).add ?_; cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hasDerivAt_const s (0 : ℝ)
  · simp only [↓reduceIte]; exact (hF A₂ c₂ d₂).sub (hF A₂ c₂ d₃)
private lemma contOn_mul_gaussExp {f : ℝ × ℝ → ℝ} (c d : ℝ)
    (hf : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt f p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ f p * Real.exp (-((c * p.2 + d) ^ 2) / (4 * p.1)))
      (Ioi 0 ×ˢ univ) := fun p hp ↦ ((hf p (mem_Ioi.mp hp.1)).mul (Real.continuous_exp.continuousAt
    |>.comp ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ -((c * q.2 + d) ^ 2)) p).div
      (by fun_prop) (mul_pos (by norm_num) (mem_Ioi.mp hp.1)).ne'))).continuousWithinAt
private lemma continuousOn_gaussAtom (A c d : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussAtom A c d p.1 p.2) (Ioi 0 ×ˢ univ) :=
  contOn_mul_gaussExp c d fun _ ht ↦ continuousAt_const.div
    (Real.continuous_sqrt.continuousAt.comp continuousAt_fst) (Real.sqrt_pos.mpr ht).ne'
private lemma continuousOn_gaussAtomDx (A c d : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussAtomDx A c d p.1 p.2) (Ioi 0 ×ˢ univ) :=
  contOn_mul_gaussExp c d fun _ ht ↦ ContinuousAt.neg (ContinuousAt.div (by fun_prop)
    ((continuousAt_const.mul continuousAt_fst).mul (Real.continuous_sqrt.continuousAt.comp
      continuousAt_fst)) (mul_ne_zero (mul_pos (by norm_num) ht).ne' (Real.sqrt_pos.mpr ht).ne'))
private lemma continuousOn_gaussAtomDt (A c d : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussAtomDt A c d p.1 p.2) (Ioi 0 ×ˢ univ) :=
  contOn_mul_gaussExp c d fun p ht ↦ (continuousAt_const.div (Real.continuous_sqrt.continuousAt
    |>.comp continuousAt_fst) (Real.sqrt_pos.mpr ht).ne').mul ((continuousAt_const.div
      (continuousAt_const.mul continuousAt_fst) (mul_pos (by norm_num) ht).ne').add
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ ↦ (c * q.2 + d) ^ 2) p).div (by fun_prop)
        (mul_pos (by norm_num) (sq_pos_of_pos ht)).ne'))
private lemma continuousOn_g3 {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ A c d, ContinuousOn (fun p : ℝ × ℝ ↦ F A c d p.1 p.2) (Ioi 0 ×ˢ univ))
    (A₁ c₁ d₁ A₂ c₂ d₂ d₃ : ℝ) (f : Bool) :
    ContinuousOn (fun p : ℝ × ℝ ↦ g3 F A₁ c₁ d₁ A₂ c₂ d₂ d₃ f p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold g3; cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hF A₁ c₁ d₁
  · simp only [↓reduceIte]; exact (hF A₁ c₁ d₁).add ((hF A₂ c₂ d₂).sub (hF A₂ c₂ d₃))
private lemma integrable_add_bound {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Integrable f volume ∧ (∫ x, f x) ≤ a) (hg : Integrable g volume ∧ (∫ x, g x) ≤ b) :
    Integrable (fun x ↦ f x + g x) volume ∧ (∫ x, f x + g x) ≤ a + b :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1]; linarith [hf.2, hg.2]⟩
private lemma integrable_and_integral_abs_gaussAtomDx {A c d t : ℝ} (hc : c ≠ 0) (ht : 0 < t) :
    Integrable (fun x ↦ |gaussAtomDx A c d t x|) volume ∧
      (∫ x : ℝ, |gaussAtomDx A c d t x|) ≤ |A| * Real.sqrt (8 * Real.pi) / Real.sqrt t := by
  have ht_s : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  let dom : ℝ → ℝ := fun x ↦ (|A| * |c| / t) * Real.exp (-(1 / (8 * t)) * (c * x + d) ^ 2)
  have hle : ∀ x : ℝ, |gaussAtomDx A c d t x| ≤ dom x := fun x ↦ by
    set v : ℝ := (c * x + d) / (2 * Real.sqrt t)
    have hv_sq : v ^ 2 = (c * x + d) ^ 2 / (4 * t) := by
      dsimp [v]; rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring
    have hv_b : |v| * Real.exp (-v ^ 2) ≤ Real.exp (-(v ^ 2 / 2)) :=
      (mul_le_mul_of_nonneg_right ((by nlinarith [sq_nonneg (|v| - 1), sq_abs v] : |v| ≤ 1 +
        v ^ 2 / 2).trans (by linarith [Real.add_one_le_exp (v ^ 2 / 2)] : 1 + v ^ 2 / 2 ≤
        Real.exp (v ^ 2 / 2))) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)
    dsimp [dom]; rw [show |gaussAtomDx A c d t x| = (|A| * |c| / t) * (|v| * Real.exp (-v ^ 2)) by
      unfold gaussAtomDx; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_div, abs_mul,
        abs_mul, abs_of_pos (by positivity : 0 < 2 * t * Real.sqrt t), hv_sq]
      dsimp [v]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt t)]
      field_simp [ht.ne', ht_s.ne'], show -(1 / (8 * t)) * (c * x + d) ^ 2 = -(v ^ 2 / 2) by
        rw [hv_sq]; ring]; exact mul_le_mul_of_nonneg_left hv_b (by positivity)
  have hdom : Integrable dom volume := (((integrable_exp_neg_mul_sq (by positivity : 0 < 1 /
    (8 * t))).comp_mul_left' hc).comp_add_right (d / c) |>.const_mul (|A| * |c| / t)).congr
      (Eventually.of_forall fun x ↦ by dsimp [dom]; congr 2; field_simp [hc])
  have hint : Integrable (fun x ↦ |gaussAtomDx A c d t x|) volume := hdom.mono'
    (((continuousOn_gaussAtomDx A c d).comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨mem_Ioi.mpr ht, mem_univ x⟩).abs).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hle x)
  refine ⟨hint, (integral_mono hint hdom hle).trans_eq ?_⟩
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ Real.exp (-(1 / (8 * t)) * y ^ 2)) c
  rw [smul_eq_mul, abs_inv] at hcomp; dsimp [dom]
  rw [MeasureTheory.integral_const_mul, show (fun x : ℝ ↦ Real.exp (-(1 / (8 * t)) *
      (c * x + d) ^ 2)) = fun x ↦ Real.exp (-(1 / (8 * t)) * (c * (x + d / c)) ^ 2) by
      ext x; congr 2; field_simp [hc], MeasureTheory.integral_add_right_eq_self
      (fun x ↦ Real.exp (-(1 / (8 * t)) * (c * x) ^ 2)), hcomp, integral_gaussian (1 / (8 * t)),
    show Real.sqrt (Real.pi / (1 / (8 * t))) = Real.sqrt (8 * Real.pi) * Real.sqrt t by
      rw [div_div_eq_mul_div, div_one, show Real.pi * (8 * t) = (8 * Real.pi) * t by ring,
        Real.sqrt_mul (by positivity)]]
  field_simp [ht.ne', ht_s.ne', abs_ne_zero.mpr hc]; rw [Real.sq_sqrt ht.le]
private lemma integrable_and_integral_abs_g3Dx {A₁ c₁ d₁ A₂ c₂ d₂ d₃ t : ℝ} {f : Bool}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : 0 < t) :
    Integrable (fun x ↦ |g3 gaussAtomDx A₁ c₁ d₁ A₂ c₂ d₂ d₃ f t x|) volume ∧
      (∫ x : ℝ, |g3 gaussAtomDx A₁ c₁ d₁ A₂ c₂ d₂ d₃ f t x|) ≤
        (|A₁| + 2 * |A₂|) * Real.sqrt (8 * Real.pi) / Real.sqrt t := by
  obtain ⟨hdom, hbd⟩ := integrable_add_bound
    (integrable_and_integral_abs_gaussAtomDx (A := A₁) (c := c₁) (d := d₁) hc₁ ht)
    (integrable_add_bound (integrable_and_integral_abs_gaussAtomDx (A := A₂) (c := c₂) (d := d₂)
      hc₂ ht) (integrable_and_integral_abs_gaussAtomDx (A := A₂) (c := c₂) (d := d₃) hc₂ ht))
  have hle : ∀ x, |g3 gaussAtomDx A₁ c₁ d₁ A₂ c₂ d₂ d₃ f t x| ≤
      |gaussAtomDx A₁ c₁ d₁ t x| + (|gaussAtomDx A₂ c₂ d₂ t x| + |gaussAtomDx A₂ c₂ d₃ t x|) := by
    intro x; unfold g3; cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      linarith [abs_nonneg (gaussAtomDx A₂ c₂ d₂ t x), abs_nonneg (gaussAtomDx A₂ c₂ d₃ t x)]
    · simp only [↓reduceIte]; linarith [abs_add_le (gaussAtomDx A₁ c₁ d₁ t x)
        (gaussAtomDx A₂ c₂ d₂ t x - gaussAtomDx A₂ c₂ d₃ t x),
        abs_sub (gaussAtomDx A₂ c₂ d₂ t x) (gaussAtomDx A₂ c₂ d₃ t x)]
  have hint : Integrable (fun x ↦ |g3 gaussAtomDx A₁ c₁ d₁ A₂ c₂ d₂ d₃ f t x|) volume :=
    hdom.mono' (((continuousOn_g3 continuousOn_gaussAtomDx _ _ _ _ _ _ _ _).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨mem_Ioi.mpr ht, mem_univ x⟩).abs
        ).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hle x)
  exact ⟨hint, ((integral_mono hint hdom hle).trans hbd).trans_eq (by ring)⟩
private lemma greensW_eq_gWP {a t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    greensW t x a = gWP gaussAtom a t x := by
  rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne', greensBoundaryTerm_eq_gaussian ht,
    greensReflectedTerm_def]; unfold gWP cA₀ cA₁ cDa g3 gaussAtom; congr 1
  · rw [gammaDiff_of_pos hx, abs_of_pos hx, Real.sqrt_inv, div_inv_eq_mul,
      Real.sqrt_mul Real.pi_pos.le t, show (Real.sqrt 2 - 1) / (Real.sqrt Real.pi * Real.sqrt t) =
        (Real.sqrt 2 - 1) / Real.sqrt Real.pi / Real.sqrt t by ring]; congr 2; ring
  · by_cases ha : 0 < a
    · simp only [ha, hx, and_self, true_or, ↓reduceIte, decide_true, gammaDiff_of_pos hx]
      rw [show 4 * Real.pi * (2⁻¹ : ℝ) * t = 2 * Real.pi * t by ring, show 4 * (2⁻¹ : ℝ) * t =
        2 * t by ring, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t, mul_sub,
        show (2⁻¹ : ℝ) / (Real.sqrt (2 * Real.pi) * Real.sqrt t) =
          1 / (2 * Real.sqrt (2 * Real.pi)) / Real.sqrt t by ring]
      congr 1 <;> congr 1 <;> congr 1
      · rw [show (Real.sqrt 2 * x + -a * Real.sqrt 2) ^ 2 = Real.sqrt 2 ^ 2 * (x - a) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]; ring
      · rw [show (Real.sqrt 2 * x + a * Real.sqrt 2) ^ 2 = Real.sqrt 2 ^ 2 * (x + a) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]; ring
    · simp only [decide_eq_true_eq, ha, ite_false, false_and, false_or]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h.2.le)
private lemma greensW_eq_gWN {a t x : ℝ} (ht : 0 < t) (hx : x < 0) :
    greensW t x a = gWN gaussAtom a t x := by
  rw [greensW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne, greensBoundaryTerm_eq_gaussian ht,
    greensReflectedTerm_def]; unfold gWN cA₀ cA₂ cDa g3 gaussAtom; congr 1
  · rw [gammaDiff_of_neg hx, abs_of_neg hx, Real.sqrt_one, div_one, Real.sqrt_mul Real.pi_pos.le t,
      show (Real.sqrt 2 - 1) / (Real.sqrt Real.pi * Real.sqrt t) =
        (Real.sqrt 2 - 1) / Real.sqrt Real.pi / Real.sqrt t by ring]; congr 2; ring
  · by_cases ha : a < 0
    · simp only [ha, hx, and_self, or_true, ↓reduceIte, decide_true, gammaDiff_of_neg hx]
      rw [show 4 * Real.pi * 1 * t = 4 * (Real.pi * t) by ring, show 4 * 1 * t = 4 * t by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul Real.pi_pos.le t, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], mul_sub,
        show (1 : ℝ) / (2 * (Real.sqrt Real.pi * Real.sqrt t)) =
          1 / (2 * Real.sqrt Real.pi) / Real.sqrt t by ring]
      congr 1 <;> congr 1 <;> congr 1 <;> ring
    · simp only [decide_eq_true_eq, ha, ite_false, false_and, or_false]
      exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h.2.le)
private lemma deriv_greensW_eq_posDx {a t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    deriv (fun u ↦ greensW t u a) x = gWP gaussAtomDx a t x :=
  ((hasDerivAt_g3 (φ := fun u ↦ (t, u)) fun _ _ _ ↦ hasDerivAt_gaussAtom_space ht
    ).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun _ hu ↦ greensW_eq_gWP ht hu)
    ).deriv
private lemma deriv_greensW_eq_negDx {a t x : ℝ} (ht : 0 < t) (hx : x < 0) :
    deriv (fun u ↦ greensW t u a) x = gWN gaussAtomDx a t x :=
  ((hasDerivAt_g3 (φ := fun u ↦ (t, u)) fun _ _ _ ↦ hasDerivAt_gaussAtom_space ht
    ).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hx) fun _ hu ↦ greensW_eq_gWN ht hu)
    ).deriv
private lemma deriv_time_greensG_eq_posDt {a t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    deriv (fun s ↦ greensG s x a) t = 2 * gWP gaussAtomDt a t x :=
  (((hasDerivAt_g3 (φ := fun s ↦ (s, x)) fun _ _ _ ↦ hasDerivAt_gaussAtom_time ht).const_mul 2
    ).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun _ hs ↦ by
      rw [greensG_def, tauSojourn_of_pos hx, greensW_eq_gWP hs hx])).deriv
private lemma deriv_time_greensG_eq_negDt {a t x : ℝ} (ht : 0 < t) (hx : x < 0) :
    deriv (fun s ↦ greensG s x a) t = gWN gaussAtomDt a t x :=
  ((hasDerivAt_g3 (φ := fun s ↦ (s, x)) fun _ _ _ ↦ hasDerivAt_gaussAtom_time ht
    ).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht) fun _ hs ↦ by
      rw [greensG_def, tauSojourn_of_neg hx, one_mul, greensW_eq_gWN hs hx])).deriv

/-! ### Section 1: Unit Total Probability Mass for Arbitrary Source `a : ℝ` -/

private lemma integral_Ioi_gaussAtom_sub {A c d t : ℝ} (hc : 0 < c) (hd : 0 < d) (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), (gaussAtom A c (-d) t x - gaussAtom A c d t x)) =
      (4 * A / c) * ∫ v in Ioc 0 (d / (2 * Real.sqrt t)), Real.exp (-v ^ 2) := by
  let B : ℝ := d / (2 * Real.sqrt t); have hB : 0 < B := div_pos hd (by positivity)
  rw [integral_sub (integrable_gaussAtom hc.ne' ht).integrableOn (integrable_gaussAtom hc.ne' ht
    ).integrableOn, integral_Ioi_gaussAtom hc ht, integral_Ioi_gaussAtom hc ht, neg_div, ← mul_sub,
    show (∫ v in Ioi (-B), Real.exp (-v ^ 2)) = (∫ v in Ioc (-B) B, Real.exp (-v ^ 2)) +
        (∫ v in Ioi B, Real.exp (-v ^ 2)) by rw [← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn,
      Ioc_union_Ioi_eq_Ioi (by linarith)],
    show (∫ v in Ioc (-B) B, Real.exp (-v ^ 2)) = (∫ v in Ioc (-B) 0, Real.exp (-v ^ 2)) +
        (∫ v in Ioc 0 B, Real.exp (-v ^ 2)) by rw [← setIntegral_union (Set.disjoint_left.mpr
      fun _ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioc integrable_exp_neg_sq.integrableOn
      integrable_exp_neg_sq.integrableOn, Ioc_union_Ioc_eq_Ioc (by linarith) hB.le],
    show (∫ v in Ioc (-B) 0, Real.exp (-v ^ 2)) = ∫ v in Ioc 0 B, Real.exp (-v ^ 2) by
      rw [← intervalIntegral.integral_of_le (by linarith : -B ≤ 0),
        ← intervalIntegral.integral_of_le hB.le, show (∫ v in (-B)..0, Real.exp (-v ^ 2)) =
          ∫ v in (-B)..0, Real.exp (-(-v) ^ 2) by simp,
        intervalIntegral.integral_comp_neg (f := fun v ↦ Real.exp (-v ^ 2))]; simp]; ring
private lemma mass_combine {B : ℝ} (hB : 0 < B) :
    2 * cA₀ * (∫ v in Ioi B, Real.exp (-v ^ 2)) +
      2 * (2 * cA₀ / Real.sqrt 2 * ∫ v in Ioi B, Real.exp (-v ^ 2)) +
      2 / Real.sqrt Real.pi * (∫ v in Ioc 0 B, Real.exp (-v ^ 2)) = 1 := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum : (∫ v in Ioc 0 B, Real.exp (-v ^ 2)) + (∫ v in Ioi B, Real.exp (-v ^ 2)) =
      Real.sqrt Real.pi / 2 := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      integrable_exp_neg_sq.integrableOn integrable_exp_neg_sq.integrableOn,
      Ioc_union_Ioi_eq_Ioi hB.le]; simpa using integral_gaussian_Ioi (1 : ℝ)
  have hc : 2 * cA₀ + 2 * (2 * cA₀ / Real.sqrt 2) = 2 / Real.sqrt Real.pi := by
    unfold cA₀; field_simp [hπ.ne', h2.ne']
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 2 * cA₀ * (∫ v in Ioi B, Real.exp (-v ^ 2)) + 2 * (2 * cA₀ / Real.sqrt 2 *
        ∫ v in Ioi B, Real.exp (-v ^ 2)) + 2 / Real.sqrt Real.pi * (∫ v in Ioc 0 B,
        Real.exp (-v ^ 2)) = (2 * cA₀ + 2 * (2 * cA₀ / Real.sqrt 2)) * (∫ v in Ioi B,
        Real.exp (-v ^ 2)) + 2 / Real.sqrt Real.pi * (∫ v in Ioc 0 B, Real.exp (-v ^ 2)) by ring,
    hc, ← mul_add, add_comm, hsum]; field_simp [hπ.ne']

/-- Unit total probability mass `∫ x, G(t, x; a) dx = 1` for arbitrary source `a : ℝ`
and `t > 0` (`\eqref{GV}`). -/
theorem integral_greensG_eq_one {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ x : ℝ, greensG t x a) = 1 := by
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsplit : (∫ x : ℝ, greensG t x a) =
      (∫ x in Iio (0 : ℝ), gWN gaussAtom a t x) + 2 * ∫ x in Ioi (0 : ℝ), gWP gaussAtom a t x := by
    have hintG := integrable_greensG (a := a) ht
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
    rw [show (∫ x : ℝ, greensG t x a) = (∫ x in Iio (0 : ℝ), greensG t x a) +
        (∫ x in Ioi (0 : ℝ), greensG t x a) by rw [← setIntegral_union hdisj measurableSet_Ioi
          hintG.integrableOn hintG.integrableOn, Iio_union_Ioi,
          MeasureTheory.restrict_compl_singleton (0 : ℝ)],
      setIntegral_congr_fun measurableSet_Iio fun x hx ↦ by
        rw [greensG_def, tauSojourn_of_neg hx, one_mul, greensW_eq_gWN ht hx],
      ← MeasureTheory.integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [greensG_def, tauSojourn_of_pos hx, greensW_eq_gWP ht hx]]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [hsplit]; let B : ℝ := (-a) / (2 * Real.sqrt t)
    have hda : cDa a = -a := by
      unfold cDa; rw [abs_of_neg ha, gammaDiff_of_neg ha, Real.sqrt_one, div_one]
    have hneg : (∫ x in Iio (0 : ℝ), gWN gaussAtom a t x) = 2 * cA₀ * (∫ v in Ioi B,
        Real.exp (-v ^ 2)) + 2 / Real.sqrt Real.pi * (∫ v in Ioc 0 B, Real.exp (-v ^ 2)) := by
      unfold gWN g3; simp only [ha, decide_true, ↓reduceIte, hda]
      have h23 : IntegrableOn (fun x ↦ gaussAtom cA₂ 1 (-a) t x - gaussAtom cA₂ 1 a t x) (Iio 0) :=
        ((integrable_gaussAtom one_ne_zero ht).sub (integrable_gaussAtom one_ne_zero ht)
          ).integrableOn
      rw [integral_add (integrable_gaussAtom (by norm_num) ht).integrableOn h23,
        integral_Iio_gaussAtom_neg_one ht, Measure.restrict_congr_set Iio_ae_eq_Iic,
        show (∫ x in Iic (0 : ℝ), (gaussAtom cA₂ 1 (-a) t x - gaussAtom cA₂ 1 a t x)) =
          ∫ u in Ioi (0 : ℝ), (gaussAtom cA₂ 1 (-(-a)) t u - gaussAtom cA₂ 1 (-a) t u) by
          have h := integral_comp_neg_Ioi (0 : ℝ) (fun x ↦ gaussAtom cA₂ 1 (-a) t x -
            gaussAtom cA₂ 1 a t x); rw [neg_zero] at h; rw [← h]; congr 1; ext u; unfold gaussAtom
          ring_nf, integral_Ioi_gaussAtom_sub one_pos (neg_pos.mpr ha) ht]
      unfold cA₂; dsimp [B]; field_simp [hπ.ne']; ring
    have hpos : (∫ x in Ioi (0 : ℝ), gWP gaussAtom a t x) = (2 * cA₀ / Real.sqrt 2) *
        ∫ v in Ioi B, Real.exp (-v ^ 2) := by
      unfold gWP g3; simp only [not_lt.mpr ha.le, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero, hda]; exact integral_Ioi_gaussAtom h2 ht
    rw [hneg, hpos]; linarith [mass_combine (div_pos (neg_pos.mpr ha) (by positivity) : 0 < B)]
  · exact integral_greensG_zero_eq_one ht
  · rw [hsplit]; let B : ℝ := a * Real.sqrt 2 / (2 * Real.sqrt t)
    have hda : cDa a = a * Real.sqrt 2 := by
      unfold cDa; rw [abs_of_pos ha, gammaDiff_of_pos ha, Real.sqrt_inv, div_inv_eq_mul]
    have hneg : (∫ x in Iio (0 : ℝ), gWN gaussAtom a t x) = 2 * cA₀ * ∫ v in Ioi B,
        Real.exp (-v ^ 2) := by
      unfold gWN g3; simp only [not_lt.mpr ha.le, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero, hda]; exact integral_Iio_gaussAtom_neg_one ht
    have hpos : (∫ x in Ioi (0 : ℝ), gWP gaussAtom a t x) = (2 * cA₀ / Real.sqrt 2) *
        (∫ v in Ioi B, Real.exp (-v ^ 2)) + 1 / Real.sqrt Real.pi * (∫ v in Ioc 0 B,
        Real.exp (-v ^ 2)) := by
      unfold gWP g3; simp only [ha, decide_true, ↓reduceIte, hda]
      have h23 : IntegrableOn (fun x ↦ gaussAtom cA₁ (Real.sqrt 2) (-a * Real.sqrt 2) t x -
          gaussAtom cA₁ (Real.sqrt 2) (a * Real.sqrt 2) t x) (Ioi 0) volume :=
        ((integrable_gaussAtom h2.ne' ht).sub (integrable_gaussAtom h2.ne' ht)).integrableOn
      rw [integral_add (integrable_gaussAtom h2.ne' ht).integrableOn h23,
        integral_Ioi_gaussAtom h2 ht, show (fun x ↦ gaussAtom cA₁ (Real.sqrt 2) (-a * Real.sqrt 2)
          t x - gaussAtom cA₁ (Real.sqrt 2) (a * Real.sqrt 2) t x) = fun x ↦ gaussAtom cA₁
          (Real.sqrt 2) (-(a * Real.sqrt 2)) t x - gaussAtom cA₁ (Real.sqrt 2) (a * Real.sqrt 2)
          t x by ext x; ring_nf, integral_Ioi_gaussAtom_sub h2 (mul_pos ha h2) ht]
      congr 1; unfold cA₁; rw [Real.sqrt_mul (by norm_num) Real.pi]; dsimp [B]
      field_simp [hπ.ne', h2.ne']; rw [Real.sq_sqrt (by norm_num)]; ring
    rw [hneg, hpos]
    convert mass_combine (div_pos (mul_pos ha h2) (by positivity) : 0 < B) using 1; ring
/-- Unit total probability mass `∫ x, G_D(t, x; a) dx = 1` for the rescaled Green's function
with diffusion coefficient `D > 0` (`\eqref{GVD}`). -/
theorem integral_greensGRescaled_eq_one {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (a : ℝ) :
    (∫ x : ℝ, greensGRescaled D t x a) = 1 := by
  simp_rw [greensGRescaled_def]; exact integral_greensG_eq_one (mul_pos hD ht) a

/-! ### Section 2: Full Space-Time Distributional Weak Solution of `\eqref{GV}` and `\eqref{GVD}` -/

private lemma exists_L1_bound_deriv_greensW (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t →
      Integrable (fun x ↦ deriv (fun u ↦ greensW t u a) x) volume ∧
        (∫ x : ℝ, |deriv (fun u ↦ greensW t u a) x|) ≤ C / Real.sqrt t := by
  refine ⟨((|cA₀| + 2 * |cA₁|) + (|cA₀| + 2 * |cA₂|)) * Real.sqrt (8 * Real.pi),
    by positivity, fun {t} ht ↦ ?_⟩
  have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  obtain ⟨hdom, hbd⟩ := integrable_add_bound (integrable_and_integral_abs_g3Dx (A₁ := cA₀)
    (c₁ := Real.sqrt 2) (d₁ := cDa a) (A₂ := cA₁) (c₂ := Real.sqrt 2) (d₂ := -a * Real.sqrt 2)
    (d₃ := a * Real.sqrt 2) (f := decide (0 < a)) h2_ne h2_ne ht) (integrable_and_integral_abs_g3Dx
    (A₁ := cA₀) (c₁ := -1) (d₁ := cDa a) (A₂ := cA₂) (c₂ := 1) (d₂ := -a) (d₃ := a)
    (f := decide (a < 0)) (by norm_num) one_ne_zero ht)
  have hbdd : ∀ᵐ x : ℝ ∂volume,
      |deriv (fun u ↦ greensW t u a) x| ≤ |gWP gaussAtomDx a t x| + |gWN gaussAtomDx a t x| := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [deriv_greensW_eq_negDx ht hlt]; linarith [abs_nonneg (gWP gaussAtomDx a t x)]
    · rw [deriv_greensW_eq_posDx ht hgt]; linarith [abs_nonneg (gWN gaussAtomDx a t x)]
  have hint : Integrable (fun x ↦ deriv (fun u ↦ greensW t u a) x) volume :=
    hdom.mono' (continuous_deriv_greensW ht).aestronglyMeasurable
      (hbdd.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hx)
  exact ⟨hint, ((integral_mono_ae hint.abs hdom hbdd).trans hbd).trans_eq (by ring)⟩

private lemma exists_support_radius_prod {ϕ : ℝ → ℝ → ℝ}
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    ∃ R : ℝ, 0 < R ∧ (∀ t x, R ≤ |t| ∨ R ≤ |x| → ϕ t x = 0) ∧
      (∀ t x, R ≤ |t| ∨ R ≤ |x| → deriv (fun s ↦ ϕ s x) t = 0) ∧
      (∀ t x, R ≤ |t| ∨ R ≤ |x| → deriv (ϕ t) x = 0) := by
  obtain ⟨M, hM⟩ := hϕ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hvan : ∀ t x, max M 0 < |t| ∨ max M 0 < |x| → ϕ t x = 0 := fun t x h ↦
    show Function.uncurry ϕ (t, x) = 0 from image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hd := Metric.mem_closedBall.mp (hM hmem)
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hd
      rcases h with ht | hx
      · linarith [le_max_left |t| |x|, le_max_left M 0]
      · linarith [le_max_right |t| |x|, le_max_left M 0]
  refine ⟨max M 0 + 1, by positivity,
    fun t x h ↦ hvan t x (h.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)), fun t x h ↦ ?_,
    fun t x h ↦ ?_⟩
  · have hev : (fun s ↦ ϕ s x) =ᶠ[𝓝 t] 0 := h.elim (fun ht ↦ Eventually.mono
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (show max M 0 < |t| by linarith))
      fun s hs ↦ hvan s x (Or.inl hs))
      (fun hx ↦ Eventually.of_forall fun s ↦ hvan s x (Or.inr (by linarith)))
    simp [hev.deriv_eq]
  · have hev : ϕ t =ᶠ[𝓝 x] 0 := h.elim (fun ht ↦ Eventually.of_forall fun u ↦ hvan t u
      (Or.inl (by linarith))) (fun hx ↦ Eventually.mono
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (show max M 0 < |x| by linarith))
      fun u hu ↦ hvan t u (Or.inr hu))
    simp [hev.deriv_eq]

private lemma hasCompactSupport_slice {ϕ : ℝ → ℝ → ℝ} {R : ℝ}
    (hϕ_zero : ∀ t x, R ≤ |t| ∨ R ≤ |x| → ϕ t x = 0) (t : ℝ) : HasCompactSupport (ϕ t) :=
  HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ hϕ_zero t x (Or.inr (by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h1 | h2 <;> linarith [neg_le_abs x, le_abs_self x]))
private lemma deriv_time_eq_fderiv {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) (t x : ℝ) :
    HasDerivAt (fun s ↦ ϕ s x) (fderiv ℝ (Function.uncurry ϕ) (t, x) (1, 0)) t := by
  simpa [Function.comp_def] using (hϕ_diff.differentiable one_ne_zero (t, x)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
private lemma continuous_deriv_time_prod {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) = fun p : ℝ × ℝ ↦
    fderiv ℝ (Function.uncurry ϕ) p (1, 0) from funext fun p ↦ (deriv_time_eq_fderiv hϕ_diff p.1
      p.2).deriv]
  exact (hϕ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma continuous_deriv_space_prod {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) = fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry ϕ) p (0, 1) from funext fun p ↦
    (show HasDerivAt (ϕ p.1) (fderiv ℝ (Function.uncurry ϕ) p (0, 1)) p.2 by
      simpa [Function.comp_def] using (hϕ_diff.differentiable one_ne_zero p).hasFDerivAt
        |>.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv]
  exact (hϕ_diff.continuous_fderiv one_ne_zero).clm_apply continuous_const
private lemma exists_bound_of_vanish_outside_box {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {R : ℝ} (hzero : ∀ t x, R ≤ |t| ∨ R ≤ |x| → f (t, x) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t x, |f (t, x)| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-R) R ×ˢ Icc (-R) R) hf.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun t x ↦ ?_⟩
  by_cases h : R ≤ |t| ∨ R ≤ |x|
  · rw [hzero t x h, abs_zero]; exact le_max_right _ _
  · push Not at h
    exact (by simpa [Real.norm_eq_abs] using hM₀ (t, x) ⟨abs_le.mp h.1.le, abs_le.mp h.2.le⟩ :
      |f (t, x)| ≤ M₀).trans (le_max_left _ _)
private lemma integrable_mul_of_bdd {f g : ℝ → ℝ} {M : ℝ} (hf : Integrable f volume)
    (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) : Integrable (fun x ↦ f x * g x) volume :=
  (hf.abs.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))
private lemma ae_prod_restrict_ne_zero {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict s).prod volume), p.1 ∈ s ∧ p.2 ≠ 0 := by
  rw [Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [ae_restrict_mem hs] with t ht
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx; exact ⟨ht, hx⟩
private lemma aestronglyMeasurable_of_split_zero {f fpos fneg : ℝ × ℝ → ℝ}
    (hpos : ContinuousOn fpos (Ioi (0 : ℝ) ×ˢ univ))
    (hneg : ContinuousOn fneg (Ioi (0 : ℝ) ×ˢ univ))
    (heq_pos : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → f p = fpos p)
    (heq_neg : ∀ p : ℝ × ℝ, 0 < p.1 → p.2 < 0 → f p = fneg p) :
    AEStronglyMeasurable f ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have h1 : AEStronglyMeasurable fpos ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hpos.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have h2 : AEStronglyMeasurable fneg ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hneg.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hpw : AEStronglyMeasurable (Set.piecewise ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) fpos fneg)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    h1.restrict.piecewise (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet h2.restrict
  refine hpw.congr (Eventually.mono (ae_prod_restrict_ne_zero measurableSet_Ioi)
    fun p ⟨h1, h2⟩ ↦ ?_)
  rcases lt_or_gt_of_ne h2 with hlt | hgt
  · simp [Set.piecewise, not_lt.mpr hlt.le, heq_neg p h1 hlt]
  · simp [Set.piecewise, hgt, heq_pos p h1 hgt]
private lemma integrableOn_Ioi_prod_of_slice_bound {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {R : ℝ}
    (hmeas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod volume))
    (hslice : ∀ t, 0 < t → Integrable (fun x ↦ F (t, x)) volume) (hg : IntegrableOn g (Ioc 0 R))
    (hbdd : ∀ t, 0 < t → t ≤ R → (∫ x : ℝ, ‖F (t, x)‖) ≤ g t)
    (hzero : ∀ t x, R < t → F (t, x) = 0) :
    IntegrableOn F (Ioi (0 : ℝ) ×ˢ univ) (volume.prod volume) := by
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ, integrable_prod_iff hmeas]
  refine ⟨Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun _ ht ↦ hslice _ ht, ?_⟩
  have hdom : Integrable ((Ioc 0 R).indicator g) (volume.restrict (Ioi 0)) := by
    rw [← IntegrableOn, integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    exact hg.mono_set inter_subset_left
  refine hdom.mono' hmeas.norm.integral_prod_right'
    (Eventually.mono (ae_restrict_mem measurableSet_Ioi) fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  by_cases hR : t ≤ R
  · rw [indicator_of_mem (mem_Ioc.mpr ⟨ht, hR⟩)]; exact hbdd t ht hR
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 R ↦ hR h.2), show (fun x : ℝ ↦ ‖F (t, x)‖) =
      fun _ ↦ 0 by ext x; rw [hzero t x (not_le.mp hR), norm_zero], integral_zero]
private lemma integrableOn_greensG_mul_deriv_time (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ greensG p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1)
      (Ioi (0 : ℝ) ×ˢ univ) (volume.prod volume) := by
  obtain ⟨R, _, _, hdt_zero, _⟩ := exists_support_radius_prod hϕ_supp
  obtain ⟨M, _, hM_bdd⟩ := exists_bound_of_vanish_outside_box (continuous_deriv_time_prod hϕ_diff)
    hdt_zero
  have hint_x : ∀ t, 0 < t → Integrable (fun x ↦ greensG t x a * deriv (fun s ↦ ϕ s x) t) volume :=
    fun t ht ↦ integrable_mul_of_bdd (integrable_greensG ht)
      ((continuous_deriv_time_prod hϕ_diff).comp (continuous_const.prodMk continuous_id)) (hM_bdd t)
  refine integrableOn_Ioi_prod_of_slice_bound (g := fun _ ↦ M) (R := R)
    (aestronglyMeasurable_of_split_zero (fpos := fun p ↦ 2 * gWP gaussAtom a p.1 p.2 *
        deriv (fun s ↦ ϕ s p.2) p.1) (fneg := fun p ↦ gWN gaussAtom a p.1 p.2 *
        deriv (fun s ↦ ϕ s p.2) p.1) ((continuousOn_const.mul (continuousOn_g3
        continuousOn_gaussAtom _ _ _ _ _ _ _ _)).mul (continuous_deriv_time_prod hϕ_diff
        ).continuousOn) ((continuousOn_g3 continuousOn_gaussAtom _ _ _ _ _ _ _ _).mul
        (continuous_deriv_time_prod hϕ_diff).continuousOn)
      (fun _ h1 h2 ↦ by rw [greensG_def, tauSojourn_of_pos h2, greensW_eq_gWP h1 h2])
      (fun _ h1 h2 ↦ by rw [greensG_def, tauSojourn_of_neg h2, one_mul, greensW_eq_gWN h1 h2]))
    hint_x (integrableOn_const (by simp [Real.volume_Ioc])) (fun t ht _ ↦ (integral_mono
      (hint_x t ht).norm ((integrable_greensG ht).const_mul M) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (greensG_pos ht), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bdd t x) (greensG_pos ht).le).trans_eq
      (by rw [MeasureTheory.integral_const_mul, integral_greensG_eq_one ht a, mul_one]))
    (fun t x hR ↦ by rw [hdt_zero t x (Or.inl (by linarith [le_abs_self t])), mul_zero])
private lemma integrableOn_flux_mul_deriv_space (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun u ↦ gammaDiff u * greensG p.1 u a) p.2 *
      deriv (ϕ p.1) p.2) (Ioi (0 : ℝ) ×ˢ univ) (volume.prod volume) := by
  simp_rw [show ∀ t, (fun u ↦ gammaDiff u * greensG t u a) = fun u ↦ greensW t u a from
    fun t ↦ funext fun u ↦ by rw [greensG_def, ← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]]
  obtain ⟨R, _, _, _, hdx_zero⟩ := exists_support_radius_prod hϕ_supp
  obtain ⟨M, hM_nn, hM_bdd⟩ := exists_bound_of_vanish_outside_box
    (continuous_deriv_space_prod hϕ_diff) hdx_zero
  obtain ⟨C, _, hC_bdd⟩ := exists_L1_bound_deriv_greensW a
  have hint_x : ∀ t, 0 < t → Integrable (fun x ↦ deriv (fun u ↦ greensW t u a) x * deriv (ϕ t) x)
      volume := fun t ht ↦ integrable_mul_of_bdd (hC_bdd ht).1 ((continuous_deriv_space_prod
    hϕ_diff).comp (continuous_const.prodMk continuous_id)) (hM_bdd t)
  have hg : IntegrableOn (fun t : ℝ ↦ M * C / Real.sqrt t) (Ioc 0 R) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 R) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (by norm_num)).1
    exact (h1.const_mul (M * C)).congr (Eventually.mono (ae_restrict_mem measurableSet_Ioc)
      fun t ht ↦ by dsimp only; rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le, ← div_eq_mul_inv])
  refine integrableOn_Ioi_prod_of_slice_bound (g := fun t ↦ M * C / Real.sqrt t) (R := R)
    (aestronglyMeasurable_of_split_zero (fpos := fun p ↦ gWP gaussAtomDx a p.1 p.2 * deriv (ϕ p.1)
        p.2) (fneg := fun p ↦ gWN gaussAtomDx a p.1 p.2 * deriv (ϕ p.1) p.2)
      ((continuousOn_g3 continuousOn_gaussAtomDx _ _ _ _ _ _ _ _).mul
        (continuous_deriv_space_prod hϕ_diff).continuousOn)
      ((continuousOn_g3 continuousOn_gaussAtomDx _ _ _ _ _ _ _ _).mul
        (continuous_deriv_space_prod hϕ_diff).continuousOn)
      (fun _ h1 h2 ↦ by rw [deriv_greensW_eq_posDx h1 h2])
      (fun _ h1 h2 ↦ by rw [deriv_greensW_eq_negDx h1 h2])) hint_x hg (fun t ht _ ↦
      ((integral_mono (hint_x t ht).norm ((hC_bdd ht).1.abs.const_mul M) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM_bdd t x) (abs_nonneg _)).trans_eq
      (MeasureTheory.integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left (hC_bdd ht).2
        hM_nn).trans_eq (by ring)))
    (fun t x hR ↦ by rw [hdx_zero t x (Or.inl (by linarith [le_abs_self t])), mul_zero])
private lemma integrableOn_deriv_time_greensG_mul_phi {a δ R : ℝ} (hδ : 0 < δ)
    {ϕ : ℝ → ℝ → ℝ} (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_zero : ∀ t x, R ≤ |t| ∨ R ≤ |x| → ϕ t x = 0) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ greensG s p.2 a) p.1 * ϕ p.1 p.2)
      (Ioc δ R ×ˢ univ) (volume.prod volume) := by
  have hsub : Icc δ R ×ˢ Icc (-R) R ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    prod_mono (fun _ ht ↦ hδ.trans_le ht.1) (subset_univ _)
  have hcp : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * gWP gaussAtomDt a p.1 p.2 * ϕ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := (continuousOn_const.mul (continuousOn_g3 continuousOn_gaussAtomDt _ _
      _ _ _ _ _ _)).mul hϕ_diff.continuous.continuousOn
  have hcn : ContinuousOn (fun p : ℝ × ℝ ↦ gWN gaussAtomDt a p.1 p.2 * ϕ p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := (continuousOn_g3 continuousOn_gaussAtomDt _ _ _ _ _ _ _ _).mul
    hϕ_diff.continuous.continuousOn
  have hcomp : IsCompact (Icc δ R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Kp, hKp⟩ := hcomp.exists_bound_of_continuousOn (hcp.mono hsub)
  obtain ⟨Kn, hKn⟩ := hcomp.exists_bound_of_continuousOn (hcn.mono hsub)
  have hmeas_Ioc : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun s ↦ greensG s p.2 a) p.1 *
      ϕ p.1 p.2) ((volume.prod volume).restrict (Ioc δ R ×ˢ univ)) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    exact (aestronglyMeasurable_of_split_zero hcp hcn (fun _ h1 h2 ↦ by
      rw [deriv_time_greensG_eq_posDt h1 h2]) (fun _ h1 h2 ↦ by
      rw [deriv_time_greensG_eq_negDt h1 h2])).mono_measure (Measure.prod_mono
        (Measure.restrict_mono (fun _ (ht : _ ∈ Ioc δ R) ↦ hδ.trans ht.1) le_rfl) le_rfl)
  have hdom : IntegrableOn ((Ioc δ R ×ˢ Icc (-R) R).indicator (fun _ : ℝ × ℝ ↦ max (max Kp Kn) 0))
      (Ioc δ R ×ˢ univ) (volume.prod volume) := by
    rw [integrableOn_indicator_iff (measurableSet_Ioc.prod measurableSet_Icc).nullMeasurableSet]
    exact (integrableOn_const (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (by
      simp [Real.volume_Ioc]) (by simp [Real.volume_Icc])).ne)).mono_set inter_subset_left
  refine hdom.mono' hmeas_Ioc ?_; rw [← Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_prod_restrict_ne_zero measurableSet_Ioc] with p ⟨hp1, hp2⟩
  by_cases hxR : |p.2| ≤ R
  · rw [indicator_of_mem (show p ∈ Ioc δ R ×ˢ Icc (-R) R from ⟨hp1, abs_le.mp hxR⟩)]
    have hmc : p ∈ Icc δ R ×ˢ Icc (-R) R := ⟨⟨hp1.1.le, hp1.2⟩, abs_le.mp hxR⟩
    rcases lt_or_gt_of_ne hp2 with hlt | hgt
    · rw [deriv_time_greensG_eq_negDt (hδ.trans hp1.1) hlt]
      exact (hKn p hmc).trans ((le_max_right Kp Kn).trans (le_max_left _ _))
    · rw [deriv_time_greensG_eq_posDt (hδ.trans hp1.1) hgt]
      exact (hKp p hmc).trans ((le_max_left Kp Kn).trans (le_max_left _ _))
  · push Not at hxR; rw [hϕ_zero p.1 p.2 (Or.inr hxR.le), mul_zero, norm_zero]
    exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) _
private lemma tendsto_integral_greensG_mul_phi_nhdsGT_zero (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    Tendsto (fun δ : ℝ ↦ ∫ x : ℝ, greensG δ x a * ϕ δ x) (𝓝[>] 0) (𝓝 (ϕ 0 a)) := by
  have hϕ0 : Continuous (ϕ 0) := hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨R, _, hϕ_zero, _, _⟩ := exists_support_radius_prod hϕ_supp
  obtain ⟨M, _, hM_bdd⟩ := exists_bound_of_vanish_outside_box hϕ_diff.continuous hϕ_zero
  have hint_sl : ∀ {δ : ℝ} (t : ℝ), 0 < δ → Integrable (fun x ↦ greensG δ x a * ϕ t x) volume :=
    fun {δ} t hδ ↦ integrable_mul_of_bdd (integrable_greensG hδ)
      (hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id)) (hM_bdd t)
  have hint_diff : ∀ {δ : ℝ}, 0 < δ →
      Integrable (fun x ↦ greensG δ x a * (ϕ δ x - ϕ 0 x)) volume := fun {δ} hδ ↦
    ((hint_sl δ hδ).sub (hint_sl 0 hδ)).congr (Eventually.of_forall fun x ↦ by simp [mul_sub])
  have herr : Tendsto (fun δ : ℝ ↦ ∫ x : ℝ, greensG δ x a * (ϕ δ x - ϕ 0 x)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
      (hϕ_supp.uniformContinuous_of_continuous hϕ_diff.continuous) (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with δ hδ; rw [Real.dist_eq, sub_zero]
    have hdiff_le : ∀ x : ℝ, |ϕ δ x - ϕ 0 x| ≤ ε / 2 := fun x ↦ by
      have hd : dist (δ, x) (0, x) < η := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hδ.1, max_eq_left hδ.1.le]
        exact hδ.2
      exact (by simpa [Real.dist_eq] using hη hd : |ϕ δ x - ϕ 0 x| < ε / 2).le
    have hle_int : (∫ x : ℝ, |greensG δ x a * (ϕ δ x - ϕ 0 x)|) ≤ ε / 2 :=
      (integral_mono (hint_diff hδ.1).abs ((integrable_greensG hδ.1).mul_const (ε / 2)) fun x ↦ by
        rw [abs_mul, abs_of_pos (greensG_pos hδ.1)]
        exact mul_le_mul_of_nonneg_left (hdiff_le x) (greensG_pos hδ.1).le).trans_eq
      (by rw [MeasureTheory.integral_mul_const, integral_greensG_eq_one hδ.1 a, one_mul])
    exact (abs_integral_le_integral_abs.trans hle_int).trans_lt (half_lt_self hε)
  have hsum := (tendsto_integral_greensG_nhdsGT_zero a hϕ0 (hasCompactSupport_slice hϕ_zero 0)).add
    herr
  rw [add_zero] at hsum; refine hsum.congr' (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ ?_)
  rw [← integral_add (hint_sl 0 (mem_Ioi.mp hδ)) (hint_diff (mem_Ioi.mp hδ))]; congr 1; ext x; ring
private lemma tendsto_setIntegral_Ioc_prod_nhdsGT_zero {F : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF_int : IntegrableOn F (Ioi (0 : ℝ) ×ˢ univ) (volume.prod volume))
    (hF_zero : ∀ p : ℝ × ℝ, R ≤ p.1 → F p = 0) :
    Tendsto (fun δ : ℝ ↦ ∫ p in Ioc δ R ×ˢ (univ : Set ℝ), F p)
      (𝓝[>] 0) (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F p)) := by
  let μ : Measure (ℝ × ℝ) := (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ univ)
  have hdct : Tendsto (fun δ : ℝ ↦ ∫ p, (Ioc δ R ×ˢ (univ : Set ℝ)).indicator F p ∂μ) (𝓝[>] 0)
      (𝓝 (∫ p, F p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖F p‖)
      (Eventually.of_forall fun _ ↦ hF_int.aestronglyMeasurable.indicator
        (measurableSet_Ioc.prod MeasurableSet.univ))
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self F p)
      hF_int.norm (Eventually.mono (ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ))
        fun p hp ↦ ?_)
    by_cases hlt : p.1 ≤ R
    · exact tendsto_const_nhds.congr' (Eventually.mono (Ioo_mem_nhdsGT (mem_Ioi.mp hp.1))
        fun _ hδ ↦ (indicator_of_mem (show p ∈ Ioc _ R ×ˢ (univ : Set ℝ) from ⟨⟨hδ.2, hlt⟩,
          trivial⟩) F).symm)
    · push Not at hlt; refine tendsto_const_nhds.congr' (Eventually.of_forall fun _ ↦ ?_)
      have hz : F p = 0 := hF_zero p hlt.le
      rw [hz]; exact (indicator_apply_eq_zero.mpr fun _ ↦ hz).symm
  rw [Measure.volume_eq_prod]
  refine hdct.congr' (Eventually.mono (Ioo_mem_nhdsGT hR) fun δ hδ ↦ ?_)
  have hsub : Ioc δ R ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    prod_mono (fun _ ht ↦ hδ.1.trans ht.1) Subset.rfl
  dsimp [μ]; rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), inter_eq_left.mpr hsub]
private lemma spacetime_weak_pde_trunc (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ))
    {R δ : ℝ} (hδ : 0 < δ) (hδR : δ < R) (hϕ_zero : ∀ t x, R ≤ |t| ∨ R ≤ |x| → ϕ t x = 0) :
    (∫ p in Ioc δ R ×ˢ (univ : Set ℝ), greensG p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1) +
      (∫ x : ℝ, greensG δ x a * ϕ δ x) = ∫ p in Ioc δ R ×ˢ (univ : Set ℝ),
        deriv (fun u ↦ gammaDiff u * greensG p.1 u a) p.2 * deriv (ϕ p.1) p.2 := by
  have hsub : Ioc δ R ×ˢ (univ : Set ℝ) ⊆ Ioi (0 : ℝ) ×ˢ univ :=
    prod_mono (fun _ ht ↦ hδ.trans ht.1) Subset.rfl
  have hint_lhs := (integrableOn_greensG_mul_deriv_time a hϕ_diff hϕ_supp).mono_set hsub
  have hint_rhs := (integrableOn_flux_mul_deriv_space a hϕ_diff hϕ_supp).mono_set hsub
  have hint_dt := integrableOn_deriv_time_greensG_mul_phi (a := a) hδ hϕ_diff hϕ_zero
  have hftc_ae : ∀ᵐ x : ℝ ∂volume, (∫ t in Ioc δ R, greensG t x a * deriv (fun s ↦ ϕ s x) t) +
      greensG δ x a * ϕ δ x = - ∫ t in Ioc δ R, deriv (fun s ↦ greensG s x a) t * ϕ t x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx0
    have hmaps : MapsTo (fun s : ℝ ↦ (s, x)) (Icc δ R) (Ioi (0 : ℝ) ×ˢ univ) :=
      fun s hs ↦ ⟨hδ.trans_le hs.1, mem_univ x⟩
    have hslice_cont : ∀ {F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
        (hF : ∀ A c d, ContinuousOn (fun p : ℝ × ℝ ↦ F A c d p.1 p.2) (Ioi 0 ×ˢ univ))
        {g : ℝ → ℝ} (hn : x < 0 → ∀ s ∈ Icc δ R, g s = gWN F a s x)
        (hp : 0 < x → ∀ s ∈ Icc δ R, g s = 2 * gWP F a s x), ContinuousOn g (uIcc δ R) := by
      intro F hF g hn hp; rw [uIcc_of_le hδR.le]; rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · exact ((continuousOn_g3 hF _ _ _ _ _ _ _ _).comp (continuous_id.prodMk
          continuous_const).continuousOn hmaps).congr (hn hlt)
      · exact (continuousOn_const.mul ((continuousOn_g3 hF _ _ _ _ _ _ _ _).comp
          (continuous_id.prodMk continuous_const).continuousOn hmaps)).congr (hp hgt)
    have hi1 : IntervalIntegrable (fun s ↦ deriv (fun r ↦ greensG r x a) s * ϕ s x) volume δ R :=
      ((hslice_cont continuousOn_gaussAtomDt (fun hlt s hs ↦ deriv_time_greensG_eq_negDt
          (hδ.trans_le hs.1) hlt) (fun hgt s hs ↦ deriv_time_greensG_eq_posDt (hδ.trans_le hs.1)
          hgt)).mul (hϕ_diff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        ).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ greensG s x a * deriv (fun r ↦ ϕ r x) s) volume δ R :=
      ((hslice_cont continuousOn_gaussAtom (fun hlt s hs ↦ by
          rw [greensG_def, tauSojourn_of_neg hlt, one_mul, greensW_eq_gWN (hδ.trans_le hs.1) hlt])
        (fun hgt s hs ↦ by rw [greensG_def, tauSojourn_of_pos hgt, greensW_eq_gWP (hδ.trans_le hs.1)
          hgt])).mul ((continuous_deriv_time_prod hϕ_diff).comp
          (continuous_id.prodMk continuous_const)).continuousOn).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r ↦ greensG r x a * ϕ r x)
      (fun s hs ↦ by
        rw [uIcc_of_le hδR.le] at hs; obtain ⟨_, _, hvt, _, _⟩ := greensG_pde (hδ.trans_le hs.1) hx0
        have hϕt := deriv_time_eq_fderiv hϕ_diff s x
        have hmul := hvt.mul hϕt; rw [← hvt.deriv, ← hϕt.deriv] at hmul; exact hmul) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, hϕ_zero R x (Or.inl (by
      rw [abs_of_pos (hδ.trans hδR)])), mul_zero, zero_sub, intervalIntegral.integral_of_le hδR.le,
      intervalIntegral.integral_of_le hδR.le] at hftc; linarith
  obtain ⟨M, _, hM_bdd⟩ := exists_bound_of_vanish_outside_box hϕ_diff.continuous hϕ_zero
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hint_lhs hint_rhs hint_dt
  have hint_t : Integrable (fun x ↦ ∫ t in Ioc δ R, greensG t x a * deriv (fun s ↦ ϕ s x) t)
      volume := hint_lhs.integral_prod_right
  have hint_init : Integrable (fun x ↦ greensG δ x a * ϕ δ x) volume := integrable_mul_of_bdd
    (integrable_greensG hδ) (hϕ_diff.continuous.comp (continuous_const.prodMk continuous_id))
    (hM_bdd δ)
  have h1 := integral_congr_ae hftc_ae
  rw [integral_add hint_t hint_init, integral_neg,
    show (∫ x : ℝ, ∫ t in Ioc δ R, greensG t x a * deriv (fun s ↦ ϕ s x) t) =
      ∫ p in Ioc δ R ×ˢ (univ : Set ℝ), greensG p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1 by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hint_lhs]
      exact (integral_integral_swap hint_lhs).symm, (integral_integral_swap hint_dt).symm,
    show (∫ t in Ioc δ R, ∫ x : ℝ, deriv (fun s ↦ greensG s x a) t * ϕ t x) =
      - ∫ t in Ioc δ R, ∫ x : ℝ, deriv (fun u ↦ gammaDiff u * greensG t u a) x * deriv (ϕ t) x by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        integral_deriv_time_greensG_eq_neg_deriv_flux (hδ.trans ht.1)
          (hϕ_diff.comp (contDiff_const.prodMk contDiff_id)) (hasCompactSupport_slice hϕ_zero t),
    neg_neg, show (∫ t in Ioc δ R, ∫ x : ℝ, deriv (fun u ↦ gammaDiff u * greensG t u a) x *
        deriv (ϕ t) x) = ∫ p in Ioc δ R ×ˢ (univ : Set ℝ),
        deriv (fun u ↦ gammaDiff u * greensG p.1 u a) p.2 * deriv (ϕ p.1) p.2 by
      rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ,
        integral_prod _ hint_rhs]] at h1; exact h1

/-- **Full space-time distributional weak solution of `\eqref{GV}`**: for every source `a : ℝ`
and every test function `ϕ ∈ C_c^1(ℝ × ℝ)`,
`∬_{(0, ∞) × ℝ} G(t, x; a) ∂_t ϕ(t, x) dx dt + ϕ(0, a) =
 ∬_{(0, ∞) × ℝ} ∂_x (γ(x) G(t, x; a)) ∂_x ϕ(t, x) dx dt`. -/
theorem greensG_spacetime_weak_pde (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        greensG p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1) + ϕ 0 a =
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        deriv (fun u ↦ gammaDiff u * greensG p.1 u a) p.2 * deriv (ϕ p.1) p.2 := by
  obtain ⟨R, hR_pos, hϕ_zero, hdt_zero, hdx_zero⟩ := exists_support_radius_prod hϕ_supp
  refine tendsto_nhds_unique (((tendsto_setIntegral_Ioc_prod_nhdsGT_zero hR_pos
      (integrableOn_greensG_mul_deriv_time a hϕ_diff hϕ_supp) fun p hp ↦ by
        rw [hdt_zero p.1 p.2 (Or.inl (hp.trans (le_abs_self p.1))), mul_zero]).add
    (tendsto_integral_greensG_mul_phi_nhdsGT_zero a hϕ_diff hϕ_supp)).congr'
    (Eventually.mono (Ioo_mem_nhdsGT hR_pos) fun _ hδ ↦
      spacetime_weak_pde_trunc a hϕ_diff hϕ_supp hδ.1 hδ.2 hϕ_zero))
    (tendsto_setIntegral_Ioc_prod_nhdsGT_zero hR_pos (integrableOn_flux_mul_deriv_space a hϕ_diff
      hϕ_supp) fun p hp ↦ by rw [hdx_zero p.1 p.2 (Or.inl (hp.trans (le_abs_self p.1))), mul_zero])

private lemma setIntegral_Ioi_prod_time_scale {D : ℝ} (hD : 0 < D) {F : ℝ × ℝ → ℝ}
    (hF : IntegrableOn F (Ioi (0 : ℝ) ×ˢ univ) (volume.prod volume)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F p) =
      D * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F (D * p.1, p.2) := by
  have hq1 : QuasiMeasurePreserving (fun t : ℝ ↦ D * t) (volume.restrict (Ioi (0 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : Measurable (fun t : ℝ ↦ D * t) := measurable_const.mul measurable_id
    refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
    rw [Measure.restrict_apply hs] at hzero; rw [Measure.map_apply hm hs, Measure.restrict_apply
      (hm hs), show (fun t : ℝ ↦ D * t) ⁻¹' s ∩ Ioi (0 : ℝ) = (fun t : ℝ ↦ D * t) ⁻¹' (s ∩ Ioi 0)
        by ext t; simp [mul_pos_iff_of_pos_left hD], Real.volume_preimage_mul_left hD.ne', hzero,
      mul_zero]
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hF
  have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F (D * p.1, p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    hF.aestronglyMeasurable.comp_quasiMeasurePreserving (hq1.prodMap (QuasiMeasurePreserving.id _))
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ F (D * p.1, p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff hmeas_g]
    have hF' := (integrable_prod_iff hF.aestronglyMeasurable).mp hF
    refine ⟨hq1.ae hF'.1, ((((integrable_indicator_iff measurableSet_Ioi).mpr hF'.2).comp_mul_left'
      hD.ne').integrableOn (s := Ioi (0 : ℝ))).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi⟩
    have hpos : D * t ∈ Ioi (0 : ℝ) := mul_pos hD (mem_Ioi.mp ht); simp [indicator_of_mem hpos]
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ, integral_prod _ hF,
    integral_prod _ hg_int]
  simpa [smul_eq_mul] using
    (MeasureTheory.integral_comp_mul_left_Ioi' (fun s ↦ ∫ x : ℝ, F (s, x)) (0 : ℝ) hD).symm

/-- **Full space-time distributional weak solution of `\eqref{GVD}`**: for every diffusion
coefficient `D > 0`, source `a : ℝ`, and test function `ϕ ∈ C_c^1(ℝ × ℝ)`,
`∬_{(0, ∞) × ℝ} G_D(t, x; a) ∂_t ϕ(t, x) dx dt + ϕ(0, a) =
 D ∬_{(0, ∞) × ℝ} ∂_x (γ(x) G_D(t, x; a)) ∂_x ϕ(t, x) dx dt`. -/
theorem greensGRescaled_spacetime_weak_pde {D : ℝ} (hD : 0 < D) (a : ℝ) {ϕ : ℝ → ℝ → ℝ}
    (hϕ_diff : ContDiff ℝ 1 (Function.uncurry ϕ))
    (hϕ_supp : HasCompactSupport (Function.uncurry ϕ)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        greensGRescaled D p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1) + ϕ 0 a =
      D * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        deriv (fun u ↦ gammaDiff u * greensGRescaled D p.1 u a) p.2 * deriv (ϕ p.1) p.2 := by
  let ψ : ℝ → ℝ → ℝ := fun s x ↦ ϕ (s / D) x
  have hψ_diff : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hϕ_diff.comp ((contDiff_fst.div_const D).prodMk contDiff_snd)
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := by
    obtain ⟨R, _, hϕ_zero, _, _⟩ := exists_support_radius_prod hϕ_supp
    refine HasCompactSupport.intro ((isCompact_Icc (a := -(D * R)) (b := D * R)).prod
      (isCompact_Icc (a := -R) (b := R))) fun p hp ↦ hϕ_zero (p.1 / D) p.2 ?_
    by_contra h; push Not at h; apply hp; refine ⟨abs_le.mp ?_, abs_le.mp h.2.le⟩
    rw [abs_div, abs_of_pos hD, div_lt_iff₀ hD] at h; linarith [h.1]
  have hmain := greensG_spacetime_weak_pde a hψ_diff hψ_supp
  have hdt_ψ : ∀ s x : ℝ,
      deriv (fun r ↦ ψ r x) s = (1 / D) * deriv (fun r ↦ ϕ r x) (s / D) := fun s x ↦ by
    have h1 := deriv_time_eq_fderiv hϕ_diff (s / D) x
    have h3 : HasDerivAt (fun r ↦ ψ r x) (fderiv ℝ (Function.uncurry ϕ) (s / D, x) (1, 0) *
        (1 / D)) s := by
      simpa [Function.comp_def, ψ] using h1.comp s ((hasDerivAt_id s).div_const D)
    rw [h3.deriv, h1.deriv, mul_comm]
  rw [setIntegral_Ioi_prod_time_scale hD (integrableOn_greensG_mul_deriv_time a hψ_diff hψ_supp),
    setIntegral_Ioi_prod_time_scale hD (integrableOn_flux_mul_deriv_space a hψ_diff hψ_supp),
    show ψ 0 a = ϕ 0 a by simp [ψ], show D * (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        greensG (D * p.1) p.2 a * deriv (fun r ↦ ψ r p.2) (D * p.1)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), greensGRescaled D p.1 p.2 a *
        deriv (fun s ↦ ϕ s p.2) p.1 by
      rw [show (fun p : ℝ × ℝ ↦ greensG (D * p.1) p.2 a * deriv (fun r ↦ ψ r p.2) (D * p.1)) =
          fun p : ℝ × ℝ ↦ (1 / D) * (greensGRescaled D p.1 p.2 a * deriv (fun s ↦ ϕ s p.2) p.1) by
        ext p; rw [hdt_ψ, mul_div_cancel_left₀ _ hD.ne', greensGRescaled_def]; ring,
        MeasureTheory.integral_const_mul, ← mul_assoc, mul_one_div_cancel hD.ne', one_mul],
    show (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), deriv (fun u ↦ gammaDiff u * greensG (D * p.1) u a)
        p.2 * deriv (ψ (D * p.1)) p.2) = ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        deriv (fun u ↦ gammaDiff u * greensGRescaled D p.1 u a) p.2 * deriv (ϕ p.1) p.2 by
      congr 1; ext p; rw [show deriv (ψ (D * p.1)) p.2 = deriv (ϕ (D * p.1 / D)) p.2 from rfl,
        mul_div_cancel_left₀ _ hD.ne']; simp_rw [greensGRescaled_def]] at hmain; exact hmain

/-! ### Section 3: Section 6 Steady-State Verification (`\eqref{6.C}`) & Sinusoidal Sojourn Time -/

/-- Steady-state PDE verification (`\eqref{6.C}`): for any everywhere-nonzero sojourn time
`τ : ℝ → ℝ` and constant `C : ℝ`, `u(x) = C * τ(x)` satisfies `(u / τ)'' = 0`. -/
theorem steadyState_deriv_deriv_eq_zero {τ : ℝ → ℝ} (hτ : ∀ x, τ x ≠ 0) (C x : ℝ) :
    deriv (deriv (fun z ↦ (C * τ z) / τ z)) x = 0 := by
  rw [show (fun z ↦ (C * τ z) / τ z) = fun _ ↦ C from funext fun z ↦ mul_div_cancel_right₀ C
    (hτ z)]; simp
/-- Sinusoidal sojourn time `τ(x) = 1 + (1 / 2) sin(x)` from Section 6 (`\eqref{6.2}`). -/
def sinusoidalSojourn (x : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * Real.sin x
/-- Definitional unfolding lemma for `sinusoidalSojourn`. -/
theorem sinusoidalSojourn_def (x : ℝ) : sinusoidalSojourn x = 1 + (1 / 2 : ℝ) * Real.sin x := by
  unfold sinusoidalSojourn; rfl
/-- Uniform positive lower bound `1 / 2 ≤ sinusoidalSojourn x`. -/
theorem sinusoidalSojourn_ge_half (x : ℝ) : (1 / 2 : ℝ) ≤ sinusoidalSojourn x := by
  rw [sinusoidalSojourn_def]; linarith [Real.neg_one_le_sin x]
/-- Strict positivity `0 < sinusoidalSojourn x` for every `x : ℝ`. -/
theorem sinusoidalSojourn_pos (x : ℝ) : 0 < sinusoidalSojourn x := by
  linarith [sinusoidalSojourn_ge_half x]
/-- Uniform upper bound `sinusoidalSojourn x ≤ 3 / 2`. -/
theorem sinusoidalSojourn_le_three_halves (x : ℝ) : sinusoidalSojourn x ≤ 3 / 2 := by
  rw [sinusoidalSojourn_def]; linarith [Real.sin_le_one x]
/-- Total integral `∫₀^{2π} (1 + (1 / 2) sin x) dx = 2π` over one period (`\eqref{6.2}`). -/
theorem integral_sinusoidalSojourn :
    (∫ x in (0 : ℝ)..(2 * Real.pi), sinusoidalSojourn x) = 2 * Real.pi := by
  simp_rw [sinusoidalSojourn_def]
  have hc2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin x) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.intervalIntegrable _ _).const_mul (1 / 2 : ℝ)
  rw [intervalIntegral.integral_add intervalIntegrable_const hc2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_two_pi]; ring
/-- Steady-state normalization constant `C = (∫₀^{2π} u₀) / (2π)` for `sinusoidalSojourn`
(`\eqref{6.C}`, `\eqref{6.2}`). -/
theorem steadyStateConst_sinusoidalSojourn (u₀ : ℝ → ℝ) :
    steadyStateConst u₀ sinusoidalSojourn (2 * Real.pi) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), u₀ x) / (2 * Real.pi) := by
  rw [steadyStateConst_def, integral_sinusoidalSojourn]
/-- Mass-conservation identity for `C * sinusoidalSojourn` on `[0, 2π]` (`\eqref{6.C}`). -/
theorem integral_steadyState_sinusoidalSojourn (u₀ : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        steadyStateConst u₀ sinusoidalSojourn (2 * Real.pi) * sinusoidalSojourn x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), u₀ x := by
  refine integral_steadyStateConst_mul ?_; rw [integral_sinusoidalSojourn]; positivity

end Papers.arxiv_2302_06275
