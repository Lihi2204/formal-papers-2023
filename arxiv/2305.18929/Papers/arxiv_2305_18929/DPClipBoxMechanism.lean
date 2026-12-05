module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Papers.arxiv_2305_18929.DPClipDynamics

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bounded Gaussian Mechanism on the Inscribed Hypercube

Geometry of the inscribed hypercube `[-τ / √d, τ / √d]^d ⊆ EuclideanSpace ℝ (Fin d)`, coordinate
box projection, normalization constants `C(y, s)`, normalization-ratio optimization `ΔC(s, c)`
with global maximizer `c⋆ = -a`, sharp upper bounds on `log ΔC(s, c⋆)`, and pure `ε'`-differential
privacy of `dpClip21BoxMeasure`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_18929.dpClip21BoxRadius`, `Papers.arxiv_2305_18929.dpClip21BoxLower`,
  `Papers.arxiv_2305_18929.dpClip21BoxUpper`, `Papers.arxiv_2305_18929.dpClip21BoxSet`,
  `Papers.arxiv_2305_18929.dpClip21BoxClip`,
  `Papers.arxiv_2305_18929.dpClip21BoxClip_one_eq_clip`: cube radius `τ / √d`, corners `a, b`,
  hypercube `[a, b]`, box clipping, and 1D identity with `clip`.
* `Papers.arxiv_2305_18929.dpClip21CoordIntegral`,
  `Papers.arxiv_2305_18929.dpClip21BoxIntegral`,
  `Papers.arxiv_2305_18929.dpClip21BoxNormConst`, `Papers.arxiv_2305_18929.dpClip21BoxDeltaC`,
  `Papers.arxiv_2305_18929.dpClip21BoxOptShift`,
  `Papers.arxiv_2305_18929.dpClip21BoxDeltaC_le_optShift`,
  `Papers.arxiv_2305_18929.dpClip21BoxNormConst_div_le_optShift`,
  `Papers.arxiv_2305_18929.log_dpClip21BoxDeltaC_optShift_le_min`: normalization integrals,
  global optimality of `c⋆ = -a`, and bound `log ΔC(s, c⋆) ≤ min (d * log 2) (3 * τ ^ 2 / s ^ 2)`.
* `Papers.arxiv_2305_18929.dpClip21BoxRefMeasure`,
  `Papers.arxiv_2305_18929.dpClip21BoxDensity`, `Papers.arxiv_2305_18929.dpClip21BoxMeasure`,
  `Papers.arxiv_2305_18929.isApproxIndistinguishable_dpClip21BoxMeasure`,
  `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxMeasure`: probability law and pure
  `ε'`-differential privacy of the bounded Gaussian mechanism on `[a, b]`.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`), Appendix L
(`thm:DPclipEF21_privacy`, `\eqref{eq:sigma_min}`) and Appendix O
(`\eqref{eqn:DP_guarantee_Clip21}`).

## Formalization Notes

The bounded Gaussian mechanism on `[a, b]` samples outputs supported on `[a, b]`, whereas
`alg:DP-Clip21-GD` adds `clip_ν(ζ)` to `clip_τ(u)` without projecting onto `[a, b]`;
counterexamples and the repaired composition theorem are proved in `DPClipPrivacy`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

section InscribedHypercube

/-- Half-side length `τ / √d` of the hypercube inscribed in the Euclidean `τ`-ball in `ℝ^d`. -/
def dpClip21BoxRadius (d : ℕ) (τ : ℝ) : ℝ := τ / Real.sqrt d
/-- Unfolding formula for `dpClip21BoxRadius`. -/
theorem dpClip21BoxRadius_def (d : ℕ) (τ : ℝ) : dpClip21BoxRadius d τ = τ / Real.sqrt d := by rfl
/-- Nonnegativity of `dpClip21BoxRadius` for `0 ≤ τ`. -/
theorem dpClip21BoxRadius_nonneg (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ dpClip21BoxRadius d τ :=
  dpClip21BoxRadius_def d τ ▸ div_nonneg hτ (Real.sqrt_nonneg d)
/-- Strict positivity of `dpClip21BoxRadius` for `0 < d` and `0 < τ`. -/
theorem dpClip21BoxRadius_pos {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 < τ) :
    0 < dpClip21BoxRadius d τ :=
  dpClip21BoxRadius_def d τ ▸ div_pos hτ (Real.sqrt_pos.2 (Nat.cast_pos.2 hd))
/-- In dimension `1`, `dpClip21BoxRadius 1 τ = τ`. -/
@[simp, grind =] theorem dpClip21BoxRadius_one (τ : ℝ) : dpClip21BoxRadius 1 τ = τ := by
  rw [dpClip21BoxRadius_def, Nat.cast_one, Real.sqrt_one, div_one]
private lemma sq_dpClip21BoxRadius (d : ℕ) (τ : ℝ) :
    (dpClip21BoxRadius d τ) ^ 2 = τ ^ 2 / (d : ℝ) := by
  rw [dpClip21BoxRadius_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
/-- Lower corner `a = (-τ / √d, ..., -τ / √d)` of the inscribed hypercube. -/
def dpClip21BoxLower (d : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ -dpClip21BoxRadius d τ)
/-- Unfolding formula for `dpClip21BoxLower`. -/
theorem dpClip21BoxLower_def (d : ℕ) (τ : ℝ) :
    dpClip21BoxLower d τ = WithLp.toLp 2 (fun _ ↦ -dpClip21BoxRadius d τ) := by rfl
/-- Coordinate evaluation of `dpClip21BoxLower`. -/
@[simp, grind =] theorem dpClip21BoxLower_apply (d : ℕ) (τ : ℝ) (j : Fin d) :
    dpClip21BoxLower d τ j = -dpClip21BoxRadius d τ := by rfl
/-- Upper corner `b = (τ / √d, ..., τ / √d)` of the inscribed hypercube. -/
def dpClip21BoxUpper (d : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ ↦ dpClip21BoxRadius d τ)
/-- Unfolding formula for `dpClip21BoxUpper`. -/
theorem dpClip21BoxUpper_def (d : ℕ) (τ : ℝ) :
    dpClip21BoxUpper d τ = WithLp.toLp 2 (fun _ ↦ dpClip21BoxRadius d τ) := by rfl
/-- Coordinate evaluation of `dpClip21BoxUpper`. -/
@[simp, grind =] theorem dpClip21BoxUpper_apply (d : ℕ) (τ : ℝ) (j : Fin d) :
    dpClip21BoxUpper d τ j = dpClip21BoxRadius d τ := by rfl
/-- Inscribed hypercube `[a, b] = {x ∈ ℝ^d | ∀ j, |x_j| ≤ τ / √d}`. -/
def dpClip21BoxSet (d : ℕ) (τ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, |x j| ≤ dpClip21BoxRadius d τ}
/-- Unfolding formula for `dpClip21BoxSet`. -/
theorem dpClip21BoxSet_def (d : ℕ) (τ : ℝ) :
    dpClip21BoxSet d τ = {x | ∀ j : Fin d, |x j| ≤ dpClip21BoxRadius d τ} := by rfl
/-- Membership characterization for `dpClip21BoxSet`. -/
@[simp, grind =] theorem mem_dpClip21BoxSet_iff {d : ℕ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dpClip21BoxSet d τ ↔ ∀ j : Fin d, |x j| ≤ dpClip21BoxRadius d τ := by rfl
/-- Equivalence of `x ∈ dpClip21BoxSet d τ` with `∀ j, a_j ≤ x_j ∧ x_j ≤ b_j`. -/
theorem mem_dpClip21BoxSet_iff_lower_upper {d : ℕ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ dpClip21BoxSet d τ ↔
      ∀ j : Fin d, dpClip21BoxLower d τ j ≤ x j ∧ x j ≤ dpClip21BoxUpper d τ j := by
  simp only [mem_dpClip21BoxSet_iff, dpClip21BoxLower_apply, dpClip21BoxUpper_apply, abs_le]
private lemma dpClip21BoxSet_eq_preimage_pi (d : ℕ) (τ : ℝ) :
    dpClip21BoxSet d τ = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-dpClip21BoxRadius d τ) (dpClip21BoxRadius d τ)) := by
  ext x
  simp only [mem_dpClip21BoxSet_iff, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, abs_le]
/-- Borel measurability of `dpClip21BoxSet d τ`. -/
theorem measurableSet_dpClip21BoxSet (d : ℕ) (τ : ℝ) : MeasurableSet (dpClip21BoxSet d τ) :=
  dpClip21BoxSet_eq_preimage_pi d τ ▸
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (WithLp.measurable_ofLp 2 _)
/-- Euclidean norm of the upper corner `b` equals `τ` when `0 < d` and `0 ≤ τ`. -/
theorem norm_dpClip21BoxUpper {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖dpClip21BoxUpper d τ‖ = τ := by
  have hsq : ‖dpClip21BoxUpper d τ‖ ^ 2 = τ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dpClip21BoxUpper_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq_dpClip21BoxRadius]
    exact mul_div_cancel₀ (τ ^ 2) (Nat.cast_ne_zero.2 hd.ne')
  nlinarith [norm_nonneg (dpClip21BoxUpper d τ)]
/-- Euclidean norm of the lower corner `a` equals `τ` when `0 < d` and `0 ≤ τ`. -/
theorem norm_dpClip21BoxLower {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖dpClip21BoxLower d τ‖ = τ := by
  rw [show dpClip21BoxLower d τ = -dpClip21BoxUpper d τ by ext j; simp, norm_neg,
    norm_dpClip21BoxUpper hd hτ]
/-- Euclidean diameter identity `‖b - a‖ = 2 * τ` when `0 < d` and `0 ≤ τ`. -/
theorem norm_dpClip21BoxUpper_sub_lower {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖dpClip21BoxUpper d τ - dpClip21BoxLower d τ‖ = 2 * τ := by
  rw [show dpClip21BoxUpper d τ - dpClip21BoxLower d τ = (2 : ℝ) • dpClip21BoxUpper d τ by
    ext j; simp [two_mul], norm_smul, Real.norm_of_nonneg zero_le_two,
    norm_dpClip21BoxUpper hd hτ]
/-- Every vector in `dpClip21BoxSet d τ` has Euclidean norm at most `τ` for `0 ≤ τ`. -/
theorem norm_le_of_mem_dpClip21BoxSet {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ dpClip21BoxSet d τ) : ‖x‖ ≤ τ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim x 0, norm_zero]; exact hτ
  · rw [mem_dpClip21BoxSet_iff] at hx
    have hsq : ‖x‖ ^ 2 ≤ τ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin d, ‖x j‖ ^ 2
          ≤ ∑ _j : Fin d, (dpClip21BoxRadius d τ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
        _ = τ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            sq_dpClip21BoxRadius]
          exact mul_div_cancel₀ (τ ^ 2) ((Nat.cast_pos.2 hd).ne')
    nlinarith [norm_nonneg x]
/-- Inclusion of `dpClip21BoxSet d τ` in `Metric.closedBall 0 τ`. -/
theorem dpClip21BoxSet_subset_closedBall {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    dpClip21BoxSet d τ ⊆ closedBall 0 τ := fun _ hx ↦
  mem_closedBall_zero_iff.2 (norm_le_of_mem_dpClip21BoxSet hτ hx)
/-- Coordinatewise projection onto the inscribed hypercube `[-τ / √d, τ / √d]^d`. -/
def dpClip21BoxClip (d : ℕ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ max (-dpClip21BoxRadius d τ) (min (dpClip21BoxRadius d τ) (x j)))
/-- Unfolding formula for `dpClip21BoxClip`. -/
theorem dpClip21BoxClip_def (d : ℕ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxClip d τ x =
      WithLp.toLp 2 (fun j ↦ max (-dpClip21BoxRadius d τ) (min (dpClip21BoxRadius d τ) (x j))) :=
  by rfl
/-- Coordinate evaluation of `dpClip21BoxClip`. -/
@[simp, grind =] theorem dpClip21BoxClip_apply (d : ℕ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : dpClip21BoxClip d τ x j =
      max (-dpClip21BoxRadius d τ) (min (dpClip21BoxRadius d τ) (x j)) := by rfl
/-- Borel measurability of coordinatewise box clipping `dpClip21BoxClip d τ`. -/
theorem measurable_dpClip21BoxClip (d : ℕ) (τ : ℝ) : Measurable (dpClip21BoxClip d τ) := by
  rw [funext (dpClip21BoxClip_def d τ)]
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ continuous_const.max
    (continuous_const.min ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))))).measurable
/-- For `0 ≤ τ`, `dpClip21BoxClip d τ x` lies in `dpClip21BoxSet d τ`. -/
theorem dpClip21BoxClip_mem {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxClip d τ x ∈ dpClip21BoxSet d τ := by
  have hr : 0 ≤ dpClip21BoxRadius d τ := dpClip21BoxRadius_nonneg d hτ
  rw [mem_dpClip21BoxSet_iff]; intro j; rw [dpClip21BoxClip_apply, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
/-- For `0 ≤ τ`, `dpClip21BoxClip d τ x` has Euclidean norm at most `τ`. -/
theorem norm_dpClip21BoxClip_le {d : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dpClip21BoxClip d τ x‖ ≤ τ := norm_le_of_mem_dpClip21BoxSet hτ (dpClip21BoxClip_mem hτ x)
/-- In dimension `1`, coordinatewise box clipping `dpClip21BoxClip 1 τ` coincides identically with
Euclidean closed-ball clipping `clip τ` for `0 ≤ τ`. -/
theorem dpClip21BoxClip_one_eq_clip {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin 1)) :
    dpClip21BoxClip 1 τ x = clip τ x := by
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [dpClip21BoxClip_apply, dpClip21BoxRadius_one, clip_def, hnorm]
  split_ifs with hx
  · rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  · have hlt : τ < |x 0| := not_le.1 hx
    change max (-τ) (min τ (x 0)) = (τ / |x 0|) * x 0
    rcases lt_trichotomy (x 0) 0 with hneg | hzero | hpos
    · have hx_lt : x 0 < -τ := by rw [abs_of_neg hneg] at hlt; linarith
      rw [abs_of_neg hneg, min_eq_right (hx_lt.le.trans (by linarith)), max_eq_left hx_lt.le]
      field_simp [hneg.ne]
    · exfalso; rw [hzero, abs_zero] at hlt; linarith
    · have hx_gt : τ < x 0 := by rwa [abs_of_pos hpos] at hlt
      rw [abs_of_pos hpos, min_eq_left hx_gt.le, max_eq_right (by linarith),
        div_mul_cancel₀ _ hpos.ne']

end InscribedHypercube

section BoxNormalization

/-- Unnormalized 1D Gaussian integral `∫_{t ∈ [-r, r]} exp(-(t - u)^2 / s^2) dt`. -/
def dpClip21CoordIntegral (r s u : ℝ) : ℝ :=
  ∫ t in Set.Icc (-r) r, Real.exp (-(t - u) ^ 2 / s ^ 2)
/-- Unfolding formula for `dpClip21CoordIntegral`. -/
theorem dpClip21CoordIntegral_def (r s u : ℝ) :
    dpClip21CoordIntegral r s u = ∫ t in Set.Icc (-r) r, Real.exp (-(t - u) ^ 2 / s ^ 2) := by rfl

private lemma intervalIntegrable_coordExp (s u a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(t - u) ^ 2 / s ^ 2)) volume a b :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t - u) ^ 2 / s ^ 2)).intervalIntegrable a b
/-- Interval-integral representation of `dpClip21CoordIntegral` when `0 ≤ r`. -/
theorem dpClip21CoordIntegral_eq_intervalIntegral {r : ℝ} (hr : 0 ≤ r) (s u : ℝ) :
    dpClip21CoordIntegral r s u = ∫ t in (-r)..r, Real.exp (-(t - u) ^ 2 / s ^ 2) := by
  rw [dpClip21CoordIntegral_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

private lemma dpClip21CoordIntegral_eq_shifted {r : ℝ} (hr : 0 ≤ r) (s u : ℝ) :
    dpClip21CoordIntegral r s u = ∫ w in (-r - u)..(r - u), Real.exp (-w ^ 2 / s ^ 2) := by
  rw [dpClip21CoordIntegral_eq_intervalIntegral hr]
  simpa using intervalIntegral.integral_comp_sub_right
    (fun w : ℝ ↦ Real.exp (-w ^ 2 / s ^ 2)) u (a := -r) (b := r)
private lemma dpClip21CoordIntegral_neg (r s u : ℝ) :
    dpClip21CoordIntegral r s (-u) = dpClip21CoordIntegral r s u := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [dpClip21CoordIntegral_def, Set.Icc_eq_empty (by linarith : ¬ -r ≤ r)]
  · rw [dpClip21CoordIntegral_eq_intervalIntegral hr,
      dpClip21CoordIntegral_eq_intervalIntegral hr]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ Real.exp (-(t - u) ^ 2 / s ^ 2)) (a := -r) (b := r)
    simp only [neg_neg] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by congr 1; ring

/-- Strict positivity of `dpClip21CoordIntegral r s u` for `0 < r`. -/
theorem dpClip21CoordIntegral_pos {r : ℝ} (hr : 0 < r) (s u : ℝ) :
    0 < dpClip21CoordIntegral r s u := by
  rw [dpClip21CoordIntegral_eq_intervalIntegral hr.le]
  set c : ℝ := Real.exp (-(r + |u|) ^ 2 / s ^ 2)
  have hc_pos : 0 < c := Real.exp_pos _
  have hlow : ∫ _t in (-r)..r, c ≤ ∫ t in (-r)..r, Real.exp (-(t - u) ^ 2 / s ^ 2) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_coordExp s u (-r) r) fun t ht ↦ Real.exp_le_exp.2 <|
        div_le_div_of_nonneg_right (neg_le_neg <| sq_abs (t - u) ▸ pow_le_pow_left₀
          (abs_nonneg _) ((abs_sub t u).trans (add_le_add (abs_le.2 ht) le_rfl)) 2) (sq_nonneg s)
  rw [intervalIntegral.integral_const, smul_eq_mul, show (r - -r) * c = 2 * r * c by ring] at hlow
  exact lt_of_lt_of_le (by positivity) hlow

private lemma dpClip21CoordIntegral_le_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : dpClip21CoordIntegral r s u ≤ dpClip21CoordIntegral r s 0 := by
  rcases le_or_gt u (2 * r) with hu2 | hu2
  · rw [dpClip21CoordIntegral_eq_shifted hr s u, dpClip21CoordIntegral_eq_shifted hr s 0]
    simp only [sub_zero]
    have hφ : ∀ a b, IntervalIntegrable (fun w ↦ Real.exp (-w ^ 2 / s ^ 2)) volume a b :=
      fun a b ↦ by simpa using intervalIntegrable_coordExp s 0 a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hφ (-r - u) (-r)) (hφ (-r) (r - u)),
      ← intervalIntegral.integral_add_adjacent_intervals (hφ (-r) (r - u)) (hφ (r - u) r)]
    suffices htail : ∫ w in (-r - u)..(-r), Real.exp (-w ^ 2 / s ^ 2) ≤
        ∫ w in (r - u)..r, Real.exp (-w ^ 2 / s ^ 2) by linarith
    have hrefl : ∫ w in (-r - u)..(-r), Real.exp (-w ^ 2 / s ^ 2) =
        ∫ w in r..(r + u), Real.exp (-w ^ 2 / s ^ 2) := by
      have h1 := intervalIntegral.integral_comp_neg (fun w ↦ Real.exp (-w ^ 2 / s ^ 2))
        (a := r) (b := r + u)
      rw [show -(r + u) = -r - u by ring] at h1; rw [← h1]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp
    have hshift : ∫ v in (r - u)..r, Real.exp (-(v + u) ^ 2 / s ^ 2) =
        ∫ w in r..(r + u), Real.exp (-w ^ 2 / s ^ 2) := by
      have h2 := intervalIntegral.integral_comp_sub_right
        (fun w ↦ Real.exp (-w ^ 2 / s ^ 2)) (-u) (a := r - u) (b := r)
      simp only [sub_neg_eq_add] at h2; rwa [show r - u + u = r by ring] at h2
    rw [hrefl, ← hshift]
    exact intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(v + u) ^ 2 / s ^ 2)).intervalIntegrable
        (r - u) r) (hφ (r - u) r) fun v hv ↦
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [hv.1]) (sq_nonneg s))
  · rw [dpClip21CoordIntegral_eq_intervalIntegral hr s u,
      dpClip21CoordIntegral_eq_intervalIntegral hr s 0]
    exact intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_coordExp s u (-r) r)
      (intervalIntegrable_coordExp s 0 (-r) r) fun t ht ↦
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by simp only [sub_zero]; nlinarith [ht.2])
        (sq_nonneg s))
/-- Global 1D unimodal maximum at `0`: `dpClip21CoordIntegral r s u ≤ dpClip21CoordIntegral r s 0`
for `0 ≤ r`. -/
theorem dpClip21CoordIntegral_le_zero {r : ℝ} (hr : 0 ≤ r) (s u : ℝ) :
    dpClip21CoordIntegral r s u ≤ dpClip21CoordIntegral r s 0 := by
  rcases le_total 0 u with hu | hu
  · exact dpClip21CoordIntegral_le_zero_of_nonneg hr s hu
  · rw [← dpClip21CoordIntegral_neg r s u]
    exact dpClip21CoordIntegral_le_zero_of_nonneg hr s (neg_nonneg.2 hu)

private lemma dpClip21CoordIntegral_neg_radius_le_of_nonpos {r : ℝ} (hr : 0 ≤ r) (s : ℝ)
    {u : ℝ} (hu_low : -r ≤ u) (hu_nonpos : u ≤ 0) :
    dpClip21CoordIntegral r s (-r) ≤ dpClip21CoordIntegral r s u := by
  set δ : ℝ := u + r
  have hδ0 : 0 ≤ δ := by linarith
  have hδr : δ ≤ r := by linarith
  have hφ : ∀ a b, IntervalIntegrable (fun w ↦ Real.exp (-w ^ 2 / s ^ 2)) volume a b :=
    fun a b ↦ by simpa using intervalIntegrable_coordExp s 0 a b
  rw [dpClip21CoordIntegral_eq_shifted hr s (-r), dpClip21CoordIntegral_eq_shifted hr s u,
    show -r - -r = (0 : ℝ) by ring, show r - -r = 2 * r by ring,
    show -r - u = -δ by dsimp [δ]; ring, show r - u = 2 * r - δ by dsimp [δ]; ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hφ 0 (2 * r - δ))
      (hφ (2 * r - δ) (2 * r)),
    ← intervalIntegral.integral_add_adjacent_intervals (hφ (-δ) 0) (hφ 0 (2 * r - δ))]
  suffices htail : ∫ w in (2 * r - δ)..(2 * r), Real.exp (-w ^ 2 / s ^ 2) ≤
      ∫ w in (-δ)..0, Real.exp (-w ^ 2 / s ^ 2) by linarith
  have hshift : ∫ v in (-δ)..0, Real.exp (-(v + 2 * r) ^ 2 / s ^ 2) =
      ∫ w in (2 * r - δ)..(2 * r), Real.exp (-w ^ 2 / s ^ 2) := by
    have h2 := intervalIntegral.integral_comp_sub_right
      (fun w ↦ Real.exp (-w ^ 2 / s ^ 2)) (-(2 * r)) (a := -δ) (b := 0)
    rw [show -δ - -(2 * r) = 2 * r - δ by ring, show (0 : ℝ) - -(2 * r) = 2 * r by ring] at h2
    simpa [sub_neg_eq_add] using h2
  rw [← hshift]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-(v + 2 * r) ^ 2 / s ^ 2)).intervalIntegrable
      (-δ) 0) (hφ (-δ) 0) fun v hv ↦ ?_
  have hvr : 0 ≤ v + r := by linarith [hv.1, hδr]
  exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg s))
/-- Endpoint minimum on `[-r, r]`: for `0 ≤ r` and `|u| ≤ r`,
`dpClip21CoordIntegral r s (-r) ≤ dpClip21CoordIntegral r s u`. -/
theorem dpClip21CoordIntegral_neg_radius_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {u : ℝ} (hu : |u| ≤ r) :
    dpClip21CoordIntegral r s (-r) ≤ dpClip21CoordIntegral r s u := by
  rcases le_total u 0 with hnp | hnn
  · exact dpClip21CoordIntegral_neg_radius_le_of_nonpos hr s (abs_le.1 hu).1 hnp
  · rw [← dpClip21CoordIntegral_neg r s u]
    exact dpClip21CoordIntegral_neg_radius_le_of_nonpos hr s (by linarith [(abs_le.1 hu).2])
      (by linarith)

private lemma dpClip21CoordIntegral_zero_eq_two_mul {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    dpClip21CoordIntegral r s 0 = 2 * ∫ v in (0 : ℝ)..r, Real.exp (-v ^ 2 / s ^ 2) := by
  have hφ : ∀ a b, IntervalIntegrable (fun v ↦ Real.exp (-v ^ 2 / s ^ 2)) volume a b :=
    fun a b ↦ by simpa using intervalIntegrable_coordExp s 0 a b
  rw [dpClip21CoordIntegral_eq_shifted hr s 0]; simp only [sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφ (-r) 0) (hφ 0 r)]
  have hrefl : ∫ v in (-r)..(0 : ℝ), Real.exp (-v ^ 2 / s ^ 2) =
      ∫ v in (0 : ℝ)..r, Real.exp (-v ^ 2 / s ^ 2) := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun v ↦ Real.exp (-v ^ 2 / s ^ 2)) (a := 0) (b := r)
    simp only [neg_zero] at h1; rw [← h1]; exact intervalIntegral.integral_congr fun _ _ ↦ by simp
  rw [hrefl]; ring
private lemma coordIntegral_zero_le_two_mul {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    dpClip21CoordIntegral r s 0 ≤ 2 * dpClip21CoordIntegral r s (-r) := by
  have hφ : ∀ a b, IntervalIntegrable (fun v ↦ Real.exp (-v ^ 2 / s ^ 2)) volume a b :=
    fun a b ↦ by simpa using intervalIntegrable_coordExp s 0 a b
  rw [dpClip21CoordIntegral_zero_eq_two_mul hr s, dpClip21CoordIntegral_eq_shifted hr s (-r),
    show -r - -r = (0 : ℝ) by ring, show r - -r = 2 * r by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hφ 0 r) (hφ r (2 * r))]
  linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : r ≤ 2 * r)
    fun v _ ↦ (Real.exp_pos (-v ^ 2 / s ^ 2)).le]
private lemma coordIntegral_zero_le_exp_mul {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    dpClip21CoordIntegral r s 0 ≤
      Real.exp (3 * r ^ 2 / s ^ 2) * dpClip21CoordIntegral r s (-r) := by
  rw [dpClip21CoordIntegral_zero_eq_two_mul hr s, dpClip21CoordIntegral_eq_shifted hr s (-r),
    show -r - -r = (0 : ℝ) by ring, show r - -r = 2 * r by ring]
  have hscale : (∫ w in (0 : ℝ)..(2 * r), Real.exp (-w ^ 2 / s ^ 2)) =
      2 * ∫ v in (0 : ℝ)..r, Real.exp (-(2 * v) ^ 2 / s ^ 2) := by
    have h := intervalIntegral.smul_integral_comp_mul_left
      (fun w ↦ Real.exp (-w ^ 2 / s ^ 2)) (2 : ℝ) (a := 0) (b := r)
    simp only [mul_zero, smul_eq_mul] at h; exact h.symm
  rw [hscale, show Real.exp (3 * r ^ 2 / s ^ 2) *
      (2 * ∫ v in (0 : ℝ)..r, Real.exp (-(2 * v) ^ 2 / s ^ 2)) =
      2 * (Real.exp (3 * r ^ 2 / s ^ 2) *
        ∫ v in (0 : ℝ)..r, Real.exp (-(2 * v) ^ 2 / s ^ 2)) by ring]
  conv_rhs => rw [← intervalIntegral.integral_const_mul]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr
    (by simpa using intervalIntegrable_coordExp s 0 0 r) ((by fun_prop : Continuous fun x : ℝ ↦
      Real.exp (3 * r ^ 2 / s ^ 2) * Real.exp (-(2 * x) ^ 2 / s ^ 2)).intervalIntegrable 0 r)
    fun v hv ↦ ?_) zero_le_two
  rw [← Real.exp_add, ← add_div]
  exact Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hv.1 hv.2 2]) (sq_nonneg s))
/-- Multivariate factorized Gaussian integral over `[a, b]` with radius `r = τ / √d`. -/
def dpClip21BoxIntegral (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (y j)
/-- Unfolding formula for `dpClip21BoxIntegral`. -/
theorem dpClip21BoxIntegral_def (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxIntegral d τ s y =
      ∏ j : Fin d, dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (y j) := by rfl
/-- Strict positivity of `dpClip21BoxIntegral` when `0 < τ`. -/
theorem dpClip21BoxIntegral_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < dpClip21BoxIntegral d τ s y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dpClip21BoxIntegral_def]
  · rw [dpClip21BoxIntegral_def]
    exact Finset.prod_pos fun j _ ↦
      dpClip21CoordIntegral_pos (dpClip21BoxRadius_pos hd hτ) s (y j)
private lemma continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X] (S : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ S, Continuous (g i)) : Continuous (fun x ↦ ∏ i ∈ S, g i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a S ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a S)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma continuous_dpClip21BoxIntegral (d : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    Continuous (dpClip21BoxIntegral d τ s) := by
  rw [funext (dpClip21BoxIntegral_def d τ s)]
  refine continuous_finset_prod_real Finset.univ fun j _ ↦ ?_
  have hc : Continuous (fun u : ℝ ↦ dpClip21CoordIntegral (dpClip21BoxRadius d τ) s u) := by
    simp_rw [dpClip21CoordIntegral_eq_intervalIntegral (dpClip21BoxRadius_nonneg d hτ)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  exact hc.comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
/-- Normalization constant `C(y, s) = (∫_{[a, b]} exp(-‖x - y‖^2 / s^2) dx)⁻¹`. -/
def dpClip21BoxNormConst (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (dpClip21BoxIntegral d τ s y)⁻¹
/-- Unfolding formula for `dpClip21BoxNormConst`. -/
theorem dpClip21BoxNormConst_def (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxNormConst d τ s y = (dpClip21BoxIntegral d τ s y)⁻¹ := by rfl
/-- Strict positivity of `dpClip21BoxNormConst` when `0 < τ`. -/
theorem dpClip21BoxNormConst_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < dpClip21BoxNormConst d τ s y :=
  dpClip21BoxNormConst_def d τ s y ▸ inv_pos.2 (dpClip21BoxIntegral_pos d hτ s y)
/-- Normalization-constant ratio `ΔC(s, c) = C(a, s) / C(a + c, s)`. -/
def dpClip21BoxDeltaC (d : ℕ) (τ s : ℝ) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dpClip21BoxNormConst d τ s (dpClip21BoxLower d τ) /
    dpClip21BoxNormConst d τ s (dpClip21BoxLower d τ + c)
/-- Unfolding formula for `dpClip21BoxDeltaC`. -/
theorem dpClip21BoxDeltaC_def (d : ℕ) (τ s : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxDeltaC d τ s c = dpClip21BoxNormConst d τ s (dpClip21BoxLower d τ) /
      dpClip21BoxNormConst d τ s (dpClip21BoxLower d τ + c) := by rfl
/-- Optimal shift `c⋆ = -a = (τ / √d, ..., τ / √d)` maximizing `ΔC(s, c)`. -/
def dpClip21BoxOptShift (d : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin d) := -dpClip21BoxLower d τ
/-- Unfolding formula for `dpClip21BoxOptShift`. -/
theorem dpClip21BoxOptShift_def (d : ℕ) (τ : ℝ) :
    dpClip21BoxOptShift d τ = -dpClip21BoxLower d τ := by rfl
/-- Coordinate evaluation of `dpClip21BoxOptShift`. -/
@[simp, grind =] theorem dpClip21BoxOptShift_apply (d : ℕ) (τ : ℝ) (j : Fin d) :
    dpClip21BoxOptShift d τ j = dpClip21BoxRadius d τ := by simp [dpClip21BoxOptShift_def]
/-- Feasibility of `c⋆ = dpClip21BoxOptShift d τ`: `0 ≤ c⋆_j ≤ (b - a)_j` and
`‖c⋆‖ = τ ≤ 2 * τ` for `0 < d` and `0 ≤ τ`. -/
theorem dpClip21BoxOptShift_feasible {d : ℕ} (hd : 0 < d) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∀ j : Fin d, 0 ≤ dpClip21BoxOptShift d τ j ∧
      dpClip21BoxOptShift d τ j ≤ (dpClip21BoxUpper d τ - dpClip21BoxLower d τ) j) ∧
      ‖dpClip21BoxOptShift d τ‖ = τ ∧ ‖dpClip21BoxOptShift d τ‖ ≤ 2 * τ := by
  have hr : 0 ≤ dpClip21BoxRadius d τ := dpClip21BoxRadius_nonneg d hτ
  have hnorm : ‖dpClip21BoxOptShift d τ‖ = τ := by
    rw [dpClip21BoxOptShift_def, norm_neg, norm_dpClip21BoxLower hd hτ]
  refine ⟨fun j ↦ ?_, hnorm, by linarith⟩
  simp only [dpClip21BoxOptShift_apply, PiLp.sub_apply, dpClip21BoxUpper_apply,
    dpClip21BoxLower_apply]
  exact ⟨hr, by linarith⟩
private lemma normConst_div_eq_integral_div (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y y' : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxNormConst d τ s y / dpClip21BoxNormConst d τ s y' =
      dpClip21BoxIntegral d τ s y' / dpClip21BoxIntegral d τ s y := by
  rw [dpClip21BoxNormConst_def, dpClip21BoxNormConst_def]
  field_simp [(dpClip21BoxIntegral_pos d hτ s y).ne', (dpClip21BoxIntegral_pos d hτ s y').ne']
private lemma deltaC_optShift_eq_prod (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) =
      ∏ _j : Fin d, (dpClip21CoordIntegral (dpClip21BoxRadius d τ) s 0 /
        dpClip21CoordIntegral (dpClip21BoxRadius d τ) s (-dpClip21BoxRadius d τ)) := by
  rw [dpClip21BoxDeltaC_def, dpClip21BoxOptShift_def, add_neg_cancel,
    normConst_div_eq_integral_div d hτ s, dpClip21BoxIntegral_def, dpClip21BoxIntegral_def,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp
/-- Worst-case normalization ratio over `[a, b]`: for `0 < τ` and `y ∈ dpClip21BoxSet d τ`,
`C(y, s) / C(y', s) ≤ ΔC(s, c⋆)`. -/
theorem dpClip21BoxNormConst_div_le_optShift (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    {y y' : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dpClip21BoxSet d τ) :
    dpClip21BoxNormConst d τ s y / dpClip21BoxNormConst d τ s y' ≤
      dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [dpClip21BoxDeltaC_def, dpClip21BoxNormConst_def, dpClip21BoxIntegral_def]
  · rw [mem_dpClip21BoxSet_iff] at hy
    have hr_pos : 0 < dpClip21BoxRadius d τ := dpClip21BoxRadius_pos hd hτ
    rw [normConst_div_eq_integral_div d hτ s, deltaC_optShift_eq_prod d hτ s,
      dpClip21BoxIntegral_def, dpClip21BoxIntegral_def, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod₀ (fun j _ ↦ div_nonneg
      (dpClip21CoordIntegral_pos hr_pos s (y' j)).le
      (dpClip21CoordIntegral_pos hr_pos s (y j)).le) fun j _ ↦ ?_
    rw [div_le_div_iff₀ (dpClip21CoordIntegral_pos hr_pos s (y j))
      (dpClip21CoordIntegral_pos hr_pos s (-dpClip21BoxRadius d τ))]
    exact mul_le_mul (dpClip21CoordIntegral_le_zero hr_pos.le s (y' j))
      (dpClip21CoordIntegral_neg_radius_le hr_pos.le s (hy j))
      (dpClip21CoordIntegral_pos hr_pos s (-dpClip21BoxRadius d τ)).le
      (dpClip21CoordIntegral_pos hr_pos s 0).le
/-- Global optimality of `c⋆`: `dpClip21BoxOptShift d τ` maximizes `dpClip21BoxDeltaC d τ s c`
over all shifts `c` when `0 < τ`. -/
theorem dpClip21BoxDeltaC_le_optShift (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxDeltaC d τ s c ≤ dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) := by
  rw [dpClip21BoxDeltaC_def]
  refine dpClip21BoxNormConst_div_le_optShift d hτ s ?_
  rw [mem_dpClip21BoxSet_iff]; intro j; simp [abs_of_nonneg (dpClip21BoxRadius_nonneg d hτ.le)]
/-- Lower bound `1 ≤ ΔC(s, c⋆)` for `0 < τ`. -/
theorem one_le_dpClip21BoxDeltaC_optShift (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    1 ≤ dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) := by
  rw [show (1 : ℝ) = dpClip21BoxDeltaC d τ s 0 by
    rw [dpClip21BoxDeltaC_def, add_zero, div_self (dpClip21BoxNormConst_pos d hτ s _).ne']]
  exact dpClip21BoxDeltaC_le_optShift d hτ s 0
/-- Sharp upper bound `log ΔC(s, c⋆) ≤ min (d * log 2) (3 * τ ^ 2 / s ^ 2)` for `0 < d`,
`0 < τ`, and `0 < s`. -/
theorem log_dpClip21BoxDeltaC_optShift_le_min {d : ℕ} (hd : 0 < d) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) :
    Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) ≤
      min ((d : ℝ) * Real.log 2) (3 * τ ^ 2 / s ^ 2) := by
  set r : ℝ := dpClip21BoxRadius d τ
  have hr : 0 < r := dpClip21BoxRadius_pos hd hτ
  have hIn : 0 < dpClip21CoordIntegral r s (-r) := dpClip21CoordIntegral_pos hr s (-r)
  have hnn : 0 ≤ dpClip21CoordIntegral r s 0 / dpClip21CoordIntegral r s (-r) :=
    div_nonneg (dpClip21CoordIntegral_pos hr s 0).le hIn.le
  have hD : 0 < dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) :=
    lt_of_lt_of_le zero_lt_one (one_le_dpClip21BoxDeltaC_optShift d hτ s)
  have hprod : dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) =
      (dpClip21CoordIntegral r s 0 / dpClip21CoordIntegral r s (-r)) ^ d := by
    rw [deltaC_optShift_eq_prod d hτ s]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, r]
  refine le_min ?_ ?_
  · exact (Real.log_le_log hD <| hprod ▸ pow_le_pow_left₀ hnn
      ((div_le_iff₀ hIn).2 (coordIntegral_zero_le_two_mul hr.le s)) d).trans_eq (Real.log_pow 2 d)
  · refine (Real.log_le_log hD <| hprod ▸ (pow_le_pow_left₀ hnn ((div_le_iff₀ hIn).2
      (coordIntegral_zero_le_exp_mul hr.le s)) d).trans_eq ?_).trans_eq (Real.log_exp _)
    rw [← Real.exp_nat_mul]; congr 1
    rw [show r ^ 2 = τ ^ 2 / (d : ℝ) from sq_dpClip21BoxRadius d τ]
    field_simp [Nat.cast_ne_zero.2 hd.ne', hs.ne']

end BoxNormalization

section BoxMechanismMeasure

/-- Lebesgue reference measure restricted to `[a, b]` on `EuclideanSpace ℝ (Fin d)`. -/
def dpClip21BoxRefMeasure (d : ℕ) (τ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ volume.restrict
    (Set.Icc (-dpClip21BoxRadius d τ) (dpClip21BoxRadius d τ))).map (WithLp.toLp 2)
/-- Unfolding formula for `dpClip21BoxRefMeasure`. -/
theorem dpClip21BoxRefMeasure_def (d : ℕ) (τ : ℝ) :
    dpClip21BoxRefMeasure d τ = (Measure.pi fun _ : Fin d ↦
      volume.restrict (Set.Icc (-dpClip21BoxRadius d τ) (dpClip21BoxRadius d τ))).map
        (WithLp.toLp 2) := by rfl
private instance instIsFiniteMeasureRestrictIcc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
/-- `dpClip21BoxRefMeasure d τ` is a finite measure for every `d` and `τ`. -/
instance isFiniteMeasure_dpClip21BoxRefMeasure (d : ℕ) (τ : ℝ) :
    IsFiniteMeasure (dpClip21BoxRefMeasure d τ) := by
  rw [dpClip21BoxRefMeasure_def]; infer_instance
/-- Almost every point under `dpClip21BoxRefMeasure d τ` belongs to `dpClip21BoxSet d τ`. -/
theorem ae_mem_dpClip21BoxSet_dpClip21BoxRefMeasure (d : ℕ) (τ : ℝ) :
    ∀ᵐ x ∂dpClip21BoxRefMeasure d τ, x ∈ dpClip21BoxSet d τ := by
  rw [ae_iff]; change dpClip21BoxRefMeasure d τ (dpClip21BoxSet d τ)ᶜ = 0
  rw [dpClip21BoxRefMeasure_def, Measure.map_apply (WithLp.measurable_toLp 2 (Fin d → ℝ))
    (measurableSet_dpClip21BoxSet d τ).compl]
  set r := dpClip21BoxRadius d τ
  set μ1 : Measure ℝ := volume.restrict (Set.Icc (-r) r)
  set B : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Icc (-r) r
  have hpre : WithLp.toLp 2 ⁻¹' (dpClip21BoxSet d τ)ᶜ = Bᶜ := by
    rw [Set.preimage_compl, compl_inj_iff]; ext x
    simp only [dpClip21BoxSet_def, B, r, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi,
      Set.mem_Icc, abs_le]
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, Set.compl_eq_univ_sdiff, measure_sdiff (Set.subset_univ B) hBm.nullMeasurableSet
    (measure_ne_top (Measure.pi fun _ : Fin d ↦ μ1) B), Measure.pi_univ, Measure.pi_pi]
  have heq : (∏ _i : Fin d, μ1 Set.univ) = ∏ _i : Fin d, μ1 (Set.Icc (-r) r) :=
    Finset.prod_congr rfl fun _ _ ↦ by
      dsimp only [μ1]
      rw [Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Icc, Set.inter_self]
  rw [heq, tsub_self]
/-- Fubini factorization identity equating the `Fin d → ℝ` box integral to
`dpClip21BoxIntegral d τ s y`. -/
theorem integral_pi_Icc_exp_eq_dpClip21BoxIntegral (d : ℕ) (τ s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∫ x : Fin d → ℝ, Real.exp (-(∑ j : Fin d, (x j - y j) ^ 2) / s ^ 2) ∂
      Measure.pi (fun _ : Fin d ↦
        volume.restrict (Set.Icc (-dpClip21BoxRadius d τ) (dpClip21BoxRadius d τ)))) =
      dpClip21BoxIntegral d τ s y := by
  have hfn : (fun x : Fin d → ℝ ↦ Real.exp (-(∑ j : Fin d, (x j - y j) ^ 2) / s ^ 2)) =
      fun x : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-(x j - y j) ^ 2 / s ^ 2) := by
    ext x; rw [← Real.exp_sum]; congr 1; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfn, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : Fin d) (t : ℝ) ↦ Real.exp (-(t - y j) ^ 2 / s ^ 2)) (μ := fun _ : Fin d ↦
      volume.restrict (Set.Icc (-dpClip21BoxRadius d τ) (dpClip21BoxRadius d τ))),
    dpClip21BoxIntegral_def]; rfl
/-- Integral of `exp(-‖x - y‖^2 / s^2)` against `dpClip21BoxRefMeasure d τ` equals
`dpClip21BoxIntegral d τ s y`. -/
theorem integral_dpClip21BoxRefMeasure_exp (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (∫ x, Real.exp (-‖x - y‖ ^ 2 / s ^ 2) ∂dpClip21BoxRefMeasure d τ) =
      dpClip21BoxIntegral d τ s y := by
  rw [dpClip21BoxRefMeasure_def, integral_map (WithLp.measurable_toLp 2 (Fin d → ℝ)).aemeasurable
    (by fun_prop : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖x - y‖ ^ 2 / s ^ 2)) _)]
  have hcongr : (fun x : Fin d → ℝ ↦ Real.exp (-‖WithLp.toLp 2 x - y‖ ^ 2 / s ^ 2)) =
      fun x : Fin d → ℝ ↦ Real.exp (-(∑ j : Fin d, (x j - y j) ^ 2) / s ^ 2) := by
    ext x; congr 1; congr 1; congr 1; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hcongr, integral_pi_Icc_exp_eq_dpClip21BoxIntegral]
/-- Normalized bounded Gaussian density `C(y, s) * exp(-‖x - y‖^2 / s^2)` on `[a, b]`. -/
def dpClip21BoxDensity (d : ℕ) (τ s : ℝ) (y x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dpClip21BoxNormConst d τ s y * Real.exp (-‖x - y‖ ^ 2 / s ^ 2)
/-- Unfolding formula for `dpClip21BoxDensity`. -/
theorem dpClip21BoxDensity_def (d : ℕ) (τ s : ℝ) (y x : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxDensity d τ s y x =
      dpClip21BoxNormConst d τ s y * Real.exp (-‖x - y‖ ^ 2 / s ^ 2) := by rfl
/-- Strict positivity of `dpClip21BoxDensity` when `0 < τ`. -/
theorem dpClip21BoxDensity_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y x : EuclideanSpace ℝ (Fin d)) : 0 < dpClip21BoxDensity d τ s y x :=
  dpClip21BoxDensity_def d τ s y x ▸ mul_pos (dpClip21BoxNormConst_pos d hτ s y) (Real.exp_pos _)
/-- Joint continuity of `(y, x) ↦ dpClip21BoxDensity d τ s y x` when `0 < τ`. -/
theorem continuous_dpClip21BoxDensity_uncurry (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dpClip21BoxDensity d τ s p.1 p.2) := by
  have hc : Continuous (dpClip21BoxNormConst d τ s) :=
    funext (dpClip21BoxNormConst_def d τ s) ▸
      (continuous_dpClip21BoxIntegral d hτ.le s).inv₀ fun y ↦
        (dpClip21BoxIntegral_pos d hτ s y).ne'
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dpClip21BoxDensity d τ s p.1 p.2) =
      fun p ↦ dpClip21BoxNormConst d τ s p.1 * Real.exp (-‖p.2 - p.1‖ ^ 2 / s ^ 2) from
    funext fun p ↦ dpClip21BoxDensity_def d τ s p.1 p.2]
  exact (hc.comp continuous_fst).mul (by fun_prop)
/-- Bounded Gaussian probability measure on `[a, b] ⊆ EuclideanSpace ℝ (Fin d)`. -/
def dpClip21BoxMeasure (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (dpClip21BoxRefMeasure d τ).withDensity (fun x ↦ ENNReal.ofReal (dpClip21BoxDensity d τ s y x))
/-- Unfolding formula for `dpClip21BoxMeasure`. -/
theorem dpClip21BoxMeasure_def (d : ℕ) (τ s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    dpClip21BoxMeasure d τ s y = (dpClip21BoxRefMeasure d τ).withDensity
      (fun x ↦ ENNReal.ofReal (dpClip21BoxDensity d τ s y x)) := by rfl
/-- Measurability of the kernel `y ↦ dpClip21BoxMeasure d τ s y` when `0 < τ`. -/
theorem measurable_dpClip21BoxMeasure (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    Measurable (dpClip21BoxMeasure d τ s) :=
  funext (dpClip21BoxMeasure_def d τ s) ▸ MeasureTheory.measurable_withDensity
    (ENNReal.measurable_ofReal.comp (continuous_dpClip21BoxDensity_uncurry d hτ s).measurable)
/-- For `0 < τ`, `dpClip21BoxMeasure d τ s y` is a probability measure. -/
theorem isProbabilityMeasure_dpClip21BoxMeasure (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (dpClip21BoxMeasure d τ s y) := by
  refine ⟨?_⟩
  rw [dpClip21BoxMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hc : Continuous (dpClip21BoxDensity d τ s y) := by
    rw [funext (dpClip21BoxDensity_def d τ s y)]; fun_prop
  have hint : Integrable (dpClip21BoxDensity d τ s y) (dpClip21BoxRefMeasure d τ) := by
    refine Integrable.of_bound hc.aestronglyMeasurable
      (dpClip21BoxNormConst d τ s y) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (dpClip21BoxDensity_pos d hτ s y x).le, dpClip21BoxDensity_def]
    exact mul_le_of_le_one_right (dpClip21BoxNormConst_pos d hτ s y).le <| Real.exp_zero ▸
      Real.exp_le_exp.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (sq_nonneg s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ (dpClip21BoxDensity_pos d hτ s y x).le)]
  simp_rw [dpClip21BoxDensity_def]
  rw [integral_const_mul, integral_dpClip21BoxRefMeasure_exp, dpClip21BoxNormConst_def,
    inv_mul_cancel₀ (dpClip21BoxIntegral_pos d hτ s y).ne', ENNReal.ofReal_one]
/-- Equivalence between `log ΔC(s, c⋆) + 6 * τ ^ 2 / s ^ 2 ≤ ε'` and
`6 * τ ^ 2 / (ε' - log ΔC(s, c⋆)) ≤ s ^ 2` when `0 < s` and `log ΔC(s, c⋆) < ε'`. -/
theorem dpClip21Box_budget_iff_var_ge (d : ℕ) (τ : ℝ) {s ε' : ℝ} (hs : 0 < s)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) < ε') :
    Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) + 6 * τ ^ 2 / s ^ 2 ≤ ε' ↔
      6 * τ ^ 2 / (ε' - Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ))) ≤
        s ^ 2 := by
  set L := Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ))
  have hsub : 0 < ε' - L := sub_pos.2 hε'
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  refine ⟨fun h ↦ (div_le_iff₀ hsub).2 ?_, fun h ↦ ?_⟩
  · linarith [(div_le_iff₀ hs2).1 (by linarith : 6 * τ ^ 2 / s ^ 2 ≤ ε' - L)]
  · linarith [(div_le_iff₀ hs2).2 (by linarith [(div_le_iff₀ hsub).1 h] : 6 * τ ^ 2 ≤
      (ε' - L) * s ^ 2)]
/-- Pointwise density ratio upper bound on `dpClip21BoxSet d τ`:
`dpClip21BoxDensity d τ s y x ≤ exp ε' * dpClip21BoxDensity d τ s y' x`. -/
theorem dpClip21BoxDensity_le_exp_mul (d : ℕ) {τ s ε' : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {y y' x : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dpClip21BoxSet d τ)
    (hy' : y' ∈ dpClip21BoxSet d τ) (hx : x ∈ dpClip21BoxSet d τ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') :
    dpClip21BoxDensity d τ s y x ≤ Real.exp ε' * dpClip21BoxDensity d τ s y' x := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hC_pos : 0 < dpClip21BoxNormConst d τ s y' := dpClip21BoxNormConst_pos d hτ s y'
  have hD : 0 < dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ) :=
    lt_of_lt_of_le zero_lt_one (one_le_dpClip21BoxDeltaC_optShift d hτ s)
  set L := Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ))
  have hratio_C : dpClip21BoxNormConst d τ s y ≤
      Real.exp L * dpClip21BoxNormConst d τ s y' := by
    rw [Real.exp_log hD]
    exact (div_le_iff₀ hC_pos).1 (dpClip21BoxNormConst_div_le_optShift d hτ s hy)
  have hxy' : ‖x - y'‖ ≤ 2 * τ := (norm_sub_le x y').trans (by
    linarith [norm_le_of_mem_dpClip21BoxSet hτ.le hx, norm_le_of_mem_dpClip21BoxSet hτ.le hy'])
  have hdist_sq : ‖x - y'‖ ^ 2 - ‖x - y‖ ^ 2 ≤ 6 * τ ^ 2 := by
    nlinarith [(pow_le_pow_left₀ (norm_nonneg _) hxy' 2).trans_eq (by ring : (2 * τ) ^ 2 =
      4 * τ ^ 2), sq_nonneg ‖x - y‖, sq_nonneg τ]
  have hexp_ratio : Real.exp (-‖x - y‖ ^ 2 / s ^ 2) ≤
      Real.exp (6 * τ ^ 2 / s ^ 2) * Real.exp (-‖x - y'‖ ^ 2 / s ^ 2) := by
    rw [← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hs2.le)
  rw [dpClip21BoxDensity_def, dpClip21BoxDensity_def]
  exact (mul_le_mul hratio_C hexp_ratio (Real.exp_pos _).le (by positivity)).trans (by
    rw [show (Real.exp L * dpClip21BoxNormConst d τ s y') *
        (Real.exp (6 * τ ^ 2 / s ^ 2) * Real.exp (-‖x - y'‖ ^ 2 / s ^ 2)) =
      Real.exp (L + 6 * τ ^ 2 / s ^ 2) *
        (dpClip21BoxNormConst d τ s y' * Real.exp (-‖x - y'‖ ^ 2 / s ^ 2)) by
      rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hε') (by positivity))
/-- Pointwise density ratio lower bound on `dpClip21BoxSet d τ`:
`exp(-ε') * dpClip21BoxDensity d τ s y' x ≤ dpClip21BoxDensity d τ s y x`. -/
theorem exp_neg_mul_dpClip21BoxDensity_le (d : ℕ) {τ s ε' : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {y y' x : EuclideanSpace ℝ (Fin d)} (hy : y ∈ dpClip21BoxSet d τ)
    (hy' : y' ∈ dpClip21BoxSet d τ) (hx : x ∈ dpClip21BoxSet d τ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') :
    Real.exp (-ε') * dpClip21BoxDensity d τ s y' x ≤ dpClip21BoxDensity d τ s y x :=
  (mul_le_mul_of_nonneg_left (dpClip21BoxDensity_le_exp_mul d hτ hs hy' hy hx hε')
    (Real.exp_pos _).le).trans_eq (by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])

/-- Pure `(ε', 0)`-approximate indistinguishability between `dpClip21BoxMeasure d τ s y` and
`dpClip21BoxMeasure d τ s y'` for any centers `y, y' ∈ dpClip21BoxSet d τ`. -/
theorem isApproxIndistinguishable_dpClip21BoxMeasure (d : ℕ) {τ s ε' : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) {y y' : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ dpClip21BoxSet d τ) (hy' : y' ∈ dpClip21BoxSet d τ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') :
    InformationTheory.IsApproxIndistinguishable ε' 0
      (dpClip21BoxMeasure d τ s y) (dpClip21BoxMeasure d τ s y') := by
  have _ : IsProbabilityMeasure (dpClip21BoxMeasure d τ s y) :=
    isProbabilityMeasure_dpClip21BoxMeasure d hτ s y
  have _ : IsProbabilityMeasure (dpClip21BoxMeasure d τ s y') :=
    isProbabilityMeasure_dpClip21BoxMeasure d hτ s y'
  have hone : ∀ {u v : EuclideanSpace ℝ (Fin d)},
      u ∈ dpClip21BoxSet d τ → v ∈ dpClip21BoxSet d τ →
      ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
        (dpClip21BoxMeasure d τ s u).real E ≤
          Real.exp ε' * (dpClip21BoxMeasure d τ s v).real E := by
    intro u v hu hv E hE
    have _ : IsProbabilityMeasure (dpClip21BoxMeasure d τ s v) :=
      isProbabilityMeasure_dpClip21BoxMeasure d hτ s v
    have hle_meas : dpClip21BoxMeasure d τ s u E ≤
        ENNReal.ofReal (Real.exp ε') * dpClip21BoxMeasure d τ s v E := by
      rw [dpClip21BoxMeasure_def, dpClip21BoxMeasure_def, withDensity_apply _ hE,
        withDensity_apply _ hE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hE ?_
      filter_upwards [ae_mem_dpClip21BoxSet_dpClip21BoxRefMeasure d τ] with x hx _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg ε')]
      exact ENNReal.ofReal_le_ofReal (dpClip21BoxDensity_le_exp_mul d hτ hs hu hv hx hε')
    simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε')] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ E)) hle_meas
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro E hE; rw [InformationTheory.approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨hone hy hy' E hE, hone hy' hy E hE⟩
/-- Pure `ε'`-differential privacy of `dpClip21BoxMeasure` for queries into
`dpClip21BoxSet d τ`. -/
theorem isDifferentiallyPrivate_dpClip21BoxMeasure {Z : Type*} {n d : ℕ}
    {q : (Fin n → Z) → EuclideanSpace ℝ (Fin d)} {τ s ε' : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    (hq : ∀ S : Fin n → Z, q S ∈ dpClip21BoxSet d τ)
    (hε' : Real.log (dpClip21BoxDeltaC d τ s (dpClip21BoxOptShift d τ)) +
      6 * τ ^ 2 / s ^ 2 ≤ ε') :
    InformationTheory.IsDifferentiallyPrivate
      (fun S ↦ dpClip21BoxMeasure d τ s (q S)) ε' 0 := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  exact fun S S' _ ↦ isApproxIndistinguishable_dpClip21BoxMeasure d hτ hs (hq S) (hq S') hε'

end BoxMechanismMeasure

end Papers.arxiv_2305_18929
end
