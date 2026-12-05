module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Partha Pratim Roy, Molla
   Basir Ahamed, "Sharp bounds for second Hankel determinant of logarithmic coefficients for
   certain classes of univalent functions", arXiv:2305.12500, https://arxiv.org/abs/2305.12500v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.FeketeSzego
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Definitions, Logarithmic Coefficients, and Coefficient Bridges for `arXiv:2305.12500`

Defines the Sakaguchi classes $\mathcal{S}^*_S$ (`IsStarlikeSymmetricPoints`) and $\mathcal{K}_S$
(`IsConvexSymmetricPoints`) of starlike and convex functions with respect to symmetric points on
`Metric.ball (0 : ℂ) 1` using canonical `Complex.IsNormalizedAnalytic`, `Complex.IsSchwarzMap`,
`Complex.IsNormalizedCaratheodory`, `Complex.logCoeff`, and `Complex.logHankelDet` carriers, and
establishes:

- Equations `\eqref{Leq-1.1}` (`logCoeff_four`, `logCoeff_five`) and the nine-term Taylor formula
  for `logHankelDet f 2 2` (`main.tex:313`).
- The normalized Carathéodory / Schwarz-function subordination representations `\eqref{eq-2.1}`
  and `\eqref{eq-2.7}` for `IsStarlikeSymmetricPoints` and `IsConvexSymmetricPoints`.
- The coefficient extraction identities `\eqref{eq-2.2}` and `\eqref{eq-2.8}` expressing
  `a₂..a₅` in terms of `c₁..c₄` of the associated Schwarz map.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2305_12500

open Complex

/-! ### Higher-order logarithmic coefficients and `H_{2,2}(F_f / 2)` -/

section LogarithmicCoefficients

private lemma taylorCoeffZero_deriv_eq {f : ℂ → ℂ} (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hfac : ((n.factorial : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (((n + 1 : ℕ) : ℂ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hfac, hn1]

private lemma logCoeff_recurrence_one_to_five {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        (taylorCoeffZero f 3) ^ 2 / 2 - (taylorCoeffZero f 2) ^ 4 / 4) / 2 ∧
    logCoeff f 5 =
      (taylorCoeffZero f 6 - taylorCoeffZero f 2 * taylorCoeffZero f 5 -
        taylorCoeffZero f 3 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 * (taylorCoeffZero f 3) ^ 2 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 4 -
        (taylorCoeffZero f 2) ^ 3 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 5 / 5) / 2 := by
  let q : ℂ → ℂ := dslope f 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hq0 : q 0 = 1 := hf.dslope_zero
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hL_an : AnalyticAt ℂ L 0 :=
    analyticAt_const.mul (hq_an.clog (hq0.symm ▸ Complex.one_mem_slitPlane))
  have hexp_ev : (fun z ↦ Complex.exp (2 * L z)) =ᶠ[𝓝 (0 : ℂ)] q := by
    have hslit : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
      hq_an.continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (hq0.symm ▸ Complex.one_mem_slitPlane))
    filter_upwards [hslit] with z hz
    dsimp only [L]
    rw [show 2 * ((1 / 2 : ℂ) * Complex.log (q z)) = Complex.log (q z) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hrel : (fun z ↦ (2 * q z) * deriv L z) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hL_an.eventually_analyticAt, hexp_ev, hexp_ev.eventuallyEq_nhds]
      with z hLa hexp hev
    have h := ((hLa.differentiableAt.hasDerivAt.const_mul 2).cexp).deriv.symm.trans hev.deriv_eq
    rw [hexp] at h
    linear_combination h
  have hq_c : ∀ k : ℕ, taylorCoeffZero q k = taylorCoeffZero f (k + 1) := hf.taylorCoeffZero_dslope
  have h2q_an : AnalyticAt ℂ (fun z ↦ 2 * q z) 0 := analyticAt_const.mul hq_an
  have h2q_c : ∀ k : ℕ, taylorCoeffZero (fun z ↦ 2 * q z) k = 2 * taylorCoeffZero f (k + 1) :=
    fun k ↦ by
      rw [taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc,
        ← taylorCoeffZero_def, hq_c k]
  have hdL_an : AnalyticAt ℂ (deriv L) 0 := hL_an.deriv
  have hdL_c : ∀ k : ℕ, taylorCoeffZero (deriv L) k = ((k + 1 : ℕ) : ℂ) * logCoeff f (k + 1) :=
    fun k ↦ by
      rw [taylorCoeffZero_deriv_eq, logCoeff_def, taylorCoeffZero_def]
  have hstep : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
          (2 * taylorCoeffZero f (k + 1)) *
            (((n - k + 1 : ℕ) : ℂ) * logCoeff f (n - k + 1)) =
        ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) := by
    intro n
    have hmul := taylorCoeffZero_mul_of_analyticAt h2q_an hdL_an n
    have heq_n : taylorCoeffZero (fun z ↦ 2 * q z * deriv L z) n =
        taylorCoeffZero (deriv q) n := taylorCoeffZero_congr_nhds hrel n
    rw [heq_n, taylorCoeffZero_deriv_eq, hq_c (n + 1), show n + 1 + 1 = n + 2 by rfl] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2q_c k, hdL_c (n - k)]
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hg1 := hf.logCoeff_one_eq_taylorCoeffZero
  have hg2 := hf.logCoeff_two_eq_taylorCoeffZero
  have hg3 := hf.logCoeff_three
  have h3 := hstep 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h3
  simp only [ha1, hg1, hg2, hg3] at h3
  norm_num at h3
  have hg4 : logCoeff f 4 =
      (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        (taylorCoeffZero f 3) ^ 2 / 2 - (taylorCoeffZero f 2) ^ 4 / 4) / 2 := by
    linear_combination h3 / 8
  have h4 := hstep 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add] at h4
  simp only [ha1, hg1, hg2, hg3, hg4] at h4
  norm_num at h4
  have hg5 : logCoeff f 5 =
      (taylorCoeffZero f 6 - taylorCoeffZero f 2 * taylorCoeffZero f 5 -
        taylorCoeffZero f 3 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 * (taylorCoeffZero f 3) ^ 2 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 4 -
        (taylorCoeffZero f 2) ^ 3 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 5 / 5) / 2 := by
    linear_combination h4 / 10
  exact ⟨hg4, hg5⟩

/-- Fourth logarithmic coefficient `\gamma_4(f)` (`\eqref{Leq-1.1}`, `main.tex:304`) for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem logCoeff_four {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 =
      (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 3 -
        (taylorCoeffZero f 3) ^ 2 / 2 - (taylorCoeffZero f 2) ^ 4 / 4) / 2 :=
  (logCoeff_recurrence_one_to_five hf).1

/-- Fifth logarithmic coefficient `\gamma_5(f)` (`\eqref{Leq-1.1}`, `main.tex:304`) for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem logCoeff_five {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 5 =
      (taylorCoeffZero f 6 - taylorCoeffZero f 2 * taylorCoeffZero f 5 -
        taylorCoeffZero f 3 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 * (taylorCoeffZero f 3) ^ 2 +
        (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 4 -
        (taylorCoeffZero f 2) ^ 3 * taylorCoeffZero f 3 +
        (taylorCoeffZero f 2) ^ 5 / 5) / 2 :=
  (logCoeff_recurrence_one_to_five hf).2

/-- Closed-form expression `H_{2,2}(F_f / 2) = \gamma_2 \gamma_4 - \gamma_3^2`. -/
theorem logHankelDet_two_two (f : ℂ → ℂ) :
    logHankelDet f 2 2 = logCoeff f 2 * logCoeff f 4 - (logCoeff f 3) ^ 2 := by
  rw [logHankelDet_def, coeffHankelDet_two]

/-- Nine-term Taylor-coefficient expansion of `H_{2,2}(F_f / 2)` (`main.tex:313`) for
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem logHankelDet_two_two_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logHankelDet f 2 2 =
      (1 / 288 : ℂ) * ((taylorCoeffZero f 2) ^ 6 -
        6 * (taylorCoeffZero f 2) ^ 4 * taylorCoeffZero f 3 -
        12 * (taylorCoeffZero f 2) ^ 3 * taylorCoeffZero f 4 +
        72 * taylorCoeffZero f 2 * taylorCoeffZero f 3 * taylorCoeffZero f 4 +
        18 * (taylorCoeffZero f 2) ^ 2 * (taylorCoeffZero f 3) ^ 2 -
        36 * (taylorCoeffZero f 2) ^ 2 * taylorCoeffZero f 5 -
        36 * (taylorCoeffZero f 3) ^ 3 - 72 * (taylorCoeffZero f 4) ^ 2 +
        72 * taylorCoeffZero f 3 * taylorCoeffZero f 5) := by
  rw [logHankelDet_two_two, hf.logCoeff_two_eq_taylorCoeffZero, hf.logCoeff_three, logCoeff_four hf]
  ring

end LogarithmicCoefficients

/-! ### Symmetric-point classes `S^*_S` and `K_S` -/

section SymmetricPointClasses

/-- The normalized odd symmetric part `(f z - f (-z)) / 2` of `f : ℂ → ℂ`. -/
noncomputable def oddSymmPart (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f z - f (-z)) / 2

/-- Definitional formula for `oddSymmPart`. -/
theorem oddSymmPart_def (f : ℂ → ℂ) :
    oddSymmPart f = fun z ↦ (f z - f (-z)) / 2 := by ext z; rw [oddSymmPart]

/-- Pointwise evaluation formula for `oddSymmPart`. -/
@[simp, grind =]
theorem oddSymmPart_apply (f : ℂ → ℂ) (z : ℂ) :
    oddSymmPart f z = (f z - f (-z)) / 2 := by rw [oddSymmPart]

private lemma differentiableOn_neg_comp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (fun z ↦ f (-z)) (Metric.ball 0 1) :=
  hf.comp differentiableOn_id.neg fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hz

private lemma deriv_oddSymmPart_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (oddSymmPart f) z = (deriv f z + deriv f (-z)) / 2 := by
  have hz_mem : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hd1 : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hd2 : HasDerivAt (fun w : ℂ ↦ f (-w)) (deriv f (-z) * (-1)) z := by
    have hfd : HasDerivAt f (deriv f (-z)) (-z) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hz_mem)).hasDerivAt
    exact hfd.comp z (hasDerivAt_id' z).neg
  have hsub : HasDerivAt (oddSymmPart f) ((deriv f z - deriv f (-z) * (-1)) / 2) z :=
    (hd1.sub hd2).div_const 2
  rw [hsub.deriv]
  ring

/-- The odd symmetric part `(f z - f (-z)) / 2` of `f ∈ Complex.IsNormalizedAnalytic` also
belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_oddSymmPart {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (oddSymmPart f) := by
  refine isNormalizedAnalytic_iff.mpr ⟨?_, ?_, ?_⟩
  · exact (hf.differentiableOn.sub (differentiableOn_neg_comp hf.differentiableOn)).div_const 2
  · simp [oddSymmPart_apply]
  · rw [deriv_oddSymmPart_eq hf.differentiableOn (mem_ball_self one_pos), neg_zero, hf.deriv_zero]
    ring

/-- Taylor coefficients at `0` of `oddSymmPart f` (`a₂ₖ = 0`, `a₂ₖ₊₁ = a₂ₖ₊₁(f)`). -/
theorem taylorCoeffZero_oddSymmPart {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (oddSymmPart f) n =
      ((1 - (-1 : ℂ) ^ n) / 2) * taylorCoeffZero f n := by
  have hneg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k * taylorCoeffZero f k) * z ^ k) (f (-z)) := fun z hz ↦ by
    have hmz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    refine (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hmz).congr_fun fun k ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hodd_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (((1 - (-1 : ℂ) ^ k) / 2) * taylorCoeffZero f k) * z ^ k)
        (oddSymmPart f z) := fun z hz ↦ by
    have hpos := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz
    have hneg := hneg_sum z hz
    refine ((hpos.sub hneg).div_const 2).congr_fun fun k ↦ ?_
    ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hodd_sum n

/-- The normalized Sakaguchi starlike quotient `f'(z) / dslope (oddSymmPart f) 0 z`, extending
`2 z f'(z) / (f(z) - f(-z))` continuously by `1` at the origin. -/
noncomputable def starlikeSymmQuot (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv f z / dslope (oddSymmPart f) 0 z

/-- Definitional formula for `starlikeSymmQuot`. -/
theorem starlikeSymmQuot_def (f : ℂ → ℂ) :
    starlikeSymmQuot f = fun z ↦ deriv f z / dslope (oddSymmPart f) 0 z := by
  ext z
  rw [starlikeSymmQuot]

/-- Pointwise evaluation formula for `starlikeSymmQuot`. -/
@[simp, grind =]
theorem starlikeSymmQuot_apply (f : ℂ → ℂ) (z : ℂ) :
    starlikeSymmQuot f z = deriv f z / dslope (oddSymmPart f) 0 z := by
  rw [starlikeSymmQuot]

/-- Away from `0`, when `f 0 = 0`, `starlikeSymmQuot f z = 2 * z * deriv f z / (f z - f (-z))`. -/
theorem starlikeSymmQuot_eq_of_ne_zero {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    starlikeSymmQuot f z = 2 * (z * deriv f z / (f z - f (-z))) := by
  have h0 : oddSymmPart f 0 = 0 := by simp [oddSymmPart_apply]
  rw [starlikeSymmQuot_apply, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero,
    oddSymmPart_apply]
  by_cases hfz : f z - f (-z) = 0
  · simp [hfz]
  · field_simp [hz, hfz]

/-- For `f ∈ Complex.IsNormalizedAnalytic`, `starlikeSymmQuot f 0 = 1`. -/
theorem starlikeSymmQuot_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    starlikeSymmQuot f 0 = 1 := by
  rw [starlikeSymmQuot_apply, hf.deriv_zero, (isNormalizedAnalytic_oddSymmPart hf).dslope_zero,
    div_one]

/-- The class $\mathcal{S}^*_S$ of normalized functions starlike with respect to symmetric points
(`main.tex:275-278`): `f ∈ Complex.IsNormalizedAnalytic` with
`0 < (starlikeSymmQuot f z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsStarlikeSymmetricPoints (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (starlikeSymmQuot f z).re

/-- Definitional formula for `IsStarlikeSymmetricPoints`. -/
theorem isStarlikeSymmetricPoints_def {f : ℂ → ℂ} :
    IsStarlikeSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (starlikeSymmQuot f z).re :=
  Iff.rfl

/-- Characterization of `IsStarlikeSymmetricPoints`. -/
@[simp, grind =]
theorem isStarlikeSymmetricPoints_iff {f : ℂ → ℂ} :
    IsStarlikeSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (starlikeSymmQuot f z).re :=
  Iff.rfl

/-- Punctured-disc characterization matching `main.tex:277`:
`Re (z f'(z) / (f(z) - f(-z))) > 0` for all `z ∈ ball 0 1 \ {0}`. -/
theorem isStarlikeSymmetricPoints_iff_re_pos {f : ℂ → ℂ} :
    IsStarlikeSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (z * deriv f z / (f z - f (-z))).re := by
  refine ⟨fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz hz0 ↦ ?_⟩, fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hpos := hre z hz
    rw [starlikeSymmQuot_eq_of_ne_zero hz0, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      at hpos
    linarith
  · by_cases hz0 : z = 0
    · subst hz0
      rw [starlikeSymmQuot_zero hf, one_re]
      exact zero_lt_one
    · rw [starlikeSymmQuot_eq_of_ne_zero hz0, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
      have hpos := hre z hz hz0
      linarith

/-- Every function in `IsStarlikeSymmetricPoints` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsStarlikeSymmetricPoints.isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) : IsNormalizedAnalytic f := hf.1

/-- Nonvanishing of `dslope (oddSymmPart f) 0` on `Metric.ball (0 : ℂ) 1` for `f ∈ S^*_S`. -/
theorem IsStarlikeSymmetricPoints.dslope_oddSymmPart_ne_zero {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (oddSymmPart f) 0 z ≠ 0 := by
  intro h0
  have hpos := hf.2 z hz
  rw [starlikeSymmQuot_apply, h0, div_zero, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `f ∈ S^*_S`, `starlikeSymmQuot f` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem IsStarlikeSymmetricPoints.isNormalizedCaratheodory {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) : IsNormalizedCaratheodory (starlikeSymmQuot f) := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨?_, fun z hz ↦ (hf.2 z hz).le⟩, starlikeSymmQuot_zero hf.isNormalizedAnalytic⟩
  exact (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).div
    (isNormalizedAnalytic_oddSymmPart hf.isNormalizedAnalytic).differentiableOn_dslope
    fun z hz ↦ hf.dslope_oddSymmPart_ne_zero hz

/-- Subordination identity `\eqref{eq-2.1}` (`main.tex:342`): for `f ∈ S^*_S`, there exists
`ω ∈ Complex.IsSchwarzMap` with `1 - ω z ≠ 0` and
`2 z f'(z) / (f(z) - f(-z)) = (1 + ω z) / (1 - ω z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeSymmetricPoints.exists_schwarzMap_eq {f : ℂ → ℂ}
    (hf : IsStarlikeSymmetricPoints f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 - ω z ≠ 0 ∧ starlikeSymmQuot f z = (1 + ω z) / (1 - ω z) := by
  have hp := hf.isNormalizedCaratheodory
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  refine ⟨cayleySchwarzMap (starlikeSymmQuot f), isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩, fun z hz ↦ ?_⟩
  have h1ω : 1 - cayleySchwarzMap (starlikeSymmQuot f) z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
  exact ⟨h1ω, hp_eq z hz⟩

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `IsStarlikeSymmetricPoints`. -/
theorem IsStarlikeSymmetricPoints.congr {f₁ f₂ : ℂ → ℂ} (hf : IsStarlikeSymmetricPoints f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStarlikeSymmetricPoints f₂ := by
  rw [isStarlikeSymmetricPoints_iff_re_pos] at hf ⊢
  refine ⟨hf.1.congr heq, fun z hz hz0 ↦ ?_⟩
  have hmz : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  have hd_eq : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  rw [← hd_eq, ← heq hz, ← heq hmz]
  exact hf.2 z hz hz0

/-- The normalized Sakaguchi convex quotient `((z f'(z))') / ((oddSymmPart f)'(z))`, equal to
`2 (z f'(z))' / (f(z) - f(-z))'` throughout `Metric.ball (0 : ℂ) 1`. -/
noncomputable def convexSymmQuot (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun w ↦ w * deriv f w) z / deriv (oddSymmPart f) z

/-- Definitional formula for `convexSymmQuot`. -/
theorem convexSymmQuot_def (f : ℂ → ℂ) :
    convexSymmQuot f =
      fun z ↦ deriv (fun w ↦ w * deriv f w) z / deriv (oddSymmPart f) z := by
  ext z
  rw [convexSymmQuot]

/-- Pointwise evaluation formula for `convexSymmQuot`. -/
@[simp, grind =]
theorem convexSymmQuot_apply (f : ℂ → ℂ) (z : ℂ) :
    convexSymmQuot f z = deriv (fun w ↦ w * deriv f w) z / deriv (oddSymmPart f) z := by
  rw [convexSymmQuot]

/-- Exact equality `convexSymmQuot f z = 2 * (deriv (fun w ↦ w * deriv f w) z /
deriv (fun w ↦ f w - f (-w)) z)`. -/
theorem convexSymmQuot_eq (f : ℂ → ℂ) (z : ℂ) :
    convexSymmQuot f z =
      2 * (deriv (fun w ↦ w * deriv f w) z / deriv (fun w ↦ f w - f (-w)) z) := by
  have hodd_eq : oddSymmPart f = fun w ↦ (1 / 2 : ℂ) * (f w - f (-w)) := by
    ext w
    rw [oddSymmPart_apply]
    ring
  rw [convexSymmQuot_apply, hodd_eq, deriv_const_mul_field]
  ring

/-- At `z = 0`, for `f ∈ Complex.IsNormalizedAnalytic`, `convexSymmQuot f 0 = 1`. -/
theorem convexSymmQuot_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    convexSymmQuot f 0 = 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hd_prod : HasDerivAt (fun w ↦ w * deriv f w) (1 * deriv f 0 + 0 * deriv (deriv f) 0) 0 :=
    (hasDerivAt_id' (0 : ℂ)).fun_mul (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  have hodd_d : deriv (oddSymmPart f) 0 = 1 := (isNormalizedAnalytic_oddSymmPart hf).deriv_zero
  rw [convexSymmQuot_apply, hd_prod.deriv, hodd_d, hf.deriv_zero]
  norm_num

/-- The class $\mathcal{K}_S$ of normalized functions convex with respect to symmetric points
(`main.tex:280-283`): `f ∈ Complex.IsNormalizedAnalytic` with
`0 < (convexSymmQuot f z).re` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsConvexSymmetricPoints (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (convexSymmQuot f z).re

/-- Definitional formula for `IsConvexSymmetricPoints`. -/
theorem isConvexSymmetricPoints_def {f : ℂ → ℂ} :
    IsConvexSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (convexSymmQuot f z).re :=
  Iff.rfl

/-- Characterization of `IsConvexSymmetricPoints`. -/
@[simp, grind =]
theorem isConvexSymmetricPoints_iff {f : ℂ → ℂ} :
    IsConvexSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (convexSymmQuot f z).re :=
  Iff.rfl

/-- Equivalence with the literal unscaled Sakaguchi condition `main.tex:282`:
`Re ((z f'(z))' / (f(z) - f(-z))') > 0` for all `z ∈ ball 0 1`. -/
theorem isConvexSymmetricPoints_iff_re_pos {f : ℂ → ℂ} :
    IsConvexSymmetricPoints f ↔
      IsNormalizedAnalytic f ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          0 < (deriv (fun w ↦ w * deriv f w) z / deriv (fun w ↦ f w - f (-w)) z).re := by
  refine ⟨fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩, fun ⟨hf, hre⟩ ↦ ⟨hf, fun z hz ↦ ?_⟩⟩
  · have hpos := hre z hz
    rw [convexSymmQuot_eq, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hpos
    linarith
  · rw [convexSymmQuot_eq, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
    have hpos := hre z hz
    linarith

/-- Every function in `IsConvexSymmetricPoints` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsConvexSymmetricPoints.isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) : IsNormalizedAnalytic f := hf.1

/-- Nonvanishing of `deriv (oddSymmPart f)` on `Metric.ball (0 : ℂ) 1` for `f ∈ K_S`. -/
theorem IsConvexSymmetricPoints.deriv_oddSymmPart_ne_zero {f : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (oddSymmPart f) z ≠ 0 := by
  intro h0
  have hpos := hf.2 z hz
  rw [convexSymmQuot_apply, h0, div_zero, zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `f ∈ K_S`, `convexSymmQuot f` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem IsConvexSymmetricPoints.isNormalizedCaratheodory {f : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) : IsNormalizedCaratheodory (convexSymmQuot f) := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  have hfA := hf.isNormalizedAnalytic
  refine ⟨⟨?_, fun z hz ↦ (hf.2 z hz).le⟩, convexSymmQuot_zero hfA⟩
  have hnum : DifferentiableOn ℂ (fun w ↦ w * deriv f w) (Metric.ball 0 1) :=
    differentiableOn_id.mul (hfA.differentiableOn.deriv isOpen_ball)
  exact (hnum.deriv isOpen_ball).div
    ((isNormalizedAnalytic_oddSymmPart hfA).differentiableOn.deriv isOpen_ball)
    fun z hz ↦ hf.deriv_oddSymmPart_ne_zero hz

/-- Subordination identity `\eqref{eq-2.7}` (`main.tex:441`): for `f ∈ K_S`, there exists
`ω ∈ Complex.IsSchwarzMap` with `1 - ω z ≠ 0` and
`2 (z f'(z))' / (f(z) - f(-z))' = (1 + ω z) / (1 - ω z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsConvexSymmetricPoints.exists_schwarzMap_eq {f : ℂ → ℂ}
    (hf : IsConvexSymmetricPoints f) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 - ω z ≠ 0 ∧ convexSymmQuot f z = (1 + ω z) / (1 - ω z) := by
  have hp := hf.isNormalizedCaratheodory
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  refine ⟨cayleySchwarzMap (convexSymmQuot f), isSchwarzMap_iff.mpr
    ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)),
      hω0⟩, fun z hz ↦ ?_⟩
  have h1ω : 1 - cayleySchwarzMap (convexSymmQuot f) z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
  exact ⟨h1ω, hp_eq z hz⟩

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `IsConvexSymmetricPoints`. -/
theorem IsConvexSymmetricPoints.congr {f₁ f₂ : ℂ → ℂ} (hf : IsConvexSymmetricPoints f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsConvexSymmetricPoints f₂ := by
  rw [isConvexSymmetricPoints_iff] at hf ⊢
  refine ⟨hf.1.congr heq, fun z hz ↦ ?_⟩
  have hnhds : f₁ =ᶠ[𝓝 z] f₂ := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  have hprod : (fun w ↦ w * deriv f₁ w) =ᶠ[𝓝 z] fun w ↦ w * deriv f₂ w := by
    filter_upwards [hnhds.deriv] with w hw
    exact congrArg (w * ·) hw
  have hodd : oddSymmPart f₁ =ᶠ[𝓝 z] oddSymmPart f₂ := by
    have hmz : (-z) ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    have hnhds_neg := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmz)
    filter_upwards [hnhds, continuous_neg.continuousAt.eventually hnhds_neg] with w hw1 hw2
    simp only [oddSymmPart_apply, hw1, hw2]
  have heq_q : convexSymmQuot f₁ z = convexSymmQuot f₂ z := by
    simp only [convexSymmQuot_apply, hprod.deriv_eq, hodd.deriv_eq]
  rw [← heq_q]
  exact hf.2 z hz

end SymmetricPointClasses

/-! ### Coefficient bridges `\eqref{eq-2.2}` and `\eqref{eq-2.8}` -/

section CoefficientBridges

private lemma sum_range_two {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ k ∈ Finset.range 2, g k = g 0 + g 1 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_three {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ k ∈ Finset.range 3, g k = g 0 + g 1 + g 2 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_four {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ k ∈ Finset.range 4, g k = g 0 + g 1 + g 2 + g 3 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_five {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ k ∈ Finset.range 5, g k = g 0 + g 1 + g 2 + g 3 + g 4 := by
  simp [Finset.sum_range_succ]

/-- Coefficient bridge `\eqref{eq-2.2}` (`main.tex:347`) for `S^*_S`: if
`2 z f'(z) / (f(z) - f(-z)) = (1 + ω z) / (1 - ω z)` on `Metric.ball (0 : ℂ) 1`, then
`a₂..a₅` of `f` are expressed explicitly in terms of `c₁..c₄` of `ω`. -/
theorem starlikeSymm_coeffs_of_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - ω z ≠ 0 ∧ starlikeSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    taylorCoeffZero f 2 = taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 = taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2 ∧
      taylorCoeffZero f 4 =
        (1 / 2 : ℂ) * (taylorCoeffZero ω 3 + 3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          2 * (taylorCoeffZero ω 1) ^ 3) ∧
      taylorCoeffZero f 5 =
        (1 / 2 : ℂ) * (taylorCoeffZero ω 4 + 2 * (taylorCoeffZero ω 2) ^ 2 +
          5 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 2 +
          2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 + 2 * (taylorCoeffZero ω 1) ^ 4) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hodd := isNormalizedAnalytic_oddSymmPart hf
  let q : ℂ → ℂ := dslope (oddSymmPart f) 0
  have hq_an : AnalyticAt ℂ q 0 := hodd.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hdf_an : AnalyticAt ℂ (deriv f) 0 := hf_an.deriv
  have hrel : (fun z ↦ (1 - ω z) * deriv f z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 + ω z) * q z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hq_ne : q z ≠ 0 := by
      intro hqz
      obtain ⟨h1ω, hquot⟩ := heq z hz
      rw [starlikeSymmQuot_apply, show dslope (oddSymmPart f) 0 z = q z from rfl, hqz, div_zero]
        at hquot
      have h1pw : (1 + ω z : ℂ) = 0 := by
        have hm := congrArg (· * (1 - ω z)) hquot
        simpa [div_mul_cancel₀ _ h1ω] using hm.symm
      have hω1 : ω z = -1 := by linear_combination h1pw
      have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
      rw [hω1, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨h1ω, hquot⟩ := heq z hz
    rw [starlikeSymmQuot_apply] at hquot
    change deriv f z / q z = (1 + ω z) / (1 - ω z) at hquot
    calc (1 - ω z) * deriv f z = (1 - ω z) * ((deriv f z / q z) * q z) := by
          rw [div_mul_cancel₀ _ hq_ne]
      _ = (1 - ω z) * (((1 + ω z) / (1 - ω z)) * q z) := by rw [hquot]
      _ = (1 + ω z) * q z := by
          rw [← mul_assoc, mul_div_cancel₀ _ h1ω]
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hP_an : AnalyticAt ℂ (fun z ↦ 1 + ω z) 0 := analyticAt_const.add hω_an
  have hD_c0 : taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    simp [taylorCoeffZero_zero, hω.map_zero]
  have hP_c0 : taylorCoeffZero (fun z ↦ 1 + ω z) 0 = 1 := by
    simp [taylorCoeffZero_zero, hω.map_zero]
  have hD_c : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k :=
    fun k hk ↦ by simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
      iteratedDeriv_fun_neg]; ring
  have hP_c : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ 1 + ω z) k = taylorCoeffZero ω k :=
    fun k hk ↦ by simp only [taylorCoeffZero_def, iteratedDeriv_const_add hk]
  have hq_c : ∀ k : ℕ, taylorCoeffZero q k = taylorCoeffZero (oddSymmPart f) (k + 1) :=
    hodd.taylorCoeffZero_dslope
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [hq_c 0, taylorCoeffZero_oddSymmPart hf 1, taylorCoeffZero_one, hf.deriv_zero]
    norm_num
  have hq1 : taylorCoeffZero q 1 = 0 := by
    rw [hq_c 1, taylorCoeffZero_oddSymmPart hf 2]
    norm_num
  have hq2 : taylorCoeffZero q 2 = taylorCoeffZero f 3 := by
    rw [hq_c 2, taylorCoeffZero_oddSymmPart hf 3]
    norm_num
  have hq3 : taylorCoeffZero q 3 = 0 := by
    rw [hq_c 3, taylorCoeffZero_oddSymmPart hf 4]
    norm_num
  have hq4 : taylorCoeffZero q 4 = taylorCoeffZero f 5 := by
    rw [hq_c 4, taylorCoeffZero_oddSymmPart hf 5]
    norm_num
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hr21 : (2 - 1 : ℕ) = 1 := rfl
  have hr31 : (3 - 1 : ℕ) = 2 := rfl
  have hr32 : (3 - 2 : ℕ) = 1 := rfl
  have hr41 : (4 - 1 : ℕ) = 3 := rfl
  have hr42 : (4 - 2 : ℕ) = 2 := rfl
  have hr43 : (4 - 3 : ℕ) = 1 := rfl
  have heq_coeff : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z ↦ 1 - ω z) k * taylorCoeffZero (deriv f) (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z ↦ 1 + ω z) k * taylorCoeffZero q (n - k) := by
    intro n
    rw [← taylorCoeffZero_mul_of_analyticAt hD_an hdf_an n,
      ← taylorCoeffZero_mul_of_analyticAt hP_an hq_an n]
    exact taylorCoeffZero_congr_nhds hrel n
  have hs1 := heq_coeff 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, sum_range_two, sum_range_two] at hs1
  simp only [Nat.sub_zero, Nat.sub_self, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl,
    taylorCoeffZero_deriv_eq, ha1, hq0, hq1, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] at hs1
  have ha2 : taylorCoeffZero f 2 = taylorCoeffZero ω 1 := by linear_combination hs1 / 2
  have hs2 := heq_coeff 2
  rw [show (2 + 1 : ℕ) = 3 by rfl, sum_range_three, sum_range_three] at hs2
  simp only [Nat.sub_zero, Nat.sub_self, hr21, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl,
    hD_c 2 (by decide), hP_c 2 (by decide), taylorCoeffZero_deriv_eq, ha1, ha2, hq0, hq1, hq2,
    Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] at hs2
  have ha3 : taylorCoeffZero f 3 = taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2 := by
    linear_combination hs2 / 2
  have hs3 := heq_coeff 3
  rw [show (3 + 1 : ℕ) = 4 by rfl, sum_range_four, sum_range_four] at hs3
  simp only [Nat.sub_zero, Nat.sub_self, hr31, hr32, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl,
    hD_c 2 (by decide), hP_c 2 (by decide), hD_c 3 (by decide), hP_c 3 (by decide),
    taylorCoeffZero_deriv_eq, ha1, ha2, ha3, hq0, hq1, hq2, hq3, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.cast_one] at hs3
  have ha4 : taylorCoeffZero f 4 =
      (1 / 2 : ℂ) * (taylorCoeffZero ω 3 + 3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        2 * (taylorCoeffZero ω 1) ^ 3) := by
    linear_combination hs3 / 4
  have hs4 := heq_coeff 4
  rw [show (4 + 1 : ℕ) = 5 by rfl, sum_range_five, sum_range_five] at hs4
  simp only [Nat.sub_zero, Nat.sub_self, hr41, hr42, hr43, hD_c0, hP_c0, hD_c 1 le_rfl,
    hP_c 1 le_rfl, hD_c 2 (by decide), hP_c 2 (by decide), hD_c 3 (by decide),
    hP_c 3 (by decide), hD_c 4 (by decide), hP_c 4 (by decide), taylorCoeffZero_deriv_eq, ha1,
    ha2, ha3, ha4, hq0, hq1, hq2, hq3, hq4, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one] at hs4
  have ha5 : taylorCoeffZero f 5 =
      (1 / 2 : ℂ) * (taylorCoeffZero ω 4 + 2 * (taylorCoeffZero ω 2) ^ 2 +
        5 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 2 +
        2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 + 2 * (taylorCoeffZero ω 1) ^ 4) := by
    linear_combination hs4 / 4
  exact ⟨ha2, ha3, ha4, ha5⟩

/-- Coefficient bridge `\eqref{eq-2.8}` (`main.tex:446`) for `K_S`: if
`2 (z f'(z))' / (f(z) - f(-z))' = (1 + ω z) / (1 - ω z)` on `Metric.ball (0 : ℂ) 1`, then
`a₂..a₅` of `f` are expressed explicitly in terms of `c₁..c₄` of `ω`. -/
theorem convexSymm_coeffs_of_eq {f ω : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hω : IsSchwarzMap ω)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - ω z ≠ 0 ∧ convexSymmQuot f z = (1 + ω z) / (1 - ω z)) :
    taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero ω 1 ∧
      taylorCoeffZero f 3 = (1 / 3 : ℂ) * (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) ∧
      taylorCoeffZero f 4 =
        (1 / 8 : ℂ) * (taylorCoeffZero ω 3 + 3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
          2 * (taylorCoeffZero ω 1) ^ 3) ∧
      taylorCoeffZero f 5 =
        (1 / 10 : ℂ) * (taylorCoeffZero ω 4 + 2 * (taylorCoeffZero ω 2) ^ 2 +
          5 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 2 +
          2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 + 2 * (taylorCoeffZero ω 1) ^ 4) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hω_an : AnalyticAt ℂ ω 0 := hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  have hodd := isNormalizedAnalytic_oddSymmPart hf
  have hodd_an : AnalyticAt ℂ (oddSymmPart f) 0 :=
    hodd.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  let g : ℂ → ℂ := fun w ↦ w * deriv f w
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_id.mul hf_an.deriv
  have hdg_an : AnalyticAt ℂ (deriv g) 0 := hg_an.deriv
  have hdodd_an : AnalyticAt ℂ (deriv (oddSymmPart f)) 0 := hodd_an.deriv
  have hrel : (fun z ↦ (1 - ω z) * deriv g z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (1 + ω z) * deriv (oddSymmPart f) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hq_ne : deriv (oddSymmPart f) z ≠ 0 := by
      intro hqz
      obtain ⟨h1ω, hquot⟩ := heq z hz
      rw [convexSymmQuot_apply, hqz, div_zero] at hquot
      have h1pw : (1 + ω z : ℂ) = 0 := by
        have hm := congrArg (· * (1 - ω z)) hquot
        simpa [div_mul_cancel₀ _ h1ω] using hm.symm
      have hω1 : ω z = -1 := by linear_combination h1pw
      have hlt : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
      rw [hω1, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
    obtain ⟨h1ω, hquot⟩ := heq z hz
    rw [convexSymmQuot_apply] at hquot
    change deriv g z / deriv (oddSymmPart f) z = (1 + ω z) / (1 - ω z) at hquot
    calc (1 - ω z) * deriv g z = (1 - ω z) * ((deriv g z / deriv (oddSymmPart f) z) *
            deriv (oddSymmPart f) z) := by rw [div_mul_cancel₀ _ hq_ne]
      _ = (1 - ω z) * (((1 + ω z) / (1 - ω z)) * deriv (oddSymmPart f) z) := by rw [hquot]
      _ = (1 + ω z) * deriv (oddSymmPart f) z := by rw [← mul_assoc, mul_div_cancel₀ _ h1ω]
  have hD_an : AnalyticAt ℂ (fun z ↦ 1 - ω z) 0 := analyticAt_const.sub hω_an
  have hP_an : AnalyticAt ℂ (fun z ↦ 1 + ω z) 0 := analyticAt_const.add hω_an
  have hD_c0 : taylorCoeffZero (fun z ↦ 1 - ω z) 0 = 1 := by
    simp [taylorCoeffZero_zero, hω.map_zero]
  have hP_c0 : taylorCoeffZero (fun z ↦ 1 + ω z) 0 = 1 := by
    simp [taylorCoeffZero_zero, hω.map_zero]
  have hD_c : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ 1 - ω z) k = -taylorCoeffZero ω k :=
    fun k hk ↦ by simp only [taylorCoeffZero_def, sub_eq_add_neg, iteratedDeriv_const_add hk,
      iteratedDeriv_fun_neg]; ring
  have hP_c : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ 1 + ω z) k = taylorCoeffZero ω k :=
    fun k hk ↦ by simp only [taylorCoeffZero_def, iteratedDeriv_const_add hk]
  have hdg_c : ∀ k : ℕ,
      taylorCoeffZero (deriv g) k = (((k + 1 : ℕ) : ℂ) ^ 2) * taylorCoeffZero f (k + 1) :=
    fun k ↦ by
      rw [taylorCoeffZero_deriv_eq]
      dsimp only [g]
      rw [taylorCoeffZero_id_mul hf_an.deriv k, taylorCoeffZero_deriv_eq]
      ring
  have hdodd_c : ∀ k : ℕ,
      taylorCoeffZero (deriv (oddSymmPart f)) k =
        ((k + 1 : ℕ) : ℂ) * (((1 - (-1 : ℂ) ^ (k + 1)) / 2) * taylorCoeffZero f (k + 1)) :=
    fun k ↦ by rw [taylorCoeffZero_deriv_eq, taylorCoeffZero_oddSymmPart hf (k + 1)]
  have ha1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hr21 : (2 - 1 : ℕ) = 1 := rfl
  have hr31 : (3 - 1 : ℕ) = 2 := rfl
  have hr32 : (3 - 2 : ℕ) = 1 := rfl
  have hr41 : (4 - 1 : ℕ) = 3 := rfl
  have hr42 : (4 - 2 : ℕ) = 2 := rfl
  have hr43 : (4 - 3 : ℕ) = 1 := rfl
  have hm1 : (-1 : ℂ) ^ 1 = -1 := by norm_num
  have hm2 : (-1 : ℂ) ^ 2 = 1 := by norm_num
  have hm3 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  have hm4 : (-1 : ℂ) ^ 4 = 1 := by norm_num
  have hm5 : (-1 : ℂ) ^ 5 = -1 := by norm_num
  have heq_coeff : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z ↦ 1 - ω z) k * taylorCoeffZero (deriv g) (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          taylorCoeffZero (fun z ↦ 1 + ω z) k *
            taylorCoeffZero (deriv (oddSymmPart f)) (n - k) := by
    intro n
    rw [← taylorCoeffZero_mul_of_analyticAt hD_an hdg_an n,
      ← taylorCoeffZero_mul_of_analyticAt hP_an hdodd_an n]
    exact taylorCoeffZero_congr_nhds hrel n
  have hs1 := heq_coeff 1
  rw [show (1 + 1 : ℕ) = 2 by rfl, sum_range_two, sum_range_two] at hs1
  simp only [Nat.sub_zero, Nat.sub_self, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl, hdg_c,
    hdodd_c, ha1, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, hm1, hm2] at hs1
  have ha2 : taylorCoeffZero f 2 = (1 / 2 : ℂ) * taylorCoeffZero ω 1 := by
    linear_combination hs1 / 4
  have hs2 := heq_coeff 2
  rw [show (2 + 1 : ℕ) = 3 by rfl, sum_range_three, sum_range_three] at hs2
  simp only [Nat.sub_zero, Nat.sub_self, hr21, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl,
    hD_c 2 (by decide), hP_c 2 (by decide), hdg_c, hdodd_c, ha1, ha2, Nat.reduceAdd,
    Nat.cast_ofNat, Nat.cast_one, hm1, hm2, hm3] at hs2
  have ha3 : taylorCoeffZero f 3 =
      (1 / 3 : ℂ) * (taylorCoeffZero ω 2 + (taylorCoeffZero ω 1) ^ 2) := by
    linear_combination hs2 / 6
  have hs3 := heq_coeff 3
  rw [show (3 + 1 : ℕ) = 4 by rfl, sum_range_four, sum_range_four] at hs3
  simp only [Nat.sub_zero, Nat.sub_self, hr31, hr32, hD_c0, hP_c0, hD_c 1 le_rfl, hP_c 1 le_rfl,
    hD_c 2 (by decide), hP_c 2 (by decide), hD_c 3 (by decide), hP_c 3 (by decide), hdg_c, hdodd_c,
    ha1, ha2, ha3, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, hm1, hm2, hm3, hm4] at hs3
  have ha4 : taylorCoeffZero f 4 =
      (1 / 8 : ℂ) * (taylorCoeffZero ω 3 + 3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 +
        2 * (taylorCoeffZero ω 1) ^ 3) := by
    linear_combination hs3 / 16
  have hs4 := heq_coeff 4
  rw [show (4 + 1 : ℕ) = 5 by rfl, sum_range_five, sum_range_five] at hs4
  simp only [Nat.sub_zero, Nat.sub_self, hr41, hr42, hr43, hD_c0, hP_c0, hD_c 1 le_rfl,
    hP_c 1 le_rfl, hD_c 2 (by decide), hP_c 2 (by decide), hD_c 3 (by decide),
    hP_c 3 (by decide), hD_c 4 (by decide), hP_c 4 (by decide), hdg_c, hdodd_c, ha1, ha2, ha3,
    ha4, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, hm1, hm2, hm3, hm4, hm5] at hs4
  have ha5 : taylorCoeffZero f 5 =
      (1 / 10 : ℂ) * (taylorCoeffZero ω 4 + 2 * (taylorCoeffZero ω 2) ^ 2 +
        5 * (taylorCoeffZero ω 1) ^ 2 * taylorCoeffZero ω 2 +
        2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 + 2 * (taylorCoeffZero ω 1) ^ 4) := by
    linear_combination hs4 / 20
  exact ⟨ha2, ha3, ha4, ha5⟩

end CoefficientBridges

end Papers.arxiv_2305_12500
