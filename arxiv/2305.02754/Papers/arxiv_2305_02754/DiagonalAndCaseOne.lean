module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.AlzerIvady
public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.YangPolygamma
public import Papers.arxiv_2305_02754.AuxiliaryPolynomials

/-!
# Diagonal Log-Beta Estimate and Case 1 Analysis

Formalizes Lemma 2.3 (`f(x) > 0` on `(0, (√3 + 1) / 2)`), the normalized log-beta difference
function `F(x, y)` with its first partial derivatives `\partial_x F` and `\partial_y F`, and
Case 1 (`1 / 5 ≤ x ≤ 1 / 2`, `x ≤ y ≤ 1 - x`) of Tiehong Zhao and Miaokun Wang,
*A lower bound for the beta function* (`arXiv:2305.02754v1`), Section 2 and Section 3.

## Main declarations

- `diagLogBetaDiff`, `diagLogBetaDiff_def`, `diagLogBetaDiffDerivHalf`,
  `diagLogBetaDiffDerivHalf_def`: diagonal function
  `f(x) = log (Γ(x + 1)^2 / Γ(2x + 1)) - log (1 - 2x^2 / (1 + 2x))` and half-derivative
  `\hat{f}(x)` from Lemma 2.3.
- `hasDerivAt_diagLogBetaDiff`, `hasDerivAt_diagLogBetaDiffDerivHalf`,
  `diagLogBetaDiffDerivHalf_deriv_gt`, `strictMonoOn_diagLogBetaDiffDerivHalf`,
  `diagLogBetaDiff_pos`: proof that `f(x) > 0` for `0 < x < (√3 + 1) / 2`.
- `betaLowerDiff`, `betaLowerDiff_def`, `betaLowerDiff_eq_log_beta`,
  `hasDerivAt_betaLowerDiff_left`, `hasDerivAt_betaLowerDiff_right`: normalized log-beta
  difference `F(x, y)` (`\eqref{pr-1}`) and its partial derivatives (`\eqref{pr-2}`,
  `\eqref{pr-3}`).
- `betaLowerDiff_pos_case_one`: proof of `F(x, y) > 0` for `1 / 5 ≤ x ≤ 1 / 2` and
  `x ≤ y ≤ 1 - x`.

## Source correspondence

- `main.tex`:
  - Section 2, Lemma 2.3 (`\label{lm-3}`, lines 230–256): `diagLogBetaDiff`,
    `diagLogBetaDiffDerivHalf`, `hasDerivAt_diagLogBetaDiff`, `hasDerivAt_diagLogBetaDiffDerivHalf`,
    `diagLogBetaDiffDerivHalf_deriv_gt`, `diagLogBetaDiff_pos`.
  - Section 3 (`\label{pr-1}`–`\label{pr-3}`, lines 316–347): `betaLowerDiff`,
    `betaLowerDiff_eq_log_beta`, `hasDerivAt_betaLowerDiff_left`, `hasDerivAt_betaLowerDiff_right`,
    `betaLowerDiff_pos_case_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02754

open Filter Set
open scoped Topology

/-- Diagonal logarithmic beta difference function
`f(x) = log (Γ(x + 1)^2 / Γ(2x + 1)) - log (1 - 2x^2 / (1 + 2x))` from Lemma 2.3. -/
noncomputable def diagLogBetaDiff (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1) ^ 2 / Real.Gamma (2 * x + 1)) -
    Real.log (1 - 2 * x ^ 2 / (1 + 2 * x))

/-- Definitional unfolding of `diagLogBetaDiff`. -/
lemma diagLogBetaDiff_def (x : ℝ) :
    diagLogBetaDiff x =
      Real.log (Real.Gamma (x + 1) ^ 2 / Real.Gamma (2 * x + 1)) -
        Real.log (1 - 2 * x ^ 2 / (1 + 2 * x)) :=
  rfl

/-- Auxiliary half-derivative function
`\hat{f}(x) = ψ(x + 1) - ψ(2x + 1) + 2x(1 + x) / ((1 + 2x)(1 + 2x - 2x^2))` from Lemma 2.3. -/
noncomputable def diagLogBetaDiffDerivHalf (x : ℝ) : ℝ :=
  Real.digamma (x + 1) - Real.digamma (2 * x + 1) +
    2 * x * (1 + x) / ((1 + 2 * x) * (1 + 2 * x - 2 * x ^ 2))

/-- Definitional unfolding of `diagLogBetaDiffDerivHalf`. -/
lemma diagLogBetaDiffDerivHalf_def (x : ℝ) :
    diagLogBetaDiffDerivHalf x =
      Real.digamma (x + 1) - Real.digamma (2 * x + 1) +
        2 * x * (1 + x) / ((1 + 2 * x) * (1 + 2 * x - 2 * x ^ 2)) :=
  rfl

private lemma one_add_two_mul_sub_two_sq_pos {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    0 < 1 + 2 * x - 2 * x ^ 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : 2 * x - 1 < Real.sqrt 3 := by linarith
  have hsq_lt : (2 * x - 1) ^ 2 < 3 := by
    rcases le_total 0 (2 * x - 1) with hpos | hneg
    · nlinarith [Real.sqrt_nonneg 3]
    · nlinarith
  linarith

private lemma one_sub_two_sq_div_pos {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    0 < 1 - 2 * x ^ 2 / (1 + 2 * x) := by
  have h1 : 0 < 1 + 2 * x := by linarith
  have h2 := one_add_two_mul_sub_two_sq_pos hx0 hx1
  have heq : 1 - 2 * x ^ 2 / (1 + 2 * x) = (1 + 2 * x - 2 * x ^ 2) / (1 + 2 * x) := by
    field_simp [h1.ne']
  rw [heq]
  positivity

private lemma hasDerivAt_log_Gamma_linear {a b x : ℝ} (hab : 0 < a * x + b) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (a * t + b)))
      (a * Real.digamma (a * x + b)) x := by
  have hpole : ∀ m : ℕ, a * x + b ≠ -(m : ℝ) := by
    intro m; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp := (Real.hasDerivAt_log_Gamma hpole).comp x hd
  change HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (a * t + b)))
      (Real.digamma (a * x + b) * a) x at hcomp
  rwa [mul_comm] at hcomp

/-- First derivative `f'(x) = 2 \hat{f}(x)` on `[0, (√3 + 1) / 2)`. -/
theorem hasDerivAt_diagLogBetaDiff {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    HasDerivAt diagLogBetaDiff (2 * diagLogBetaDiffDerivHalf x) x := by
  have h12x : 0 < 1 + 2 * x := by linarith
  have hquad : 0 < 1 + 2 * x - 2 * x ^ 2 := one_add_two_mul_sub_two_sq_pos hx0 hx1
  have hlog_eq : ∀ᶠ t in 𝓝 x,
      diagLogBetaDiff t =
        2 * Real.log (Real.Gamma (1 * t + 1)) - Real.log (Real.Gamma (2 * t + 1)) -
          Real.log (1 - 2 * t ^ 2 / (1 + 2 * t)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -1 / 2 < x)] with t ht
    have ht0 : -1 / 2 < t := mem_Ioi.mp ht
    have hGt1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGt2 : 0 < Real.Gamma (2 * t + 1) := Real.Gamma_pos_of_pos (by linarith)
    dsimp only [diagLogBetaDiff]
    rw [one_mul, Real.log_div (pow_ne_zero 2 hGt1.ne') hGt2.ne', Real.log_pow]
    push_cast; ring
  have hd1 := (hasDerivAt_log_Gamma_linear (a := 1) (b := 1) (x := x) (by linarith)).const_mul 2
  have hd2 := hasDerivAt_log_Gamma_linear (a := 2) (b := 1) (x := x) (by linarith)
  have hd_rat : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t ^ 2 / (1 + 2 * t))
      (-(4 * x * (1 + x) / (1 + 2 * x) ^ 2)) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    refine ((hasDerivAt_const x (1 : ℝ)).sub (hnum.div hden h12x.ne')).congr_deriv ?_
    field_simp [h12x.ne']
    ring
  have hd3 := hd_rat.log (one_sub_two_sq_div_pos hx0 hx1).ne'
  have hsub := (hd1.sub hd2).sub hd3
  refine (hsub.congr_of_eventuallyEq
    (hlog_eq.mono fun t ht ↦ by dsimp only [Pi.sub_apply]; exact ht)).congr_deriv ?_
  dsimp only [diagLogBetaDiffDerivHalf]
  rw [one_mul, one_mul]
  have hrat_eq : 1 - 2 * x ^ 2 / (1 + 2 * x) = (1 + 2 * x - 2 * x ^ 2) / (1 + 2 * x) := by
    field_simp [h12x.ne']
  rw [hrat_eq]
  field_simp [h12x.ne', hquad.ne']
  ring

/-- Second-level derivative `\hat{f}'(x)` on `[0, (√3 + 1) / 2)`. -/
theorem hasDerivAt_diagLogBetaDiffDerivHalf {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    HasDerivAt diagLogBetaDiffDerivHalf
      (Real.polygamma 1 (x + 1) - 2 * Real.polygamma 1 (2 * x + 1) +
        2 * (1 + 2 * x + 2 * x ^ 2 + 8 * x ^ 3 + 4 * x ^ 4) /
          ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2)) x := by
  have h12x : 0 < 1 + 2 * x := by linarith
  have hquad : 0 < 1 + 2 * x - 2 * x ^ 2 := one_add_two_mul_sub_two_sq_pos hx0 hx1
  have hpg0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.digamma (t + 1)) (Real.polygamma 1 (x + 1)) x := by
    have hd := (Real.differentiableAt_polygamma 0
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        (x + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    rw [← Real.polygamma_succ, hpg0] at hd
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.digamma (t + 1))
        (Real.polygamma 1 (x + 1) * 1) x :=
      hd.comp x ((hasDerivAt_id' x).add_const (1 : ℝ))
    rwa [mul_one] at hcomp
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.digamma (2 * t + 1))
      (2 * Real.polygamma 1 (2 * x + 1)) x := by
    have hd := (Real.differentiableAt_polygamma 0
      (fun k : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) k] :
        (2 * x + 1) + (k : ℝ) ≠ 0))).hasDerivAt
    rw [← Real.polygamma_succ, hpg0] at hd
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.digamma (2 * t + 1))
        (Real.polygamma 1 (2 * x + 1) * 2) x :=
      hd.comp x hlin
    rwa [mul_comm] at hcomp
  have hd_rat : HasDerivAt (fun t : ℝ ↦ 2 * t * (1 + t) / ((1 + 2 * t) * (1 + 2 * t - 2 * t ^ 2)))
      (2 * (1 + 2 * x + 2 * x ^ 2 + 8 * x ^ 3 + 4 * x ^ 4) /
        ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2)) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t * (1 + t)) (2 + 4 * x) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
      refine (ha.mul hb).congr_deriv ?_
      ring
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + 2 * t) * (1 + 2 * t - 2 * t ^ 2))
        (2 * (1 + 2 * x - 2 * x ^ 2) + (1 + 2 * x) * (2 - 4 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
        simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t - 2 * t ^ 2) (2 - 4 * x) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact (ha.sub hsq).congr_deriv (by ring)
      exact ha.mul hb
    refine (hnum.div hden (mul_ne_zero h12x.ne' hquad.ne')).congr_deriv ?_
    field_simp [h12x.ne', hquad.ne']
    ring
  exact (hd1.sub hd2).add hd_rat

/-- Strict positivity of `\hat{f}'(x)` on `(0, (√3 + 1) / 2)` via Yang's rational trigamma
bounds `\mathcal{L}_x(x, 4/5) < \psi'(x + 1)` and `\psi'(2x + 1) < \mathcal{L}_x(2x, 2/5)`. -/
theorem diagLogBetaDiffDerivHalf_deriv_gt {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    0 < Real.polygamma 1 (x + 1) - 2 * Real.polygamma 1 (2 * x + 1) +
      2 * (1 + 2 * x + 2 * x ^ 2 + 8 * x ^ 3 + 4 * x ^ 4) /
        ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2) := by
  have h1 := Real.yangTrigammaApprox_four_fifths_lt_polygamma_one hx0
  have h2 := Real.polygamma_one_lt_yangTrigammaApprox_two_fifths (by linarith : 0 < 2 * x)
  rw [Real.yangTrigammaApprox_four_fifths] at h1
  rw [Real.yangTrigammaApprox_two_fifths] at h2
  have hd1 : 0 < 1 + 2 * x := by linarith
  have hd2 : 0 < 1 + 2 * x - 2 * x ^ 2 := one_add_two_mul_sub_two_sq_pos hx0.le hx1
  have hd3 : 0 < 17 + 15 * x + 15 * x ^ 2 := by positivity
  have hd4 : 0 < 11 + 36 * x + 36 * x ^ 2 := by positivity
  have hd5 : 0 < 11 + 15 * (2 * x) + 15 * (2 * x) ^ 2 := by positivity
  have hd6 : 0 < 5 + 18 * (2 * x) + 18 * (2 * x) ^ 2 := by positivity
  have hid :
      3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
          (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) -
        2 * (3 * (1 + 2 * (2 * x)) * (61 + 90 * (2 * x) + 90 * (2 * x) ^ 2) /
          (2 * (11 + 15 * (2 * x) + 15 * (2 * x) ^ 2) *
            (5 + 18 * (2 * x) + 18 * (2 * x) ^ 2))) +
        2 * (1 + 2 * x + 2 * x ^ 2 + 8 * x ^ 3 + 4 * x ^ 4) /
          ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2) =
      (5533 + 37994 * x + 92054 * x ^ 2 + 935456 * x ^ 3 + 11448028 * x ^ 4 +
        67479864 * x ^ 5 + 232646232 * x ^ 6 + 513934848 * x ^ 7 + 747879552 * x ^ 8 +
        717361920 * x ^ 9 + 442143360 * x ^ 10 + 158630400 * x ^ 11 + 18662400 * x ^ 12) /
      (2 * ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2 *
        (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2) *
        (11 + 30 * x + 60 * x ^ 2) * (5 + 36 * x + 72 * x ^ 2))) := by
    have hd5' : 0 < 11 + 30 * x + 60 * x ^ 2 := by positivity
    have hd6' : 0 < 5 + 36 * x + 72 * x ^ 2 := by positivity
    field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne', hd5.ne', hd6.ne', hd5'.ne', hd6'.ne']
    ring
  have hrat_pos :
      0 < 3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
          (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) -
        2 * (3 * (1 + 2 * (2 * x)) * (61 + 90 * (2 * x) + 90 * (2 * x) ^ 2) /
          (2 * (11 + 15 * (2 * x) + 15 * (2 * x) ^ 2) *
            (5 + 18 * (2 * x) + 18 * (2 * x) ^ 2))) +
        2 * (1 + 2 * x + 2 * x ^ 2 + 8 * x ^ 3 + 4 * x ^ 4) /
          ((1 + 2 * x) ^ 2 * (1 + 2 * x - 2 * x ^ 2) ^ 2) := by
    rw [hid]
    have hd5' : 0 < 11 + 30 * x + 60 * x ^ 2 := by positivity
    have hd6' : 0 < 5 + 36 * x + 72 * x ^ 2 := by positivity
    positivity
  linarith

/-- Strict monotonicity of `\hat{f}` on `[0, (√3 + 1) / 2)`. -/
theorem strictMonoOn_diagLogBetaDiffDerivHalf :
    StrictMonoOn diagLogBetaDiffDerivHalf (Ico 0 ((Real.sqrt 3 + 1) / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 ((Real.sqrt 3 + 1) / 2))
    (fun x hx ↦ (hasDerivAt_diagLogBetaDiffDerivHalf hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx ↦ ?_)
  rw [interior_Ico] at hx
  rw [(hasDerivAt_diagLogBetaDiffDerivHalf hx.1.le hx.2).deriv]
  exact diagLogBetaDiffDerivHalf_deriv_gt hx.1 hx.2

/-- **Lemma 2.3**: for all `0 < x < (√3 + 1) / 2`, `diagLogBetaDiff x > 0`. -/
theorem diagLogBetaDiff_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < (Real.sqrt 3 + 1) / 2) :
    0 < diagLogBetaDiff x := by
  have hsqrt : 0 < (Real.sqrt 3 + 1) / 2 := by positivity
  have hf_mono : StrictMonoOn diagLogBetaDiff (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht ↦
        (hasDerivAt_diagLogBetaDiff ht.1 (ht.2.trans_lt hx1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    rw [(hasDerivAt_diagLogBetaDiff ht.1.le (ht.2.trans hx1)).deriv]
    have hhat0 : diagLogBetaDiffDerivHalf 0 = 0 := by
      dsimp only [diagLogBetaDiffDerivHalf]; norm_num
    have hhat_pos : 0 < diagLogBetaDiffDerivHalf t := by
      rw [← hhat0]
      exact strictMonoOn_diagLogBetaDiffDerivHalf ⟨le_rfl, hsqrt⟩
        ⟨ht.1.le, ht.2.trans hx1⟩ ht.1
    positivity
  have hf0 : diagLogBetaDiff 0 = 0 := by
    dsimp only [diagLogBetaDiff]; norm_num
  rw [← hf0]
  exact hf_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0

/-- Normalized log-beta difference function
`F(x, y) = log(Γ(x + 1) Γ(y + 1) / Γ(x + y + 1)) - log(1 - 2xy / (x + y + 1))`
from Section 3 (`\eqref{pr-1}`). -/
noncomputable def betaLowerDiff (x y : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1)) -
    Real.log (1 - 2 * x * y / (x + y + 1))

/-- Definitional unfolding of `betaLowerDiff`. -/
lemma betaLowerDiff_def (x y : ℝ) :
    betaLowerDiff x y =
      Real.log (Real.Gamma (x + 1) * Real.Gamma (y + 1) / Real.Gamma (x + y + 1)) -
        Real.log (1 - 2 * x * y / (x + y + 1)) :=
  rfl

/-- Symmetry `F(x, y) = F(y, x)`. -/
lemma betaLowerDiff_comm (x y : ℝ) : betaLowerDiff x y = betaLowerDiff y x := by
  dsimp only [betaLowerDiff]
  have hxy : 2 * x * y = 2 * y * x := by ring
  rw [mul_comm (Real.Gamma (x + 1)), add_comm x y, hxy]

/-- Diagonal identity `F(x, x) = f(x)`. -/
lemma betaLowerDiff_diag (x : ℝ) : betaLowerDiff x x = diagLogBetaDiff x := by
  dsimp only [betaLowerDiff, diagLogBetaDiff]
  rw [← sq, ← two_mul]
  congr 3
  ring

/-- Equivalence of `betaLowerDiff x y` with
`log(x y B(x, y) / (x + y)) - log(1 - 2 x y / (x + y + 1))` for `x, y > 0`. -/
theorem betaLowerDiff_eq_log_beta {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    betaLowerDiff x y =
      Real.log (x * y * ProbabilityTheory.beta x y / (x + y)) -
        Real.log (1 - 2 * x * y / (x + y + 1)) := by
  have hxy : 0 < x + y := add_pos hx hy
  dsimp only [betaLowerDiff]
  congr 2
  rw [ProbabilityTheory.beta, Real.Gamma_add_one hx.ne', Real.Gamma_add_one hy.ne',
    Real.Gamma_add_one hxy.ne']
  field_simp [hx.ne', hy.ne', hxy.ne', (Real.Gamma_pos_of_pos hxy).ne']

private lemma one_add_sub_two_mul_pos {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hnot11 : ¬ (x = 1 ∧ y = 1)) :
    0 < 1 + x + y - 2 * x * y := by
  have h2 : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have hid : 1 + x + y - 2 * x * y = (1 - x * y) + x * (1 - y) + y := by ring
  rw [hid]
  have hxy_nonneg : 0 ≤ x * (1 - y) := mul_nonneg hx0 h2
  by_cases hx_eq : x = 1
  · subst hx_eq
    have hy_lt : y < 1 := lt_of_le_of_ne hy1 fun h ↦ hnot11 ⟨rfl, h⟩
    linarith
  · have hx_lt : x < 1 := lt_of_le_of_ne hx1 hx_eq
    have hxy_lt : x * y < 1 := by nlinarith
    linarith

/-- Partial derivative `\partial_x F(x, y)` (`\eqref{pr-2}`) for `x, y ≥ 0` with `(x, y) ≠ (1, 1)`
and `x ≤ 1, y ≤ 1`. -/
theorem hasDerivAt_betaLowerDiff_left {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hnot11 : ¬ (x = 1 ∧ y = 1)) :
    HasDerivAt (fun t : ℝ ↦ betaLowerDiff t y)
      (Real.digamma (x + 1) - Real.digamma (x + y + 1) +
        2 * y * (1 + y) / ((1 + x + y) * (1 + x + y - 2 * x * y))) x := by
  have hden1 : 0 < 1 + x + y := by linarith
  have hden2 : 0 < 1 + x + y - 2 * x * y := one_add_sub_two_mul_pos hx0 hx1 hy0 hy1 hnot11
  have hlog_eq : ∀ᶠ t in 𝓝 x,
      betaLowerDiff t y =
        Real.log (Real.Gamma (1 * t + 1)) + Real.log (Real.Gamma (y + 1)) -
          Real.log (Real.Gamma (1 * t + (y + 1))) -
          Real.log (1 - 2 * t * y / (t + y + 1)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -1 / 2 < x)] with t ht
    have ht0 : -1 / 2 < t := mem_Ioi.mp ht
    have hGt1 : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGy1 : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hGty1 : 0 < Real.Gamma (t + y + 1) := Real.Gamma_pos_of_pos (by linarith)
    dsimp only [betaLowerDiff]
    rw [one_mul, ← add_assoc, Real.log_div (mul_ne_zero hGt1.ne' hGy1.ne') hGty1.ne',
      Real.log_mul hGt1.ne' hGy1.ne']
  have hd1 := hasDerivAt_log_Gamma_linear (a := 1) (b := 1) (x := x) (by linarith)
  have hd2 := hasDerivAt_log_Gamma_linear (a := 1) (b := y + 1) (x := x) (by linarith)
  have hd_rat : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t * y / (t + y + 1))
      (-(2 * y * (1 + y) / (x + y + 1) ^ 2)) x := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t * y) (2 * y) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const y
    have hden : HasDerivAt (fun t : ℝ ↦ t + y + 1) 1 x := by
      simpa using ((hasDerivAt_id x).add_const y).add_const (1 : ℝ)
    refine ((hasDerivAt_const x (1 : ℝ)).sub (hnum.div hden (by linarith))).congr_deriv ?_
    field_simp [(by linarith : x + y + 1 ≠ 0)]
    ring
  have harg : 0 < 1 - 2 * x * y / (x + y + 1) := by
    have heq : 1 - 2 * x * y / (x + y + 1) = (1 + x + y - 2 * x * y) / (x + y + 1) := by
      field_simp [(by linarith : x + y + 1 ≠ 0)]; ring
    rw [heq]; positivity
  have hd3 := hd_rat.log harg.ne'
  have hsub := ((hd1.add_const (Real.log (Real.Gamma (y + 1)))).sub hd2).sub hd3
  refine (hsub.congr_of_eventuallyEq
    (hlog_eq.mono fun t ht ↦ by dsimp only [Pi.sub_apply]; exact ht)).congr_deriv ?_
  rw [one_mul, one_mul, ← add_assoc]
  have heq : 1 - 2 * x * y / (x + y + 1) = (1 + x + y - 2 * x * y) / (x + y + 1) := by
    field_simp [(by linarith : x + y + 1 ≠ 0)]; ring
  rw [heq]
  field_simp [(by linarith : x + y + 1 ≠ 0), hden1.ne', hden2.ne']
  ring

/-- Partial derivative `\partial_y F(x, y)` (`\eqref{pr-3}`) for `x, y ≥ 0` with `(x, y) ≠ (1, 1)`
and `x ≤ 1, y ≤ 1`. -/
theorem hasDerivAt_betaLowerDiff_right {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hnot11 : ¬ (x = 1 ∧ y = 1)) :
    HasDerivAt (fun t : ℝ ↦ betaLowerDiff x t)
      (Real.digamma (y + 1) - Real.digamma (x + y + 1) +
        2 * x * (1 + x) / ((1 + x + y) * (1 + x + y - 2 * x * y))) y := by
  have h := hasDerivAt_betaLowerDiff_left hy0 hy1 hx0 hx1 (fun h ↦ hnot11 ⟨h.2, h.1⟩)
  have hfn : (fun t : ℝ ↦ betaLowerDiff t x) = (fun t : ℝ ↦ betaLowerDiff x t) := by
    ext t; exact betaLowerDiff_comm t x
  rw [hfn] at h
  refine h.congr_deriv ?_
  have h1 : y + x + 1 = x + y + 1 := by ring
  have h2 : (1 + y + x) * (1 + y + x - 2 * y * x) =
      (1 + x + y) * (1 + x + y - 2 * x * y) := by ring
  rw [h1, h2]

/-- **Section 3, Case 1**: for `1 / 5 ≤ x ≤ 1 / 2` and `x ≤ y ≤ 1 - x`, `betaLowerDiff x y > 0`. -/
theorem betaLowerDiff_pos_case_one {x y : ℝ}
    (hx_lo : 1 / 5 ≤ x) (hx_hi : x ≤ 1 / 2) (hy_lo : x ≤ y) (hy_hi : y ≤ 1 - x) :
    0 < betaLowerDiff x y := by
  have hsqrt : (1 : ℝ) / 2 < (Real.sqrt 3 + 1) / 2 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hdiag : 0 < betaLowerDiff x x := by
    rw [betaLowerDiff_diag]
    exact diagLogBetaDiff_pos (by linarith) (hx_hi.trans_lt hsqrt)
  rcases hy_lo.eq_or_lt with rfl | hxy
  · exact hdiag
  · have hx_lt : x < 1 / 2 := by linarith
    have hy0 : 0 < y := by linarith
    have hy1 : y ≤ 1 := by linarith
    have hnot11 : ¬ (x = 1 ∧ y = 1) := by intro h; linarith [h.1]
    have hmono : StrictMonoOn (fun t : ℝ ↦ betaLowerDiff x t) (Icc x (1 - x)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x (1 - x))
        (fun t ht ↦ (hasDerivAt_betaLowerDiff_right (by linarith) (by linarith)
          (by linarith [ht.1]) (by linarith [ht.2]) (fun h ↦ by linarith [h.1])).continuousAt
          |>.continuousWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      rw [(hasDerivAt_betaLowerDiff_right (by linarith) (by linarith)
        (by linarith [ht.1]) (by linarith [ht.2]) (fun h ↦ by linarith [h.1])).deriv]
      have ht0 : 0 < t := by linarith [ht.1]
      have hxt : 0 < x + t := by linarith
      have hrec := Real.digamma_apply_add_one
        (fun m : ℕ ↦ (by linarith [Nat.cast_nonneg (α := ℝ) m] : t + x ≠ -(m : ℝ)))
      rw [show t + x + 1 = x + t + 1 by ring, show t + x = x + t by ring] at hrec
      have halz := Real.alzer_digamma_sub_gt 3 ht0 (s := x) ⟨by linarith, by linarith⟩
      rw [show t + x + (3 : ℕ) = x + t + 3 by push_cast; ring,
        show t + x = x + t by ring] at halz
      have hden_pos : 0 < 1 + x + t - 2 * x * t :=
        one_add_sub_two_mul_pos (by linarith) (by linarith) ht0.le (by linarith [ht.2])
          (fun h ↦ by linarith [h.1])
      have hcomb := case_one_alzer_rational_eq (by linarith : 0 < x) ht0 hden_pos.ne'
      have hQ := zhaoWangBigQ_pos ⟨hx_lo, hx_hi⟩ ⟨ht0.le, ht.2.le⟩
      have hprod_pos : 0 < (1 + x + t - 2 * x * t) *
          ((t + 1) * (x + t + 1) * ((t + 2) * (x + t + 2)) * ((t + 3) * (x + t + 3))) := by
        positivity
      have hfrac_pos : 0 < x * zhaoWangBigQ x t /
          ((1 + x + t - 2 * x * t) *
            ((t + 1) * (x + t + 1) * ((t + 2) * (x + t + 2)) * ((t + 3) * (x + t + 3)))) :=
        div_pos (mul_pos (by linarith) hQ) hprod_pos
      rw [hrec]
      linarith
    have hlt := hmono ⟨le_rfl, by linarith⟩ ⟨hy_lo, hy_hi⟩ hxy
    linarith

end Papers.arxiv_2305_02754
