module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Branch-Cut Roots and Critical Thresholds

This module formalizes Appendix A.1 (`\label{eq:BranchCutEquation}`–`\label{zc2}` and the
Lambert $W_{-1}$ threshold $\xi_2$) of `arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».branchCutLHS`: left-hand side
  $e^{-p^2 + \xi^2 / 4} + z(p + \xi / 2)$ of the branch-cut saddle equation.
* `Papers.«arxiv-2307.15041».xi1`, `Papers.«arxiv-2307.15041».xi2`: critical velocity
  thresholds $\xi_1 = \sqrt{8}$ and $\xi_2 \simeq 3.13395$ expressed via `Real.lambertWNeg`.
* `Papers.«arxiv-2307.15041».zCrit`, `Papers.«arxiv-2307.15041».zCrit1`,
  `Papers.«arxiv-2307.15041».zCrit2`: critical fugacity curves $z_c(\xi)$, $z_{c1}(\xi)$, and
  $z_{c2}(\xi)$.
* `Papers.«arxiv-2307.15041».branchRoot1`, `Papers.«arxiv-2307.15041».branchRoot2`,
  `Papers.«arxiv-2307.15041».branchRoot3`: canonical branch root selectors $p_1(z, \xi)$,
  $p_2(z, \xi)$, and $p_3(z, \xi)$ together with complete root counts, ordering, coalescences,
  and derivatives.

## Source correspondence

* Appendix A.1, L1216–1220 (`\eqref{eq:BranchCutEquation}`): `branchCutLHS`,
  `branchCutLHS_zero_pos`, `not_exists_branchCutLHS_zero`,
  `existsUnique_branchCutLHS_eq_zero_of_pos`, `branchCutLHS_eq_zero_iff_of_neg`.
* Appendix A.1, L1224–1242 (`\eqref{zc2}`): `xi1`, `zCrit`, `zCrit1`, `zCrit2`,
  `existsUnique_branchCutLHS_eq_zero_of_le_xi1`, `exists_three_roots_of_Ioo_zCrit1_zCrit2`,
  `zCrit1_lt_zCrit2`, `zCrit1_eq_zCrit2_at_xi1`.
* Appendix A.1, L1243–1250: `xi2`, `xi2_gt_xi1`, `xi2_bounds`, `zCrit_eq_zCrit2_iff`,
  `three_roots_with_pos_and_neg_of_gt_xi2`, `branchRoot1`, `branchRoot2`, `branchRoot3`.

## Formalization notes

* Appendix A.1, L1225–1230: at $z = 0$, the printed equation $e^{-p^2 + \xi^2 / 4} = 0$ has no
  real solutions (`not_exists_branchCutLHS_zero`), whereas the text states "For $z_c \le z \le 0$,
  there is always one positive zero"; and for $\xi > \xi_2$ (where $z_c < z_{c2}$), the interval
  $z \in (z_c, z_{c2})$ admits three roots $p_1 > 0 > p_2 > p_3 > -\xi / 2$
  (`three_roots_with_pos_and_neg_of_gt_xi2`), not a single positive zero.
-/

namespace Papers.arxiv_2307_15041

noncomputable section

open Filter Set
open scoped Topology

@[expose] public section AlgebraicDefs

/-! ### 1. Algebraic Definitions (Eqs. (A6)–(A8)) -/

/-- Left-hand side $e^{-p^2 + \xi^2 / 4} + z(p + \xi / 2)$ of the branch-cut equation. -/
def branchCutLHS (ξ z p : ℝ) : ℝ :=
  Real.exp (-p ^ 2 + ξ ^ 2 / 4) + z * (p + ξ / 2)

/-- Lower critical velocity threshold $\xi_1 = \sqrt{8}$ separating one-root and three-root
regimes for $z < 0$. -/
def xi1 : ℝ :=
  Real.sqrt 8

/-- Primary branch-point fugacity threshold $z_c(\xi) = -\frac{2}{\xi} e^{\xi^2 / 4}$. -/
def zCrit (ξ : ℝ) : ℝ :=
  -(2 / ξ) * Real.exp (ξ ^ 2 / 4)

/-- Lower turning-point fugacity threshold $z_{c1}(\xi)$ for $\xi > \xi_1$. -/
def zCrit1 (ξ : ℝ) : ℝ :=
  -(1 / 2) * Real.exp ((ξ * (ξ + Real.sqrt (ξ ^ 2 - 8)) + 4) / 8) *
    (ξ - Real.sqrt (ξ ^ 2 - 8))

/-- Upper turning-point fugacity threshold $z_{c2}(\xi)$ for $\xi > \xi_1$. -/
def zCrit2 (ξ : ℝ) : ℝ :=
  -(1 / 2) * Real.exp ((ξ * (ξ - Real.sqrt (ξ ^ 2 - 8)) + 4) / 8) *
    (ξ + Real.sqrt (ξ ^ 2 - 8))

/-- Upper critical velocity threshold $\xi_2$ where $z_c(\xi_2) = z_{c2}(\xi_2)$, expressed via
the lower real Lambert $W$ branch `Real.lambertWNeg`. -/
def xi2 : ℝ :=
  -2 * Real.sqrt (2 / (-2 * Real.lambertWNeg (-1 / (2 * Real.sqrt (Real.exp 1))) - 1)) *
    Real.lambertWNeg (-1 / (2 * Real.sqrt (Real.exp 1)))

/-- Canonical rightmost root $p_1(z, \xi)$ of the branch-cut saddle equation. -/
def branchRoot1 (ξ z : ℝ) : ℝ :=
  sSup {p : ℝ | branchCutLHS ξ z p = 0}

/-- Canonical middle root $p_2(z, \xi) \in [p_-, p_+]$ of the branch-cut saddle equation for
$\xi > \xi_1$ and $z_{c1}(\xi) \le z \le z_{c2}(\xi)$. -/
def branchRoot2 (ξ z : ℝ) : ℝ :=
  sSup {p : ℝ | branchCutLHS ξ z p = 0 ∧
    (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ≤ p ∧ p ≤ (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4}

/-- Canonical leftmost root $p_3(z, \xi) \in (-\xi / 2, p_-]$ of the branch-cut saddle equation for
$\xi > \xi_1$ and $z \le z_{c2}(\xi)$. -/
def branchRoot3 (ξ z : ℝ) : ℝ :=
  sInf {p : ℝ | branchCutLHS ξ z p = 0}

end AlgebraicDefs

public section Analysis

/-! ### 2. Boundary Cases (`z = 0`, `z > 0`) and Negative-`z` Reduction -/

/-- Unfolding identity for `branchCutLHS`. -/
theorem branchCutLHS_apply (ξ z p : ℝ) :
    branchCutLHS ξ z p = Real.exp (-p ^ 2 + ξ ^ 2 / 4) + z * (p + ξ / 2) := rfl

/-- Unfolding identity for `xi1`. -/
theorem xi1_def : xi1 = Real.sqrt 8 := rfl

/-- Unfolding identity for `zCrit`. -/
theorem zCrit_apply (ξ : ℝ) : zCrit ξ = -(2 / ξ) * Real.exp (ξ ^ 2 / 4) := rfl

/-- Unfolding identity for `zCrit1`. -/
theorem zCrit1_apply (ξ : ℝ) :
    zCrit1 ξ =
      -(1 / 2) * Real.exp ((ξ * (ξ + Real.sqrt (ξ ^ 2 - 8)) + 4) / 8) *
        (ξ - Real.sqrt (ξ ^ 2 - 8)) := rfl

/-- Unfolding identity for `zCrit2`. -/
theorem zCrit2_apply (ξ : ℝ) :
    zCrit2 ξ =
      -(1 / 2) * Real.exp ((ξ * (ξ - Real.sqrt (ξ ^ 2 - 8)) + 4) / 8) *
        (ξ + Real.sqrt (ξ ^ 2 - 8)) := rfl

/-- Unfolding identity for `xi2`. -/
theorem xi2_def :
    xi2 =
      -2 * Real.sqrt (2 / (-2 * Real.lambertWNeg (-1 / (2 * Real.sqrt (Real.exp 1))) - 1)) *
        Real.lambertWNeg (-1 / (2 * Real.sqrt (Real.exp 1))) := rfl

/-- At $z = 0$, `branchCutLHS` reduces to $e^{-p^2 + \xi^2 / 4} > 0$. -/
theorem branchCutLHS_zero_pos (ξ p : ℝ) : 0 < branchCutLHS ξ 0 p := by
  rw [branchCutLHS_apply]; simpa using Real.exp_pos (-p ^ 2 + ξ ^ 2 / 4)

/-- At $z = 0$, the branch-cut equation `branchCutLHS ξ 0 p = 0` admits no real roots. -/
theorem not_exists_branchCutLHS_zero (ξ : ℝ) : ¬ ∃ p : ℝ, branchCutLHS ξ 0 p = 0 :=
  fun ⟨p, hp⟩ ↦ (branchCutLHS_zero_pos ξ p).ne' hp

/-- For $z > 0$ and $p \ge -\xi / 2$, `branchCutLHS ξ z p` is strictly positive. -/
theorem branchCutLHS_pos_of_pos_of_le {ξ z p : ℝ} (hz : 0 < z) (hp : -ξ / 2 ≤ p) :
    0 < branchCutLHS ξ z p := by
  rw [branchCutLHS_apply]
  linarith [Real.exp_pos (-p ^ 2 + ξ ^ 2 / 4), mul_nonneg hz.le (by linarith : 0 ≤ p + ξ / 2)]

/-- Every real root of the branch-cut equation for $z > 0$ satisfies $p < -\xi / 2$. -/
theorem lt_neg_half_of_branchCutLHS_eq_zero_of_pos {ξ z p : ℝ} (hz : 0 < z)
    (hp : branchCutLHS ξ z p = 0) : p < -ξ / 2 := by
  by_contra hge; push Not at hge; linarith [branchCutLHS_pos_of_pos_of_le hz hge]

/-- For $\xi > 0$ and $z > 0$, `branchCutLHS ξ z` is strictly increasing on
$(-\infty, -\xi / 2]$. -/
theorem strictMonoOn_branchCutLHS_Iic {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    StrictMonoOn (branchCutLHS ξ z) (Iic (-ξ / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  rw [branchCutLHS_apply, branchCutLHS_apply]
  have hneg₂ : p₂ < 0 := by linarith [mem_Iic.mp hp₂]
  have hsq : p₂ ^ 2 < p₁ ^ 2 := by nlinarith
  have hexp := Real.exp_lt_exp.mpr (by linarith : -p₁ ^ 2 + ξ ^ 2 / 4 < -p₂ ^ 2 + ξ ^ 2 / 4)
  linarith [mul_lt_mul_of_pos_left (by linarith : p₁ + ξ / 2 < p₂ + ξ / 2) hz]

private lemma continuous_branchCutLHS (ξ z : ℝ) : Continuous (branchCutLHS ξ z) := by
  unfold branchCutLHS; fun_prop

/-- Unique real root of `branchCutLHS ξ z p = 0` in $(-\infty, -\xi / 2)$ for $\xi, z > 0$. -/
theorem existsUnique_branchCutLHS_eq_zero_of_pos {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    ∃! p : ℝ, branchCutLHS ξ z p = 0 := by
  set p₀ : ℝ := -ξ / 2 - (Real.exp (ξ ^ 2 / 4) + 1) / z
  have hp₀_lt : p₀ < -ξ / 2 := by
    have : 0 < (Real.exp (ξ ^ 2 / 4) + 1) / z := by positivity
    dsimp [p₀]; linarith
  have hp₀_val : branchCutLHS ξ z p₀ < 0 := by
    rw [branchCutLHS_apply]
    have hexp : Real.exp (-p₀ ^ 2 + ξ ^ 2 / 4) ≤ Real.exp (ξ ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p₀])
    have hlin : z * (p₀ + ξ / 2) = -(Real.exp (ξ ^ 2 / 4) + 1) := by
      dsimp [p₀]; field_simp [hz.ne']; ring
    linarith
  obtain ⟨p, hpIcc, hp⟩ := intermediate_value_Icc hp₀_lt.le
    (continuous_branchCutLHS ξ z).continuousOn
    ⟨hp₀_val.le, (branchCutLHS_pos_of_pos_of_le hz le_rfl).le⟩
  exact ⟨p, hp, fun q hq ↦ (strictMonoOn_branchCutLHS_Iic hξ hz).injOn
    (lt_neg_half_of_branchCutLHS_eq_zero_of_pos hz hq).le hpIcc.2 (hq.trans hp.symm)⟩

/-- Every real root of the branch-cut equation for $z < 0$ satisfies $p > -\xi / 2$. -/
theorem neg_half_lt_of_branchCutLHS_eq_zero_of_neg {ξ z p : ℝ} (hz : z < 0)
    (hp : branchCutLHS ξ z p = 0) : -ξ / 2 < p := by
  rw [branchCutLHS_apply] at hp
  have hmul : 0 < (-z) * (p + ξ / 2) := by linarith [Real.exp_pos (-p ^ 2 + ξ ^ 2 / 4)]
  linarith [(mul_pos_iff_of_pos_left (neg_pos.mpr hz)).mp hmul]

/-- For $z < 0$, real roots of the branch-cut equation are characterized by $p > -\xi / 2$ and
$-z = e^{-p^2 + \xi^2 / 4} / (p + \xi / 2)$. -/
theorem branchCutLHS_eq_zero_iff_of_neg {ξ z p : ℝ} (hz : z < 0) :
    branchCutLHS ξ z p = 0 ↔ -ξ / 2 < p ∧ -z = Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) := by
  refine ⟨fun hp ↦ ?_, fun ⟨hgt, heq⟩ ↦ ?_⟩
  · have hgt := neg_half_lt_of_branchCutLHS_eq_zero_of_neg hz hp
    rw [branchCutLHS_apply] at hp
    exact ⟨hgt, (eq_div_iff (by linarith)).mpr (by linarith)⟩
  · rw [eq_div_iff (by linarith)] at heq; rw [branchCutLHS_apply]; linarith

/-! ### 3. Derivative, Asymptotics, and Turning Points of the Profile Function -/

private def branchProfile (ξ p : ℝ) : ℝ := Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2)
private def turningMinus (ξ : ℝ) : ℝ := (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4
private def turningPlus (ξ : ℝ) : ℝ := (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4

private lemma neg_branchProfile_eq_of_root {ξ z p : ℝ} (hp : p ≠ -ξ / 2)
    (hroot : branchCutLHS ξ z p = 0) : -branchProfile ξ p = z := by
  have hden : p + ξ / 2 ≠ 0 := fun h ↦ hp (by linarith)
  dsimp [branchProfile]; rw [← neg_div, div_eq_iff hden]; rw [branchCutLHS_apply] at hroot; linarith

/-- Exact derivative of the profile function $p \mapsto e^{-p^2 + \xi^2 / 4} / (p + \xi / 2)$
for $p \neq -\xi / 2$. -/
theorem hasDerivAt_branchCutProfile {ξ p : ℝ} (hp : p ≠ -ξ / 2) :
    HasDerivAt (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2))
      (-(2 * p ^ 2 + ξ * p + 1) * Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) ^ 2) p := by
  have hden : p + ξ / 2 ≠ 0 := fun h ↦ hp (by linarith)
  have hpoly : HasDerivAt (fun t ↦ -t ^ 2 + ξ ^ 2 / 4) (-2 * p) p := by
    simpa using (((hasDerivAt_id p).pow 2).neg).add_const (ξ ^ 2 / 4)
  have hexp : HasDerivAt (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4))
      (Real.exp (-p ^ 2 + ξ ^ 2 / 4) * (-2 * p)) p := (Real.hasDerivAt_exp _).comp p hpoly
  have hlin : HasDerivAt (fun t ↦ t + ξ / 2) 1 p := by
    simpa using (hasDerivAt_id p).add_const (ξ / 2)
  refine (hexp.div hlin hden).congr_deriv ?_
  field_simp [hden]; ring

private lemma hasStrictDerivAt_neg_branchProfile {ξ p : ℝ} (hp : p ≠ -ξ / 2) :
    HasStrictDerivAt (fun t ↦ -branchProfile ξ t)
      ((2 * p ^ 2 + ξ * p + 1) * Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) ^ 2) p := by
  have hden : p + ξ / 2 ≠ 0 := fun h ↦ hp (by linarith)
  have hpoly : HasStrictDerivAt (fun t ↦ -t ^ 2 + ξ ^ 2 / 4) (-2 * p) p := by
    simpa using (((hasStrictDerivAt_id p).pow 2).neg).add_const (ξ ^ 2 / 4)
  have hexp : HasStrictDerivAt (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4))
      (Real.exp (-p ^ 2 + ξ ^ 2 / 4) * (-2 * p)) p :=
    (Real.hasStrictDerivAt_exp _).comp p hpoly
  have hlin : HasStrictDerivAt (fun t ↦ t + ξ / 2) 1 p := by
    simpa using (hasStrictDerivAt_id p).add_const (ξ / 2)
  refine (hexp.div hlin hden).neg.congr_deriv ?_
  field_simp [hden]; ring

private lemma continuousOn_branchProfile (ξ : ℝ) : ContinuousOn (branchProfile ξ) (Ioi (-ξ / 2)) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hp ↦ by linarith [mem_Ioi.mp hp]

/-- Value of the profile function at $p = 0$ equals $-z_c(\xi)$. -/
theorem branchCutProfile_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    Real.exp (-0 ^ 2 + ξ ^ 2 / 4) / (0 + ξ / 2) = -zCrit ξ := by
  rw [zCrit_apply]; simp only [zero_pow two_ne_zero, neg_zero, zero_add]
  field_simp [hξ]

/-- Right-hand blowup of the profile function as $p \to (-\xi / 2)^+$ for $\xi > 0$. -/
theorem tendsto_branchCutProfile_nhdsGT_neg_half {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun p ↦ Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2)) (𝓝[>] (-ξ / 2)) atTop := by
  rw [tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hmin : 0 < min (ξ / 2) B⁻¹ := lt_min (by positivity) (inv_pos.mpr hB)
  filter_upwards [Ioo_mem_nhdsGT (show -ξ / 2 < -ξ / 2 + min (ξ / 2) B⁻¹ by linarith)]
    with p hp
  have hp0 : p < 0 := by linarith [hp.2, min_le_left (ξ / 2) B⁻¹]
  have hp_den_pos : 0 < p + ξ / 2 := by linarith [hp.1]
  have hsq : p ^ 2 < (ξ / 2) ^ 2 := sq_lt_sq' (by linarith [hp.1]) (by linarith)
  have hgt : 1 / (p + ξ / 2) < branchProfile ξ p :=
    div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr (by linarith)) hp_den_pos
  have hinv : B < 1 / (p + ξ / 2) := by
    rw [one_div, ← inv_inv B]
    exact (inv_lt_inv₀ (inv_pos.mpr hB) hp_den_pos).mpr
      (by linarith [hp.2, min_le_right (ξ / 2) B⁻¹])
  change M ≤ branchProfile ξ p; linarith [le_max_left M 1]

/-- Decay of the profile function to $0$ as $p \to +\infty$. -/
theorem tendsto_branchCutProfile_atTop (ξ : ℝ) :
    Tendsto (fun p ↦ Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set C : ℝ := Real.exp (ξ ^ 2 / 4)
  refine ⟨max (-ξ / 2 + 1) (C / ε - ξ / 2 + 1), fun p hp ↦ ?_⟩
  have hp1 : -ξ / 2 < p := by linarith [le_max_left (-ξ / 2 + 1) (C / ε - ξ / 2 + 1)]
  have hp2 : C / ε < p + ξ / 2 := by linarith [le_max_right (-ξ / 2 + 1) (C / ε - ξ / 2 + 1)]
  have hden : 0 < p + ξ / 2 := by linarith
  have hle : branchProfile ξ p ≤ C / (p + ξ / 2) :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])) hden.le
  have hlt : C / (p + ξ / 2) < ε := (div_lt_iff₀ hden).mpr (by linarith [(div_lt_iff₀ hε).mp hp2])
  have hpos : 0 < branchProfile ξ p := div_pos (Real.exp_pos _) hden
  change |branchProfile ξ p - 0| < ε
  rw [sub_zero, abs_of_pos hpos]; exact hle.trans_lt hlt

/-- Positivity of $\xi_1 = \sqrt{8}$. -/
theorem xi1_pos : 0 < xi1 := Real.sqrt_pos.mpr (by norm_num)

/-- Square identity $\xi_1^2 = 8$. -/
theorem xi1_sq : xi1 ^ 2 = 8 := Real.sq_sqrt (by norm_num)

/-- Negativity of $z_c(\xi)$ for $\xi > 0$. -/
theorem zCrit_neg {ξ : ℝ} (hξ : 0 < ξ) : zCrit ξ < 0 := by
  rw [zCrit_apply]; have h1 : 0 < 2 / ξ := div_pos zero_lt_two hξ
  have h2 : 0 < Real.exp (ξ ^ 2 / 4) := Real.exp_pos _; nlinarith

private lemma sqrt_eight_eq_two_mul_sqrt_two : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Value of $z_{c1}$ at the critical threshold $\xi_1 = \sqrt{8}$. -/
theorem zCrit1_xi1 : zCrit1 xi1 = -Real.exp (3 / 2) * Real.sqrt 2 := by
  rw [zCrit1_apply, xi1_sq]; simp only [sub_self, Real.sqrt_zero, add_zero, sub_zero]
  rw [← sq, xi1_sq, show (8 + 4 : ℝ) / 8 = 3 / 2 by norm_num, xi1_def,
    sqrt_eight_eq_two_mul_sqrt_two]
  ring

/-- Value of $z_{c2}$ at the critical threshold $\xi_1 = \sqrt{8}$. -/
theorem zCrit2_xi1 : zCrit2 xi1 = -Real.exp (3 / 2) * Real.sqrt 2 := by
  rw [zCrit2_apply, xi1_sq]; simp only [sub_self, Real.sqrt_zero, add_zero, sub_zero]
  rw [← sq, xi1_sq, show (8 + 4 : ℝ) / 8 = 3 / 2 by norm_num, xi1_def,
    sqrt_eight_eq_two_mul_sqrt_two]
  ring

/-- Coincidence $z_{c1}(\xi_1) = z_{c2}(\xi_1)$ at $\xi = \xi_1$. -/
theorem zCrit1_eq_zCrit2_at_xi1 : zCrit1 xi1 = zCrit2 xi1 := zCrit1_xi1.trans zCrit2_xi1.symm

private lemma eight_lt_sq_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) : 8 < ξ ^ 2 :=
  xi1_sq.symm.trans_lt (sq_lt_sq' (by linarith [xi1_pos]) hξ)

private lemma quad_factor_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) (p : ℝ) :
    2 * p ^ 2 + ξ * p + 1 = 2 * (p - turningMinus ξ) * (p - turningPlus ξ) := by
  have hξsq := eight_lt_sq_of_gt_xi1 hξ
  have hs_sq : Real.sqrt (ξ ^ 2 - 8) ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  dsimp [turningMinus, turningPlus]; linear_combination (1 / 8 : ℝ) * hs_sq

/-- For $\xi > \xi_1$, the turning points $p_- = (-\xi - \sqrt{\xi^2 - 8})/4$ and
$p_+ = (-\xi + \sqrt{\xi^2 - 8})/4$ satisfy $-\xi / 2 < p_- < p_+ < 0$. -/
theorem turningPoints_ordered {ξ : ℝ} (hξ : xi1 < ξ) :
    -ξ / 2 < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 < (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < 0 := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hξsq := eight_lt_sq_of_gt_xi1 hξ
  have hs_pos : 0 < Real.sqrt (ξ ^ 2 - 8) := Real.sqrt_pos.mpr (by linarith)
  have hs_lt : Real.sqrt (ξ ^ 2 - 8) < ξ :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq (Real.sqrt_sq hξ0.le)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- At $p_+ = (-\xi + \sqrt{\xi^2 - 8}) / 4$, the profile function equals $-z_{c1}(\xi)$. -/
theorem branchCutProfile_turningPlus {ξ : ℝ} (hξ : xi1 < ξ) :
    let p := (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4
    Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) = -zCrit1 ξ := by
  intro p; have hξsq := eight_lt_sq_of_gt_xi1 hξ
  set s : ℝ := Real.sqrt (ξ ^ 2 - 8)
  have hs_sq : s ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hxs_pos : 0 < ξ + s := by linarith [xi1_pos.trans hξ, Real.sqrt_nonneg (ξ ^ 2 - 8)]
  have hexp_eq : -p ^ 2 + ξ ^ 2 / 4 = (ξ * (ξ + s) + 4) / 8 := by
    dsimp [p]; linear_combination -(1 / 16 : ℝ) * hs_sq
  have hden_eq : p + ξ / 2 = (ξ + s) / 4 := by dsimp [p]; ring
  rw [hexp_eq, hden_eq, zCrit1_apply]
  change Real.exp ((ξ * (ξ + s) + 4) / 8) / ((ξ + s) / 4) =
    -(-(1 / 2) * Real.exp ((ξ * (ξ + s) + 4) / 8) * (ξ - s))
  rw [div_eq_iff (by positivity)]
  linear_combination (Real.exp ((ξ * (ξ + s) + 4) / 8) / 8) * hs_sq

/-- At $p_- = (-\xi - \sqrt{\xi^2 - 8}) / 4$, the profile function equals $-z_{c2}(\xi)$. -/
theorem branchCutProfile_turningMinus {ξ : ℝ} (hξ : xi1 < ξ) :
    let p := (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4
    Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) = -zCrit2 ξ := by
  intro p; have hξ0 : 0 < ξ := xi1_pos.trans hξ; have hξsq := eight_lt_sq_of_gt_xi1 hξ
  set s : ℝ := Real.sqrt (ξ ^ 2 - 8)
  have hs_sq : s ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hs_lt : s < ξ :=
    (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq (Real.sqrt_sq hξ0.le)
  have hexp_eq : -p ^ 2 + ξ ^ 2 / 4 = (ξ * (ξ - s) + 4) / 8 := by
    dsimp [p]; linear_combination -(1 / 16 : ℝ) * hs_sq
  have hden_eq : p + ξ / 2 = (ξ - s) / 4 := by dsimp [p]; ring
  rw [hexp_eq, hden_eq, zCrit2_apply]
  change Real.exp ((ξ * (ξ - s) + 4) / 8) / ((ξ - s) / 4) =
    -(-(1 / 2) * Real.exp ((ξ * (ξ - s) + 4) / 8) * (ξ + s))
  rw [div_eq_iff (by linarith)]
  linear_combination (Real.exp ((ξ * (ξ - s) + 4) / 8) / 8) * hs_sq

private lemma strictMonoOn_branchProfile_turning {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (branchProfile ξ) (Icc (turningMinus ξ) (turningPlus ξ)) := by
  have hord := turningPoints_ordered hξ
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((continuousOn_branchProfile ξ).mono fun _ hp ↦ lt_of_lt_of_le hord.1 hp.1) fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp_ne : p ≠ -ξ / 2 := by have := hp.1; dsimp [turningMinus] at this; linarith [hord.1]
  change 0 < deriv (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) p
  rw [(hasDerivAt_branchCutProfile hp_ne).deriv]
  have hquad : 2 * p ^ 2 + ξ * p + 1 < 0 := by
    rw [quad_factor_of_gt_xi1 hξ]; nlinarith [sub_pos.mpr hp.1, sub_neg.mpr hp.2]
  exact div_pos (mul_pos (by linarith) (Real.exp_pos _))
    (sq_pos_of_ne_zero (fun h ↦ hp_ne (by linarith)))

/-- Strict separation $z_{c1}(\xi) < z_{c2}(\xi)$ for $\xi > \xi_1$. -/
theorem zCrit1_lt_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) : zCrit1 ξ < zCrit2 ξ := by
  have hord := turningPoints_ordered hξ
  have hlt := strictMonoOn_branchProfile_turning hξ ⟨le_rfl, hord.2.1.le⟩
    ⟨hord.2.1.le, le_rfl⟩ hord.2.1
  have hm := branchCutProfile_turningMinus hξ; have hp := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp
  dsimp [turningMinus, turningPlus] at hlt hm hp
  linarith

/-- Strict negativity $z_{c2}(\xi) < 0$ for $\xi > \xi_1$. -/
theorem zCrit2_neg {ξ : ℝ} (hξ : xi1 < ξ) : zCrit2 ξ < 0 := by
  have hm := branchCutProfile_turningMinus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm
  have hpos : 0 < branchProfile ξ (turningMinus ξ) := by
    dsimp [branchProfile, turningMinus]
    exact div_pos (Real.exp_pos _) (by linarith [(turningPoints_ordered hξ).1])
  linarith

/-- Strict negativity $z_{c1}(\xi) < 0$ for $\xi > \xi_1$. -/
theorem zCrit1_neg {ξ : ℝ} (hξ : xi1 < ξ) : zCrit1 ξ < 0 :=
  (zCrit1_lt_zCrit2 hξ).trans (zCrit2_neg hξ)

/-! ### 4. Complete Root Classification for `z < 0` -/

private lemma exists_branchProfile_gt_left {ξ b c : ℝ} (hξ : 0 < ξ) (hb : -ξ / 2 < b) :
    ∃ a ∈ Ioo (-ξ / 2) b, c < branchProfile ξ a := by
  obtain ⟨a, ha1, ha2⟩ :=
    ((tendsto_branchCutProfile_nhdsGT_neg_half hξ).eventually (eventually_gt_atTop c) |>.and
      (Ioo_mem_nhdsGT hb)).exists
  exact ⟨a, ha2, ha1⟩

private lemma exists_branchProfile_lt_right {ξ b c : ℝ} (hc : 0 < c) :
    ∃ d > b, branchProfile ξ d < c := by
  obtain ⟨d, hd1, hd2⟩ :=
    ((tendsto_branchCutProfile_atTop ξ).eventually (eventually_lt_nhds hc) |>.and
      (eventually_gt_atTop b)).exists
  exact ⟨d, hd2, hd1⟩

private lemma strictAntiOn_branchProfile_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    StrictAntiOn (branchProfile ξ) (Ioi (-ξ / 2)) := by
  have hξsq : ξ ^ 2 ≤ 8 := (sq_le_sq' (by linarith [xi1_pos]) hξ1).trans_eq xi1_sq
  have hderiv_neg : ∀ p : ℝ, p ≠ -ξ / 2 → p ≠ -ξ / 4 → deriv (branchProfile ξ) p < 0 := by
    intro p hp1 hp2
    change deriv (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) p < 0
    rw [(hasDerivAt_branchCutProfile hp1).deriv]
    have hsq : 0 < (4 * p + ξ) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hp2 (by linarith))
    have hquad : 0 < 2 * p ^ 2 + ξ * p + 1 := by nlinarith
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
      (sq_pos_of_ne_zero (fun h ↦ hp1 (by linarith)))
  have h_left : StrictAntiOn (branchProfile ξ) (Ioc (-ξ / 2) (-ξ / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      ((continuousOn_branchProfile ξ).mono Ioc_subset_Ioi_self) fun p hp ↦ by
      rw [interior_Ioc] at hp; exact hderiv_neg p (by linarith [hp.1]) (by linarith [hp.2])
  have h_right : StrictAntiOn (branchProfile ξ) (Ici (-ξ / 4)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _)
      ((continuousOn_branchProfile ξ).mono fun p hp ↦ by
        have hp' : -ξ / 4 ≤ p := mem_Ici.mp hp; change -ξ / 2 < p; linarith)
      fun p hp ↦ by
        rw [interior_Ici] at hp
        exact hderiv_neg p (by linarith [mem_Ioi.mp hp]) (by linarith [mem_Ioi.mp hp])
  intro x hx y hy hxy
  rcases le_or_gt y (-ξ / 4) with hy_le | hy_gt
  · exact h_left ⟨hx, by linarith⟩ ⟨hy, hy_le⟩ hxy
  · rcases le_or_gt (-ξ / 4) x with hx_ge | hx_lt
    · exact h_right hx_ge (mem_Ici.mpr (by linarith)) hxy
    · exact (h_right le_rfl (mem_Ici.mpr (by linarith)) hy_gt).trans
        (h_left ⟨hx, hx_lt.le⟩ ⟨by linarith, le_rfl⟩ hx_lt)

/-- In the subcritical regime $0 < \xi \le \xi_1$, `branchCutLHS ξ z p = 0` has a unique real root
for every $z < 0$. -/
theorem existsUnique_branchCutLHS_eq_zero_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) : ∃! p : ℝ, branchCutLHS ξ z p = 0 := by
  have hanti := strictAntiOn_branchProfile_of_le_xi1 hξ0 hξ1
  obtain ⟨a, ha, hfa⟩ := exists_branchProfile_gt_left (b := 0) (c := -z) hξ0 (by linarith)
  obtain ⟨d, hd, hfd⟩ := exists_branchProfile_lt_right (b := 0) (c := -z) (neg_pos.mpr hz)
  obtain ⟨p, hpIcc, hp⟩ := intermediate_value_Icc' (by linarith [ha.2] : a ≤ d)
    ((continuousOn_branchProfile ξ).mono fun _ hx ↦ lt_of_lt_of_le ha.1 hx.1)
    ⟨hfd.le, hfa.le⟩
  have hp_gt : -ξ / 2 < p := lt_of_lt_of_le ha.1 hpIcc.1
  refine ⟨p, (branchCutLHS_eq_zero_iff_of_neg hz).mpr ⟨hp_gt, hp.symm⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_gt, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hq
  exact hanti.injOn hq_gt hp_gt (hq_eq.symm.trans hp.symm)

/-- Sign classification ($p > 0 \iff z_c(\xi) < z$) in the subcritical regime
$0 < \xi \le \xi_1$. -/
theorem branchCutLHS_root_pos_iff_of_le_xi1 {ξ z p : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hp : branchCutLHS ξ z p = 0) : 0 < p ↔ zCrit ξ < z := by
  have hanti := strictAntiOn_branchProfile_of_le_xi1 hξ0 hξ1
  obtain ⟨hp_gt, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hp
  have h0_mem : (0 : ℝ) ∈ Ioi (-ξ / 2) := mem_Ioi.mpr (by linarith)
  have hf0 : branchProfile ξ 0 = -zCrit ξ := branchCutProfile_zero hξ0.ne'
  change -z = branchProfile ξ p at hp_eq
  refine ⟨fun hp_pos ↦ by linarith [hanti h0_mem hp_gt hp_pos], fun hz_gt ↦ ?_⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt0
  · linarith
  · linarith [hanti hp_gt h0_mem hlt0]

/-- Critical coincidence ($p = 0 \iff z = z_c(\xi)$) in the subcritical regime
$0 < \xi \le \xi_1$. -/
theorem branchCutLHS_root_eq_zero_iff_of_le_xi1 {ξ z p : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hp : branchCutLHS ξ z p = 0) : p = 0 ↔ z = zCrit ξ := by
  obtain ⟨_, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hp
  have hf0 : branchProfile ξ 0 = -zCrit ξ := branchCutProfile_zero hξ0.ne'
  refine ⟨fun h ↦ by subst h; change -z = branchProfile ξ 0 at hp_eq; linarith, fun h ↦ ?_⟩
  subst h
  have h0 := (branchCutLHS_eq_zero_iff_of_neg (zCrit_neg hξ0)).mpr ⟨by linarith, hf0.symm⟩
  exact (existsUnique_branchCutLHS_eq_zero_of_le_xi1 hξ0 hξ1 (zCrit_neg hξ0)).unique hp h0

/-- Negative-root regime ($p < 0 \iff z < z_c(\xi)$) in the subcritical regime
$0 < \xi \le \xi_1$. -/
theorem branchCutLHS_root_neg_iff_of_le_xi1 {ξ z p : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hp : branchCutLHS ξ z p = 0) : p < 0 ↔ z < zCrit ξ := by
  have hpos := branchCutLHS_root_pos_iff_of_le_xi1 hξ0 hξ1 hz hp
  have heq := branchCutLHS_root_eq_zero_iff_of_le_xi1 hξ0 hξ1 hz hp
  constructor
  · intro hlt; by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt <;> [linarith [heq.mpr rfl]; linarith [hpos.mpr hgt]]
  · intro hlt; by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt <;> [linarith [heq.mp rfl]; linarith [hpos.mp hgt]]

private lemma strictAntiOn_branchProfile_left {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (branchProfile ξ) (Ioc (-ξ / 2) (turningMinus ξ)) := by
  have hord := turningPoints_ordered hξ
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_branchProfile ξ).mono Ioc_subset_Ioi_self) fun p hp ↦ ?_
  rw [interior_Ioc] at hp
  change deriv (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) p < 0
  rw [(hasDerivAt_branchCutProfile hp.1.ne').deriv]
  have hquad : 0 < 2 * p ^ 2 + ξ * p + 1 := by
    rw [quad_factor_of_gt_xi1 hξ]
    have h2 : p - turningPlus ξ < 0 := by
      have := hp.2; dsimp [turningMinus, turningPlus] at this ⊢; linarith [hord.2.1]
    nlinarith [sub_neg.mpr hp.2]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
    (sq_pos_of_ne_zero (by linarith [hp.1]))

private lemma strictAntiOn_branchProfile_right {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (branchProfile ξ) (Ici (turningPlus ξ)) := by
  have hord := turningPoints_ordered hξ
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    ((continuousOn_branchProfile ξ).mono fun p hp ↦ by
      have hp' : turningPlus ξ ≤ p := mem_Ici.mp hp
      change -ξ / 2 < p; dsimp [turningPlus] at hp'; linarith [hord.1, hord.2.1]) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  have hp_gt : -ξ / 2 < p := by
    have hp' : turningPlus ξ < p := mem_Ioi.mp hp
    dsimp [turningPlus] at hp'; linarith [hord.1, hord.2.1]
  change deriv (fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) p < 0
  rw [(hasDerivAt_branchCutProfile hp_gt.ne').deriv]
  have hquad : 0 < 2 * p ^ 2 + ξ * p + 1 := by
    rw [quad_factor_of_gt_xi1 hξ]
    have h1 : 0 < p - turningMinus ξ := by
      have hp' : turningPlus ξ < p := mem_Ioi.mp hp
      dsimp [turningMinus, turningPlus] at hp' ⊢; linarith [hord.2.1]
    nlinarith [sub_pos.mpr (mem_Ioi.mp hp)]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
    (sq_pos_of_ne_zero (by linarith))

private lemma exists_root_gt_turningPlus {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) :
    ∃ p₁ > turningPlus ξ, branchCutLHS ξ z p₁ = 0 := by
  have hord := turningPoints_ordered hξ
  have hp_val := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp_val
  have hpPlus_gt : -ξ / 2 < turningPlus ξ := by dsimp [turningPlus]; linarith [hord.1, hord.2.1]
  obtain ⟨d, hd, hfd⟩ := exists_branchProfile_lt_right (b := turningPlus ξ) (c := -z)
    (neg_pos.mpr hz2)
  obtain ⟨p₁, hp₁Icc, hp₁⟩ := intermediate_value_Icc' hd.le
    ((continuousOn_branchProfile ξ).mono fun _ hx ↦ lt_of_lt_of_le hpPlus_gt hx.1)
    ⟨hfd.le, by linarith⟩
  have hp₁_gt : turningPlus ξ < p₁ := by
    rcases eq_or_lt_of_le hp₁Icc.1 with h | hlt
    · rw [← h] at hp₁; linarith
    · exact hlt
  exact ⟨p₁, hp₁_gt, (branchCutLHS_eq_zero_iff_of_neg hz2).mpr ⟨hpPlus_gt.trans hp₁_gt, hp₁.symm⟩⟩

private lemma exists_root_lt_turningMinus {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    ∃ p₃ ∈ Ioo (-ξ / 2) (turningMinus ξ), branchCutLHS ξ z p₃ = 0 := by
  have hz_neg : z < 0 := hz.trans (zCrit2_neg hξ)
  have hord := turningPoints_ordered hξ
  have hm_val := branchCutProfile_turningMinus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm_val
  obtain ⟨a, ha, hfa⟩ := exists_branchProfile_gt_left (b := turningMinus ξ) (c := -z)
    (xi1_pos.trans hξ) hord.1
  obtain ⟨p₃, hp₃Icc, hp₃⟩ := intermediate_value_Icc' ha.2.le
    ((continuousOn_branchProfile ξ).mono fun _ hx ↦ lt_of_lt_of_le ha.1 hx.1)
    ⟨by linarith, hfa.le⟩
  have hp₃_gt : -ξ / 2 < p₃ := lt_of_lt_of_le ha.1 hp₃Icc.1
  have hp₃_lt : p₃ < turningMinus ξ := by
    rcases eq_or_lt_of_le hp₃Icc.2 with h | hlt
    · rw [h] at hp₃; linarith
    · exact hlt
  exact ⟨p₃, ⟨hp₃_gt, hp₃_lt⟩, (branchCutLHS_eq_zero_iff_of_neg hz_neg).mpr ⟨hp₃_gt, hp₃.symm⟩⟩

/-- For $\xi > \xi_1$, $z_{c1}(\xi) < z_c(\xi)$. -/
theorem zCrit1_lt_zCrit {ξ : ℝ} (hξ : xi1 < ξ) : zCrit1 ξ < zCrit ξ := by
  have hord := turningPoints_ordered hξ
  have hlt := strictAntiOn_branchProfile_right hξ le_rfl (mem_Ici.mpr hord.2.2.le) hord.2.2
  have hp := branchCutProfile_turningPlus hξ
  have hf0 := branchCutProfile_zero (xi1_pos.trans hξ).ne'
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp
  change branchProfile ξ 0 = -zCrit ξ at hf0
  linarith

private lemma branchProfile_ge_neg_zCrit2_of_le_turningMinus {ξ q : ℝ} (hξ : xi1 < ξ)
    (hq1 : -ξ / 2 < q) (hq2 : q ≤ turningMinus ξ) : -zCrit2 ξ ≤ branchProfile ξ q := by
  have hm := branchCutProfile_turningMinus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm
  have h := (strictAntiOn_branchProfile_left hξ).antitoneOn ⟨hq1, hq2⟩
    ⟨(turningPoints_ordered hξ).1, le_rfl⟩ hq2
  dsimp [turningMinus] at h hm
  linarith

private lemma branchProfile_Icc_of_turning {ξ q : ℝ} (hξ : xi1 < ξ)
    (hq1 : turningMinus ξ ≤ q) (hq2 : q ≤ turningPlus ξ) :
    -zCrit2 ξ ≤ branchProfile ξ q ∧ branchProfile ξ q ≤ -zCrit1 ξ := by
  have hord := turningPoints_ordered hξ
  have hm := branchCutProfile_turningMinus hξ; have hp := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp
  have h1 := (strictMonoOn_branchProfile_turning hξ).monotoneOn
    ⟨le_rfl, hord.2.1.le⟩ ⟨hq1, hq2⟩ hq1
  have h2 := (strictMonoOn_branchProfile_turning hξ).monotoneOn
    ⟨hq1, hq2⟩ ⟨hord.2.1.le, le_rfl⟩ hq2
  dsimp [turningMinus, turningPlus] at h1 h2 hm hp
  exact ⟨by linarith, by linarith⟩

private lemma branchProfile_le_neg_zCrit1_of_ge_turningPlus {ξ q : ℝ} (hξ : xi1 < ξ)
    (hq : turningPlus ξ ≤ q) : branchProfile ξ q ≤ -zCrit1 ξ := by
  have hp := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp
  linarith [(strictAntiOn_branchProfile_right hξ).antitoneOn le_rfl (mem_Ici.mpr hq) hq]

/-- For $\xi > \xi_1$ and $z_{c2}(\xi) < z < 0$, `branchCutLHS ξ z p = 0` has a unique real root,
lying in $(p_+, +\infty)$. -/
theorem existsUnique_branchCutLHS_eq_zero_of_gt_zCrit2 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit2 ξ < z) (hz2 : z < 0) : ∃! p : ℝ, branchCutLHS ξ z p = 0 := by
  obtain ⟨p₁, hp₁_gt, hr1⟩ := exists_root_gt_turningPlus hξ ((zCrit1_lt_zCrit2 hξ).trans hz1) hz2
  obtain ⟨_, hp₁_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz2).mp hr1
  refine ⟨p₁, hr1, fun q hq ↦ ?_⟩
  obtain ⟨hq_gt, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz2).mp hq
  change -z = branchProfile ξ q at hq_eq
  rcases le_or_gt q (turningMinus ξ) with hq1 | hq1
  · linarith [branchProfile_ge_neg_zCrit2_of_le_turningMinus hξ hq_gt hq1]
  · rcases le_or_gt q (turningPlus ξ) with hq2 | hq2
    · linarith [(branchProfile_Icc_of_turning hξ hq1.le hq2).1]
    · exact (strictAntiOn_branchProfile_right hξ).injOn hq2.le hp₁_gt.le
        (hq_eq.symm.trans hp₁_eq)

/-- For $\xi > \xi_1$ and $z_{c1}(\xi) < z < z_{c2}(\xi)$, `branchCutLHS ξ z p = 0` has three
distinct real roots $p_1 > p_+ > p_2 > p_- > p_3 > -\xi / 2$, and no others. -/
theorem exists_three_roots_of_Ioo_zCrit1_zCrit2 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    ∃ p₁ p₂ p₃ : ℝ,
      branchCutLHS ξ z p₁ = 0 ∧ branchCutLHS ξ z p₂ = 0 ∧ branchCutLHS ξ z p₃ = 0 ∧
      (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < p₁ ∧
      (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 < p₂ ∧ p₂ < (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      -ξ / 2 < p₃ ∧ p₃ < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      ∀ p : ℝ, branchCutLHS ξ z p = 0 → p = p₁ ∨ p = p₂ ∨ p = p₃ := by
  have hz_neg : z < 0 := hz2.trans (zCrit2_neg hξ)
  have hord := turningPoints_ordered hξ
  have hm_val := branchCutProfile_turningMinus hξ; have hp_val := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm_val
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp_val
  obtain ⟨p₁, hp₁_gt, hr1⟩ := exists_root_gt_turningPlus hξ hz1 hz_neg
  obtain ⟨p₃, hp₃_mem, hr3⟩ := exists_root_lt_turningMinus hξ hz2
  obtain ⟨p₂, hp₂Icc, hp₂⟩ := intermediate_value_Icc
    (a := turningMinus ξ) (b := turningPlus ξ) hord.2.1.le
    ((continuousOn_branchProfile ξ).mono fun _ hx ↦ lt_of_lt_of_le hord.1 hx.1)
    ⟨hm_val.symm ▸ (neg_lt_neg hz2).le, hp_val.symm ▸ (neg_lt_neg hz1).le⟩
  have hp₂_lo : turningMinus ξ < p₂ := by
    rcases eq_or_lt_of_le hp₂Icc.1 with h | hlt
    · rw [← h] at hp₂; linarith [hm_val, hz2]
    · exact hlt
  have hp₂_hi : p₂ < turningPlus ξ := by
    rcases eq_or_lt_of_le hp₂Icc.2 with h | hlt
    · rw [h] at hp₂; linarith [hp_val, hz1]
    · exact hlt
  have hr2 : branchCutLHS ξ z p₂ = 0 :=
    (branchCutLHS_eq_zero_iff_of_neg hz_neg).mpr ⟨hord.1.trans hp₂_lo, hp₂.symm⟩
  obtain ⟨_, hp₁_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hr1
  obtain ⟨_, hp₃_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hr3
  refine ⟨p₁, p₂, p₃, hr1, hr2, hr3, hp₁_gt, hp₂_lo, hp₂_hi, hp₃_mem.1, hp₃_mem.2, fun q hq ↦ ?_⟩
  obtain ⟨hq_gt, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hq
  change -z = branchProfile ξ q at hq_eq
  rcases le_or_gt q (turningMinus ξ) with hq1 | hq1
  · exact Or.inr (Or.inr ((strictAntiOn_branchProfile_left hξ).injOn ⟨hq_gt, hq1⟩
      ⟨hp₃_mem.1, hp₃_mem.2.le⟩ (hq_eq.symm.trans hp₃_eq)))
  · rcases le_or_gt q (turningPlus ξ) with hq2 | hq2
    · exact Or.inr (Or.inl ((strictMonoOn_branchProfile_turning hξ).injOn ⟨hq1.le, hq2⟩
        ⟨hp₂_lo.le, hp₂_hi.le⟩ (hq_eq.symm.trans hp₂.symm)))
    · exact Or.inl ((strictAntiOn_branchProfile_right hξ).injOn hq2.le hp₁_gt.le
        (hq_eq.symm.trans hp₁_eq))

/-- At $z = z_{c2}(\xi)$ ($\xi > \xi_1$), `branchCutLHS ξ (zCrit2 ξ) p = 0` has the double
turning-point root $p_- = (-\xi - \sqrt{\xi^2 - 8})/4$ and a unique root
$p_1 > (-\xi + \sqrt{\xi^2 - 8})/4$. -/
theorem branchCutLHS_eq_zero_iff_at_zCrit2 {ξ p : ℝ} (hξ : xi1 < ξ) :
    branchCutLHS ξ (zCrit2 ξ) p = 0 ↔
      p = (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ∨
        ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < p ∧ branchCutLHS ξ (zCrit2 ξ) p = 0) := by
  have hz_neg := zCrit2_neg hξ; have hord := turningPoints_ordered hξ
  have hm_val := branchCutProfile_turningMinus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm_val
  refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hp_gt, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hp
    change -zCrit2 ξ = branchProfile ξ p at hp_eq
    rcases le_or_gt p (turningMinus ξ) with h1 | h1
    · exact Or.inl ((strictAntiOn_branchProfile_left hξ).injOn ⟨hp_gt, h1⟩ ⟨hord.1, le_rfl⟩
        (hp_eq.symm.trans hm_val.symm))
    · rcases le_or_gt p (turningPlus ξ) with h2 | h2
      · exfalso
        have := strictMonoOn_branchProfile_turning hξ ⟨le_rfl, hord.2.1.le⟩ ⟨h1.le, h2⟩ h1
        linarith
      · exact Or.inr ⟨h2, hp⟩
  · rcases h with rfl | ⟨_, hp⟩
    · exact (branchCutLHS_eq_zero_iff_of_neg hz_neg).mpr ⟨hord.1, hm_val.symm⟩
    · exact hp

/-- At $z = z_{c1}(\xi)$ ($\xi > \xi_1$), `branchCutLHS ξ (zCrit1 ξ) p = 0` has the double
turning-point root $p_+ = (-\xi + \sqrt{\xi^2 - 8})/4$ and a unique root $p_3 \in (-\xi/2, p_-)$. -/
theorem branchCutLHS_eq_zero_iff_at_zCrit1 {ξ p : ℝ} (hξ : xi1 < ξ) :
    branchCutLHS ξ (zCrit1 ξ) p = 0 ↔
      p = (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 ∨
        (-ξ / 2 < p ∧ p < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
          branchCutLHS ξ (zCrit1 ξ) p = 0) := by
  have hz_neg := zCrit1_neg hξ; have hord := turningPoints_ordered hξ
  have hp_val := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp_val
  have hpPlus_gt : -ξ / 2 < turningPlus ξ := by dsimp [turningPlus]; linarith [hord.1, hord.2.1]
  refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hp_gt, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hp
    change -zCrit1 ξ = branchProfile ξ p at hp_eq
    rcases lt_or_ge p (turningMinus ξ) with h1 | h1
    · exact Or.inr ⟨hp_gt, h1, hp⟩
    · rcases lt_or_ge p (turningPlus ξ) with h2 | h2
      · exfalso
        have := strictMonoOn_branchProfile_turning hξ ⟨h1, h2.le⟩ ⟨hord.2.1.le, le_rfl⟩ h2
        dsimp [turningPlus] at hp_val
        linarith
      · exact Or.inl ((strictAntiOn_branchProfile_right hξ).injOn (mem_Ici.mpr h2) le_rfl
          (hp_eq.symm.trans hp_val.symm))
  · rcases h with rfl | ⟨_, _, hp⟩
    · exact (branchCutLHS_eq_zero_iff_of_neg hz_neg).mpr ⟨hpPlus_gt, hp_val.symm⟩
    · exact hp

/-- For $\xi > \xi_1$ and $z < z_{c1}(\xi)$, `branchCutLHS ξ z p = 0` has a unique real root,
lying in $(-\xi / 2, p_-)$. -/
theorem existsUnique_branchCutLHS_eq_zero_of_lt_zCrit1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz : z < zCrit1 ξ) : ∃! p : ℝ, branchCutLHS ξ z p = 0 := by
  have hz_neg : z < 0 := hz.trans (zCrit1_neg hξ)
  obtain ⟨p₃, hp₃_mem, hr3⟩ := exists_root_lt_turningMinus hξ (hz.trans (zCrit1_lt_zCrit2 hξ))
  obtain ⟨_, hp₃_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hr3
  refine ⟨p₃, hr3, fun q hq ↦ ?_⟩
  obtain ⟨hq_gt, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hq
  change -z = branchProfile ξ q at hq_eq
  rcases le_or_gt q (turningMinus ξ) with h1 | h1
  · exact (strictAntiOn_branchProfile_left hξ).injOn ⟨hq_gt, h1⟩
      ⟨hp₃_mem.1, hp₃_mem.2.le⟩ (hq_eq.symm.trans hp₃_eq)
  · rcases le_or_gt q (turningPlus ξ) with h2 | h2
    · linarith [(branchProfile_Icc_of_turning hξ h1.le h2).2]
    · linarith [branchProfile_le_neg_zCrit1_of_ge_turningPlus hξ h2.le]

/-! ### 5. Exact Characterization and Bounds for `xi2` (Eq. (A8)) -/

private def lambertArg : ℝ := -1 / (2 * Real.sqrt (Real.exp 1))
private def lambertBranchVal : ℝ := Real.lambertWNeg lambertArg

/-- The Lambert argument $-1 / (2\sqrt{e})$ lies in the open principal lower-branch domain
$(-e^{-1}, 0)$. -/
theorem lambertArg_mem_Ioo :
    -1 / (2 * Real.sqrt (Real.exp 1)) ∈ Ioo (-Real.exp (-1)) 0 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr hexp_pos
  have hsqrt_lt : Real.sqrt (Real.exp 1) < 2 :=
    (Real.sqrt_lt_sqrt hexp_pos.le (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hsq : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt hexp_pos.le
  have h2 : 1 / (2 * Real.sqrt (Real.exp 1)) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ hexp_pos (by nlinarith)
  have hneg : -1 / (2 * Real.sqrt (Real.exp 1)) = -(1 / (2 * Real.sqrt (Real.exp 1))) := neg_div _ _
  exact ⟨by linarith [h2, hneg], div_neg_of_neg_of_pos (by norm_num) (by positivity)⟩

private lemma lambertBranchVal_lt_neg_one : lambertBranchVal < -1 :=
  Real.lambertWNeg_lt_neg_one lambertArg_mem_Ioo.1 lambertArg_mem_Ioo.2

private lemma lambertBranchVal_mul_exp :
    lambertBranchVal * Real.exp lambertBranchVal = lambertArg :=
  Real.lambertWNeg_mul_exp lambertArg_mem_Ioo.1.le lambertArg_mem_Ioo.2

private lemma xi2_sq_eq : xi2 ^ 2 = 8 * lambertBranchVal ^ 2 / (-2 * lambertBranchVal - 1) := by
  have hw := lambertBranchVal_lt_neg_one
  have hden : 0 < -2 * lambertBranchVal - 1 := by linarith
  have hsq := Real.sq_sqrt (div_nonneg zero_le_two hden.le)
  rw [xi2_def]
  calc (-2 * Real.sqrt (2 / (-2 * lambertBranchVal - 1)) * lambertBranchVal) ^ 2
      = 4 * Real.sqrt (2 / (-2 * lambertBranchVal - 1)) ^ 2 * lambertBranchVal ^ 2 := by ring
    _ = 8 * lambertBranchVal ^ 2 / (-2 * lambertBranchVal - 1) := by rw [hsq]; ring

/-- Positivity of $\xi_2$. -/
theorem xi2_pos : 0 < xi2 := by
  have hw := lambertBranchVal_lt_neg_one
  have hden : 0 < -2 * lambertBranchVal - 1 := by linarith
  have hsqrt : 0 < Real.sqrt (2 / (-2 * lambertBranchVal - 1)) := Real.sqrt_pos.mpr (by positivity)
  rw [xi2_def]
  change 0 < -2 * Real.sqrt (2 / (-2 * lambertBranchVal - 1)) * lambertBranchVal
  nlinarith

/-- Strict ordering $\xi_1 < \xi_2$. -/
theorem xi2_gt_xi1 : xi1 < xi2 := by
  have hw := lambertBranchVal_lt_neg_one
  have hden : 0 < -2 * lambertBranchVal - 1 := by linarith
  have hsq_pos : 0 < (lambertBranchVal + 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hsq_lt : xi1 ^ 2 < xi2 ^ 2 := by rw [xi1_sq, xi2_sq_eq, lt_div_iff₀ hden]; nlinarith
  nlinarith [xi1_pos, xi2_pos]

private lemma lambertBranchVal_lt_neg_seventeen_tenths : lambertBranchVal < -17 / 10 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow5 : Real.exp (24 / 10) < 289 / 25 := by
    have h1 : (Real.exp (24 / 10)) ^ 5 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 12 < (289 / 25 : ℝ) ^ 5 :=
      (pow_lt_pow_left₀ Real.exp_one_lt_d9 hexp_pos.le (by norm_num)).trans (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by linarith)
  have hsq_lt : (Real.exp (17 / 10)) ^ 2 < ((17 / 5) * Real.sqrt (Real.exp 1)) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (17 / 10 : ℝ) = 24 / 10 + 1 by norm_num, Real.exp_add,
      mul_pow, Real.sq_sqrt hexp_pos.le, show (17 / 5 : ℝ) ^ 2 = 289 / 25 by norm_num]
    exact mul_lt_mul_of_pos_right hpow5 hexp_pos
  have hexp17 := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hcmp : (-17 / 10 : ℝ) * Real.exp (-17 / 10) < lambertArg := by
    dsimp [lambertArg]
    rw [show (-17 / 10 : ℝ) = -(17 / 10) by norm_num, Real.exp_neg, ← div_eq_mul_inv,
      neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) (Real.exp_pos _)]
    linarith
  have hanti := Real.lambertWNeg_strictAntiOn
    ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)⟩
    ⟨lambertArg_mem_Ioo.1.le, lambertArg_mem_Ioo.2⟩ hcmp
  rwa [Real.lambertWNeg_mul_exp_self (by norm_num)] at hanti

private lemma neg_thirty_seven_twentieths_lt_lambertBranchVal : -37 / 20 < lambertBranchVal := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow10 : 1369 / 100 < Real.exp (27 / 10) := by
    have h1 : (Real.exp (27 / 10)) ^ 10 = (Real.exp 1) ^ 27 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : (1369 / 100 : ℝ) ^ 10 < (Real.exp 1) ^ 27 :=
      lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
    exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le (by linarith)
  have hsq_lt : ((37 / 10) * Real.sqrt (Real.exp 1)) ^ 2 < (Real.exp (37 / 20)) ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (37 / 20 : ℝ) = 27 / 10 + 1 by norm_num, Real.exp_add,
      mul_pow, Real.sq_sqrt hexp_pos.le, show (37 / 10 : ℝ) ^ 2 = 1369 / 100 by norm_num]
    exact mul_lt_mul_of_pos_right hpow10 hexp_pos
  have hexp37 := lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq_lt
  have hcmp : lambertArg < (-37 / 20 : ℝ) * Real.exp (-37 / 20) := by
    dsimp [lambertArg]
    rw [show (-37 / 20 : ℝ) = -(37 / 20) by norm_num, Real.exp_neg, ← div_eq_mul_inv,
      neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hanti := Real.lambertWNeg_strictAntiOn ⟨lambertArg_mem_Ioo.1.le, lambertArg_mem_Ioo.2⟩
    ⟨Real.neg_exp_neg_one_le_mul_exp _, mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)⟩ hcmp
  rwa [Real.lambertWNeg_mul_exp_self (by norm_num)] at hanti

/-- Numerical localization $3.1 < \xi_2 < 3.2$. -/
theorem xi2_bounds : 3.1 < xi2 ∧ xi2 < 3.2 := by
  have hw_hi := lambertBranchVal_lt_neg_seventeen_tenths
  have hw_lo := neg_thirty_seven_twentieths_lt_lambertBranchVal
  have hden : 0 < -2 * lambertBranchVal - 1 := by linarith
  have hsq_lo : (31 / 10 : ℝ) ^ 2 < xi2 ^ 2 := by rw [xi2_sq_eq, lt_div_iff₀ hden]; nlinarith
  have hsq_hi : xi2 ^ 2 < (32 / 10 : ℝ) ^ 2 := by rw [xi2_sq_eq, div_lt_iff₀ hden]; nlinarith
  exact ⟨by linarith [lt_of_pow_lt_pow_left₀ 2 xi2_pos.le hsq_lo],
    by linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_hi]⟩

/-- Exact coincidence $z_{c2}(\xi_2) = z_c(\xi_2)$ at $\xi = \xi_2$. -/
theorem zCrit2_eq_zCrit_at_xi2 : zCrit2 xi2 = zCrit xi2 := by
  have hw := lambertBranchVal_lt_neg_one
  have hden : 0 < -2 * lambertBranchVal - 1 := by linarith
  have hsub8 : xi2 ^ 2 - 8 = 8 * (lambertBranchVal + 1) ^ 2 / (-2 * lambertBranchVal - 1) := by
    rw [xi2_sq_eq, div_sub' hden.ne']; congr 1; ring
  set r : ℝ := Real.sqrt (2 / (-2 * lambertBranchVal - 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 2 / (-2 * lambertBranchVal - 1) := Real.sq_sqrt (by positivity)
  have hxi2_r : xi2 = -2 * r * lambertBranchVal := xi2_def
  have hs_eq : Real.sqrt (xi2 ^ 2 - 8) = 2 * r * (-lambertBranchVal - 1) := by
    have hprod : xi2 ^ 2 - 8 = (2 * r * (-lambertBranchVal - 1)) ^ 2 := by
      rw [hsub8]; calc 8 * (lambertBranchVal + 1) ^ 2 / (-2 * lambertBranchVal - 1)
        = 4 * (2 / (-2 * lambertBranchVal - 1)) * (-lambertBranchVal - 1) ^ 2 := by ring
      _ = (2 * r * (-lambertBranchVal - 1)) ^ 2 := by rw [← hr_sq]; ring
    rw [hprod, Real.sqrt_sq (by nlinarith)]
  have hplus : xi2 + Real.sqrt (xi2 ^ 2 - 8) = 2 * r * (-2 * lambertBranchVal - 1) := by
    rw [hs_eq, hxi2_r]; ring
  have hminus : xi2 - Real.sqrt (xi2 ^ 2 - 8) = 2 * r := by rw [hs_eq, hxi2_r]; ring
  have hexp_diff :
      (xi2 * (xi2 - Real.sqrt (xi2 ^ 2 - 8)) + 4) / 8 - xi2 ^ 2 / 4 = lambertBranchVal + 1 / 2 := by
    rw [hminus, hxi2_r,
      show (-2 * r * lambertBranchVal * (2 * r) + 4) / 8 - (-2 * r * lambertBranchVal) ^ 2 / 4 =
        r ^ 2 * (-lambertBranchVal / 2 - lambertBranchVal ^ 2) + 1 / 2 by ring,
      hr_sq, add_left_inj (1 / 2 : ℝ), div_mul_eq_mul_div, div_eq_iff hden.ne']; ring
  have hexp_split :
      Real.exp ((xi2 * (xi2 - Real.sqrt (xi2 ^ 2 - 8)) + 4) / 8) =
        Real.exp (xi2 ^ 2 / 4) * (Real.exp lambertBranchVal * Real.sqrt (Real.exp 1)) := by
    have hhalf : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
      rw [← show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by rw [← Real.exp_nat_mul]; norm_num,
        Real.sqrt_sq (Real.exp_pos _).le]
    rw [show (xi2 * (xi2 - Real.sqrt (xi2 ^ 2 - 8)) + 4) / 8 =
      xi2 ^ 2 / 4 + (lambertBranchVal + (1 / 2 : ℝ)) by linarith,
      Real.exp_add, Real.exp_add, hhalf]
  have hmul_w : lambertBranchVal * Real.exp lambertBranchVal * Real.sqrt (Real.exp 1) =
      -(1 / 2 : ℝ) := by
    rw [lambertBranchVal_mul_exp]; dsimp [lambertArg]
    field_simp [(Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
  have hfrac : r ^ 2 * (-2 * lambertBranchVal - 1) = 2 := by rw [hr_sq, div_mul_cancel₀ _ hden.ne']
  rw [zCrit2_apply, zCrit_apply, hplus, hexp_split, hxi2_r]
  field_simp [hr_pos.ne', (show lambertBranchVal ≠ 0 by linarith)]
  calc -(r ^ 2 * lambertBranchVal * Real.exp lambertBranchVal *
          Real.sqrt (Real.exp 1) * (-(2 * lambertBranchVal) - 1))
      = -(r ^ 2 * (-2 * lambertBranchVal - 1)) *
          (lambertBranchVal * Real.exp lambertBranchVal * Real.sqrt (Real.exp 1)) := by ring
    _ = 1 := by rw [hfrac, hmul_w]; norm_num

private def critRatioLog (ξ : ℝ) : ℝ :=
  Real.log (ξ * (ξ + Real.sqrt (ξ ^ 2 - 8)) / 4) +
    (-ξ ^ 2 - ξ * Real.sqrt (ξ ^ 2 - 8) + 4) / 8

private lemma exp_critRatioLog_eq {ξ : ℝ} (hξ : xi1 < ξ) :
    Real.exp (critRatioLog ξ) = zCrit2 ξ / zCrit ξ := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ; have hξsq := eight_lt_sq_of_gt_xi1 hξ
  set s : ℝ := Real.sqrt (ξ ^ 2 - 8)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  dsimp [critRatioLog]
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < ξ * (ξ + s) / 4), zCrit2_apply, zCrit_apply,
    show Real.exp ((ξ * (ξ - s) + 4) / 8) =
      Real.exp (ξ ^ 2 / 4) * Real.exp ((-ξ ^ 2 - ξ * s + 4) / 8) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [hξ0.ne', (Real.exp_pos (ξ ^ 2 / 4)).ne']; ring

private lemma strictAntiOn_critRatioLog : StrictAntiOn critRatioLog (Ioi xi1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi xi1) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · have hξ0 : 0 < ξ := xi1_pos.trans (mem_Ioi.mp hξ)
    have hξsq := eight_lt_sq_of_gt_xi1 (mem_Ioi.mp hξ)
    have hs : 0 < Real.sqrt (ξ ^ 2 - 8) := Real.sqrt_pos.mpr (by linarith)
    exact ((by fun_prop : ContinuousAt (fun t : ℝ ↦ t * (t + Real.sqrt (t ^ 2 - 8)) / 4) ξ).log
      (by positivity)).continuousWithinAt.add (by fun_prop)
  · rw [interior_Ioi] at hξ
    have hξ' : xi1 < ξ := mem_Ioi.mp hξ
    have hξ0 : 0 < ξ := xi1_pos.trans hξ'; have hξsq := eight_lt_sq_of_gt_xi1 hξ'
    set s : ℝ := Real.sqrt (ξ ^ 2 - 8)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
    have hsqrt_at : HasStrictDerivAt Real.sqrt (2 * s)⁻¹ (ξ ^ 2 - 8) := by
      have hsub : ∀ᶠ y in 𝓝 (ξ ^ 2 - 8), (Real.sqrt y) ^ 2 = y :=
        Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun _ hy ↦
          Real.sq_sqrt (mem_Ioi.mp hy).le
      have hsq_strict : HasStrictDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
        simpa using hasStrictDerivAt_pow 2 s
      have hinv := hsq_strict.of_local_left_inverse
        Real.continuous_sqrt.continuousAt (by positivity) hsub
      simpa [s] using hinv
    have hs_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - 8)) (ξ / s) ξ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 8) (2 * ξ) ξ := by
        simpa using (hasDerivAt_pow 2 ξ).sub_const 8
      refine (hsqrt_at.hasDerivAt.comp ξ h1).congr_deriv ?_
      field_simp [hs_pos.ne']
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ t + Real.sqrt (t ^ 2 - 8)) ((ξ + s) / s) ξ := by
      refine ((hasDerivAt_id ξ).add hs_deriv).congr_deriv ?_; field_simp [hs_pos.ne']; ring
    have harg_deriv : HasDerivAt (fun t : ℝ ↦ t * (t + Real.sqrt (t ^ 2 - 8)) / 4)
        ((ξ + s) ^ 2 / (4 * s)) ξ := by
      refine (((hasDerivAt_id ξ).mul hsum_deriv).div_const 4).congr_deriv ?_
      simp only [id_eq]; field_simp [hs_pos.ne']; ring
    have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (t * (t + Real.sqrt (t ^ 2 - 8)) / 4))
        ((ξ + s) / (ξ * s)) ξ := by
      refine (harg_deriv.log (by positivity)).congr_deriv ?_
      field_simp [hξ0.ne', hs_pos.ne', (show ξ + s ≠ 0 by linarith)]; ring
    have hpoly_deriv : HasDerivAt (fun t : ℝ ↦ (-t ^ 2 - t * Real.sqrt (t ^ 2 - 8) + 4) / 8)
        (-(ξ + s) ^ 2 / (8 * s)) ξ := by
      have hnum : HasDerivAt (fun t : ℝ ↦ -t ^ 2 - t * Real.sqrt (t ^ 2 - 8) + 4)
          (-2 * ξ - (1 * s + ξ * (ξ / s))) ξ := by
        simpa [s] using
          (((hasDerivAt_pow 2 ξ).neg).sub ((hasDerivAt_id ξ).mul hs_deriv)).add_const 4
      refine (hnum.div_const 8).congr_deriv ?_; field_simp [hs_pos.ne']; ring
    have htot : HasDerivAt critRatioLog (((ξ + s) / (8 * ξ * s)) * (8 - ξ * (ξ + s))) ξ := by
      refine (hlog_deriv.add hpoly_deriv).congr_deriv ?_; field_simp [hξ0.ne', hs_pos.ne']; ring
    rw [htot.deriv]; exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)

/-- For $\xi > \xi_1$, $z_c(\xi) = z_{c2}(\xi)$ holds if and only if $\xi = \xi_2$. -/
theorem zCrit_eq_zCrit2_iff {ξ : ℝ} (hξ : xi1 < ξ) : zCrit ξ = zCrit2 ξ ↔ ξ = xi2 := by
  have hzc_neg : zCrit ξ < 0 := zCrit_neg (xi1_pos.trans hξ)
  have hratio := (exp_critRatioLog_eq hξ).symm
  have hratio_xi2 : Real.exp (critRatioLog xi2) = 1 := by
    rw [exp_critRatioLog_eq xi2_gt_xi1, zCrit2_eq_zCrit_at_xi2, div_self (zCrit_neg xi2_pos).ne]
  refine ⟨fun heq ↦ strictAntiOn_critRatioLog.injOn hξ xi2_gt_xi1 (Real.exp_injective ?_),
    fun h ↦ h ▸ zCrit2_eq_zCrit_at_xi2.symm⟩
  rw [← hratio, hratio_xi2, ← heq, div_self hzc_neg.ne]

/-- For $\xi > \xi_2$, we have $z_c(\xi) < z_{c2}(\xi)$. -/
theorem zCrit_lt_zCrit2_of_gt_xi2 {ξ : ℝ} (hξ : xi2 < ξ) : zCrit ξ < zCrit2 ξ := by
  have hξ1 := xi2_gt_xi1.trans hξ
  have hzc_neg := zCrit_neg (xi1_pos.trans hξ1)
  have hexp_lt : zCrit2 ξ / zCrit ξ < 1 := by
    rw [← exp_critRatioLog_eq hξ1]
    calc Real.exp (critRatioLog ξ) < Real.exp (critRatioLog xi2) :=
          Real.exp_lt_exp.mpr (strictAntiOn_critRatioLog xi2_gt_xi1 hξ1 hξ)
      _ = zCrit2 xi2 / zCrit xi2 := exp_critRatioLog_eq xi2_gt_xi1
      _ = 1 := by rw [zCrit2_eq_zCrit_at_xi2, div_self (zCrit_neg xi2_pos).ne]
  rwa [div_lt_one_of_neg hzc_neg] at hexp_lt

/-- For $\xi_1 < \xi < \xi_2$, we have $z_{c2}(\xi) < z_c(\xi)$. -/
theorem zCrit2_lt_zCrit_of_lt_xi2 {ξ : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ < xi2) :
    zCrit2 ξ < zCrit ξ := by
  have hzc_neg := zCrit_neg (xi1_pos.trans hξ1)
  have hexp_gt : 1 < zCrit2 ξ / zCrit ξ := by
    rw [← exp_critRatioLog_eq hξ1]
    calc 1 = zCrit2 xi2 / zCrit xi2 := by
            rw [zCrit2_eq_zCrit_at_xi2, div_self (zCrit_neg xi2_pos).ne]
      _ = Real.exp (critRatioLog xi2) := (exp_critRatioLog_eq xi2_gt_xi1).symm
      _ < Real.exp (critRatioLog ξ) :=
            Real.exp_lt_exp.mpr (strictAntiOn_critRatioLog hξ1 xi2_gt_xi1 hξ2)
  rwa [one_lt_div_of_neg hzc_neg] at hexp_gt

/-- For $\xi > \xi_2$ (where $z_c(\xi) < z_{c2}(\xi)$) and $z \in (z_c(\xi), z_{c2}(\xi))$,
`branchCutLHS ξ z p = 0` admits three distinct real roots satisfying
$p_1 > 0 > p_2 > p_3 > -\xi / 2$, rather than a single positive root. -/
theorem three_roots_with_pos_and_neg_of_gt_xi2 {ξ z : ℝ} (hξ : xi2 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < zCrit2 ξ) :
    ∃ p₁ p₂ p₃ : ℝ,
      branchCutLHS ξ z p₁ = 0 ∧ branchCutLHS ξ z p₂ = 0 ∧ branchCutLHS ξ z p₃ = 0 ∧
      0 < p₁ ∧ p₂ < 0 ∧ p₃ < p₂ ∧ -ξ / 2 < p₃ := by
  have hξ1 := xi2_gt_xi1.trans hξ
  have hz_neg := hz2.trans (zCrit2_neg hξ1)
  have hord := turningPoints_ordered hξ1
  obtain ⟨p₁, p₂, p₃, hr1, hr2, hr3, hp1_gt, hp2_lo, hp2_hi, hp3_gt, hp3_lt, _⟩ :=
    exists_three_roots_of_Ioo_zCrit1_zCrit2 hξ1 ((zCrit1_lt_zCrit hξ1).trans hz1) hz2
  have hp1_pos : 0 < p₁ := by
    obtain ⟨_, hp1_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz_neg).mp hr1
    change -z = branchProfile ξ p₁ at hp1_eq
    have hf0 := branchCutProfile_zero (xi1_pos.trans hξ1).ne'
    change branchProfile ξ 0 = -zCrit ξ at hf0
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt0
    · linarith
    · linarith [strictAntiOn_branchProfile_right hξ1 (mem_Ici.mpr hp1_gt.le)
        (mem_Ici.mpr hord.2.2.le) hlt0]
  exact ⟨p₁, p₂, p₃, hr1, hr2, hr3, hp1_pos, hp2_hi.trans hord.2.2, hp3_lt.trans hp2_lo, hp3_gt⟩

/-! ### 6. Canonical Root Selectors `branchRoot1`, `branchRoot2`, `branchRoot3` -/

/-- Unfolding identity for `branchRoot1`. -/
theorem branchRoot1_def (ξ z : ℝ) : branchRoot1 ξ z = sSup {p : ℝ | branchCutLHS ξ z p = 0} := rfl
/-- Unfolding identity for `branchRoot2`. -/
theorem branchRoot2_def (ξ z : ℝ) :
    branchRoot2 ξ z =
      sSup {p : ℝ | branchCutLHS ξ z p = 0 ∧
        (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ≤ p ∧ p ≤ (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4} := rfl
/-- Unfolding identity for `branchRoot3`. -/
theorem branchRoot3_def (ξ z : ℝ) : branchRoot3 ξ z = sInf {p : ℝ | branchCutLHS ξ z p = 0} := rfl

private lemma sSup_eq_of_unique {P : ℝ → Prop} {p : ℝ} (hp : P p) (hu : ∀ q, P q → q = p) :
    sSup {q | P q} = p :=
  by rw [show {q | P q} = {p} from Set.ext fun q ↦ ⟨hu q, fun h ↦ h ▸ hp⟩, csSup_singleton]

private lemma sSup_eq_of_le_all {P : ℝ → Prop} {p : ℝ} (hp : P p) (hle : ∀ q, P q → q ≤ p) :
    sSup {q | P q} = p := le_antisymm (csSup_le ⟨p, hp⟩ hle) (le_csSup ⟨p, hle⟩ hp)

private lemma sInf_eq_of_all_le {P : ℝ → Prop} {p : ℝ} (hp : P p) (hle : ∀ q, P q → p ≤ q) :
    sInf {q | P q} = p := le_antisymm (csInf_le ⟨p, hle⟩ hp) (le_csInf ⟨p, hp⟩ hle)

/-- For $\xi > 0$ and $z > 0$, `branchRoot1 ξ z` is the unique real root of `branchCutLHS ξ z` and
satisfies $p_1(z, \xi) < -\xi / 2$. -/
theorem branchRoot1_spec_of_pos {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    branchCutLHS ξ z (branchRoot1 ξ z) = 0 ∧ branchRoot1 ξ z < -ξ / 2 := by
  obtain ⟨p, hp, hu⟩ := existsUnique_branchCutLHS_eq_zero_of_pos hξ hz
  rw [branchRoot1_def, sSup_eq_of_unique (P := fun q ↦ branchCutLHS ξ z q = 0) hp hu]
  exact ⟨hp, lt_neg_half_of_branchCutLHS_eq_zero_of_pos hz hp⟩

/-- In the subcritical regime $0 < \xi \le \xi_1$ and $z < 0$, `branchRoot1 ξ z` is the unique
real root of `branchCutLHS ξ z` and satisfies $p_1(z, \xi) > -\xi / 2$. -/
theorem branchRoot1_spec_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (hz : z < 0) :
    branchCutLHS ξ z (branchRoot1 ξ z) = 0 ∧ -ξ / 2 < branchRoot1 ξ z := by
  obtain ⟨p, hp, hu⟩ := existsUnique_branchCutLHS_eq_zero_of_le_xi1 hξ0 hξ1 hz
  rw [branchRoot1_def, sSup_eq_of_unique (P := fun q ↦ branchCutLHS ξ z q = 0) hp hu]
  exact ⟨hp, neg_half_lt_of_branchCutLHS_eq_zero_of_neg hz hp⟩

/-- Boundary evaluation $p_1(z_c(\xi), \xi) = 0$ for $\xi > 0$. -/
theorem branchRoot1_zCrit {ξ : ℝ} (hξ : 0 < ξ) : branchRoot1 ξ (zCrit ξ) = 0 := by
  have hz : zCrit ξ < 0 := zCrit_neg hξ
  have hf0 := branchCutProfile_zero hξ.ne'
  change branchProfile ξ 0 = -zCrit ξ at hf0
  have h0 : branchCutLHS ξ (zCrit ξ) 0 = 0 :=
    (branchCutLHS_eq_zero_iff_of_neg hz).mpr ⟨by linarith, hf0.symm⟩
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · obtain ⟨p, hp, hu⟩ := existsUnique_branchCutLHS_eq_zero_of_le_xi1 hξ hξ1 hz
    rw [branchRoot1_def, sSup_eq_of_unique (P := fun q ↦ branchCutLHS ξ (zCrit ξ) q = 0) hp hu,
      ← hu 0 h0]
  · have hord := turningPoints_ordered hξ1
    refine sSup_eq_of_le_all (P := fun q ↦ branchCutLHS ξ (zCrit ξ) q = 0) h0 fun q hq ↦ ?_
    obtain ⟨_, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hq
    change -zCrit ξ = branchProfile ξ q at hq_eq
    rcases le_or_gt q (turningPlus ξ) with h2 | h2
    · dsimp [turningPlus] at h2; linarith [hord.2.2]
    · by_contra hq_pos; push Not at hq_pos
      linarith [strictAntiOn_branchProfile_right hξ1
        (mem_Ici.mpr hord.2.2.le) (mem_Ici.mpr h2.le) hq_pos]

private lemma branchRoot1_eq_of_ge_turningPlus {ξ z p : ℝ} (hξ : xi1 < ξ) (hz : z < 0)
    (hp : turningPlus ξ ≤ p) (hr : branchCutLHS ξ z p = 0) : branchRoot1 ξ z = p := by
  obtain ⟨_, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hr
  change -z = branchProfile ξ p at hp_eq
  refine sSup_eq_of_le_all (P := fun q ↦ branchCutLHS ξ z q = 0) hr fun q hq ↦ ?_
  obtain ⟨_, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hq
  change -z = branchProfile ξ q at hq_eq
  rcases le_or_gt q (turningPlus ξ) with hq_le | hq_gt'
  · exact hq_le.trans hp
  · exact ((strictAntiOn_branchProfile_right hξ).injOn
      (mem_Ici.mpr hq_gt'.le) (mem_Ici.mpr hp) (hq_eq.symm.trans hp_eq)).le

private lemma branchRoot2_eq_of_mem_turning {ξ z p : ℝ} (hξ : xi1 < ξ) (hz : z < 0)
    (hp1 : turningMinus ξ ≤ p) (hp2 : p ≤ turningPlus ξ) (hr : branchCutLHS ξ z p = 0) :
    branchRoot2 ξ z = p := by
  obtain ⟨_, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hr
  change -z = branchProfile ξ p at hp_eq
  refine sSup_eq_of_unique (P := fun q ↦ branchCutLHS ξ z q = 0 ∧
    (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ≤ q ∧ q ≤ (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4)
    ⟨hr, hp1, hp2⟩ fun q ⟨hq, hq1, hq2⟩ ↦ ?_
  obtain ⟨_, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hq
  change -z = branchProfile ξ q at hq_eq
  exact (strictMonoOn_branchProfile_turning hξ).injOn ⟨hq1, hq2⟩ ⟨hp1, hp2⟩
    (hq_eq.symm.trans hp_eq)

private lemma branchRoot3_eq_of_le_turningMinus {ξ z p : ℝ} (hξ : xi1 < ξ) (hz : z < 0)
    (hp : p ≤ turningMinus ξ) (hr : branchCutLHS ξ z p = 0) : branchRoot3 ξ z = p := by
  obtain ⟨hp_gt, hp_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hr
  change -z = branchProfile ξ p at hp_eq
  refine sInf_eq_of_all_le (P := fun q ↦ branchCutLHS ξ z q = 0) hr fun q hq ↦ ?_
  obtain ⟨hq_gt, hq_eq⟩ := (branchCutLHS_eq_zero_iff_of_neg hz).mp hq
  change -z = branchProfile ξ q at hq_eq
  rcases le_or_gt q (turningMinus ξ) with hq_le | hq_gt'
  · exact ((strictAntiOn_branchProfile_left hξ).injOn ⟨hq_gt, hq_le⟩ ⟨hp_gt, hp⟩
      (hq_eq.symm.trans hp_eq)).symm.le
  · exact hp.trans hq_gt'.le

/-- In the supercritical regime $\xi > \xi_1$ and $z_{c1}(\xi) \le z < 0$, `branchRoot1 ξ z` is
the rightmost root $p_1(z, \xi) \ge (-\xi + \sqrt{\xi^2 - 8})/4$. -/
theorem branchRoot1_spec_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z < 0) :
    branchCutLHS ξ z (branchRoot1 ξ z) = 0 ∧
      (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 ≤ branchRoot1 ξ z := by
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · have hr := (branchCutLHS_eq_zero_iff_at_zCrit1 hξ).mpr (Or.inl rfl)
    rw [branchRoot1_eq_of_ge_turningPlus hξ hz2 le_rfl hr]; exact ⟨hr, le_rfl⟩
  · obtain ⟨p₁, hp₁_gt, hr1⟩ := exists_root_gt_turningPlus hξ hz1' hz2
    rw [branchRoot1_eq_of_ge_turningPlus hξ hz2 hp₁_gt.le hr1]; exact ⟨hr1, hp₁_gt.le⟩

/-- Coalescence $p_1(z_{c1}(\xi), \xi) = (-\xi + \sqrt{\xi^2 - 8})/4$ for $\xi > \xi_1$. -/
theorem branchRoot1_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) :
    branchRoot1 ξ (zCrit1 ξ) = (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 :=
  branchRoot1_eq_of_ge_turningPlus hξ (zCrit1_neg hξ) le_rfl
    ((branchCutLHS_eq_zero_iff_at_zCrit1 hξ).mpr (Or.inl rfl))

/-- For $\xi > \xi_1$ and $z_{c1}(\xi) \le z \le z_{c2}(\xi)$, `branchRoot2 ξ z` is the unique
root of `branchCutLHS ξ z` in $[p_-, p_+]$. -/
theorem branchRoot2_spec_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z ≤ zCrit2 ξ) :
    branchCutLHS ξ z (branchRoot2 ξ z) = 0 ∧
      (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ≤ branchRoot2 ξ z ∧
      branchRoot2 ξ z ≤ (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 := by
  have hz_neg := hz2.trans_lt (zCrit2_neg hξ); have hord := turningPoints_ordered hξ
  have hm_val := branchCutProfile_turningMinus hξ; have hp_val := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm_val
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp_val
  obtain ⟨p₂, hp₂Icc, hp₂⟩ := intermediate_value_Icc
    (a := turningMinus ξ) (b := turningPlus ξ) hord.2.1.le
    ((continuousOn_branchProfile ξ).mono fun _ hx ↦ lt_of_lt_of_le hord.1 hx.1)
    ⟨hm_val.symm ▸ (neg_le_neg hz2), hp_val.symm ▸ (neg_le_neg hz1)⟩
  have hr2 : branchCutLHS ξ z p₂ = 0 :=
    (branchCutLHS_eq_zero_iff_of_neg hz_neg).mpr ⟨lt_of_lt_of_le hord.1 hp₂Icc.1, hp₂.symm⟩
  rw [branchRoot2_eq_of_mem_turning hξ hz_neg hp₂Icc.1 hp₂Icc.2 hr2]
  exact ⟨hr2, hp₂Icc.1, hp₂Icc.2⟩

/-- Coalescence $p_2(z_{c1}(\xi), \xi) = (-\xi + \sqrt{\xi^2 - 8})/4$ for $\xi > \xi_1$. -/
theorem branchRoot2_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) :
    branchRoot2 ξ (zCrit1 ξ) = (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 :=
  branchRoot2_eq_of_mem_turning hξ (zCrit1_neg hξ) (turningPoints_ordered hξ).2.1.le le_rfl
    ((branchCutLHS_eq_zero_iff_at_zCrit1 hξ).mpr (Or.inl rfl))

/-- Coalescence $p_2(z_{c2}(\xi), \xi) = (-\xi - \sqrt{\xi^2 - 8})/4$ for $\xi > \xi_1$. -/
theorem branchRoot2_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) :
    branchRoot2 ξ (zCrit2 ξ) = (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 :=
  branchRoot2_eq_of_mem_turning hξ (zCrit2_neg hξ) le_rfl (turningPoints_ordered hξ).2.1.le
    ((branchCutLHS_eq_zero_iff_at_zCrit2 hξ).mpr (Or.inl rfl))

/-- For $\xi > \xi_1$ and $z \le z_{c2}(\xi)$, `branchRoot3 ξ z` is the leftmost root
$p_3(z, \xi) \in (-\xi / 2, (-\xi - \sqrt{\xi^2 - 8})/4]$. -/
theorem branchRoot3_spec_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit2 ξ) :
    branchCutLHS ξ z (branchRoot3 ξ z) = 0 ∧
      -ξ / 2 < branchRoot3 ξ z ∧
      branchRoot3 ξ z ≤ (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 := by
  have hz_neg := hz.trans_lt (zCrit2_neg hξ); have hord := turningPoints_ordered hξ
  rcases eq_or_lt_of_le hz with rfl | hz'
  · have hr := (branchCutLHS_eq_zero_iff_at_zCrit2 hξ).mpr (Or.inl rfl)
    rw [branchRoot3_eq_of_le_turningMinus hξ hz_neg le_rfl hr]; exact ⟨hr, hord.1, le_rfl⟩
  · obtain ⟨p₃, hp₃_mem, hr3⟩ := exists_root_lt_turningMinus hξ hz'
    rw [branchRoot3_eq_of_le_turningMinus hξ hz_neg hp₃_mem.2.le hr3]
    exact ⟨hr3, hp₃_mem.1, hp₃_mem.2.le⟩

/-- Coalescence $p_3(z_{c2}(\xi), \xi) = (-\xi - \sqrt{\xi^2 - 8})/4$ for $\xi > \xi_1$. -/
theorem branchRoot3_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) :
    branchRoot3 ξ (zCrit2 ξ) = (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 :=
  branchRoot3_eq_of_le_turningMinus hξ (zCrit2_neg hξ) le_rfl
    ((branchCutLHS_eq_zero_iff_at_zCrit2 hξ).mpr (Or.inl rfl))

/-- Strict separation of all three canonical branches for $\xi > \xi_1$ and
$z_{c1}(\xi) < z < z_{c2}(\xi)$:
$-\xi / 2 < p_3(z, \xi) < p_- < p_2(z, \xi) < p_+ < p_1(z, \xi)$. -/
theorem branchRoot_strict_order {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    -ξ / 2 < branchRoot3 ξ z ∧
      branchRoot3 ξ z < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 < branchRoot2 ξ z ∧
      branchRoot2 ξ z < (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 ∧
      (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < branchRoot1 ξ z := by
  have hz_neg := hz2.trans (zCrit2_neg hξ)
  obtain ⟨p₁, p₂, p₃, hr1, hr2, hr3, hp1_gt, hp2_lo, hp2_hi, hp3_gt, hp3_lt, _⟩ :=
    exists_three_roots_of_Ioo_zCrit1_zCrit2 hξ hz1 hz2
  rw [branchRoot1_eq_of_ge_turningPlus hξ hz_neg hp1_gt.le hr1,
    branchRoot2_eq_of_mem_turning hξ hz_neg hp2_lo.le hp2_hi.le hr2,
    branchRoot3_eq_of_le_turningMinus hξ hz_neg hp3_lt.le hr3]
  exact ⟨hp3_gt, hp3_lt, hp2_lo, hp2_hi, hp1_gt⟩

private lemma turningPlus_lt_branchRoot1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) : turningPlus ξ < branchRoot1 ξ z := by
  have hord := turningPoints_ordered hξ; have hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  have hp_val := branchCutProfile_turningPlus hξ
  change branchProfile ξ (turningPlus ξ) = -zCrit1 ξ at hp_val
  rcases eq_or_lt_of_le hspec.2 with heq | hlt
  · exfalso
    have h1 := neg_branchProfile_eq_of_root
      (by have := hspec.2; linarith [hord.1, hord.2.1]) hspec.1
    rw [← heq] at h1; dsimp [turningPlus] at hp_val h1; linarith
  · exact hlt

private lemma branchRoot3_lt_turningMinus {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    branchRoot3 ξ z < turningMinus ξ := by
  have hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le
  have hm_val := branchCutProfile_turningMinus hξ
  change branchProfile ξ (turningMinus ξ) = -zCrit2 ξ at hm_val
  rcases eq_or_lt_of_le hspec.2.2 with heq | hlt
  · exfalso; have h1 := neg_branchProfile_eq_of_root hspec.2.1.ne' hspec.1
    rw [heq] at h1; dsimp [turningMinus] at hm_val h1; linarith
  · exact hlt

private lemma continuousAt_of_strictMonoOn_inv {f g : ℝ → ℝ} {z : ℝ} (lo hi : ℝ)
    (hgz : g z ∈ Ioo lo hi) (hf_mono : StrictMonoOn f (Ioo lo hi))
    (hlocal : ∀ᶠ y in 𝓝 z, g y ∈ Ioo lo hi ∧ f (g y) = y) : ContinuousAt g z := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 2) (min ((g z - lo) / 2) ((hi - g z) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hgz.1]) (by linarith [hgz.2]))
  have h1 : δ ≤ (g z - lo) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ (hi - g z) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha_mem : g z - δ ∈ Ioo lo hi := ⟨by linarith [hgz.1], by linarith [hgz.2]⟩
  have hb_mem : g z + δ ∈ Ioo lo hi := ⟨by linarith [hgz.1], by linarith [hgz.2]⟩
  have hfgz : f (g z) = z := hlocal.self_of_nhds.2
  have hza : f (g z - δ) < z := by have h := hf_mono ha_mem hgz (by linarith); rwa [hfgz] at h
  have hzb : z < f (g z + δ) := by have h := hf_mono hgz hb_mem (by linarith); rwa [hfgz] at h
  filter_upwards [hlocal, Ioo_mem_nhds hza hzb] with y hy hyIoo
  have hgy_lo : g z - δ < g y := by
    by_contra hle; push Not at hle; linarith [hf_mono.monotoneOn hy.1 ha_mem hle, hy.2, hyIoo.1]
  have hgy_hi : g y < g z + δ := by
    by_contra hge; push Not at hge; linarith [hf_mono.monotoneOn hb_mem hy.1 hge, hy.2, hyIoo.2]
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_root_of_local_mono {ξ z : ℝ} {g : ℝ → ℝ}
    (hp_ne : g z ≠ -ξ / 2) (hquad_ne : 2 * (g z) ^ 2 + ξ * g z + 1 ≠ 0) (hz_ne : z ≠ 0)
    (hcont : ContinuousAt g z) (hlocal : ∀ᶠ y in 𝓝 z, branchCutLHS ξ y (g y) = 0) :
    HasDerivAt g (-(g z + ξ / 2) / (z * (2 * (g z) ^ 2 + ξ * g z + 1))) z := by
  have hden : g z + ξ / 2 ≠ 0 := fun h ↦ hp_ne (by linarith)
  have hinv : ∀ᶠ y in 𝓝 z, -branchProfile ξ (g y) = y :=
    (hlocal.and (hcont.eventually_ne hp_ne)).mono fun _ hy ↦ neg_branchProfile_eq_of_root hy.2 hy.1
  have hf'_ne : (2 * (g z) ^ 2 + ξ * g z + 1) * Real.exp (-(g z) ^ 2 + ξ ^ 2 / 4) /
      (g z + ξ / 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hquad_ne (Real.exp_ne_zero _)) (pow_ne_zero 2 hden)
  have hg := ((hasStrictDerivAt_neg_branchProfile hp_ne).of_local_left_inverse hcont hf'_ne
    hinv).hasDerivAt
  have hroot := hlocal.self_of_nhds; rw [branchCutLHS_apply] at hroot
  have hexp_eq : Real.exp (-(g z) ^ 2 + ξ ^ 2 / 4) = -z * (g z + ξ / 2) := by linarith
  refine hg.congr_deriv ?_; rw [hexp_eq]; field_simp [hz_ne, hquad_ne, hden]

private lemma hasDerivAt_branchRoot_of_strictAntiOn {ξ z : ℝ} (lo hi : ℝ) {g : ℝ → ℝ}
    (hgz : g z ∈ Ioo lo hi) (hne_half : ∀ p ∈ Ioo lo hi, p ≠ -ξ / 2)
    (hquad_ne : 2 * (g z) ^ 2 + ξ * g z + 1 ≠ 0) (hz_ne : z ≠ 0)
    (hanti : StrictAntiOn (branchProfile ξ) (Ioo lo hi))
    (hlocal : ∀ᶠ y in 𝓝 z, g y ∈ Ioo lo hi ∧ branchCutLHS ξ y (g y) = 0) :
    HasDerivAt g (-(g z + ξ / 2) / (z * (2 * (g z) ^ 2 + ξ * g z + 1))) z :=
  hasDerivAt_root_of_local_mono (hne_half _ hgz) hquad_ne hz_ne
    (continuousAt_of_strictMonoOn_inv lo hi hgz (fun _ h1 _ h2 hlt ↦ neg_lt_neg (hanti h1 h2 hlt))
      (hlocal.mono fun _ hy ↦ ⟨hy.1, neg_branchProfile_eq_of_root (hne_half _ hy.1) hy.2⟩))
    (hlocal.mono fun _ h ↦ h.2)

private lemma strictAntiOn_branchProfile_Iio {ξ : ℝ} (hξ : 0 ≤ ξ) :
    StrictAntiOn (branchProfile ξ) (Iio (-ξ / 2)) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have h1 : p₁ < -ξ / 2 := mem_Iio.mp hp₁; have h2 : p₂ < -ξ / 2 := mem_Iio.mp hp₂
  have hden1 : 0 < -p₁ - ξ / 2 := by linarith
  have hden2 : 0 < -p₂ - ξ / 2 := by linarith
  have hp₁_neg : p₁ < 0 := by linarith
  have hp₂_neg : p₂ < 0 := by linarith
  have hsq : p₂ ^ 2 < p₁ ^ 2 := by nlinarith
  have hexp := Real.exp_lt_exp.mpr (by linarith : -p₁ ^ 2 + ξ ^ 2 / 4 < -p₂ ^ 2 + ξ ^ 2 / 4)
  rw [← mul_lt_mul_iff_of_pos_right (mul_pos hden1 hden2)]
  have hl : branchProfile ξ p₁ * ((-p₁ - ξ / 2) * (-p₂ - ξ / 2)) =
      -Real.exp (-p₁ ^ 2 + ξ ^ 2 / 4) * (-p₂ - ξ / 2) := by
    dsimp [branchProfile]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  have hr : branchProfile ξ p₂ * ((-p₁ - ξ / 2) * (-p₂ - ξ / 2)) =
      -Real.exp (-p₂ ^ 2 + ξ ^ 2 / 4) * (-p₁ - ξ / 2) := by
    dsimp [branchProfile]; rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]; ring
  change branchProfile ξ p₂ * ((-p₁ - ξ / 2) * (-p₂ - ξ / 2)) <
    branchProfile ξ p₁ * ((-p₁ - ξ / 2) * (-p₂ - ξ / 2))
  rw [hl, hr]; nlinarith [Real.exp_pos (-p₁ ^ 2 + ξ ^ 2 / 4)]

/-- Derivative of $p_1(z, \xi)$ for $\xi > 0$ and $z > 0$:
$\partial_z p_1 = -(p_1 + \xi / 2) / (z (2 p_1^2 + \xi p_1 + 1))$. -/
theorem hasDerivAt_branchRoot1_of_pos {ξ z : ℝ} (hξ : 0 < ξ) (hz : 0 < z) :
    HasDerivAt (branchRoot1 ξ)
      (-(branchRoot1 ξ z + ξ / 2) /
        (z * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z := by
  have hspec := branchRoot1_spec_of_pos hξ hz; have hp_lt := hspec.2
  have hquad_pos : 0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
    have hp0 : branchRoot1 ξ z < 0 := by linarith
    have hp2 : 2 * branchRoot1 ξ z + ξ < 0 := by linarith
    nlinarith [mul_pos_of_neg_of_neg hp0 hp2]
  have hanti := strictAntiOn_branchProfile_Iio hξ.le
  have hlo_lt : -branchProfile ξ (branchRoot1 ξ z - 1) < z := by
    have h1 := neg_branchProfile_eq_of_root hp_lt.ne hspec.1
    linarith [hanti (show branchRoot1 ξ z - 1 < -ξ / 2 by linarith) hp_lt (by linarith)]
  refine hasDerivAt_branchRoot_of_strictAntiOn (branchRoot1 ξ z - 1) (-ξ / 2)
    ⟨by linarith, hp_lt⟩ (fun _ h ↦ h.2.ne) hquad_pos.ne' hz.ne' (hanti.mono fun _ h ↦ h.2) ?_
  filter_upwards [Ioi_mem_nhds (max_lt hz hlo_lt)] with y hy
  obtain ⟨hy0, _⟩ := max_lt_iff.mp (mem_Ioi.mp hy); have hys := branchRoot1_spec_of_pos hξ hy0
  refine ⟨⟨?_, hys.2⟩, hys.1⟩; by_contra hle; push Not at hle
  have hy_eq := neg_branchProfile_eq_of_root hys.2.ne hys.1
  linarith [hanti.antitoneOn hys.2 (show branchRoot1 ξ z - 1 < -ξ / 2 by linarith) hle]

private lemma neg_branchProfile_xi1_turning : -branchProfile xi1 (-xi1 / 4) = zCrit1 xi1 := by
  dsimp [branchProfile]
  rw [zCrit1_xi1, show -(-xi1 / 4) ^ 2 + xi1 ^ 2 / 4 = 3 / 2 by
    linear_combination (3 / 16 : ℝ) * xi1_sq,
    show -xi1 / 4 + xi1 / 2 = xi1 / 4 by ring, xi1_def, sqrt_eight_eq_two_mul_sqrt_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [← neg_div, div_eq_iff (by positivity)]; linear_combination (Real.exp (3 / 2) / 2) * hsq

/-- Derivative of $p_1(z, \xi)$ in the subcritical regime $0 < \xi \le \xi_1$ and $z < 0$
(away from the inflection point $(\xi, z) = (\xi_1, z_{c1}(\xi_1))$). -/
theorem hasDerivAt_branchRoot1_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (hz : z < 0)
    (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    HasDerivAt (branchRoot1 ξ)
      (-(branchRoot1 ξ z + ξ / 2) /
        (z * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z := by
  have hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz; have hp_gt := hspec.2
  have hquad_pos : 0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
    by_contra h_nonpos; push Not at h_nonpos
    have h8 : 8 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1) =
        (4 * branchRoot1 ξ z + ξ) ^ 2 + (8 - ξ ^ 2) := by ring
    have hξsq : ξ ^ 2 ≤ 8 := (sq_le_sq' (by linarith [xi1_pos]) hξ1).trans_eq xi1_sq
    rcases hne with hlt | hne_z
    · have : ξ ^ 2 < 8 := (sq_lt_sq' (by linarith [xi1_pos]) hlt).trans_eq xi1_sq
      linarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)]
    · have h4 : 4 * branchRoot1 ξ z + ξ = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)])
      have hξ_eq : ξ = xi1 := le_antisymm hξ1 (by
        by_contra hlt; push Not at hlt
        have : ξ ^ 2 < 8 := (sq_lt_sq' (by linarith [xi1_pos]) hlt).trans_eq xi1_sq
        linarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)])
      have hz_eq : z = zCrit1 ξ := by
        have := neg_branchProfile_eq_of_root hp_gt.ne' hspec.1
        rw [show branchRoot1 ξ z = -ξ / 4 by linarith, hξ_eq] at this
        rw [hξ_eq, ← this, neg_branchProfile_xi1_turning]
      exact hne_z hz_eq
  have hanti := strictAntiOn_branchProfile_of_le_xi1 hξ0 hξ1
  have hhi_gt : z < -branchProfile ξ (branchRoot1 ξ z + 1) := by
    have h1 := neg_branchProfile_eq_of_root hp_gt.ne' hspec.1
    linarith [hanti hp_gt (show -ξ / 2 < branchRoot1 ξ z + 1 by linarith) (by linarith)]
  refine hasDerivAt_branchRoot_of_strictAntiOn (-ξ / 2) (branchRoot1 ξ z + 1)
    ⟨hp_gt, by linarith⟩ (fun _ h ↦ h.1.ne') hquad_pos.ne' hz.ne (hanti.mono fun _ h ↦ h.1) ?_
  filter_upwards [Ioo_mem_nhds (show z - 1 < z by linarith) (lt_min hz hhi_gt)] with y hy
  obtain ⟨hy0, _⟩ := lt_min_iff.mp (mem_Ioo.mp hy).2
  have hys := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hy0
  refine ⟨⟨hys.2, ?_⟩, hys.1⟩; by_contra hge; push Not at hge
  have hy_eq := neg_branchProfile_eq_of_root hys.2.ne' hys.1
  linarith [hanti.antitoneOn (show -ξ / 2 < branchRoot1 ξ z + 1 by linarith) hys.2 hge]

/-- Derivative of $p_1(z, \xi)$ in the supercritical regime $\xi > \xi_1$ and
$z_{c1}(\xi) < z < 0$. -/
theorem hasDerivAt_branchRoot1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) :
    HasDerivAt (branchRoot1 ξ)
      (-(branchRoot1 ξ z + ξ / 2) /
        (z * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1))) z := by
  have hord := turningPoints_ordered hξ; have hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  have hp_gt := turningPlus_lt_branchRoot1 hξ hz1 hz2
  have hp_gt_half : -ξ / 2 < branchRoot1 ξ z := by
    dsimp [turningPlus] at hp_gt; linarith [hord.1, hord.2.1]
  have hquad_pos : 0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
    rw [quad_factor_of_gt_xi1 hξ]
    have h1 : 0 < branchRoot1 ξ z - turningMinus ξ := by
      dsimp [turningMinus, turningPlus] at hp_gt ⊢; linarith [hord.2.1]
    nlinarith [sub_pos.mpr hp_gt]
  have hright := strictAntiOn_branchProfile_right hξ
  have hhi_gt : z < -branchProfile ξ (branchRoot1 ξ z + 1) := by
    have h1 := neg_branchProfile_eq_of_root hp_gt_half.ne' hspec.1
    linarith [hright hp_gt.le (show turningPlus ξ ≤ branchRoot1 ξ z + 1 by linarith) (by linarith)]
  refine hasDerivAt_branchRoot_of_strictAntiOn (turningPlus ξ) (branchRoot1 ξ z + 1)
    ⟨hp_gt, by linarith⟩
    (fun _ h ↦ by have := h.1; dsimp [turningPlus] at this; linarith [hord.1, hord.2.1])
    hquad_pos.ne' hz2.ne (hright.mono fun _ h ↦ h.1.le) ?_
  filter_upwards [Ioo_mem_nhds hz1 (lt_min hz2 hhi_gt)] with y hy
  obtain ⟨hy1, hyhi⟩ := mem_Ioo.mp hy; obtain ⟨hy2, hyhi'⟩ := lt_min_iff.mp hyhi
  have hys := branchRoot1_spec_of_gt_xi1 hξ hy1.le hy2
  have hp_lo := turningPlus_lt_branchRoot1 hξ hy1 hy2
  refine ⟨⟨hp_lo, ?_⟩, hys.1⟩
  by_contra hge; push Not at hge
  have hy_eq := neg_branchProfile_eq_of_root (by have := hys.2; linarith [hord.1, hord.2.1]) hys.1
  have hle_plus : turningPlus ξ ≤ branchRoot1 ξ z + 1 := by linarith
  linarith [hright.antitoneOn hle_plus hp_lo.le hge]

/-- Derivative of the middle root $p_2(z, \xi)$ for $\xi > \xi_1$ and
$z_{c1}(\xi) < z < z_{c2}(\xi)$. -/
theorem hasDerivAt_branchRoot2_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    HasDerivAt (branchRoot2 ξ)
      (-(branchRoot2 ξ z + ξ / 2) /
        (z * (2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1))) z := by
  have hz_neg := hz2.trans (zCrit2_neg hξ); have hord := branchRoot_strict_order hξ hz1 hz2
  have hp_gt_half : -ξ / 2 < branchRoot2 ξ z := hord.1.trans (hord.2.1.trans hord.2.2.1)
  have hquad_neg : 2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1 < 0 := by
    rw [quad_factor_of_gt_xi1 hξ]
    have h1 : 0 < branchRoot2 ξ z - turningMinus ξ := sub_pos.mpr hord.2.2.1
    have h2 : branchRoot2 ξ z - turningPlus ξ < 0 := sub_neg.mpr hord.2.2.2.1
    nlinarith
  have hmid := strictMonoOn_branchProfile_turning hξ
  have hlocal : ∀ᶠ y in 𝓝 z, branchRoot2 ξ y ∈ Ioo (turningMinus ξ) (turningPlus ξ) ∧
      branchCutLHS ξ y (branchRoot2 ξ y) = 0 := by
    filter_upwards [Ioo_mem_nhds hz1 hz2] with y hy
    obtain ⟨hy1, hy2⟩ := mem_Ioo.mp hy
    have hy_ord := branchRoot_strict_order hξ hy1 hy2
    exact ⟨⟨hy_ord.2.2.1, hy_ord.2.2.2.1⟩, (branchRoot2_spec_of_gt_xi1 hξ hy1.le hy2.le).1⟩
  have hcont : ContinuousAt (branchRoot2 ξ) z := by
    have hcont_neg : ContinuousAt (fun y ↦ -branchRoot2 ξ y) z :=
      continuousAt_of_strictMonoOn_inv (-turningPlus ξ) (-turningMinus ξ)
        ⟨neg_lt_neg hord.2.2.2.1, neg_lt_neg hord.2.2.1⟩
        (fun u₁ hu₁ u₂ hu₂ hlt ↦ neg_lt_neg (hmid
          ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
          ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩ (neg_lt_neg hlt)))
        (hlocal.mono fun y hy ↦ ⟨⟨neg_lt_neg hy.1.2, neg_lt_neg hy.1.1⟩, by
          simp only [neg_neg]; have h1 := hy.1.1; dsimp [turningMinus] at h1
          exact neg_branchProfile_eq_of_root (by linarith [(turningPoints_ordered hξ).1]) hy.2⟩)
    simpa using hcont_neg.neg
  exact hasDerivAt_root_of_local_mono hp_gt_half.ne' hquad_neg.ne hz_neg.ne hcont
    (hlocal.mono fun _ h ↦ h.2)

/-- Derivative of the leftmost root $p_3(z, \xi)$ for $\xi > \xi_1$ and $z < z_{c2}(\xi)$. -/
theorem hasDerivAt_branchRoot3_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    HasDerivAt (branchRoot3 ξ)
      (-(branchRoot3 ξ z + ξ / 2) /
        (z * (2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1))) z := by
  have hz_neg := hz.trans (zCrit2_neg hξ); have hord := turningPoints_ordered hξ
  have hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le; have hp_lt := branchRoot3_lt_turningMinus hξ hz
  have hquad_pos : 0 < 2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1 := by
    rw [quad_factor_of_gt_xi1 hξ]
    have h2 : branchRoot3 ξ z - turningPlus ξ < 0 := by
      dsimp [turningMinus, turningPlus] at hp_lt ⊢; linarith [hord.2.1]
    nlinarith [sub_neg.mpr hp_lt]
  refine hasDerivAt_branchRoot_of_strictAntiOn (-ξ / 2) (turningMinus ξ)
    ⟨hspec.2.1, hp_lt⟩ (fun _ h ↦ h.1.ne')
    hquad_pos.ne' hz_neg.ne ((strictAntiOn_branchProfile_left hξ).mono fun _ h ↦ ⟨h.1, h.2.le⟩) ?_
  filter_upwards [Ioo_mem_nhds (show z - 1 < z by linarith) hz] with y hy
  have hy2 := (mem_Ioo.mp hy).2
  exact ⟨⟨(branchRoot3_spec_of_gt_xi1 hξ hy2.le).2.1, branchRoot3_lt_turningMinus hξ hy2⟩,
    (branchRoot3_spec_of_gt_xi1 hξ hy2.le).1⟩

end Analysis
end
end Papers.arxiv_2307_15041
