module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas L. P. Lundström, Gunnar J.
   Söderbacka, "Analytical approximations of Lotka-Volterra integrals", arXiv:2311.03069,
   https://arxiv.org/abs/2311.03069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lotka-Volterra integral equation and inverse factor

This module formalizes the auxiliary function $Z(z) = \ln z / z$, the unique solution
$x(y) = -W_0(-y e^{-y}) \in (0, 1)$ of $x - \ln x = y - \ln y$ for $y > 1$, its scaled
counterpart $x - a \ln x = y - a \ln y$ ($0 < x < a < y$), and the decreasing factor
$z(y) = e^{x(y)} \in (1, e)$ from Sections 1 and 2 of Niklas L. P. Lundström and Gunnar J.
Söderbacka, "Analytical approximations of Lotka-Volterra integrals" (arXiv:2311.03069, CC0 1.0).

## Main declarations

* `Papers.arxiv_2311_03069.logSubFn`: auxiliary function $Z(z) = \ln z / z$ (Eq. (2.1)).
* `Papers.arxiv_2311_03069.mul_exp_neg_pos`,
  `Papers.arxiv_2311_03069.mul_exp_neg_lt_exp_neg_one`: range bounds $0 < y e^{-y} < e^{-1}$
  for $y > 1$.
* `Papers.arxiv_2311_03069.invIntegralSol` and
  `Papers.arxiv_2311_03069.scaled_log_sub_eq_iff`: unique solution $x \in (0, 1)$ of
  $x - \ln x = y - \ln y$ for $y > 1$, and its scaled version.
* `Papers.arxiv_2311_03069.invIntegralFactor`: decreasing factor $z(y) = e^{x(y)} \in (1, e)$
  satisfying $x = z(y) y e^{-y}$ and $Z(z(y)) = y e^{-y}$.

## Source correspondence

* `LV_2024_05.tex` lines 163–170, 247–254 (Eq. (1.3)):
  `Papers.arxiv_2311_03069.invIntegralSol`, `Papers.arxiv_2311_03069.invIntegralFactor`.
* `LV_2024_05.tex` lines 311–314, 371–413 (Theorem 2.1, Eq. (2.1)):
  `Papers.arxiv_2311_03069.logSubFn`, `Papers.arxiv_2311_03069.scaled_log_sub_eq_iff`,
  `Papers.arxiv_2311_03069.hasDerivAt_invIntegralFactor`,
  `Papers.arxiv_2311_03069.strictAntiOn_invIntegralFactor`.
-/

public section

namespace Papers.arxiv_2311_03069

open Filter Set Topology

/-! ### Auxiliary function `Z(z) = ln z / z` and solution `x - ln x = y - ln y` -/

/-- Auxiliary function $Z(z) = \ln z / z$ in the transformed equation $Z(z) = y e^{-y}$. -/
noncomputable def logSubFn (z : ℝ) : ℝ := Real.log z / z

/-- Definitional unfolding of `logSubFn`. -/
theorem logSubFn_def : logSubFn = fun z ↦ Real.log z / z := by rfl

@[simp, grind =]
theorem logSubFn_apply (z : ℝ) : logSubFn z = Real.log z / z := by rfl

/-- Derivative of `logSubFn` away from zero: $Z'(z) = (1 - \ln z) / z^2$. -/
theorem hasDerivAt_logSubFn {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt logSubFn ((1 - Real.log z) / z ^ 2) z := by
  rw [logSubFn_def]
  refine ((Real.hasDerivAt_log hz).div (hasDerivAt_id z) hz).congr_deriv ?_
  simp only [id_eq]; field_simp [hz]

/-- `logSubFn` is strictly increasing on $[1, e]$. -/
theorem strictMonoOn_logSubFn : StrictMonoOn logSubFn (Set.Icc 1 (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 1 (Real.exp 1)) ?_ fun z hz ↦ ?_
  · exact (Real.continuousOn_log.mono fun z (hz : z ∈ Set.Icc 1 (Real.exp 1)) ↦
      (by linarith [hz.1] : z ≠ 0)).div continuousOn_id
      fun z (hz : z ∈ Set.Icc 1 (Real.exp 1)) ↦ by linarith [hz.1]
  · rw [interior_Icc] at hz
    rw [(hasDerivAt_logSubFn (by linarith [hz.1])).deriv]
    have hlog : Real.log z < 1 := by
      simpa [Real.log_exp] using Real.log_lt_log (by linarith [hz.1]) hz.2
    exact div_pos (sub_pos.mpr hlog) (sq_pos_of_pos (by linarith [hz.1]))

/-- Value of `logSubFn` at `1`. -/
theorem logSubFn_one : logSubFn 1 = 0 := by simp

/-- Value of `logSubFn` at `e`. -/
theorem logSubFn_exp : logSubFn (Real.exp 1) = Real.exp (-1) := by
  simp [Real.exp_neg, one_div]

/-- Positivity of $y e^{-y}$ for $y > 1$. -/
theorem mul_exp_neg_pos {y : ℝ} (hy : 1 < y) : 0 < y * Real.exp (-y) :=
  mul_pos (zero_lt_one.trans hy) (Real.exp_pos (-y))

/-- Strict upper bound $y e^{-y} < e^{-1}$ for $y > 1$. -/
theorem mul_exp_neg_lt_exp_neg_one {y : ℝ} (hy : 1 < y) :
    y * Real.exp (-y) < Real.exp (-1) := by
  have hexp : y < Real.exp (y - 1) := by
    simpa using Real.add_one_lt_exp (sub_ne_zero.mpr hy.ne')
  calc y * Real.exp (-y) < Real.exp (y - 1) * Real.exp (-y) :=
        mul_lt_mul_of_pos_right hexp (Real.exp_pos (-y))
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

private lemma neg_exp_neg_one_lt_neg_mul_exp_neg {y : ℝ} (hy : 1 < y) :
    -Real.exp (-1) < -y * Real.exp (-y) := by linarith [mul_exp_neg_lt_exp_neg_one hy]

/-- The branch $x(y) = -W_0(-y e^{-y})$ solving $x - \ln x = y - \ln y$ in $(0, 1)$ for $y > 1$.
-/
noncomputable def invIntegralSol (y : ℝ) : ℝ := -Real.lambertW (-y * Real.exp (-y))

/-- Definitional unfolding of `invIntegralSol`. -/
theorem invIntegralSol_def :
    invIntegralSol = fun y ↦ -Real.lambertW (-y * Real.exp (-y)) := by rfl

@[simp, grind =]
theorem invIntegralSol_apply (y : ℝ) :
    invIntegralSol y = -Real.lambertW (-y * Real.exp (-y)) := by rfl

/-- Positivity of `invIntegralSol y` for $y > 1$. -/
theorem invIntegralSol_pos {y : ℝ} (hy : 1 < y) : 0 < invIntegralSol y := by
  rw [invIntegralSol_apply, neg_pos, ← Real.lambertW_zero]
  exact Real.lambertW_strictMonoOn (neg_exp_neg_one_lt_neg_mul_exp_neg hy).le
    (neg_nonpos.mpr (Real.exp_pos (-1)).le) (by linarith [mul_exp_neg_pos hy])

/-- Strict upper bound `invIntegralSol y < 1` for $y > 1$. -/
theorem invIntegralSol_lt_one {y : ℝ} (hy : 1 < y) : invIntegralSol y < 1 := by
  rw [invIntegralSol_apply]
  linarith [Real.lambertW_neg_one_lt (neg_exp_neg_one_lt_neg_mul_exp_neg hy)]

/-- `invIntegralSol y` satisfies $x - \ln x = y - \ln y$ for $y > 1$. -/
theorem invIntegralSol_spec {y : ℝ} (hy : 1 < y) :
    invIntegralSol y - Real.log (invIntegralSol y) = y - Real.log y := by
  have hx0 : 0 < invIntegralSol y := invIntegralSol_pos hy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hW := Real.lambertW_mul_exp (neg_exp_neg_one_lt_neg_mul_exp_neg hy).le
  have hmul : invIntegralSol y * Real.exp (-invIntegralSol y) = y * Real.exp (-y) := by
    rw [invIntegralSol_apply, neg_neg]; linarith [hW]
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul hx0.ne' (Real.exp_ne_zero _), Real.log_mul hy0.ne' (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp] at hlog
  linarith

/-- Characterization of `invIntegralSol y` as the unique solution in $(0, 1)$ of
$x - \ln x = y - \ln y$ for $y > 1$. -/
theorem invIntegralSol_eq_iff {x y : ℝ} (hy : 1 < y) :
    (0 < x ∧ x < 1 ∧ x - Real.log x = y - Real.log y) ↔ x = invIntegralSol y := by
  refine ⟨?_, fun h ↦ h ▸ ⟨invIntegralSol_pos hy, invIntegralSol_lt_one hy, invIntegralSol_spec hy⟩⟩
  rintro ⟨hx0, hx1, heq⟩
  have hexp : Real.exp (Real.log x - x) = Real.exp (Real.log y - y) :=
    congrArg Real.exp (by linarith)
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hx0, Real.exp_log (zero_lt_one.trans hy),
    div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg] at hexp
  have hW := (Real.lambertW_eq_iff (neg_exp_neg_one_lt_neg_mul_exp_neg hy).le
    (by linarith)).mpr (by linarith : (-x) * Real.exp (-x) = -y * Real.exp (-y))
  rw [invIntegralSol_apply, hW, neg_neg]

/-- Uniqueness of the solution in $(0, 1)$ to $x - \ln x = y - \ln y$ for $y > 1$. -/
theorem invIntegralSol_unique {x y : ℝ} (hy : 1 < y) (hx0 : 0 < x) (hx1 : x < 1)
    (heq : x - Real.log x = y - Real.log y) : x = invIntegralSol y :=
  (invIntegralSol_eq_iff hy).mp ⟨hx0, hx1, heq⟩

/-- Scaling reduction for $x - a \ln x = y - a \ln y$ with $0 < x < a < y$. -/
theorem scaled_log_sub_eq_iff {a x y : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hxa : x < a) (hay : a < y) :
    x - a * Real.log x = y - a * Real.log y ↔ x = a * invIntegralSol (y / a) := by
  have hy0 : 0 < y := ha.trans hay
  have hxa0 : 0 < x / a := div_pos hx0 ha
  have hxa1 : x / a < 1 := (div_lt_one ha).mpr hxa
  have hya1 : 1 < y / a := (one_lt_div ha).mpr hay
  have hscale : (x - a * Real.log x = y - a * Real.log y) ↔
      (x / a - Real.log (x / a) = y / a - Real.log (y / a)) := by
    rw [Real.log_div hx0.ne' ha.ne', Real.log_div hy0.ne' ha.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hd := congrArg (· / a) h; field_simp [ha.ne'] at hd ⊢; linarith
    · have hm := congrArg (a * ·) h; field_simp [ha.ne'] at hm ⊢; linarith
  rw [hscale]
  refine ⟨fun h ↦ ((div_eq_iff ha.ne').mp ((invIntegralSol_eq_iff hya1).mp ⟨hxa0, hxa1, h⟩)).trans
      (mul_comm _ _),
    fun h ↦ ((invIntegralSol_eq_iff hya1).mpr
      ((div_eq_iff ha.ne').mpr (h.trans (mul_comm _ _)))).2.2⟩

/-- The rescaled factor $z(y) = e^{x(y)} \in (1, e)$ satisfying $x(y) = z(y) y e^{-y}$. -/
noncomputable def invIntegralFactor (y : ℝ) : ℝ := Real.exp (invIntegralSol y)

/-- Definitional unfolding of `invIntegralFactor`. -/
theorem invIntegralFactor_def :
    invIntegralFactor = fun y ↦ Real.exp (invIntegralSol y) := by rfl

@[simp, grind =]
theorem invIntegralFactor_apply (y : ℝ) :
    invIntegralFactor y = Real.exp (invIntegralSol y) := by rfl

/-- Strict lower bound `1 < invIntegralFactor y` for $y > 1$. -/
theorem one_lt_invIntegralFactor {y : ℝ} (hy : 1 < y) : 1 < invIntegralFactor y :=
  Real.one_lt_exp_iff.mpr (invIntegralSol_pos hy)

/-- Strict upper bound `invIntegralFactor y < Real.exp 1` for $y > 1$. -/
theorem invIntegralFactor_lt_exp {y : ℝ} (hy : 1 < y) : invIntegralFactor y < Real.exp 1 :=
  Real.exp_lt_exp.mpr (invIntegralSol_lt_one hy)

/-- Factor representation $x(y) = z(y) y e^{-y}$ for $y > 1$. -/
theorem invIntegralSol_eq_mul {y : ℝ} (hy : 1 < y) :
    invIntegralSol y = invIntegralFactor y * (y * Real.exp (-y)) := by
  have hspec := invIntegralSol_spec hy
  have hlog : Real.log (invIntegralSol y) =
      Real.log (invIntegralFactor y * (y * Real.exp (-y))) := by
    rw [invIntegralFactor_apply, Real.log_mul (Real.exp_pos _).ne' (mul_exp_neg_pos hy).ne',
      Real.log_exp, Real.log_mul (zero_lt_one.trans hy).ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith
  exact Real.log_injOn_pos (invIntegralSol_pos hy)
    (mul_pos (Real.exp_pos _) (mul_exp_neg_pos hy)) hlog

/-- Quotient representation $z(y) = x(y) / (y e^{-y})$ for $y > 1$. -/
theorem invIntegralFactor_eq_div {y : ℝ} (hy : 1 < y) :
    invIntegralFactor y = invIntegralSol y / (y * Real.exp (-y)) :=
  eq_div_of_mul_eq (mul_exp_neg_pos hy).ne' (invIntegralSol_eq_mul hy).symm

/-- Fixed-point equation $Z(z(y)) = y e^{-y}$ for $y > 1$. -/
theorem logSubFn_invIntegralFactor {y : ℝ} (hy : 1 < y) :
    logSubFn (invIntegralFactor y) = y * Real.exp (-y) := by
  rw [logSubFn_apply]
  conv_lhs => lhs; rw [invIntegralFactor_apply, Real.log_exp]
  rw [invIntegralSol_eq_mul hy]
  field_simp [(Real.exp_pos _).ne']

/-- Uniqueness of the solution $z \in (1, e)$ to $Z(z) = y e^{-y}$ for $y > 1$. -/
theorem invIntegralFactor_eq_of_logSubFn_eq {y z : ℝ} (hy : 1 < y) (hz1 : 1 < z)
    (hze : z < Real.exp 1) (hz : logSubFn z = y * Real.exp (-y)) : z = invIntegralFactor y :=
  strictMonoOn_logSubFn.injOn ⟨hz1.le, hze.le⟩
    ⟨(one_lt_invIntegralFactor hy).le, (invIntegralFactor_lt_exp hy).le⟩
    (hz.trans (logSubFn_invIntegralFactor hy).symm)

/-- Derivative of `invIntegralFactor` for $y > 1$:
$z'(y) = z(y)^2 e^{-y} \frac{1 - y}{1 - \ln z(y)}$. -/
theorem hasDerivAt_invIntegralFactor {y : ℝ} (hy : 1 < y) :
    HasDerivAt invIntegralFactor
      ((invIntegralFactor y) ^ 2 * Real.exp (-y) *
        ((1 - y) / (1 - Real.log (invIntegralFactor y)))) y := by
  have hg_deriv :
      HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-t)) ((y - 1) * Real.exp (-y)) y := by
    refine ((hasDerivAt_neg y).mul ((hasDerivAt_neg y).exp)).congr_deriv ?_
    ring
  have hW_deriv :=
    (Real.hasDerivAt_lambertW (neg_exp_neg_one_lt_neg_mul_exp_neg hy)).comp y hg_deriv
  have hx_deriv : HasDerivAt invIntegralSol
      (-(Real.exp (invIntegralSol y) / (1 - invIntegralSol y) * ((y - 1) * Real.exp (-y)))) y := by
    rw [invIntegralSol_def]
    refine hW_deriv.neg.congr_deriv ?_
    dsimp only; ring
  refine (invIntegralFactor_def ▸ hx_deriv.exp).congr_deriv ?_
  have hlog : Real.log (invIntegralFactor y) = invIntegralSol y := by
    rw [invIntegralFactor_apply, Real.log_exp]
  rw [hlog, ← invIntegralFactor_apply]
  field_simp [sub_ne_zero.mpr (invIntegralSol_lt_one hy).ne']
  ring

/-- `invIntegralFactor` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_invIntegralFactor : StrictAntiOn invIntegralFactor (Set.Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun y hy ↦ (hasDerivAt_invIntegralFactor hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_invIntegralFactor hy).deriv]
  have hz0 : 0 < invIntegralFactor y := zero_lt_one.trans (one_lt_invIntegralFactor hy)
  have hlog_lt : Real.log (invIntegralFactor y) < 1 := by
    rw [invIntegralFactor_apply, Real.log_exp]; exact invIntegralSol_lt_one hy
  exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hz0) (Real.exp_pos (-y)))
    (div_neg_of_neg_of_pos (sub_neg.mpr hy) (sub_pos.mpr hlog_lt))


end Papers.arxiv_2311_03069

end
