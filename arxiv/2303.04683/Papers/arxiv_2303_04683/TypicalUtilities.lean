module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v2), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PseudoContinuity.GeneralizedConvex
public import Papers.arxiv_2303_04683.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Typical Metaverse Utility Classes, Semistrict Quasiconcavity, and Power-Only Optimization

This module formalizes Section 7.1, Appendix E.2, Footnote 7, and Lemma 9
(`\label{lemma-quasiconvex}` in Appendix C.1 and its proof in Appendix D.1) of
`arXiv:2303.04683v2`:
1. **Typical Metaverse Utilities and Heterogeneous Mixes (§7.1, App. E.2)**: Type 1 (`type1Utility`,
   `type1UtilityShifted`, Eq. 29), Type 2 (`type2Utility`, `type2UtilityShifted`, Eq. 30), and
   Type 3 (`type3Utility`, `type3UtilityShifted`, Eq. 31) utilities, strict concavity on
   $(0, \infty)$, right-continuity at $0$, $\lim_{x \to \infty} f_n'(x) = 0$, and `Condition2`.
2. **Semistrict Quasiconcavity / Quasiconvexity and Bridges (Footnote 7)**:
   `IsSemistrictQuasiconcaveOn`, `IsSemistrictQuasiconvexOn`, and bridges to
   `_root_.IsSemiStrictlyQuasiconvexOn` and `_root_.IsPseudoConvexOn`.
3. **Power Thresholds, Repaired Lemma 9(i), and Counterexample (App. C.1 & D.1)**:
   `FDMANetwork.minPowerGivenB`, `FDMANetwork.secPowerGivenB`, repaired Lemma 9(i), and
   `exists_counterexample_lemma9_not_quasiconvex`.
4. **Asymptotic Decay, Stationary Power Existence, and Lemma 9(ii) (App. C.1 & D.1)**:
   `FDMANetwork.tendsto_userUEE_power_atTop_zero`, `FDMANetwork.exists_stationary_power_userUEE`,
   `FDMANetwork.userUEE_max_at_max_minPower_stationary`,
   `FDMANetwork.userUEE_max_at_minPower_of_deriv_nonpos`, and
   `exists_counterexample_lemma9_no_stationary_power_of_pos_at_zero`.

## Main declarations

* `Papers.arxiv_2303_04683.type1Utility`, `type2Utility`, `type3Utility` (+ `*Shifted` variants)
* `Papers.arxiv_2303_04683.FDMANetwork.strictConcave_and_tendsto_zero_of_heterogeneous_utilities`
* `Papers.arxiv_2303_04683.IsSemistrictQuasiconcaveOn`, `IsSemistrictQuasiconvexOn`
* `Papers.arxiv_2303_04683.isSemiStrictlyQuasiconvexOn_iff_quasiconvex_and_semistrict`
* `Papers.arxiv_2303_04683.FDMANetwork.minPowerGivenB`, `FDMANetwork.secPowerGivenB`
* `Papers.arxiv_2303_04683.FDMANetwork.isPseudoconcaveOn_userUEE_power`,
  `FDMANetwork.isSemistrictQuasiconcaveOn_userUEE_power`,
  `FDMANetwork.isSemiStrictlyQuasiconvexOn_neg_userUEE_power`
* `Papers.arxiv_2303_04683.exists_counterexample_lemma9_not_quasiconvex`,
  `exists_counterexample_lemma9_no_stationary_power_of_pos_at_zero`
* `Papers.arxiv_2303_04683.FDMANetwork.tendsto_userUEE_power_atTop_zero`,
  `FDMANetwork.exists_stationary_power_userUEE`,
  `FDMANetwork.userUEE_max_at_max_minPower_stationary`,
  `FDMANetwork.userUEE_max_at_minPower_of_deriv_nonpos`

## Source correspondence

* Section 7.1 Eqs. (29)–(31) & Appendix E.2: `type1Utility`, `type2Utility`, `type3Utility`,
  `type1UtilityShifted`, `type2UtilityShifted`, `type3UtilityShifted`,
  `FDMANetwork.condition2_of_type1Utility`, `FDMANetwork.condition2_of_type2Utility`,
  `FDMANetwork.condition2_of_type3Utility`,
  `FDMANetwork.strictConcave_and_tendsto_zero_of_heterogeneous_utilities`.
* Appendix C.1 & D.1 Eq. (43), Footnote 7, and
  Lemma 9: `FDMANetwork.minPowerGivenB`, `FDMANetwork.secPowerGivenB`,
  `IsSemistrictQuasiconcaveOn`, `FDMANetwork.isPseudoconcaveOn_userUEE_power`,
  `FDMANetwork.isSemistrictQuasiconcaveOn_userUEE_power`,
  `FDMANetwork.tendsto_userUEE_power_atTop_zero`, `FDMANetwork.exists_stationary_power_userUEE`,
  `FDMANetwork.userUEE_max_at_max_minPower_stationary`,
  `FDMANetwork.userUEE_max_at_minPower_of_deriv_nonpos`,
  `exists_counterexample_lemma9_no_stationary_power_of_pos_at_zero`.

## Formalization Notes

1. **Lemma 9(i) (`\label{lemma-quasiconvex}`, line 3535)**: states that
   $p_n \mapsto \varphi_n(p_n, B_n)$ is "pseudoconvex and semistrictly quasiconvex" on
   $[p_n^{\min}, \infty)$, whereas it is pseudoconcave and semistrictly quasiconcave; see
   `exists_counterexample_lemma9_not_quasiconvex`, `FDMANetwork.isPseudoconcaveOn_userUEE_power`,
   and `FDMANetwork.isSemistrictQuasiconcaveOn_userUEE_power`.
2. **Lemma 9(ii) and Appendix D.1 (`\label{lemma-quasiconvex}`, lines 3537 and 3838)**:
   Appendix D.1 assumes $\varphi_n(p_n^{\sec}, B_n) = 0$ ($f_n(0) = 0$) to obtain an interior
   stationary point on $(p_n^{\sec}, \infty)$, whereas Condition 2 and
   Section 7.1 allow $f_n(0) > 0$, where $\partial_{p_n} \varphi_n < 0$ can hold throughout
   $(p_n^{\sec}, \infty)$ with the maximum on $[p_n^{\min}, \infty)$ at $p_n^{\min}$; see
   `exists_counterexample_lemma9_no_stationary_power_of_pos_at_zero`,
   `FDMANetwork.exists_stationary_power_userUEE`, and
   `FDMANetwork.userUEE_max_at_minPower_of_deriv_nonpos`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683

local macro "_root_.IsSemiStrictlyQuasiconvexOn" : term =>
  `(PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn)
local macro "_root_.IsPseudoConvexOn" : term =>
  `(PaperLib.PseudoContinuity.IsPseudoConvexOn)

/-! ### 1. Three Typical Metaverse Utility Classes and Heterogeneous Mixes (§7.1, App. E.2) -/

/-- Type 1 logarithmic utility $f(x) = k_1 + k_2 \ln(1 + a x)$ (Section 7.1, Eq. 29). -/
def type1Utility (k1 k2 a x : ℝ) : ℝ := k1 + k2 * Real.log (1 + a * x)

/-- Definitional unfolding of `type1Utility`. -/
theorem type1Utility_def (k1 k2 a x : ℝ) :
    type1Utility k1 k2 a x = k1 + k2 * Real.log (1 + a * x) := rfl

/-- Shifted Type 1 logarithmic utility $f(x) = \kappa \ln(b + a x)$ (Eq. 29). -/
def type1UtilityShifted (κ b a x : ℝ) : ℝ := κ * Real.log (b + a * x)

/-- Definitional unfolding of `type1UtilityShifted`. -/
theorem type1UtilityShifted_def (κ b a x : ℝ) :
    type1UtilityShifted κ b a x = κ * Real.log (b + a * x) := rfl

/-- Setting $b = 1$ in `type1UtilityShifted` recovers `type1Utility 0 κ a`. -/
theorem type1UtilityShifted_one_eq_type1Utility (κ a : ℝ) :
    type1UtilityShifted κ 1 a = type1Utility 0 κ a := by
  ext x; simp [type1UtilityShifted, type1Utility]

/-- First derivative of `type1UtilityShifted κ b a` on $(0, \infty)$ for $b \ge 0$ and $a > 0$. -/
private lemma hasDerivAt_type1UtilityShifted {κ b a x : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (type1UtilityShifted κ b a) (κ * a / (b + a * x)) x := by
  have hpos : 0 < b + a * x := add_pos_of_nonneg_of_pos hb (mul_pos ha hx)
  have hinner : HasDerivAt (fun y : ℝ ↦ b + a * y) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).const_add b
  unfold type1UtilityShifted
  convert (hinner.log hpos.ne').const_mul κ using 1; ring

/-- Second derivative of `type1UtilityShifted κ b a` on $(0, \infty)$ for $b \ge 0$ and $a > 0$. -/
private lemma hasDerivAt_deriv_type1UtilityShifted {κ b a x : ℝ} (hb : 0 ≤ b) (ha : 0 < a)
    (hx : 0 < x) :
    HasDerivAt (deriv (type1UtilityShifted κ b a)) (-κ * a ^ 2 / (b + a * x) ^ 2) x := by
  have hpos : 0 < b + a * x := add_pos_of_nonneg_of_pos hb (mul_pos ha hx)
  have hinner : HasDerivAt (fun y : ℝ ↦ b + a * y) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).const_add b
  have hinv : HasDerivAt (fun y : ℝ ↦ (b + a * y)⁻¹) (-a / (b + a * x) ^ 2) x := hinner.inv hpos.ne'
  have hq : HasDerivAt (fun y : ℝ ↦ κ * a / (b + a * y)) (-κ * a ^ 2 / (b + a * x) ^ 2) x := by
    convert (hinv.const_mul (κ * a)) using 1; · ext y; ring
    · ring
  refine hq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact (hasDerivAt_type1UtilityShifted hb ha hy).deriv

/-- Strict concavity of `type1UtilityShifted κ b a` on $(0, \infty)$ for $\kappa > 0$, $b \ge 0$,
and $a > 0$. -/
theorem strictConcaveOn_type1UtilityShifted {κ b a : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) (ha : 0 < a) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (type1UtilityShifted κ b a) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hne u v hu hv huv ↦ ?_⟩
  simp only [mem_Ioi] at hx hy
  have hbx : b + a * x ∈ Ioi (0 : ℝ) := add_pos_of_nonneg_of_pos hb (mul_pos ha hx)
  have hby : b + a * y ∈ Ioi (0 : ℝ) := add_pos_of_nonneg_of_pos hb (mul_pos ha hy)
  have hne' : b + a * x ≠ b + a * y := fun h ↦ hne (mul_left_cancel₀ ha.ne' (by linarith))
  have hcomb : u • (b + a * x) + v • (b + a * y) = b + a * (u • x + v • y) := by
    simp only [smul_eq_mul]; linear_combination b * huv
  have hlt := strictConcaveOn_log_Ioi.2 hbx hby hne' hu hv huv
  rw [hcomb] at hlt; simp only [type1UtilityShifted, smul_eq_mul] at hlt ⊢
  linarith [mul_lt_mul_of_pos_left hlt hκ]

/-- First derivative of `type1Utility` on $(0, \infty)$ for $a > 0$. -/
theorem hasDerivAt_type1Utility {k1 k2 a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (type1Utility k1 k2 a) (k2 * a / (1 + a * x)) x :=
  (hasDerivAt_type1UtilityShifted zero_le_one ha hx (κ := k2)).const_add k1

/-- Differentiability of `type1Utility` on $(0, \infty)$ for $a > 0$. -/
theorem differentiableAt_type1Utility {k1 k2 a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    DifferentiableAt ℝ (type1Utility k1 k2 a) x :=
  (hasDerivAt_type1Utility ha hx).differentiableAt

/-- Value of the first derivative of `type1Utility` on $(0, \infty)$. -/
theorem deriv_type1Utility {k1 k2 a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (type1Utility k1 k2 a) x = k2 * a / (1 + a * x) := (hasDerivAt_type1Utility ha hx).deriv

/-- Strict positivity of the first derivative of `type1Utility` on $(0, \infty)$. -/
theorem deriv_type1Utility_pos {k1 k2 a x : ℝ} (hk2 : 0 < k2) (ha : 0 < a) (hx : 0 < x) :
    0 < deriv (type1Utility k1 k2 a) x := by rw [deriv_type1Utility ha hx]; positivity

/-- Second derivative of `type1Utility` on $(0, \infty)$ for $a > 0$. -/
theorem hasDerivAt_deriv_type1Utility {k1 k2 a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (deriv (type1Utility k1 k2 a)) (-k2 * a ^ 2 / (1 + a * x) ^ 2) x := by
  refine (hasDerivAt_deriv_type1UtilityShifted zero_le_one ha hx (κ := k2)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  rw [deriv_type1Utility ha hy, (hasDerivAt_type1UtilityShifted zero_le_one ha hy).deriv]

/-- Value of the second derivative of `type1Utility` on $(0, \infty)$. -/
theorem deriv2_type1Utility {k1 k2 a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    deriv (deriv (type1Utility k1 k2 a)) x = -k2 * a ^ 2 / (1 + a * x) ^ 2 :=
  (hasDerivAt_deriv_type1Utility ha hx).deriv

/-- Strict negativity of the second derivative of `type1Utility` on $(0, \infty)$. -/
theorem deriv2_type1Utility_neg {k1 k2 a x : ℝ} (hk2 : 0 < k2) (ha : 0 < a) (hx : 0 < x) :
    deriv (deriv (type1Utility k1 k2 a)) x < 0 := by
  rw [deriv2_type1Utility ha hx]
  exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos ha]) (by positivity)

/-- Strict concavity of `type1Utility k1 k2 a` on $(0, \infty)$ for $k_2 > 0$ and $a > 0$. -/
theorem strictConcaveOn_type1Utility {k1 k2 a : ℝ} (hk2 : 0 < k2) (ha : 0 < a) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (type1Utility k1 k2 a) := by
  refine ((strictConcaveOn_type1UtilityShifted hk2 zero_le_one ha).add_const k1).congr fun x _ ↦ ?_
  simp [type1Utility, type1UtilityShifted, add_comm]

/-- Concavity of `type1Utility k1 k2 a` on $(0, \infty)$ for $k_2 > 0$ and $a > 0$. -/
theorem concaveOn_type1Utility {k1 k2 a : ℝ} (hk2 : 0 < k2) (ha : 0 < a) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (type1Utility k1 k2 a) :=
  (strictConcaveOn_type1Utility hk2 ha).concaveOn

/-- Right-continuity of `type1Utility k1 k2 a` at $0$. -/
theorem continuousWithinAt_type1Utility_zero {k1 k2 a : ℝ} :
    ContinuousWithinAt (type1Utility k1 k2 a) (Ioi (0 : ℝ)) 0 := by
  have hinner : ContinuousAt (fun x : ℝ ↦ 1 + a * x) 0 :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  exact (continuousAt_const.add
    (continuousAt_const.mul (hinner.log (by norm_num)))).continuousWithinAt

/-- Marginal utility of `type1Utility k1 k2 a` vanishes as $x \to \infty$ for $a > 0$
(used in Lemma B.1). -/
theorem tendsto_deriv_type1Utility_atTop_zero {k1 k2 a : ℝ} (ha : 0 < a) :
    Tendsto (deriv (type1Utility k1 k2 a)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun x : ℝ ↦ 1 + a * x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop ha)
  have hq : Tendsto (fun x : ℝ ↦ k2 * a / (1 + a * x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlin).const_mul (k2 * a)
  exact hq.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hx ↦ (deriv_type1Utility ha hx).symm)

/-- Any network with shifted Type 1 utilities $f_n(x) = \kappa_n \ln(b_n + a_n x)$ ($\kappa_n > 0$,
$b_n \ge 0$, $a_n > 0$, Eq. 29) satisfies `Condition2`. -/
theorem FDMANetwork.condition2_of_type1UtilityShifted {N : ℕ} (sys : FDMANetwork N)
    (κ b a : Fin N → ℝ) (hκ : ∀ n, 0 < κ n) (hb : ∀ n, 0 ≤ b n) (ha : ∀ n, 0 < a n)
    (hfun : ∀ n, sys.utilityFun n = type1UtilityShifted (κ n) (b n) (a n)) :
    sys.Condition2 where
  concaveOn_Ioi n :=
    (hfun n).symm ▸ (strictConcaveOn_type1UtilityShifted (hκ n) (hb n) (ha n)).concaveOn
  differentiableOn_Ioi n _ hx :=
    (hfun n).symm ▸ (hasDerivAt_type1UtilityShifted (hb n) (ha n) hx).differentiableAt
  second_differentiableOn_Ioi n _ hx :=
    (hfun n).symm ▸ (hasDerivAt_deriv_type1UtilityShifted (hb n) (ha n) hx).differentiableAt
  deriv_pos n x hx := by
    rw [hfun n, (hasDerivAt_type1UtilityShifted (hb n) (ha n) hx).deriv]
    exact div_pos (mul_pos (hκ n) (ha n)) (add_pos_of_nonneg_of_pos (hb n) (mul_pos (ha n) hx))
  deriv2_nonpos n x hx := by
    rw [hfun n, (hasDerivAt_deriv_type1UtilityShifted (hb n) (ha n) hx).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hκ n, sq_pos_of_pos (ha n)]) (sq_nonneg _)

/-- Type 2 exponential utility $f(x) = d_1 - d_2 e^{-a x}$ (Section 7.1, Eq. 30). -/
def type2Utility (d1 d2 a x : ℝ) : ℝ := d1 - d2 * Real.exp (-a * x)

/-- Definitional unfolding of `type2Utility`. -/
theorem type2Utility_def (d1 d2 a x : ℝ) :
    type2Utility d1 d2 a x = d1 - d2 * Real.exp (-a * x) := rfl

/-- Shifted Type 2 utility $f(x) = \kappa (1 - e^{-a x + c})$ (Eq. 30). -/
def type2UtilityShifted (κ a c x : ℝ) : ℝ := κ * (1 - Real.exp (-a * x + c))

/-- Definitional unfolding of `type2UtilityShifted`. -/
theorem type2UtilityShifted_def (κ a c x : ℝ) :
    type2UtilityShifted κ a c x = κ * (1 - Real.exp (-a * x + c)) := rfl

/-- Exact reduction of `type2UtilityShifted κ a c` to `type2Utility κ (κ * Real.exp c) a`. -/
theorem type2UtilityShifted_eq_type2Utility (κ a c : ℝ) :
    type2UtilityShifted κ a c = type2Utility κ (κ * Real.exp c) a := by
  ext x; simp only [type2UtilityShifted, type2Utility, Real.exp_add]; ring

/-- First derivative of `type2Utility`. -/
theorem hasDerivAt_type2Utility (d1 d2 a x : ℝ) :
    HasDerivAt (type2Utility d1 d2 a) (d2 * a * Real.exp (-a * x)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a)) x :=
    (Real.hasDerivAt_exp (-a * x)).comp x hinner
  have hsub : HasDerivAt (type2Utility d1 d2 a) (0 - d2 * (Real.exp (-a * x) * (-a))) x :=
    (hasDerivAt_const x d1).sub (hexp.const_mul d2)
  convert hsub using 1; ring

/-- Global differentiability of `type2Utility`. -/
theorem differentiableAt_type2Utility (d1 d2 a x : ℝ) :
    DifferentiableAt ℝ (type2Utility d1 d2 a) x :=
  (hasDerivAt_type2Utility d1 d2 a x).differentiableAt

/-- Value of the first derivative of `type2Utility`. -/
theorem deriv_type2Utility (d1 d2 a x : ℝ) :
    deriv (type2Utility d1 d2 a) x = d2 * a * Real.exp (-a * x) :=
  (hasDerivAt_type2Utility d1 d2 a x).deriv

/-- Strict positivity of the first derivative of `type2Utility` for $d_2 > 0$ and $a > 0$. -/
theorem deriv_type2Utility_pos {d1 d2 a : ℝ} (hd2 : 0 < d2) (ha : 0 < a) (x : ℝ) :
    0 < deriv (type2Utility d1 d2 a) x := by rw [deriv_type2Utility]; positivity

/-- Second derivative of `type2Utility`. -/
theorem hasDerivAt_deriv_type2Utility (d1 d2 a x : ℝ) :
    HasDerivAt (deriv (type2Utility d1 d2 a)) (-d2 * a ^ 2 * Real.exp (-a * x)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ -a * y) (-a) x := by
    simpa using (hasDerivAt_id x).const_mul (-a)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a)) x :=
    (Real.hasDerivAt_exp (-a * x)).comp x hinner
  have hmul : HasDerivAt (fun y : ℝ ↦ (d2 * a) * Real.exp (-a * y))
      ((d2 * a) * (Real.exp (-a * x) * (-a))) x := hexp.const_mul (d2 * a)
  rw [funext (deriv_type2Utility d1 d2 a)]; convert hmul using 1; ring

/-- Value of the second derivative of `type2Utility`. -/
theorem deriv2_type2Utility (d1 d2 a x : ℝ) :
    deriv (deriv (type2Utility d1 d2 a)) x = -d2 * a ^ 2 * Real.exp (-a * x) :=
  (hasDerivAt_deriv_type2Utility d1 d2 a x).deriv

/-- Strict negativity of the second derivative of `type2Utility` for $d_2 > 0$ and $a > 0$. -/
theorem deriv2_type2Utility_neg {d1 d2 a : ℝ} (hd2 : 0 < d2) (ha : 0 < a) (x : ℝ) :
    deriv (deriv (type2Utility d1 d2 a)) x < 0 := by
  rw [deriv2_type2Utility]
  linarith [show 0 < d2 * a ^ 2 * Real.exp (-a * x) by positivity]

/-- Strict concavity of `type2Utility d1 d2 a` on $(0, \infty)$ for $d_2 > 0$ and $a > 0$. -/
theorem strictConcaveOn_type2Utility {d1 d2 a : ℝ} (hd2 : 0 < d2) (ha : 0 < a) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (type2Utility d1 d2 a) := by
  refine ⟨convex_Ioi 0, fun x _ y _ hne u v hu hv huv ↦ ?_⟩
  have hne' : -a * x ≠ -a * y := fun h ↦ hne (mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') h)
  have hcomb : u • (-a * x) + v • (-a * y) = -a * (u • x + v • y) := by
    simp only [smul_eq_mul]; ring
  have hlt := strictConvexOn_exp.2 (mem_univ (-a * x)) (mem_univ (-a * y)) hne' hu hv huv
  rw [hcomb] at hlt; simp only [type2Utility, smul_eq_mul] at hlt ⊢
  have hd1 : u * d1 + v * d1 = d1 := by linear_combination d1 * huv
  linarith [mul_lt_mul_of_pos_left hlt hd2]

/-- Concavity of `type2Utility d1 d2 a` on $(0, \infty)$ for $d_2 > 0$ and $a > 0$. -/
theorem concaveOn_type2Utility {d1 d2 a : ℝ} (hd2 : 0 < d2) (ha : 0 < a) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (type2Utility d1 d2 a) :=
  (strictConcaveOn_type2Utility hd2 ha).concaveOn

/-- Right-continuity of `type2Utility d1 d2 a` at $0$. -/
theorem continuousWithinAt_type2Utility_zero {d1 d2 a : ℝ} :
    ContinuousWithinAt (type2Utility d1 d2 a) (Ioi (0 : ℝ)) 0 := by
  have hcont : Continuous (type2Utility d1 d2 a) := by unfold type2Utility; fun_prop
  exact hcont.continuousAt.continuousWithinAt

/-- Marginal utility of `type2Utility d1 d2 a` vanishes as $x \to \infty$ for $a > 0$. -/
theorem tendsto_deriv_type2Utility_atTop_zero {d1 d2 a : ℝ} (ha : 0 < a) :
    Tendsto (deriv (type2Utility d1 d2 a)) atTop (𝓝 0) := by
  rw [funext (deriv_type2Utility d1 d2 a)]
  have hbot : Tendsto (fun x : ℝ ↦ -a * x) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
  simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (d2 * a)

/-- Type 3 Cobb–Douglas power utility $f(x) = b x^a$ (Section 7.1, Eq. 31). -/
def type3Utility (b a x : ℝ) : ℝ := b * x ^ a

/-- Definitional unfolding of `type3Utility`. -/
theorem type3Utility_def (b a x : ℝ) : type3Utility b a x = b * x ^ a := rfl

/-- Shifted Type 3 utility $f(x) = \kappa (x + d)^a$ (Eq. 31). -/
def type3UtilityShifted (κ d a x : ℝ) : ℝ := κ * (x + d) ^ a

/-- Definitional unfolding of `type3UtilityShifted`. -/
theorem type3UtilityShifted_def (κ d a x : ℝ) : type3UtilityShifted κ d a x = κ * (x + d) ^ a := rfl

/-- Setting $d = 0$ in `type3UtilityShifted` recovers `type3Utility`. -/
theorem type3UtilityShifted_zero_eq_type3Utility (κ a : ℝ) :
    type3UtilityShifted κ 0 a = type3Utility κ a := by
  ext x; simp [type3UtilityShifted, type3Utility]

/-- First derivative of `type3UtilityShifted κ d a` on $(0, \infty)$ for $d \ge 0$. -/
private lemma hasDerivAt_type3UtilityShifted {κ d a x : ℝ} (hd : 0 ≤ d) (hx : 0 < x) :
    HasDerivAt (type3UtilityShifted κ d a) (κ * a * (x + d) ^ (a - 1)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ y + d) 1 x := (hasDerivAt_id x).add_const d
  have hrpow : HasDerivAt (fun y : ℝ ↦ (y + d) ^ a) (1 * a * (x + d) ^ (a - 1)) x :=
    hinner.rpow_const (Or.inl (add_pos_of_pos_of_nonneg hx hd).ne')
  unfold type3UtilityShifted; convert hrpow.const_mul κ using 1; ring

/-- Second derivative of `type3UtilityShifted κ d a` on $(0, \infty)$ for $d \ge 0$. -/
private lemma hasDerivAt_deriv_type3UtilityShifted {κ d a x : ℝ} (hd : 0 ≤ d) (hx : 0 < x) :
    HasDerivAt (deriv (type3UtilityShifted κ d a))
      (κ * a * (a - 1) * (x + d) ^ (a - 2)) x := by
  have hinner : HasDerivAt (fun y : ℝ ↦ y + d) 1 x := (hasDerivAt_id x).add_const d
  have hrpow : HasDerivAt (fun y : ℝ ↦ (y + d) ^ (a - 1))
      (1 * (a - 1) * (x + d) ^ (a - 1 - 1)) x :=
    hinner.rpow_const (Or.inl (add_pos_of_pos_of_nonneg hx hd).ne')
  rw [show a - 1 - 1 = a - 2 by ring] at hrpow
  have hmul : HasDerivAt (fun y : ℝ ↦ (κ * a) * (y + d) ^ (a - 1))
      (κ * a * (a - 1) * (x + d) ^ (a - 2)) x := by convert hrpow.const_mul (κ * a) using 1; ring
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact (hasDerivAt_type3UtilityShifted hd hy).deriv

/-- Strict concavity of `type3UtilityShifted κ d a` on $(0, \infty)$ for $\kappa > 0$, $d \ge 0$,
and $0 < a < 1$. -/
theorem strictConcaveOn_type3UtilityShifted {κ d a : ℝ} (hκ : 0 < κ) (hd : 0 ≤ d)
    (ha0 : 0 < a) (ha1 : a < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (type3UtilityShifted κ d a) := by
  have hrpow := Real.strictConcaveOn_rpow ha0 ha1
  refine ⟨convex_Ioi 0, fun x hx y hy hne u v hu hv huv ↦ ?_⟩
  simp only [mem_Ioi] at hx hy
  have hxd : x + d ∈ Ici (0 : ℝ) := (add_pos_of_pos_of_nonneg hx hd).le
  have hyd : y + d ∈ Ici (0 : ℝ) := (add_pos_of_pos_of_nonneg hy hd).le
  have hcomb : u • (x + d) + v • (y + d) = (u • x + v • y) + d := by
    simp only [smul_eq_mul]; linear_combination d * huv
  have hlt := hrpow.2 hxd hyd (fun h ↦ hne (by linarith)) hu hv huv
  rw [hcomb] at hlt; simp only [type3UtilityShifted, smul_eq_mul] at hlt ⊢
  linarith [mul_lt_mul_of_pos_left hlt hκ]

/-- First derivative of `type3Utility` on $(0, \infty)$. -/
theorem hasDerivAt_type3Utility {b a x : ℝ} (hx : 0 < x) :
    HasDerivAt (type3Utility b a) (b * a * x ^ (a - 1)) x := by
  rw [← type3UtilityShifted_zero_eq_type3Utility]
  simpa using hasDerivAt_type3UtilityShifted le_rfl hx (κ := b) (a := a)

/-- Differentiability of `type3Utility` on $(0, \infty)$. -/
theorem differentiableAt_type3Utility {b a x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (type3Utility b a) x := (hasDerivAt_type3Utility hx).differentiableAt

/-- Value of the first derivative of `type3Utility` on $(0, \infty)$. -/
theorem deriv_type3Utility {b a x : ℝ} (hx : 0 < x) :
    deriv (type3Utility b a) x = b * a * x ^ (a - 1) := (hasDerivAt_type3Utility hx).deriv

/-- Strict positivity of the first derivative of `type3Utility` on $(0, \infty)$. -/
theorem deriv_type3Utility_pos {b a x : ℝ} (hb : 0 < b) (ha : 0 < a) (hx : 0 < x) :
    0 < deriv (type3Utility b a) x := by rw [deriv_type3Utility hx]; positivity

/-- Second derivative of `type3Utility` on $(0, \infty)$. -/
theorem hasDerivAt_deriv_type3Utility {b a x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (type3Utility b a)) (b * a * (a - 1) * x ^ (a - 2)) x := by
  rw [← type3UtilityShifted_zero_eq_type3Utility]
  simpa using hasDerivAt_deriv_type3UtilityShifted le_rfl hx (κ := b) (a := a)

/-- Value of the second derivative of `type3Utility` on $(0, \infty)$. -/
theorem deriv2_type3Utility {b a x : ℝ} (hx : 0 < x) :
    deriv (deriv (type3Utility b a)) x = b * a * (a - 1) * x ^ (a - 2) :=
  (hasDerivAt_deriv_type3Utility hx).deriv

/-- Strict negativity of the second derivative of `type3Utility` on $(0, \infty)$. -/
theorem deriv2_type3Utility_neg {b a x : ℝ} (hb : 0 < b) (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) :
    deriv (deriv (type3Utility b a)) x < 0 := by
  rw [deriv2_type3Utility hx]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hb ha0) (sub_neg.mpr ha1))
    (Real.rpow_pos_of_pos hx (a - 2))

/-- Strict concavity of `type3Utility b a` on $(0, \infty)$ for $b > 0$ and $0 < a < 1$. -/
theorem strictConcaveOn_type3Utility {b a : ℝ} (hb : 0 < b) (ha0 : 0 < a) (ha1 : a < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ)) (type3Utility b a) := by
  rw [← type3UtilityShifted_zero_eq_type3Utility]
  exact strictConcaveOn_type3UtilityShifted hb le_rfl ha0 ha1

/-- Concavity of `type3Utility b a` on $(0, \infty)$ for $b > 0$ and $0 < a < 1$. -/
theorem concaveOn_type3Utility {b a : ℝ} (hb : 0 < b) (ha0 : 0 < a) (ha1 : a < 1) :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (type3Utility b a) :=
  (strictConcaveOn_type3Utility hb ha0 ha1).concaveOn

/-- Right-continuity of `type3Utility b a` at $0$ for $a > 0$. -/
theorem continuousWithinAt_type3Utility_zero {b a : ℝ} (ha0 : 0 < a) :
    ContinuousWithinAt (type3Utility b a) (Ioi (0 : ℝ)) 0 :=
  (continuousAt_const.mul (Real.continuousAt_rpow_const 0 a (Or.inr ha0.le))).continuousWithinAt

/-- Marginal utility of `type3Utility b a` vanishes as $x \to \infty$ for $a < 1$. -/
theorem tendsto_deriv_type3Utility_atTop_zero {b a : ℝ} (ha1 : a < 1) :
    Tendsto (deriv (type3Utility b a)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (a - 1)) atTop (𝓝 0) := by
    rw [show a - 1 = -(1 - a) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr ha1)
  have hmul : Tendsto (fun x : ℝ ↦ (b * a) * x ^ (a - 1)) atTop (𝓝 0) := by
    simpa using hrpow.const_mul (b * a)
  exact hmul.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun _ hx ↦ (deriv_type3Utility hx).symm)

/-- Any network with shifted Type 3 utilities $f_n(x) = \kappa_n (x + d_n)^{a_n}$ ($\kappa_n > 0$,
$d_n \ge 0$, $0 < a_n < 1$, Eq. 31) satisfies `Condition2`. -/
theorem FDMANetwork.condition2_of_type3UtilityShifted {N : ℕ} (sys : FDMANetwork N)
    (κ d a : Fin N → ℝ) (hκ : ∀ n, 0 < κ n) (hd : ∀ n, 0 ≤ d n)
    (ha0 : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1)
    (hfun : ∀ n, sys.utilityFun n = type3UtilityShifted (κ n) (d n) (a n)) :
    sys.Condition2 where
  concaveOn_Ioi n :=
    (hfun n).symm ▸ (strictConcaveOn_type3UtilityShifted (hκ n) (hd n) (ha0 n) (ha1 n)).concaveOn
  differentiableOn_Ioi n _ hx :=
    (hfun n).symm ▸ (hasDerivAt_type3UtilityShifted (hd n) hx).differentiableAt
  second_differentiableOn_Ioi n _ hx :=
    (hfun n).symm ▸ (hasDerivAt_deriv_type3UtilityShifted (hd n) hx).differentiableAt
  deriv_pos n x hx := by
    rw [hfun n, (hasDerivAt_type3UtilityShifted (hd n) hx).deriv]
    exact mul_pos (mul_pos (hκ n) (ha0 n))
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hx (hd n)) _)
  deriv2_nonpos n x hx := by
    rw [hfun n, (hasDerivAt_deriv_type3UtilityShifted (hd n) hx).deriv]
    have h1 : κ n * a n * (a n - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (hκ n) (ha0 n)) (sub_neg.mpr (ha1 n))
    exact (mul_neg_of_neg_of_pos h1
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hx (hd n)) _)).le

/-- Heterogeneous-utility criterion (Section 7.1 and Appendix E.2):
any network in which each user $n \in \mathcal{N}$ adopts a Type 1, Type 2, or Type 3 utility
function satisfies `Condition2`. -/
theorem FDMANetwork.condition2_of_heterogeneous_utilities {N : ℕ} (sys : FDMANetwork N)
    (husers : ∀ n : Fin N,
      (∃ k1 k2 a : ℝ, 0 < k2 ∧ 0 < a ∧ sys.utilityFun n = type1Utility k1 k2 a) ∨
      (∃ d1 d2 a : ℝ, 0 < d2 ∧ 0 < a ∧ sys.utilityFun n = type2Utility d1 d2 a) ∨
      (∃ b a : ℝ, 0 < b ∧ 0 < a ∧ a < 1 ∧ sys.utilityFun n = type3Utility b a)) :
    sys.Condition2 where
  concaveOn_Ioi n := by
    rcases husers n with ⟨_, _, _, hk2, ha, hfn⟩ | ⟨_, _, _, hd2, ha, hfn⟩ |
      ⟨_, _, hb, ha0, ha1, hfn⟩
    · exact hfn.symm ▸ concaveOn_type1Utility hk2 ha
    · exact hfn.symm ▸ concaveOn_type2Utility hd2 ha
    · exact hfn.symm ▸ concaveOn_type3Utility hb ha0 ha1
  differentiableOn_Ioi n x hx := by
    rcases husers n with ⟨_, _, _, _, ha, hfn⟩ | ⟨d1, d2, a, _, _, hfn⟩ | ⟨_, _, _, _, _, hfn⟩
    · exact hfn.symm ▸ differentiableAt_type1Utility ha hx
    · exact hfn.symm ▸ differentiableAt_type2Utility d1 d2 a x
    · exact hfn.symm ▸ differentiableAt_type3Utility hx
  second_differentiableOn_Ioi n x hx := by
    rcases husers n with ⟨_, _, _, _, ha, hfn⟩ | ⟨d1, d2, a, _, _, hfn⟩ | ⟨_, _, _, _, _, hfn⟩
    · exact hfn.symm ▸ (hasDerivAt_deriv_type1Utility ha hx).differentiableAt
    · exact hfn.symm ▸ (hasDerivAt_deriv_type2Utility d1 d2 a x).differentiableAt
    · exact hfn.symm ▸ (hasDerivAt_deriv_type3Utility hx).differentiableAt
  deriv_pos n x hx := by
    rcases husers n with ⟨_, _, _, hk2, ha, hfn⟩ | ⟨_, _, _, hd2, ha, hfn⟩ |
      ⟨_, _, hb, ha0, _, hfn⟩
    · exact hfn.symm ▸ deriv_type1Utility_pos hk2 ha hx
    · exact hfn.symm ▸ deriv_type2Utility_pos hd2 ha x
    · exact hfn.symm ▸ deriv_type3Utility_pos hb ha0 hx
  deriv2_nonpos n x hx := by
    rcases husers n with ⟨_, _, _, hk2, ha, hfn⟩ | ⟨_, _, _, hd2, ha, hfn⟩ |
      ⟨_, _, hb, ha0, ha1, hfn⟩
    · exact hfn.symm ▸ (deriv2_type1Utility_neg hk2 ha hx).le
    · exact hfn.symm ▸ (deriv2_type2Utility_neg hd2 ha x).le
    · exact hfn.symm ▸ (deriv2_type3Utility_neg hb ha0 ha1 hx).le

/-- Any network with Type 1 user utilities satisfies `Condition2` (Section 7.1). -/
theorem FDMANetwork.condition2_of_type1Utility {N : ℕ} (sys : FDMANetwork N)
    (k1 k2 a : Fin N → ℝ) (hk2 : ∀ n, 0 < k2 n) (ha : ∀ n, 0 < a n)
    (hfun : ∀ n, sys.utilityFun n = type1Utility (k1 n) (k2 n) (a n)) :
    sys.Condition2 :=
  sys.condition2_of_heterogeneous_utilities fun n ↦
    Or.inl ⟨k1 n, k2 n, a n, hk2 n, ha n, hfun n⟩

/-- Any network with Type 2 user utilities satisfies `Condition2` (Section 7.1). -/
theorem FDMANetwork.condition2_of_type2Utility {N : ℕ} (sys : FDMANetwork N)
    (d1 d2 a : Fin N → ℝ) (hd2 : ∀ n, 0 < d2 n) (ha : ∀ n, 0 < a n)
    (hfun : ∀ n, sys.utilityFun n = type2Utility (d1 n) (d2 n) (a n)) :
    sys.Condition2 :=
  sys.condition2_of_heterogeneous_utilities fun n ↦
    Or.inr (Or.inl ⟨d1 n, d2 n, a n, hd2 n, ha n, hfun n⟩)

/-- Any network with shifted Type 2 utilities $f_n(x) = \kappa_n (1 - e^{-a_n x + c_n})$
($\kappa_n > 0$, $a_n > 0$, Eq. 30) satisfies `Condition2`. -/
theorem FDMANetwork.condition2_of_type2UtilityShifted {N : ℕ} (sys : FDMANetwork N)
    (κ a c : Fin N → ℝ) (hκ : ∀ n, 0 < κ n) (ha : ∀ n, 0 < a n)
    (hfun : ∀ n, sys.utilityFun n = type2UtilityShifted (κ n) (a n) (c n)) :
    sys.Condition2 :=
  sys.condition2_of_type2Utility κ (fun n ↦ κ n * Real.exp (c n)) a
    (fun n ↦ mul_pos (hκ n) (Real.exp_pos (c n))) ha
    (fun n ↦ (hfun n).trans (type2UtilityShifted_eq_type2Utility (κ n) (a n) (c n)))

/-- Any network with Type 3 user utilities satisfies `Condition2` (Section 7.1). -/
theorem FDMANetwork.condition2_of_type3Utility {N : ℕ} (sys : FDMANetwork N)
    (b a : Fin N → ℝ) (hb : ∀ n, 0 < b n) (ha0 : ∀ n, 0 < a n) (ha1 : ∀ n, a n < 1)
    (hfun : ∀ n, sys.utilityFun n = type3Utility (b n) (a n)) :
    sys.Condition2 :=
  sys.condition2_of_heterogeneous_utilities fun n ↦
    Or.inr (Or.inr ⟨b n, a n, hb n, ha0 n, ha1 n, hfun n⟩)

/-- Full heterogeneous-utility regularity bundle (Section 7.1, Lemma 7, Lemma 8, Lemma B.1,
Appendix E.2): any heterogeneous mix of Type 1, Type 2, and Type 3 utilities satisfies
`Condition2`, strict concavity on $(0, \infty)$, right-continuity at $0$, and
$\lim_{x \to \infty} f_n'(x) = 0$. -/
theorem FDMANetwork.strictConcave_and_tendsto_zero_of_heterogeneous_utilities {N : ℕ}
    (sys : FDMANetwork N)
    (husers : ∀ n : Fin N,
      (∃ k1 k2 a : ℝ, 0 < k2 ∧ 0 < a ∧ sys.utilityFun n = type1Utility k1 k2 a) ∨
      (∃ d1 d2 a : ℝ, 0 < d2 ∧ 0 < a ∧ sys.utilityFun n = type2Utility d1 d2 a) ∨
      (∃ b a : ℝ, 0 < b ∧ 0 < a ∧ a < 1 ∧ sys.utilityFun n = type3Utility b a)) :
    sys.Condition2 ∧
      (∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin N, ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0) ∧
      (∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) := by
  refine ⟨sys.condition2_of_heterogeneous_utilities husers, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases husers n with ⟨_, _, _, hk2, ha, hfn⟩ | ⟨_, _, _, hd2, ha, hfn⟩ |
      ⟨_, _, hb, ha0, ha1, hfn⟩
    · exact hfn.symm ▸ strictConcaveOn_type1Utility hk2 ha
    · exact hfn.symm ▸ strictConcaveOn_type2Utility hd2 ha
    · exact hfn.symm ▸ strictConcaveOn_type3Utility hb ha0 ha1
  · rcases husers n with ⟨_, _, _, _, _, hfn⟩ | ⟨_, _, _, _, _, hfn⟩ | ⟨_, _, _, ha0, _, hfn⟩
    · exact hfn.symm ▸ continuousWithinAt_type1Utility_zero
    · exact hfn.symm ▸ continuousWithinAt_type2Utility_zero
    · exact hfn.symm ▸ continuousWithinAt_type3Utility_zero ha0
  · rcases husers n with ⟨_, _, _, _, ha, hfn⟩ | ⟨_, _, _, _, ha, hfn⟩ | ⟨_, _, _, _, ha1, hfn⟩
    · exact hfn.symm ▸ tendsto_deriv_type1Utility_atTop_zero ha
    · exact hfn.symm ▸ tendsto_deriv_type2Utility_atTop_zero ha
    · exact hfn.symm ▸ tendsto_deriv_type3Utility_atTop_zero ha1

/-! ### 2. Semistrict Quasiconcavity / Quasiconvexity and Canonical Bridges (Footnote 7) -/

section SemistrictQuasiconvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Semistrict quasiconcavity on a convex set $S \subseteq E$ (Footnote 7):
for $x_1, x_2 \in S$ with $f(x_1) \ne f(x_2)$ and $t \in (0, 1)$,
$\min\{f(x_1), f(x_2)\} < f(t x_1 + (1 - t) x_2)$. -/
def IsSemistrictQuasiconcaveOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
    min (f x₁) (f x₂) < f (t • x₁ + (1 - t) • x₂)

/-- Definitional equality for `IsSemistrictQuasiconcaveOn`. -/
theorem isSemistrictQuasiconcaveOn_def (S : Set E) (f : E → ℝ) :
    IsSemistrictQuasiconcaveOn S f = (Convex ℝ S ∧
      ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        min (f x₁) (f x₂) < f (t • x₁ + (1 - t) • x₂)) := rfl

/-- Logical equivalence unfolding `IsSemistrictQuasiconcaveOn`. -/
@[simp, grind =]
theorem isSemistrictQuasiconcaveOn_iff (S : Set E) (f : E → ℝ) :
    IsSemistrictQuasiconcaveOn S f ↔ Convex ℝ S ∧
      ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        min (f x₁) (f x₂) < f (t • x₁ + (1 - t) • x₂) := Iff.rfl

/-- Semistrict quasiconvexity on a convex set $S \subseteq E$ (Footnote 7):
for $x_1, x_2 \in S$ with $f(x_1) \ne f(x_2)$ and $t \in (0, 1)$,
$f(t x_1 + (1 - t) x_2) < \max\{f(x_1), f(x_2)\}$. -/
def IsSemistrictQuasiconvexOn (S : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ S ∧ ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
    f (t • x₁ + (1 - t) • x₂) < max (f x₁) (f x₂)

/-- Definitional equality for `IsSemistrictQuasiconvexOn`. -/
theorem isSemistrictQuasiconvexOn_def (S : Set E) (f : E → ℝ) :
    IsSemistrictQuasiconvexOn S f = (Convex ℝ S ∧
      ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (t • x₁ + (1 - t) • x₂) < max (f x₁) (f x₂)) := rfl

/-- Logical equivalence unfolding `IsSemistrictQuasiconvexOn`. -/
@[simp, grind =]
theorem isSemistrictQuasiconvexOn_iff (S : Set E) (f : E → ℝ) :
    IsSemistrictQuasiconvexOn S f ↔ Convex ℝ S ∧
      ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃x₂⦄, x₂ ∈ S → f x₁ ≠ f x₂ → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (t • x₁ + (1 - t) • x₂) < max (f x₁) (f x₂) := Iff.rfl

/-- Footnote 7 sign duality: $f$ is semistrictly quasiconcave on $S$ iff
$-f$ is semistrictly quasiconvex on $S$. -/
theorem isSemistrictQuasiconcaveOn_iff_neg_isSemistrictQuasiconvexOn {S : Set E} {f : E → ℝ} :
    IsSemistrictQuasiconcaveOn S f ↔ IsSemistrictQuasiconvexOn S (-f) := by
  refine ⟨fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ hne t ht ↦ ?_⟩,
    fun ⟨hS, hf⟩ ↦ ⟨hS, fun x₁ hx₁ x₂ hx₂ hne t ht ↦ ?_⟩⟩
  · have hlt := min_lt_iff.mp (hf hx₁ hx₂ (fun h ↦ hne (by simp [h])) ht)
    simpa only [Pi.neg_apply, lt_max_iff, neg_lt_neg_iff] using hlt
  · have hlt := lt_max_iff.mp (hf hx₁ hx₂ (by simp [hne]) ht)
    simp only [Pi.neg_apply, neg_lt_neg_iff] at hlt; exact min_lt_iff.mpr hlt

/-- Every differentiable pseudoconvex function on $S$ is semistrictly quasiconvex on $S$
(Cambini–Martein Theorem 2.3.8, Appendix D.1, line 3828). -/
theorem isSemistrictQuasiconvexOn_of_isPseudoconvexOn {S : Set E} {f : E → ℝ}
    (hf : IsPseudoconvexOn S f) (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsSemistrictQuasiconvexOn S f := by
  have hqc : IsQuasiconvexOn S f := isQuasiconvexOn_of_isPseudoconvexOn hf hdiff
  refine ⟨hf.1, fun x₁ hx₁ x₂ hx₂ hne t ht ↦ ?_⟩
  let γ : ℝ → E := fun s ↦ s • x₁ + (1 - s) • x₂
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S := fun s hs ↦
    hf.1 hx₁ hx₂ hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel s 1)
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  refine lt_of_le_of_ne (hqc.2 hx₁ hx₂ ht_Icc) fun heq ↦ ?_
  have hloc : IsLocalMax (f ∘ γ) t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change f (γ s) ≤ f (γ t)
    rw [heq]
    exact hqc.2 hx₁ hx₂ (Ioo_subset_Icc_self hs)
  have hγ_deriv : HasDerivAt γ (x₁ - x₂) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
      (hasDerivAt_id t).smul_const x₁
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₂) ((-1 : ℝ) • x₂) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const x₂
    convert h1.add h2 using 1
    module
  have hcomp_deriv : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (x₁ - x₂)) t :=
    (hdiff (γ t) (hγ_mem t ht_Icc)).hasFDerivAt.comp_hasDerivAt t hγ_deriv
  have hderiv_zero : fderiv ℝ f (γ t) (x₁ - x₂) = 0 := by
    rw [← hcomp_deriv.deriv]; exact hloc.deriv_eq_zero
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpseudo := hf.2 (hγ_mem t ht_Icc) hx₁ (by rw [heq, max_eq_right hlt.le]; exact hlt)
    have hvec : x₁ - γ t = (1 - t) • (x₁ - x₂) := by simp only [γ]; module
    rw [hvec, map_smul, smul_eq_mul, hderiv_zero, mul_zero] at hpseudo
    exact lt_irrefl 0 hpseudo
  · have hpseudo := hf.2 (hγ_mem t ht_Icc) hx₂ (by rw [heq, max_eq_left hgt.le]; exact hgt)
    have hvec : x₂ - γ t = (-t) • (x₁ - x₂) := by simp only [γ]; module
    rw [hvec, map_smul, smul_eq_mul, hderiv_zero, mul_zero] at hpseudo
    exact lt_irrefl 0 hpseudo

/-- Every differentiable pseudoconcave function on $S$ is semistrictly quasiconcave on $S$
(Cambini–Martein Theorem 2.3.8(iii), Appendix D.1, line 3828). -/
theorem isSemistrictQuasiconcaveOn_of_isPseudoconcaveOn {S : Set E} {f : E → ℝ}
    (hf : IsPseudoconcaveOn S f) (hdiff : ∀ x ∈ S, DifferentiableAt ℝ f x) :
    IsSemistrictQuasiconcaveOn S f := by
  rw [isSemistrictQuasiconcaveOn_iff_neg_isSemistrictQuasiconvexOn]
  exact isSemistrictQuasiconvexOn_of_isPseudoconvexOn
    (isPseudoconcaveOn_iff_neg_isPseudoconvexOn.mp hf) fun x hx ↦ (hdiff x hx).neg

/-- Canonical bridge to `PaperLib.Analysis.PseudoContinuity.GeneralizedConvex`:
`_root_.IsSemiStrictlyQuasiconvexOn S f ↔ IsQuasiconvexOn S f ∧ IsSemistrictQuasiconvexOn S f`. -/
theorem isSemiStrictlyQuasiconvexOn_iff_quasiconvex_and_semistrict {S : Set E} {f : E → ℝ} :
    _root_.IsSemiStrictlyQuasiconvexOn S f ↔
      IsQuasiconvexOn S f ∧ IsSemistrictQuasiconvexOn S f := by
  rw [PaperLib.PseudoContinuity.isSemiStrictlyQuasiconvexOn_iff,
    isQuasiconvexOn_iff_quasiconvexOn]
  refine ⟨fun ⟨hqc, hss⟩ ↦ ⟨hqc, hqc.convex, fun x₁ hx₁ x₂ hx₂ hne t ht ↦ ?_⟩,
    fun ⟨hqc, hss⟩ ↦ ⟨hqc, fun x hx y hy hxy t ht0 ht1 ↦ ?_⟩⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le]; exact hss x₁ hx₁ x₂ hx₂ hlt t ht.1 ht.2
    · rw [max_eq_left hgt.le]
      have hswap := hss x₂ hx₂ x₁ hx₁ hgt (1 - t) (sub_pos.mpr ht.2) (sub_lt_self 1 ht.1)
      have hcomb : (1 - t) • x₂ + (1 - (1 - t)) • x₁ = t • x₁ + (1 - t) • x₂ := by module
      rwa [hcomb] at hswap
  · simpa [max_eq_right hxy.le] using hss.2 hx hy hxy.ne ⟨ht0, ht1⟩

end SemistrictQuasiconvexity

section HilbertBridge

/-- Canonical Hilbert-space bridge to `PaperLib.Analysis.PseudoContinuity.GeneralizedConvex`:
`_root_.IsPseudoConvexOn S f ↔ Differentiable ℝ f ∧ IsPseudoconvexOn S f`. -/
theorem isPseudoConvexOn_iff_differentiable_and_isPseudoconvexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} {f : H → ℝ} :
    _root_.IsPseudoConvexOn S f ↔ Differentiable ℝ f ∧ IsPseudoconvexOn S f := by
  rw [PaperLib.PseudoContinuity.isPseudoConvexOn_iff, isPseudoconvexOn_iff]
  refine ⟨fun ⟨hS, hdiff, hgrad⟩ ↦ ⟨hdiff, hS, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩,
    fun ⟨hdiff, hS, hpseudo⟩ ↦ ⟨hS, hdiff, fun x hx y hy hgrad ↦ ?_⟩⟩
  · by_contra hnonneg
    push Not at hnonneg
    rw [← inner_gradient_left] at hnonneg
    linarith [hgrad x₁ hx₁ x₂ hx₂ hnonneg]
  · rw [inner_gradient_left] at hgrad
    by_contra hlt
    push Not at hlt
    linarith [hpseudo hx hy hlt]

end HilbertBridge

/-! ### 3. Power Thresholds, Repaired Lemma 9(i), and Counterexample (App. C.1 & D.1) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Minimum required transmission power
$p_n^{\min} := \frac{(2^{r_n^{\min} / B_n} - 1) \sigma_n^2 B_n}{g_n}$ (Eq. 27). -/
def minPowerGivenB (sys : FDMANetwork N) (n : Fin N) (B : ℝ) : ℝ :=
  ((2 : ℝ) ^ (sys.minRate n / B) - 1) * sys.noisePSD n * B / sys.channelGain n

/-- Definitional unfolding of `minPowerGivenB`. -/
theorem minPowerGivenB_def (sys : FDMANetwork N) (n : Fin N) (B : ℝ) :
    sys.minPowerGivenB n B =
      ((2 : ℝ) ^ (sys.minRate n / B) - 1) * sys.noisePSD n * B / sys.channelGain n := rfl

/-- Secrecy-threshold transmission power
$p_n^{\sec} := \frac{(2^{r_{n,\mathrm{e}} / B_n} - 1) \sigma_n^2 B_n}{g_n}$ (Appendix D.1,
line 3835). -/
def secPowerGivenB (sys : FDMANetwork N) (n : Fin N) (B : ℝ) : ℝ :=
  ((2 : ℝ) ^ (sys.eavesdropRate n / B) - 1) * sys.noisePSD n * B / sys.channelGain n

/-- Definitional unfolding of `secPowerGivenB`. -/
theorem secPowerGivenB_def (sys : FDMANetwork N) (n : Fin N) (B : ℝ) :
    sys.secPowerGivenB n B =
      ((2 : ℝ) ^ (sys.eavesdropRate n / B) - 1) * sys.noisePSD n * B / sys.channelGain n := rfl

/-- Helper inverting `p ↦ transmissionRate sys n p B` at target rate `R`. -/
private lemma transmissionRate_threshold_eq (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (R : ℝ) {B : ℝ} (hB : 0 < B) :
    sys.transmissionRate n (((2 : ℝ) ^ (R / B) - 1) * sys.noisePSD n * B / sys.channelGain n) B =
      R := by
  rw [transmissionRate_def]
  have hg : sys.channelGain n ≠ 0 := (hwf.channelGain_pos n).ne'
  have hσ : sys.noisePSD n ≠ 0 := (hwf.noisePSD_pos n).ne'
  have hBne : B ≠ 0 := hB.ne'
  have harg : 1 + sys.channelGain n *
      (((2 : ℝ) ^ (R / B) - 1) * sys.noisePSD n * B / sys.channelGain n) /
      (sys.noisePSD n * B) = (2 : ℝ) ^ (R / B) := by
    field_simp [hg, hσ, hBne]; ring
  rw [harg, Real.logb_rpow two_pos one_lt_two.ne', mul_div_cancel₀ _ hBne]

/-- Helper comparing `R` against `transmissionRate sys n p B` for `p ≥ 0` and `B > 0`. -/
private lemma le_transmissionRate_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (R : ℝ) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    R ≤ sys.transmissionRate n p B ↔
      ((2 : ℝ) ^ (R / B) - 1) * sys.noisePSD n * B / sys.channelGain n ≤ p := by
  rw [transmissionRate_def]
  have hg : 0 < sys.channelGain n := hwf.channelGain_pos n
  have hσB : 0 < sys.noisePSD n * B := mul_pos (hwf.noisePSD_pos n) hB
  have harg_pos : 0 < 1 + sys.channelGain n * p / (sys.noisePSD n * B) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hg.le hp) hσB.le)
  have hstep : R ≤ B * Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) ↔
      (2 : ℝ) ^ (R / B) ≤ 1 + sys.channelGain n * p / (sys.noisePSD n * B) := by
    rw [← div_le_iff₀' hB]
    conv_lhs => rw [← Real.logb_rpow two_pos one_lt_two.ne' (x := R / B)]
    simp only [Real.logb]
    rw [div_le_div_iff_of_pos_right (Real.log_pos one_lt_two),
      Real.log_le_log_iff (Real.rpow_pos_of_pos two_pos _) harg_pos]
  rw [hstep, div_le_iff₀ hg, ← sub_le_iff_le_add', le_div_iff₀ hσB]
  constructor <;> intro h <;> linarith

/-- Helper comparing `R < transmissionRate sys n p B` for `p ≥ 0` and `B > 0`. -/
private lemma lt_transmissionRate_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) (R : ℝ) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    R < sys.transmissionRate n p B ↔
      ((2 : ℝ) ^ (R / B) - 1) * sys.noisePSD n * B / sys.channelGain n < p := by
  rw [transmissionRate_def]
  have hg : 0 < sys.channelGain n := hwf.channelGain_pos n
  have hσB : 0 < sys.noisePSD n * B := mul_pos (hwf.noisePSD_pos n) hB
  have harg_pos : 0 < 1 + sys.channelGain n * p / (sys.noisePSD n * B) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hg.le hp) hσB.le)
  have hstep : R < B * Real.logb 2 (1 + sys.channelGain n * p / (sys.noisePSD n * B)) ↔
      (2 : ℝ) ^ (R / B) < 1 + sys.channelGain n * p / (sys.noisePSD n * B) := by
    rw [← div_lt_iff₀' hB]
    conv_lhs => rw [← Real.logb_rpow two_pos one_lt_two.ne' (x := R / B)]
    simp only [Real.logb]
    rw [div_lt_div_iff_of_pos_right (Real.log_pos one_lt_two),
      Real.log_lt_log_iff (Real.rpow_pos_of_pos two_pos _) harg_pos]
  rw [hstep, div_lt_iff₀ hg, ← sub_lt_iff_lt_add', lt_div_iff₀ hσB]
  constructor <;> intro h <;> linarith

/-- Under `IsWellFormed`, `Condition1`, and $B > 0$, $p_n^{\min} > 0$. -/
theorem minPowerGivenB_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    0 < sys.minPowerGivenB n B := by
  rw [minPowerGivenB_def]
  have h1 : 1 < (2 : ℝ) ^ (sys.minRate n / B) :=
    Real.one_lt_rpow one_lt_two (div_pos (hcond1 n).2.1 hB)
  have hsub : 0 < (2 : ℝ) ^ (sys.minRate n / B) - 1 := by linarith
  have hσ : 0 < sys.noisePSD n := hwf.noisePSD_pos n
  have hg : 0 < sys.channelGain n := hwf.channelGain_pos n
  positivity

/-- Under `IsWellFormed`, `Condition1`, and $B > 0$, $p_n^{\sec} \ge 0$. -/
theorem secPowerGivenB_nonneg (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    0 ≤ sys.secPowerGivenB n B := by
  rw [secPowerGivenB_def]
  have h1 : 1 ≤ (2 : ℝ) ^ (sys.eavesdropRate n / B) :=
    Real.one_le_rpow one_le_two (div_nonneg (hcond1 n).2.2 hB.le)
  have hsub : 0 ≤ (2 : ℝ) ^ (sys.eavesdropRate n / B) - 1 := by linarith
  have hσ : 0 < sys.noisePSD n := hwf.noisePSD_pos n
  have hg : 0 < sys.channelGain n := hwf.channelGain_pos n
  positivity

/-- Under `IsWellFormed`, `Condition1`, and $B > 0$, $p_n^{\sec} \le p_n^{\min}$. -/
theorem secPowerGivenB_le_minPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    sys.secPowerGivenB n B ≤ sys.minPowerGivenB n B := by
  rw [secPowerGivenB_def, minPowerGivenB_def]
  have hrpow : (2 : ℝ) ^ (sys.eavesdropRate n / B) ≤ (2 : ℝ) ^ (sys.minRate n / B) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right (hcond1 n).1 hB.le)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (hwf.noisePSD_pos n).le) hB.le)
    (hwf.channelGain_pos n).le

/-- When $r_{n,\mathrm{e}} < r_n^{\min}$ and $B > 0$, $p_n^{\sec} < p_n^{\min}$. -/
theorem secPowerGivenB_lt_minPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {B : ℝ} (hB : 0 < B) (hlt : sys.eavesdropRate n < sys.minRate n) :
    sys.secPowerGivenB n B < sys.minPowerGivenB n B := by
  rw [secPowerGivenB_def, minPowerGivenB_def]
  have hrpow : (2 : ℝ) ^ (sys.eavesdropRate n / B) < (2 : ℝ) ^ (sys.minRate n / B) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right hlt hB)
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) (hwf.noisePSD_pos n)) hB)
    (hwf.channelGain_pos n)

/-- At $p = p_n^{\min}$, the transmission rate equals $r_n^{\min}$ (Eq. 27). -/
theorem transmissionRate_minPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {B : ℝ} (hB : 0 < B) :
    sys.transmissionRate n (sys.minPowerGivenB n B) B = sys.minRate n :=
  sys.transmissionRate_threshold_eq hwf n (sys.minRate n) hB

/-- At $p = p_n^{\sec}$, the secrecy rate equals $0$ (Appendix D.1, lines 3835–3838). -/
theorem secrecyRate_secPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {B : ℝ} (hB : 0 < B) :
    sys.secrecyRate n (sys.secPowerGivenB n B) B = 0 := by
  rw [secrecyRate_def, secPowerGivenB_def,
    sys.transmissionRate_threshold_eq hwf n (sys.eavesdropRate n) hB, sub_self]

/-- Characterization $r_n(p_n, B_n) \ge r_n^{\min} \iff p_n \ge p_n^{\min}$ (Appendix C.1). -/
theorem transmissionRate_ge_minRate_iff_ge_minPowerGivenB (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    sys.minRate n ≤ sys.transmissionRate n p B ↔ sys.minPowerGivenB n B ≤ p :=
  sys.le_transmissionRate_iff hwf n (sys.minRate n) hp hB

/-- Characterization $r_{n,\mathrm{s}}(p_n, B_n) > 0 \iff p_n > p_n^{\sec}$ (Appendix D.1). -/
theorem secrecyRate_pos_iff_gt_secPowerGivenB (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (n : Fin N) {p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B) :
    0 < sys.secrecyRate n p B ↔ sys.secPowerGivenB n B < p := by
  rw [secrecyRate_def, sub_pos, sys.lt_transmissionRate_iff hwf n (sys.eavesdropRate n) hp hB,
    secPowerGivenB_def]

/-- Differentiability of $q \mapsto f_n(r_{n,\mathrm{s}}(q, B))$ for $q > p_n^{\sec}$. -/
private lemma differentiableAt_utility_secrecyRate_power (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {p B : ℝ} (hB : 0 < B) (hp : sys.secPowerGivenB n B < p) :
    DifferentiableAt ℝ (fun q : ℝ ↦ sys.utilityFun n (sys.secrecyRate n q B)) p := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hrs : 0 < sys.secrecyRate n p B :=
    (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp0 hB).mpr hp
  have h2 := sys.differentiableAt_utility_secrecyRate hwf hcond2 n (z := (p, B)) hp0 hB hrs
  have hin : DifferentiableAt ℝ (fun q : ℝ ↦ (q, B)) p :=
    differentiableAt_id.prodMk (differentiableAt_const B)
  exact DifferentiableAt.comp (g := fun w : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n w.1 w.2))
    p h2 hin

/-- Differentiability of $q \mapsto \varphi_n(q, B)$ at every $p > p_n^{\sec}$ for $B > 0$. -/
theorem differentiableAt_userUEE_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {p B : ℝ}
    (hB : 0 < B) (hp : sys.secPowerGivenB n B < p) :
    DifferentiableAt ℝ (fun q : ℝ ↦ sys.userUEE n q B) p := by
  have hp0 : 0 ≤ p := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp.le
  have hu := sys.differentiableAt_utility_secrecyRate_power hwf hcond1 hcond2 n hB hp
  have hd_pos : 0 < p + sys.circuitPower n := add_pos_of_nonneg_of_pos hp0 (hwf.circuitPower_pos n)
  rw [funext fun q ↦ sys.userUEE_def n q B]
  exact hu.div ((hasDerivAt_id p).add_const (sys.circuitPower n)).differentiableAt hd_pos.ne'

/-- Concavity of $p \mapsto f_n(r_{n,\mathrm{s}}(p, B))$ on $(p_n^{\sec}, \infty)$ for $B > 0$. -/
theorem concaveOn_utility_secrecyRate_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    ConcaveOn ℝ (Ioi (sys.secPowerGivenB n B))
      (fun p : ℝ ↦ sys.utilityFun n (sys.secrecyRate n p B)) := by
  have hconc := sys.concaveOn_utility_secrecyRate hwf hcond2 n
  refine ⟨convex_Ioi _, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp₁0 : 0 ≤ p₁ := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans (mem_Ioi.mp hp₁).le
  have hp₂0 : 0 ≤ p₂ := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans (mem_Ioi.mp hp₂).le
  have hrs₁ := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp₁0 hB).mpr hp₁
  have hrs₂ := (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp₂0 hB).mpr hp₂
  have hineq := hconc.2 (x := (p₁, B)) ⟨hp₁0, hB, hrs₁⟩ (y := (p₂, B)) ⟨hp₂0, hB, hrs₂⟩ ha hb hab
  have hcomb2 : a * B + b * B = B := by linear_combination B * hab
  simpa [smul_eq_mul, hcomb2] using hineq

/-- Repaired Lemma 9(i) (`\label{lemma-quasiconvex}`, Appendix C.1 & D.1): for fixed $B > 0$,
$p \mapsto \varphi_n(p, B)$ is **pseudoconcave** on $(p_n^{\sec}, \infty)$. -/
theorem isPseudoconcaveOn_userUEE_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    IsPseudoconcaveOn (Ioi (sys.secPowerGivenB n B)) (fun p : ℝ ↦ sys.userUEE n p B) := by
  refine isPseudoconcaveOn_div_of_concaveOn
    (sys.concaveOn_utility_secrecyRate_power hwf hcond1 hcond2 n hB)
    (fun _ hp ↦ sys.differentiableAt_utility_secrecyRate_power hwf hcond1 hcond2 n hB hp)
    (fun _ hp ↦ add_pos_of_nonneg_of_pos
      ((sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans (mem_Ioi.mp hp).le)
      (hwf.circuitPower_pos n))
    (fun _ _ ↦ differentiableAt_id.add (differentiableAt_const _))
    (Or.inl fun x _ y _ ↦ ?_)
  have hfd : HasDerivAt (fun q : ℝ ↦ q + sys.circuitPower n) 1 x :=
    (hasDerivAt_id x).add_const (sys.circuitPower n)
  rw [fderiv_eq_smul_deriv, smul_eq_mul, hfd.deriv]
  ring

/-- Repaired Lemma 9(i) (semistrict quasiconcavity, Appendix D.1, line 3828): for fixed $B > 0$,
$p \mapsto \varphi_n(p, B)$ is semistrictly quasiconcave on $(p_n^{\sec}, \infty)$. -/
theorem isSemistrictQuasiconcaveOn_userUEE_power (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {B : ℝ} (hB : 0 < B) :
    IsSemistrictQuasiconcaveOn (Ioi (sys.secPowerGivenB n B))
      (fun p : ℝ ↦ sys.userUEE n p B) :=
  isSemistrictQuasiconcaveOn_of_isPseudoconcaveOn
    (sys.isPseudoconcaveOn_userUEE_power hwf hcond1 hcond2 n hB)
    fun _ hp ↦ sys.differentiableAt_userUEE_power hwf hcond1 hcond2 n hB hp

/-- Repaired Lemma 9(i) (negated pseudoconvexity): $p \mapsto -\varphi_n(p, B)$ is pseudoconvex
on $(p_n^{\sec}, \infty)$. -/
theorem isPseudoconvexOn_neg_userUEE_power (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    IsPseudoconvexOn (Ioi (sys.secPowerGivenB n B)) (fun p : ℝ ↦ -sys.userUEE n p B) :=
  isPseudoconcaveOn_iff_neg_isPseudoconvexOn.mp
    (sys.isPseudoconcaveOn_userUEE_power hwf hcond1 hcond2 n hB)

/-- Repaired Lemma 9(i) (negated semistrict quasiconvexity): $p \mapsto -\varphi_n(p, B)$ is
semistrictly quasiconvex on $(p_n^{\sec}, \infty)$. -/
theorem isSemistrictQuasiconvexOn_neg_userUEE_power (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {B : ℝ} (hB : 0 < B) :
    IsSemistrictQuasiconvexOn (Ioi (sys.secPowerGivenB n B))
      (fun p : ℝ ↦ -sys.userUEE n p B) :=
  isSemistrictQuasiconcaveOn_iff_neg_isSemistrictQuasiconvexOn.mp
    (sys.isSemistrictQuasiconcaveOn_userUEE_power hwf hcond1 hcond2 n hB)

/-- Repaired Lemma 9(i) on `_root_.IsSemiStrictlyQuasiconvexOn` for $p \mapsto -\varphi_n(p, B)$
on $(p_n^{\sec}, \infty)$. -/
theorem isSemiStrictlyQuasiconvexOn_neg_userUEE_power (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {B : ℝ} (hB : 0 < B) :
    _root_.IsSemiStrictlyQuasiconvexOn (Ioi (sys.secPowerGivenB n B))
      (fun p : ℝ ↦ -sys.userUEE n p B) := by
  rw [isSemiStrictlyQuasiconvexOn_iff_quasiconvex_and_semistrict]
  refine ⟨isQuasiconvexOn_of_isPseudoconvexOn
    (sys.isPseudoconvexOn_neg_userUEE_power hwf hcond1 hcond2 n hB)
    (fun _ hp ↦ (sys.differentiableAt_userUEE_power hwf hcond1 hcond2 n hB hp).neg),
    sys.isSemistrictQuasiconvexOn_neg_userUEE_power hwf hcond1 hcond2 n hB⟩

/-- Restriction of repaired Lemma 9(i) pseudoconcavity to $[p_n^{\min}, \infty)$ whenever
$r_{n,\mathrm{e}} < r_n^{\min}$. -/
theorem isPseudoconcaveOn_userUEE_power_Ici (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B)
    (hlt : sys.eavesdropRate n < sys.minRate n) :
    IsPseudoconcaveOn (Ici (sys.minPowerGivenB n B)) (fun p : ℝ ↦ sys.userUEE n p B) := by
  have hp := sys.isPseudoconcaveOn_userUEE_power hwf hcond1 hcond2 n hB
  have hsub : Ici (sys.minPowerGivenB n B) ⊆ Ioi (sys.secPowerGivenB n B) := fun _ hp' ↦
    lt_of_lt_of_le (sys.secPowerGivenB_lt_minPowerGivenB hwf n hB hlt) hp'
  exact ⟨convex_Ici _, fun _ hx₁ _ hx₂ hlt' ↦ hp.2 (hsub hx₁) (hsub hx₂) hlt'⟩

/-- Restriction of repaired Lemma 9(i) semistrict quasiconcavity to $[p_n^{\min}, \infty)$ whenever
$r_{n,\mathrm{e}} < r_n^{\min}$. -/
theorem isSemistrictQuasiconcaveOn_userUEE_power_Ici (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {B : ℝ} (hB : 0 < B) (hlt : sys.eavesdropRate n < sys.minRate n) :
    IsSemistrictQuasiconcaveOn (Ici (sys.minPowerGivenB n B))
      (fun p : ℝ ↦ sys.userUEE n p B) :=
  isSemistrictQuasiconcaveOn_of_isPseudoconcaveOn
    (sys.isPseudoconcaveOn_userUEE_power_Ici hwf hcond1 hcond2 n hB hlt)
    fun _ hp ↦ sys.differentiableAt_userUEE_power hwf hcond1 hcond2 n hB
      (lt_of_lt_of_le (sys.secPowerGivenB_lt_minPowerGivenB hwf n hB hlt) hp)

/-- Restriction of `_root_.IsSemiStrictlyQuasiconvexOn` for $-\varphi_n(\cdot, B)$ to
$[p_n^{\min}, \infty)$ whenever $r_{n,\mathrm{e}} < r_n^{\min}$. -/
theorem isSemiStrictlyQuasiconvexOn_neg_userUEE_power_Ici (sys : FDMANetwork N)
    (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (n : Fin N) {B : ℝ} (hB : 0 < B) (hlt : sys.eavesdropRate n < sys.minRate n) :
    _root_.IsSemiStrictlyQuasiconvexOn (Ici (sys.minPowerGivenB n B))
      (fun p : ℝ ↦ -sys.userUEE n p B) :=
  (sys.isSemiStrictlyQuasiconvexOn_neg_userUEE_power hwf hcond1 hcond2 n hB).mono
    (fun _ hp ↦ lt_of_lt_of_le (sys.secPowerGivenB_lt_minPowerGivenB hwf n hB hlt) hp)
    (convex_Ici _)

end FDMANetwork

/-- Counterexample to the literal phrasing of Lemma 9(i) (`\label{lemma-quasiconvex}`,
Appendix C.1): there exists a well-formed single-user `FDMANetwork 1` satisfying `Condition1`
($r_{0,\mathrm{e}} = 0 < 1 = r_0^{\min}$) and `Condition2` (Type 3 utility $f_0(x) = \sqrt{x}$)
on which $p \mapsto \varphi_0(p, B)$ fails `IsSemistrictQuasiconvexOn`,
`_root_.IsSemiStrictlyQuasiconvexOn`, `IsQuasiconvexOn`, and `IsPseudoconvexOn` on
$[p_0^{\min}, \infty)$. -/
theorem exists_counterexample_lemma9_not_quasiconvex :
    ∃ (sys : FDMANetwork 1) (B : ℝ),
      0 < B ∧ sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
        ¬ IsSemistrictQuasiconvexOn (Ici (sys.minPowerGivenB 0 B))
          (fun p : ℝ ↦ sys.userUEE 0 p B) ∧
        ¬ _root_.IsSemiStrictlyQuasiconvexOn (Ici (sys.minPowerGivenB 0 B))
          (fun p : ℝ ↦ sys.userUEE 0 p B) ∧
        ¬ IsQuasiconvexOn (Ici (sys.minPowerGivenB 0 B))
          (fun p : ℝ ↦ sys.userUEE 0 p B) ∧
        ¬ IsPseudoconvexOn (Ici (sys.minPowerGivenB 0 B))
          (fun p : ℝ ↦ sys.userUEE 0 p B) := by
  let sys : FDMANetwork 1 :=
    { bTotal := 2, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 7, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type3Utility 1 (1 / 2) }
  have hwf : sys.IsWellFormed := ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have hcond2 : sys.Condition2 := sys.condition2_of_type3Utility (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ rfl)
  have hpmin : sys.minPowerGivenB 0 1 = 1 := by simp [sys, FDMANetwork.minPowerGivenB_def]; norm_num
  have hr1 : sys.userUEE 0 1 1 = 1 / 8 := by
    simp [sys, FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def,
      FDMANetwork.transmissionRate_def, type3Utility_def]; norm_num
  have hr15 : sys.userUEE 0 15 1 = 1 / 11 := by
    have hlog : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    have hpow4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
    simp only [sys, FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def,
      FDMANetwork.transmissionRate_def, type3Utility_def]; norm_num [hlog, hpow4]
  have hr3 : sys.userUEE 0 3 1 = Real.sqrt 2 / 10 := by
    have hlog : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    simp only [sys, FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def,
      FDMANetwork.transmissionRate_def, type3Utility_def]; norm_num [hlog, Real.sqrt_eq_rpow]
  have hsqrt2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3_gt : max (sys.userUEE 0 1 1) (sys.userUEE 0 15 1) < sys.userUEE 0 3 1 := by
    rw [hr1, hr15, hr3, max_eq_left (by norm_num : (1 / 11 : ℝ) ≤ 1 / 8)]; linarith
  have h1_mem : (1 : ℝ) ∈ Ici (sys.minPowerGivenB 0 1) := by rw [hpmin]; exact le_rfl
  have h15_mem : (15 : ℝ) ∈ Ici (sys.minPowerGivenB 0 1) := by rw [hpmin]; norm_num
  have hcomb : ((6 / 7 : ℝ) • (1 : ℝ) + (1 - (6 / 7 : ℝ)) • (15 : ℝ)) = 3 := by
    simp only [smul_eq_mul]; norm_num
  have hnot_ssqc : ¬ IsSemistrictQuasiconvexOn (Ici (sys.minPowerGivenB 0 1))
      (fun p : ℝ ↦ sys.userUEE 0 p 1) := fun hss ↦ by
    have hlt := hss.2 h1_mem h15_mem (by dsimp only; rw [hr1, hr15]; norm_num)
      (t := (6 / 7 : ℝ)) ⟨by norm_num, by norm_num⟩
    dsimp only at hlt; rw [hcomb] at hlt; linarith
  have hnot_qc : ¬ IsQuasiconvexOn (Ici (sys.minPowerGivenB 0 1))
      (fun p : ℝ ↦ sys.userUEE 0 p 1) := fun hqc ↦ by
    have hle := hqc.2 h1_mem h15_mem (t := (6 / 7 : ℝ)) ⟨by norm_num, by norm_num⟩
    dsimp only at hle; rw [hcomb] at hle; linarith
  have hnot_mh_ssqc : ¬ _root_.IsSemiStrictlyQuasiconvexOn (Ici (sys.minPowerGivenB 0 1))
      (fun p : ℝ ↦ sys.userUEE 0 p 1) := fun h ↦
    hnot_qc (isSemiStrictlyQuasiconvexOn_iff_quasiconvex_and_semistrict.mp h).1
  have hnot_pc : ¬ IsPseudoconvexOn (Ici (sys.minPowerGivenB 0 1))
      (fun p : ℝ ↦ sys.userUEE 0 p 1) := fun hpc ↦ by
    have hpsec : sys.secPowerGivenB 0 1 = 0 := by simp [sys, FDMANetwork.secPowerGivenB_def]
    exact hnot_qc (isQuasiconvexOn_of_isPseudoconvexOn hpc fun _ hp ↦
      sys.differentiableAt_userUEE_power hwf hcond1 hcond2 0 one_pos
        (by rw [hpsec]; rw [hpmin] at hp; exact lt_of_lt_of_le zero_lt_one (mem_Ici.mp hp)))
  exact ⟨sys, 1, one_pos, hwf, hcond1, hcond2, hnot_ssqc, hnot_mh_ssqc, hnot_qc, hnot_pc⟩

/-! ### 4. Asymptotic Decay, Existence of Stationary Power, and Lemma 9(ii) (App. D.1) -/

namespace FDMANetwork

variable {N : ℕ}

/-- Elementary limit $\lim_{p \to \infty} \frac{\ln p}{p} = 0$. -/
private lemma tendsto_log_div_self_atTop_zero :
    Tendsto (fun p : ℝ ↦ Real.log p / p) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun p : ℝ ↦ 2 * p ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun p hp ↦
      div_nonneg (Real.log_nonneg hp) (zero_lt_one.trans_le hp).le)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun p hp ↦ ?_) hrpow
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hlog_le : Real.log p ≤ 2 * p ^ (1 / 2 : ℝ) := by
    linarith [Real.log_rpow hp0 (1 / 2 : ℝ), Real.log_le_self (Real.rpow_nonneg hp0.le (1 / 2 : ℝ))]
  calc Real.log p / p
      ≤ (2 * p ^ (1 / 2 : ℝ)) / p := div_le_div_of_nonneg_right hlog_le hp0.le
    _ = 2 * (p ^ (1 / 2 : ℝ) / p ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = 2 * p ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_sub hp0]; norm_num

/-- Asymptotic UEE decay (Appendix D.1, line 3838): under `IsWellFormed` and `Condition2`, for any
fixed bandwidth $B > 0$, $\lim_{p \to \infty} \varphi_n(p, B) = 0$. -/
theorem tendsto_userUEE_power_atTop_zero (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun p : ℝ ↦ sys.userUEE n p B) atTop (𝓝 0) := by
  have hg : 0 < sys.channelGain n := hwf.channelGain_pos n
  have hσ : 0 < sys.noisePSD n := hwf.noisePSD_pos n
  have hpcir : 0 < sys.circuitPower n := hwf.circuitPower_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c : ℝ := sys.channelGain n / (sys.noisePSD n * B)
  have hc : 0 < c := div_pos hg (mul_pos hσ hB)
  set R : ℝ := 1 + |sys.eavesdropRate n|
  set P₁ : ℝ := ((2 : ℝ) ^ (R / B) - 1) * sys.noisePSD n * B / sys.channelGain n
  set P₀ : ℝ := max (max P₁ 1) (1 / c)
  set f : ℝ → ℝ := sys.utilityFun n
  have hd1_pos : 0 < deriv f 1 := hcond2.deriv_pos n 1 zero_lt_one
  set K₀ : ℝ := B / Real.log 2 * |Real.log (2 * c)| + |sys.eavesdropRate n|
  set K₁ : ℝ := B / Real.log 2
  set M₀ : ℝ := |f 1| + deriv f 1 * K₀
  set M₁ : ℝ := deriv f 1 * K₁
  have hlim_rhs : Tendsto (fun p : ℝ ↦ M₀ * p⁻¹ + M₁ * (Real.log p / p)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ M₀ * p⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul M₀
    have h2 : Tendsto (fun p : ℝ ↦ M₁ * (Real.log p / p)) atTop (𝓝 0) := by
      simpa using tendsto_log_div_self_atTop_zero.const_mul M₁
    simpa using h1.add h2
  refine squeeze_zero_norm' (eventually_ge_atTop P₀ |>.mono fun p hp ↦ ?_) hlim_rhs
  have hp_P₁ : P₁ ≤ p := (le_max_left P₁ 1).trans ((le_max_left _ _).trans hp)
  have hp_1 : 1 ≤ p := (le_max_right P₁ 1).trans ((le_max_left _ _).trans hp)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_1
  have hcp_ge1 : 1 ≤ c * p := (div_le_iff₀' hc).mp ((le_max_right _ _).trans hp)
  have hrs_ge1 : 1 ≤ sys.secrecyRate n p B := by
    have htr := (sys.le_transmissionRate_iff hwf n R hp_pos.le hB).mpr hp_P₁
    rw [secrecyRate_def]
    linarith [le_abs_self (sys.eavesdropRate n), show R = 1 + |sys.eavesdropRate n| from rfl]
  set x : ℝ := sys.secrecyRate n p B
  have hx_pos : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (zero_lt_one.trans_le hrs_ge1)
  have h1_mem : (1 : ℝ) ∈ Ioi (0 : ℝ) := mem_Ioi.mpr zero_lt_one
  have hf_lo : f 1 ≤ f x := (hcond2.monotoneOn_Ioi n) h1_mem hx_pos hrs_ge1
  have hf_hi : f x ≤ f 1 + deriv f 1 * (x - 1) := by
    have h := concaveOn_le_add_fderiv (hcond2.concaveOn_Ioi n) h1_mem hx_pos
      (hcond2.differentiableOn_Ioi n 1 zero_lt_one)
    rw [fderiv_eq_smul_deriv, smul_eq_mul] at h; linarith
  have hfx_abs : |f x| ≤ |f 1| + deriv f 1 * x :=
    abs_le.mpr ⟨by linarith [neg_abs_le (f 1), mul_pos hd1_pos (zero_lt_one.trans_le hrs_ge1)],
      by linarith [le_abs_self (f 1)]⟩
  have hx_le : x ≤ K₀ + K₁ * Real.log p := by
    have hc_eq : sys.channelGain n * p / (sys.noisePSD n * B) = c * p := by simp only [c]; ring
    have h2c_pos : 0 < 2 * c := by positivity
    have hlog_le : Real.log (1 + c * p) ≤ Real.log (2 * c) + Real.log p :=
      (Real.log_le_log (by positivity) (by linarith : 1 + c * p ≤ (2 * c) * p)).trans_eq
        (Real.log_mul h2c_pos.ne' hp_pos.ne')
    have htr_le : sys.transmissionRate n p B ≤ K₁ * (Real.log (2 * c) + Real.log p) := by
      rw [transmissionRate_def, hc_eq, Real.logb]
      calc B * (Real.log (1 + c * p) / Real.log 2)
          = K₁ * Real.log (1 + c * p) := by simp only [K₁]; ring
        _ ≤ K₁ * (Real.log (2 * c) + Real.log p) :=
            mul_le_mul_of_nonneg_left hlog_le (div_nonneg hB.le hlog2.le)
    have h1 : K₁ * Real.log (2 * c) ≤ K₁ * |Real.log (2 * c)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hB.le hlog2.le)
    change sys.transmissionRate n p B - sys.eavesdropRate n ≤
      K₁ * |Real.log (2 * c)| + |sys.eavesdropRate n| + K₁ * Real.log p
    linarith [neg_le_abs (sys.eavesdropRate n)]
  have hnum_le : |f x| ≤ M₀ + M₁ * Real.log p := by
    have hmul := mul_le_mul_of_nonneg_left hx_le hd1_pos.le
    calc |f x| ≤ |f 1| + deriv f 1 * x := hfx_abs
      _ ≤ |f 1| + deriv f 1 * (K₀ + K₁ * Real.log p) := by linarith
      _ = M₀ + M₁ * Real.log p := by simp only [M₀, M₁]; ring
  have hden_pos : 0 < p + sys.circuitPower n := by positivity
  rw [Real.norm_eq_abs, userUEE_def, abs_div, abs_of_pos hden_pos]
  calc |f x| / (p + sys.circuitPower n)
      ≤ |f x| / p := div_le_div_of_nonneg_left (abs_nonneg _) hp_pos (by linarith)
    _ ≤ (M₀ + M₁ * Real.log p) / p := div_le_div_of_nonneg_right hnum_le hp_pos.le
    _ = M₀ * p⁻¹ + M₁ * (Real.log p / p) := by rw [add_div, div_eq_mul_inv, mul_div_assoc]

/-- Right-continuity of $p \mapsto \varphi_n(p, B)$ at $p_n^{\sec}$ on $(p_n^{\sec}, \infty)$
whenever $f_n$ is right-continuous at $0$. -/
theorem continuousWithinAt_userUEE_secPowerGivenB (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (n : Fin N) {B : ℝ} (hB : 0 < B)
    (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0) :
    ContinuousWithinAt (fun p : ℝ ↦ sys.userUEE n p B)
      (Ioi (sys.secPowerGivenB n B)) (sys.secPowerGivenB n B) := by
  set p₀ : ℝ := sys.secPowerGivenB n B
  have hp₀ : 0 ≤ p₀ := sys.secPowerGivenB_nonneg hwf hcond1 n hB
  have harg_pos : 0 < 1 + sys.channelGain n * p₀ / (sys.noisePSD n * B) :=
    add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (mul_nonneg (hwf.channelGain_pos n).le hp₀)
        (mul_pos (hwf.noisePSD_pos n) hB).le)
  have hinner_cont : ContinuousAt
      (fun q : ℝ ↦ 1 + sys.channelGain n * q / (sys.noisePSD n * B)) p₀ :=
    continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div_const _)
  have hlog_cont : ContinuousAt
      (fun q : ℝ ↦ Real.log (1 + sys.channelGain n * q / (sys.noisePSD n * B))) p₀ :=
    hinner_cont.log harg_pos.ne'
  have hrs_cont : ContinuousAt (fun q : ℝ ↦ sys.secrecyRate n q B) p₀ := by
    have htr : ContinuousAt (fun q : ℝ ↦ sys.transmissionRate n q B) p₀ := by
      simp only [transmissionRate_def, Real.logb]
      exact continuousAt_const.mul (hlog_cont.div_const _)
    exact htr.sub continuousAt_const
  have hmaps : MapsTo (fun q : ℝ ↦ sys.secrecyRate n q B) (Ioi p₀) (Ioi (0 : ℝ)) := fun q hq ↦
    (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n (hp₀.trans (mem_Ioi.mp hq).le) hB).mpr hq
  have hcont0' : ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) (sys.secrecyRate n p₀ B) := by
    rwa [sys.secrecyRate_secPowerGivenB hwf n hB]
  have hu_cont : ContinuousWithinAt
      (fun q : ℝ ↦ sys.utilityFun n (sys.secrecyRate n q B)) (Ioi p₀) p₀ :=
    ContinuousWithinAt.comp (f := fun q : ℝ ↦ sys.secrecyRate n q B)
      hcont0' hrs_cont.continuousWithinAt hmaps
  have hd_pos : 0 < p₀ + sys.circuitPower n := add_pos_of_nonneg_of_pos hp₀ (hwf.circuitPower_pos n)
  exact hu_cont.div (continuousAt_id.add continuousAt_const).continuousWithinAt hd_pos.ne'

/-- Existence of an interior stationary power $\overline{p}_n > p_n^{\sec}$ of
$p \mapsto \varphi_n(p, B)$ (Appendix D.1, lines 3838–3839): if $f_n$ is right-continuous at $0$
with $f_n(0) \le 0$ and $\varphi_n(p, B) > 0$ at some $p > p_n^{\sec}$, then there exists
$\overline{p}_n > p_n^{\sec}$ satisfying
$\frac{\partial \varphi_n}{\partial p}(\overline{p}_n, B) = 0$. -/
theorem exists_stationary_power_userUEE (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B)
    (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    (hf0 : sys.utilityFun n 0 ≤ 0)
    (hpos : ∃ p > sys.secPowerGivenB n B, 0 < sys.userUEE n p B) :
    ∃ pBar > sys.secPowerGivenB n B,
      deriv (fun q : ℝ ↦ sys.userUEE n q B) pBar = 0 := by
  set p₀ : ℝ := sys.secPowerGivenB n B
  let g : ℝ → ℝ := fun q ↦ sys.userUEE n q B
  obtain ⟨p₁, hp₁_gt, hv₁_pos⟩ := hpos
  set v₁ : ℝ := g p₁
  have hp₀_nonneg : 0 ≤ p₀ := sys.secPowerGivenB_nonneg hwf hcond1 n hB
  have hgp₀_nonpos : g p₀ ≤ 0 := by
    have hrs0 : sys.secrecyRate n p₀ B = 0 := sys.secrecyRate_secPowerGivenB hwf n hB
    simp only [g, userUEE_def, hrs0]
    exact div_nonpos_of_nonpos_of_nonneg hf0
      (add_pos_of_nonneg_of_pos hp₀_nonneg (hwf.circuitPower_pos n)).le
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp
    ((sys.tendsto_userUEE_power_atTop_zero hwf hcond2 n hB).eventually
      (gt_mem_nhds (half_pos hv₁_pos)))
  set P : ℝ := max (p₁ + 1) P₀
  have hp₁_lt_P : p₁ < P := lt_of_lt_of_le (lt_add_one p₁) (le_max_left _ _)
  have hgP_lt : g P < v₁ / 2 := hP₀ P (le_max_right _ _)
  have hg_cont_Ici : ContinuousWithinAt g (Ici p₀) p₀ := by
    have hIci_eq : Ici p₀ = insert p₀ (Ioi p₀) := by ext q; simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, hIci_eq, nhdsWithin_insert]
    exact (tendsto_pure_nhds g p₀).sup
      (sys.continuousWithinAt_userUEE_secPowerGivenB hwf hcond1 n hB hcont0)
  have hg_contOn : ContinuousOn g (Icc p₀ P) := fun q hq ↦ by
    rcases eq_or_lt_of_le hq.1 with rfl | hq_gt
    · exact hg_cont_Ici.mono Icc_subset_Ici_self
    · exact (sys.differentiableAt_userUEE_power hwf hcond1 hcond2 n hB
        hq_gt).continuousAt.continuousWithinAt
  have hp₁_mem : p₁ ∈ Icc p₀ P := ⟨hp₁_gt.le, hp₁_lt_P.le⟩
  obtain ⟨pBar, hpBar_mem, hpBar_max⟩ := isCompact_Icc.exists_isMaxOn ⟨p₁, hp₁_mem⟩ hg_contOn
  have hv₁_le : v₁ ≤ g pBar := hpBar_max hp₁_mem
  have hpBar_ne_p₀ : pBar ≠ p₀ := by rintro rfl; linarith
  have hpBar_ne_P : pBar ≠ P := by rintro rfl; linarith
  have hpBar_Ioo : pBar ∈ Ioo p₀ P :=
    ⟨lt_of_le_of_ne hpBar_mem.1 (Ne.symm hpBar_ne_p₀),
      lt_of_le_of_ne hpBar_mem.2 hpBar_ne_P⟩
  have hloc : IsLocalMax g pBar := by
    filter_upwards [isOpen_Ioo.mem_nhds hpBar_Ioo] with q hq
    exact hpBar_max (Ioo_subset_Icc_self hq)
  exact ⟨pBar, hpBar_Ioo.1, hloc.deriv_eq_zero⟩

/-- Specialization of `exists_stationary_power_userUEE` when $f_n(0) = 0$ (Appendix D.1, line 3838,
satisfied by Type 1 with $b_n = 1$, Type 2 with $c_n = 0$, and Type 3 with $d_n = 0$). -/
theorem exists_stationary_power_userUEE_of_map_zero (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N) {B : ℝ} (hB : 0 < B)
    (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    (hf0 : sys.utilityFun n 0 = 0) :
    ∃ pBar > sys.secPowerGivenB n B,
      deriv (fun q : ℝ ↦ sys.userUEE n q B) pBar = 0 := by
  refine sys.exists_stationary_power_userUEE hwf hcond1 hcond2 n hB hcont0 hf0.le ?_
  set p₁ : ℝ := sys.secPowerGivenB n B + 1
  have hp₁_gt : sys.secPowerGivenB n B < p₁ := lt_add_one _
  have hp₁_nonneg : 0 ≤ p₁ := (sys.secPowerGivenB_nonneg hwf hcond1 n hB).trans hp₁_gt.le
  have hrs_pos : 0 < sys.secrecyRate n p₁ B :=
    (sys.secrecyRate_pos_iff_gt_secPowerGivenB hwf n hp₁_nonneg hB).mpr hp₁_gt
  set r₁ : ℝ := sys.secrecyRate n p₁ B
  have hr_half_pos : 0 < r₁ / 2 := half_pos hrs_pos
  have hf_half_nonneg : 0 ≤ sys.utilityFun n (r₁ / 2) := by
    have hev : ∀ᶠ x in 𝓝[Ioi 0] (0 : ℝ), sys.utilityFun n x ≤ sys.utilityFun n (r₁ / 2) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [gt_mem_nhds hr_half_pos] with x hx_lt hx_pos
      exact (hcond2.monotoneOn_Ioi n) hx_pos hr_half_pos hx_lt.le
    simpa [hf0] using le_of_tendsto hcont0 hev
  have hf_pos : 0 < sys.utilityFun n r₁ :=
    lt_of_le_of_lt hf_half_nonneg
      ((hcond2.strictMonoOn_Ioi n) hr_half_pos hrs_pos (half_lt_self hrs_pos))
  exact ⟨p₁, hp₁_gt,
    div_pos hf_pos (add_pos_of_nonneg_of_pos hp₁_nonneg (hwf.circuitPower_pos n))⟩

/-- A pseudoconcave function $g : \mathbb{R} \to \mathbb{R}$ on a convex domain
$S \subseteq \mathbb{R}$ achieves its global maximum on $S$ at any stationary point $p_0 \in S$
with `deriv g p₀ = 0`, and is non-increasing on $S \cap [p_0, \infty)$. -/
theorem deriv_zero_isMaxOn_of_isPseudoconcaveOn {S : Set ℝ} {g : ℝ → ℝ}
    (hg : IsPseudoconcaveOn S g)
    {p₀ : ℝ} (hp₀ : p₀ ∈ S) (hderiv : deriv g p₀ = 0) :
    (∀ x ∈ S, g x ≤ g p₀) ∧ (∀ x ∈ S, ∀ y ∈ S, p₀ ≤ x → x ≤ y → g y ≤ g x) := by
  have hmax : ∀ x ∈ S, g x ≤ g p₀ := fun x hx ↦ by
    by_contra hlt
    push Not at hlt
    have hpos := hg.2 hp₀ hx hlt
    rw [fderiv_eq_smul_deriv, smul_eq_mul, hderiv, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hmax, fun x hx y hy hpx hxy ↦ ?_⟩
  rcases eq_or_lt_of_le hxy with rfl | hxy_lt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    rcases lt_or_eq_of_le hpx with hp₀x | rfl
    · have hpos := hg.2 hx hy hgt
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hpos
      have hderiv_x_pos := (mul_pos_iff_of_pos_left (sub_pos.mpr hxy_lt)).mp hpos
      have hpos2 := hg.2 hx hp₀ (lt_of_lt_of_le hgt (hmax y hy))
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hpos2
      linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hp₀x) hderiv_x_pos]
    · linarith [hmax y hy]

/-- Lemma 9(ii) (`\label{lemma-quasiconvex}`, Appendix C.1 & D.1):
if $\overline{p}_n > p_n^{\sec}$ is a stationary point of $p \mapsto \varphi_n(p, B_n)$
($\frac{\partial \varphi_n}{\partial p}(\overline{p}_n, B_n) = 0$), and either
$r_{n,\mathrm{e}} < r_n^{\min}$ or $f_n$ is right-continuous at $0$ (which holds for all three
typical utility classes in Section 7.1), then $p_n^* := \max\{p_n^{\min}, \overline{p}_n\}$
maximizes $\varphi_n(\cdot, B_n)$ over all $p \in [p_n^{\min}, \infty)$. -/
theorem userUEE_max_at_max_minPower_stationary (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N)
    (hbdry : sys.eavesdropRate n < sys.minRate n ∨
      ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    {B pBar : ℝ} (hB : 0 < B) (hpBar_sec : sys.secPowerGivenB n B < pBar)
    (hstat : deriv (fun q : ℝ ↦ sys.userUEE n q B) pBar = 0) :
    ∀ p : ℝ, sys.minPowerGivenB n B ≤ p →
      sys.userUEE n p B ≤ sys.userUEE n (max (sys.minPowerGivenB n B) pBar) B := by
  have hpseudo := sys.isPseudoconcaveOn_userUEE_power hwf hcond1 hcond2 n hB
  obtain ⟨hmax, hanti⟩ := deriv_zero_isMaxOn_of_isPseudoconcaveOn hpseudo hpBar_sec hstat
  intro p hp
  rcases le_total (sys.minPowerGivenB n B) pBar with hmin_le | hpBar_le
  · rw [max_eq_right hmin_le]
    rcases lt_or_eq_of_le ((sys.secPowerGivenB_le_minPowerGivenB hwf hcond1 n hB).trans hp) with
      hp_gt | hp_eq
    · exact hmax p hp_gt
    · subst hp_eq
      rcases hbdry with hlt_rate | hcont0
      · exact absurd (lt_of_lt_of_le (sys.secPowerGivenB_lt_minPowerGivenB hwf n hB hlt_rate) hp)
          (lt_irrefl _)
      · have hcont_uee := sys.continuousWithinAt_userUEE_secPowerGivenB hwf hcond1 n hB hcont0
        have hev : ∀ᶠ q in 𝓝[Ioi (sys.secPowerGivenB n B)] (sys.secPowerGivenB n B),
            sys.userUEE n q B ≤ sys.userUEE n pBar B := by
          filter_upwards [self_mem_nhdsWithin] with q hq
          exact hmax q hq
        exact le_of_tendsto hcont_uee hev
  · rw [max_eq_left hpBar_le]
    have hmin_sec : sys.secPowerGivenB n B < sys.minPowerGivenB n B :=
      lt_of_lt_of_le hpBar_sec hpBar_le
    exact hanti (sys.minPowerGivenB n B) hmin_sec p (lt_of_lt_of_le hmin_sec hp) hpBar_le hp

/-- Boundary maximum of $p \mapsto \varphi_n(p, B)$ at $p_n^{\min}$ when
$\frac{\partial \varphi_n}{\partial p}(p, B) \le 0$ on $(p_n^{\min}, \infty)$ and either
$r_{n,\mathrm{e}} < r_n^{\min}$ or $f_n$ is right-continuous at $0$. -/
theorem userUEE_max_at_minPower_of_deriv_nonpos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (n : Fin N)
    (hbdry : sys.eavesdropRate n < sys.minRate n ∨
      ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0)
    {B : ℝ} (hB : 0 < B)
    (hderiv : ∀ p > sys.minPowerGivenB n B, deriv (fun q : ℝ ↦ sys.userUEE n q B) p ≤ 0) :
    ∀ p : ℝ, sys.minPowerGivenB n B ≤ p →
      sys.userUEE n p B ≤ sys.userUEE n (sys.minPowerGivenB n B) B := by
  set pₘ : ℝ := sys.minPowerGivenB n B; let g : ℝ → ℝ := fun q ↦ sys.userUEE n q B
  have hpseudo := sys.isPseudoconcaveOn_userUEE_power hwf hcond1 hcond2 n hB
  have hsec_le := sys.secPowerGivenB_le_minPowerGivenB hwf hcond1 n hB
  have hg_cont : ContinuousWithinAt g (Ioi pₘ) pₘ := by
    rcases lt_or_eq_of_le hsec_le with hlt | heq
    · exact (sys.differentiableAt_userUEE_power hwf hcond1 hcond2 n hB
        hlt).continuousAt.continuousWithinAt
    · rcases hbdry with hlt_rate | hcont0
      · exact absurd (sys.secPowerGivenB_lt_minPowerGivenB hwf n hB hlt_rate) (by linarith)
      · simpa [heq] using sys.continuousWithinAt_userUEE_secPowerGivenB hwf hcond1 n hB hcont0
  intro p hp; rcases eq_or_lt_of_le hp with rfl | hp_gt; · exact le_rfl
  refine ge_of_tendsto hg_cont (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [gt_mem_nhds hp_gt] with q hq_lt hq_gt
  by_contra hlt; push Not at hlt
  have hpos := hpseudo.2 (hsec_le.trans_lt hq_gt) (hsec_le.trans_lt hp_gt) hlt
  rw [fderiv_eq_smul_deriv, smul_eq_mul] at hpos; nlinarith [hderiv q hq_gt, sub_pos.mpr hq_lt]

end FDMANetwork

/-- Well-formed single-user `FDMANetwork 1` with $B > 0$ and utility $f_0(x) = 10 - e^{-x}$
satisfying `Condition1`, `Condition2`, strict concavity on $(0, \infty)$, right-continuity at $0$,
$\lim_{x \to \infty} f_0'(x) = 0$, and $f_0(0) > 0$, where
$\frac{\partial \varphi_0}{\partial p}(p, B) < 0$ for all $p > p_0^{\mathrm{sec}}$. -/
theorem exists_counterexample_lemma9_no_stationary_power_of_pos_at_zero :
    ∃ (sys : FDMANetwork 1) (B : ℝ),
      0 < B ∧ sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      (∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 1, ContinuousWithinAt (sys.utilityFun n) (Ioi (0 : ℝ)) 0) ∧
      (∀ n : Fin 1, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      0 < sys.utilityFun 0 0 ∧
      (∀ p > sys.secPowerGivenB 0 B, deriv (fun q : ℝ ↦ sys.userUEE 0 q B) p < 0) ∧
      ¬ (∃ pBar > sys.secPowerGivenB 0 B, deriv (fun q : ℝ ↦ sys.userUEE 0 q B) pBar = 0) := by
  let sys : FDMANetwork 1 :=
    { bTotal := 2, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility 10 1 1 }
  have hwf : sys.IsWellFormed := ⟨by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have hreg := sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
    Or.inr (Or.inl ⟨10, 1, 1, one_pos, one_pos, rfl⟩)
  have hpsec : sys.secPowerGivenB 0 1 = 0 := by simp [sys, FDMANetwork.secPowerGivenB_def]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.add_one_le_exp (-Real.log 2); rw [Real.exp_neg, Real.exp_log two_pos] at h
    linarith
  have hderiv_neg : ∀ p > sys.secPowerGivenB 0 1, deriv (fun q : ℝ ↦ sys.userUEE 0 q 1) p < 0 := by
    intro p hp; rw [hpsec] at hp; set r : ℝ → ℝ := fun q ↦ Real.log (1 + q) / Real.log 2
    have hp1 : 0 < 1 + p := by linarith
    have hrp_pos : 0 < r p := div_pos (Real.log_pos (by linarith)) hlog2_pos
    have hfn_eq : (fun q : ℝ ↦ sys.userUEE 0 q 1) =
        fun q ↦ (type2Utility 10 1 1 ∘ r) q / (q + 1) := by
      ext q; simp [sys, FDMANetwork.userUEE_def, FDMANetwork.secrecyRate_def,
        FDMANetwork.transmissionRate_def, Real.logb, r]
    have hr_hd : HasDerivAt r (1 / (1 + p) / Real.log 2) p := by
      simpa using (((hasDerivAt_id' p).const_add 1).log hp1.ne').div_const (Real.log 2)
    have hq_hd := ((hasDerivAt_type2Utility 10 1 1 (r p)).comp p hr_hd).fun_div
      ((hasDerivAt_id' p).add_const 1) (by linarith : p + 1 ≠ 0)
    rw [hfn_eq, hq_hd.deriv]; simp only [Function.comp_apply]
    have hexp_lt : Real.exp (-r p) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hdiv_le : Real.exp (-r p) / Real.log 2 ≤ 2 := (div_le_iff₀ hlog2_pos).mpr (by linarith)
    have hnum_eq : 1 * 1 * Real.exp (-1 * r p) * (1 / (1 + p) / Real.log 2) * (p + 1) -
        type2Utility 10 1 1 (r p) * 1 = Real.exp (-r p) / Real.log 2 - (10 - Real.exp (-r p)) := by
      rw [type2Utility_def, neg_one_mul]; field_simp [hp1.ne', hlog2_pos.ne']; ring
    rw [hnum_eq]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact ⟨sys, 1, one_pos, hwf, hcond1, hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2,
    by norm_num [sys, type2Utility_def, Real.exp_zero], hderiv_neg,
    fun ⟨pBar, hpBar, hzero⟩ ↦ (hderiv_neg pBar hpBar).ne hzero⟩

end Papers.arxiv_2303_04683
