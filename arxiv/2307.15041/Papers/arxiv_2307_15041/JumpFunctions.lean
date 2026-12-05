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

public import Papers.arxiv_2307_15041.BranchCutRoots

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Jump Functions, Table II Branch Classification, and Erratum 5

Formalizes $\hat{\Delta}(p)$, $\Delta_\ell(z) = \hat{\Delta}(p_\ell(z, \xi))$ (Appendix A.1,
Eqs. (A3)–(A5)), Table II (`\label{tab:MainTextTableJump}`), derivatives, $-\infty$ asymptotics,
ordering on $(z_{c1}, z_{c2})$, $z^*$ (Eq. (A15)), and Erratum 5 for `arXiv:2307.15041v1` under
standard Lean axioms.

## Main declarations & source correspondence

* `hatDeltaPaper`, `hatDelta`, `deltaBranch{1,2,3}`, `deltaBranches`: Eqs. (A3)–(A5), Table II.
* `deltaRootDeriv`, `hasDerivAt_hatDelta`, `hasDerivAt_deltaBranch{1,2,3}_*`: exact derivatives.
* `tendsto_deriv_deltaBranch{1,3}_atBot_*`, `tendsto_deriv_hatDeltaPaper_branchRoot{1,3}_atBot_*`:
  $-\infty$ asymptotics $\Delta'(-\infty) = 1$ vs. Erratum 5 printed sign ($\to -1$, L1132/L1212).
* `strictAnti_deltaRootDeriv`, `deltaBranchDeriv_strictOrder`, `deltaBranch{1,3}_lt_deltaBranch2`,
  `existsUnique_deltaBranch1_eq_deltaBranch3`: Tables II–V ordering and Eq. (A15) transition
  $z^*$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Jump Kernel `hatDeltaPaper`, Repaired `hatDelta`, and Branch Functions -/

/-- Printed jump kernel $\hat{\Delta}_{\mathrm{paper}}(\xi, p)$ with the literal source sign. -/
def hatDeltaPaper (ξ p : ℝ) : ℝ :=
  (1 / ξ) * (-(ξ ^ 2 + 2) * (Real.log ξ - Real.log (ξ + 2 * p)) +
    2 * p * (p - ξ) - 4 * p / (ξ + 2 * p))

/-- Definitional unfolding of `hatDeltaPaper`. -/
theorem hatDeltaPaper_def :
    hatDeltaPaper = fun ξ p ↦ (1 / ξ) * (-(ξ ^ 2 + 2) * (Real.log ξ - Real.log (ξ + 2 * p)) +
      2 * p * (p - ξ) - 4 * p / (ξ + 2 * p)) := by unfold hatDeltaPaper; rfl
/-- Pointwise evaluation identity for `hatDeltaPaper`. -/
theorem hatDeltaPaper_apply (ξ p : ℝ) :
    hatDeltaPaper ξ p = (1 / ξ) * (-(ξ ^ 2 + 2) * (Real.log ξ - Real.log (ξ + 2 * p)) +
      2 * p * (p - ξ) - 4 * p / (ξ + 2 * p)) := by unfold hatDeltaPaper; rfl

/-- Vanishing of `hatDeltaPaper` at $p = 0$. -/
theorem hatDeltaPaper_zero (ξ : ℝ) : hatDeltaPaper ξ 0 = 0 := by rw [hatDeltaPaper_apply]; simp

/-- Repaired jump kernel $\hat{\Delta}(\xi, p) = -\hat{\Delta}_{\mathrm{paper}}(\xi, p)$. -/
def hatDelta (ξ p : ℝ) : ℝ := -hatDeltaPaper ξ p
/-- Definitional unfolding of `hatDelta`. -/
theorem hatDelta_def : hatDelta = fun ξ p ↦ -hatDeltaPaper ξ p := by unfold hatDelta; rfl
/-- Pointwise evaluation identity for `hatDelta`. -/
theorem hatDelta_apply (ξ p : ℝ) : hatDelta ξ p = -hatDeltaPaper ξ p := by unfold hatDelta; rfl

/-- Vanishing of `hatDelta` at $p = 0$. -/
@[simp] theorem hatDelta_zero (ξ : ℝ) : hatDelta ξ 0 = 0 := by
  rw [hatDelta_apply, hatDeltaPaper_zero, neg_zero]

/-- Primary branch jump function $\Delta_1(z) = \hat{\Delta}(\xi, p_1(z, \xi))$. -/
def deltaBranch1 (ξ z : ℝ) : ℝ := hatDelta ξ (branchRoot1 ξ z)
/-- Definitional unfolding of `deltaBranch1`. -/
theorem deltaBranch1_def : deltaBranch1 = fun ξ z ↦ hatDelta ξ (branchRoot1 ξ z) := by
  unfold deltaBranch1; rfl
/-- Pointwise evaluation identity for `deltaBranch1`. -/
theorem deltaBranch1_apply (ξ z : ℝ) : deltaBranch1 ξ z = hatDelta ξ (branchRoot1 ξ z) := by
  unfold deltaBranch1; rfl

/-- Middle branch jump function $\Delta_2(z) = \hat{\Delta}(\xi, p_2(z, \xi))$. -/
def deltaBranch2 (ξ z : ℝ) : ℝ := hatDelta ξ (branchRoot2 ξ z)
/-- Definitional unfolding of `deltaBranch2`. -/
theorem deltaBranch2_def : deltaBranch2 = fun ξ z ↦ hatDelta ξ (branchRoot2 ξ z) := by
  unfold deltaBranch2; rfl
/-- Pointwise evaluation identity for `deltaBranch2`. -/
theorem deltaBranch2_apply (ξ z : ℝ) : deltaBranch2 ξ z = hatDelta ξ (branchRoot2 ξ z) := by
  unfold deltaBranch2; rfl

/-- Lower branch jump function $\Delta_3(z) = \hat{\Delta}(\xi, p_3(z, \xi))$. -/
def deltaBranch3 (ξ z : ℝ) : ℝ := hatDelta ξ (branchRoot3 ξ z)
/-- Definitional unfolding of `deltaBranch3`. -/
theorem deltaBranch3_def : deltaBranch3 = fun ξ z ↦ hatDelta ξ (branchRoot3 ξ z) := by
  unfold deltaBranch3; rfl
/-- Pointwise evaluation identity for `deltaBranch3`. -/
theorem deltaBranch3_apply (ξ z : ℝ) : deltaBranch3 ξ z = hatDelta ξ (branchRoot3 ξ z) := by
  unfold deltaBranch3; rfl

/-- Vanishing $\Delta_1(z_c(\xi)) = 0$ at $z = z_c(\xi)$ for $\xi > 0$. -/
theorem deltaBranch1_zCrit {ξ : ℝ} (hξ : 0 < ξ) : deltaBranch1 ξ (zCrit ξ) = 0 := by
  rw [deltaBranch1_apply, branchRoot1_zCrit hξ, hatDelta_zero]

/-- Coalescence $\Delta_1(z_{c1}(\xi)) = \Delta_2(z_{c1}(\xi))$ for $\xi > \xi_1$. -/
theorem deltaBranch1_eq_deltaBranch2_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) :
    deltaBranch1 ξ (zCrit1 ξ) = deltaBranch2 ξ (zCrit1 ξ) := by
  rw [deltaBranch1_apply, deltaBranch2_apply, branchRoot1_zCrit1 hξ, branchRoot2_zCrit1 hξ]

/-- Coalescence $\Delta_2(z_{c2}(\xi)) = \Delta_3(z_{c2}(\xi))$ for $\xi > \xi_1$. -/
theorem deltaBranch2_eq_deltaBranch3_zCrit2 {ξ : ℝ} (hξ : xi1 < ξ) :
    deltaBranch2 ξ (zCrit2 ξ) = deltaBranch3 ξ (zCrit2 ξ) := by
  rw [deltaBranch2_apply, deltaBranch3_apply, branchRoot2_zCrit2 hξ, branchRoot3_zCrit2 hξ]

/-! ### 2. Table II Multi-Valued Jump Branch Classification -/

/-- Multi-valued set of jump-branch values $\Delta(z)$ across all $\xi$ and $z$ regimes. -/
def deltaBranches (ξ z : ℝ) : Set ℝ :=
  if ξ ≤ 0 then {0}
  else if ξ ≤ xi1 then {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z)}
  else if ξ ≤ xi2 then
    {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
      (zCrit1 ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z) ∨
      (z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z)}
  else
    {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
      (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch2 ξ z) ∨
      (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z - deltaBranch1 ξ z) ∨
      (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z - deltaBranch1 ξ z) ∨
      (z ≤ zCrit ξ ∧ y = deltaBranch3 ξ z)}

/-- Definitional unfolding of `deltaBranches`. -/
theorem deltaBranches_def : deltaBranches = fun ξ z ↦ if ξ ≤ 0 then {0}
    else if ξ ≤ xi1 then {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z)}
    else if ξ ≤ xi2 then
      {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
        (zCrit1 ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z) ∨
        (z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z)}
    else
      {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
        (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch2 ξ z) ∨
        (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z - deltaBranch1 ξ z) ∨
        (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z - deltaBranch1 ξ z) ∨
        (z ≤ zCrit ξ ∧ y = deltaBranch3 ξ z)} := by unfold deltaBranches; rfl
/-- Pointwise evaluation identity for `deltaBranches`. -/
theorem deltaBranches_apply (ξ z : ℝ) : deltaBranches ξ z = if ξ ≤ 0 then {0}
    else if ξ ≤ xi1 then {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z)}
    else if ξ ≤ xi2 then
      {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
        (zCrit1 ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z) ∨
        (z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z)}
    else
      {y | (zCrit ξ ≤ z ∧ y = 0) ∨ (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch1 ξ z) ∨
        (zCrit1 ξ ≤ z ∧ z ≤ zCrit ξ ∧ y = deltaBranch2 ξ z) ∨
        (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch2 ξ z - deltaBranch1 ξ z) ∨
        (zCrit ξ ≤ z ∧ z ≤ zCrit2 ξ ∧ y = deltaBranch3 ξ z - deltaBranch1 ξ z) ∨
        (z ≤ zCrit ξ ∧ y = deltaBranch3 ξ z)} := by unfold deltaBranches; rfl

private lemma sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

private lemma zCrit1_lt_zCrit_at_xi1 : zCrit1 xi1 < zCrit xi1 := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [zCrit1_xi1, zCrit_apply, xi1_sq, xi1_def, sqrt_eight,
    show (2 : ℝ) / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 by field_simp [hsqrt2.ne'],
    show (8 : ℝ) / 4 = 3 / 2 + 1 / 2 by norm_num, Real.exp_add]
  have he := Real.exp_pos (3 / 2 : ℝ)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlt : Real.exp (3 / 2) * Real.exp (1 / 2) / Real.sqrt 2 < Real.exp (3 / 2) * Real.sqrt 2 :=
    (div_lt_iff₀ hsqrt2).mpr (by nlinarith)
  linarith [show (1 / Real.sqrt 2) * (Real.exp (3 / 2) * Real.exp (1 / 2)) =
    Real.exp (3 / 2) * Real.exp (1 / 2) / Real.sqrt 2 by ring]

private lemma zCrit2_le_zCrit_of_le_xi2 {ξ : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ ≤ xi2) :
    zCrit2 ξ ≤ zCrit ξ :=
  (eq_or_lt_of_le hξ2).elim (fun h ↦ h ▸ zCrit2_eq_zCrit_at_xi2.le)
    fun h ↦ (zCrit2_lt_zCrit_of_lt_xi2 hξ1 h).le

/-- For $\xi \le 0$, the multi-branch jump set assigns only $\Delta(z) = 0$. -/
theorem deltaBranches_of_nonpos {ξ : ℝ} (hξ : ξ ≤ 0) (z : ℝ) : deltaBranches ξ z = {0} := by
  rw [deltaBranches_apply, ite_eq_left_iff.mpr fun h ↦ absurd hξ h]

/-- For all $\xi \in \mathbb{R}$ and $z \ge 0$, the jump set reduces to $\{0\}$. -/
theorem deltaBranches_of_nonneg (ξ : ℝ) {z : ℝ} (hz : 0 ≤ z) : deltaBranches ξ z = {0} := by
  rw [deltaBranches_apply]; split_ifs with h0 h1 h2
  · rfl
  · have hzc := (zCrit_neg (not_le.mp h0)).trans_le hz; ext y; simp [hzc.not_ge, hzc.le]
  all_goals
    have hzc := (zCrit_neg (not_le.mp h0)).trans_le hz
    have hzc2 := (zCrit2_neg (not_le.mp h1)).trans_le hz
    ext y; simp [hzc.le, hzc.not_ge, hzc2.not_ge]

/-- Subcritical branch regime ($0 < \xi \le \xi_1$, $z_c(\xi) \le z$): $\Delta(z) = \{0\}$. -/
theorem deltaBranches_of_ge_zCrit_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : zCrit ξ ≤ z) : deltaBranches ξ z = {0} := by
  rw [deltaBranches_apply]; split_ifs <;> try linarith
  rcases eq_or_lt_of_le hz with rfl | hgt
  · ext y; simp [deltaBranch1_zCrit hξ0]
  · ext y; simp [hz, hgt.not_ge]

/-- Subcritical regime ($0 < \xi \le \xi_1$, $z \le z_c(\xi)$): $\Delta(z) = \{\Delta_1(z)\}$. -/
theorem deltaBranches_of_le_zCrit_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z ≤ zCrit ξ) : deltaBranches ξ z = {deltaBranch1 ξ z} := by
  rw [deltaBranches_apply]; split_ifs <;> try linarith
  rcases eq_or_lt_of_le hz with rfl | hlt
  · ext y; simp [deltaBranch1_zCrit hξ0]
  · ext y; simp [hz, hlt.not_ge]

/-- Intermediate branch regime ($\xi_1 < \xi \le \xi_2$, $z_c(\xi) < z$): $\Delta(z) = \{0\}$. -/
theorem deltaBranches_of_gt_zCrit_of_le_xi2 {ξ z : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ ≤ xi2)
    (hz : zCrit ξ < z) : deltaBranches ξ z = {0} := by
  have hzc2 := (zCrit2_le_zCrit_of_le_xi2 hξ1 hξ2).trans_lt hz
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  ext y; simp [hz.le, hz.not_ge, hzc2.not_ge]

/-- Intermediate regime ($\xi_1 < \xi < \xi_2$, $z_{c2} < z < z_c$): $\{\Delta_1(z)\}$. -/
theorem deltaBranches_of_Ioo_zCrit2_zCrit_of_lt_xi2 {ξ z : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ < xi2)
    (hz1 : zCrit2 ξ < z) (hz2 : z < zCrit ξ) : deltaBranches ξ z = {deltaBranch1 ξ z} := by
  have hz_c1 := ((zCrit1_lt_zCrit2 hξ1).trans hz1).le
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  ext y; simp [hz2.not_ge, hz2.le, hz_c1, hz1.not_ge]

/-- Intermediate regime ($\xi_1 < \xi \le \xi_2$, $z_{c1} < z < z_{c2}$): three branches. -/
theorem deltaBranches_of_Ioo_zCrit1_zCrit2_of_le_xi2 {ξ z : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ ≤ xi2)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    deltaBranches ξ z = {deltaBranch1 ξ z, deltaBranch2 ξ z, deltaBranch3 ξ z} := by
  have hzc := hz2.trans_le (zCrit2_le_zCrit_of_le_xi2 hξ1 hξ2)
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  ext y; simp [hzc.not_ge, hzc.le, hz1.le, hz2.le]

/-- Supercritical lower-tail regime ($\xi_1 < \xi$, $z < z_{c1}$): $\{\Delta_3(z)\}$. -/
theorem deltaBranches_of_lt_zCrit1_of_gt_xi1 {ξ z : ℝ} (hξ1 : xi1 < ξ) (hz : z < zCrit1 ξ) :
    deltaBranches ξ z = {deltaBranch3 ξ z} := by
  have hzc2 := hz.trans (zCrit1_lt_zCrit2 hξ1); have hzc := hz.trans (zCrit1_lt_zCrit hξ1)
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  · ext y; simp [hzc.not_ge, hz.not_ge, hzc2.le]
  · ext y; simp [hzc.not_ge, hz.not_ge, hzc.le]

/-- Upper supercritical regime ($\xi_2 < \xi$, $z_{c2}(\xi) < z$): $\Delta(z) = \{0\}$. -/
theorem deltaBranches_of_gt_zCrit2_of_gt_xi2 {ξ z : ℝ} (hξ2 : xi2 < ξ) (hz : zCrit2 ξ < z) :
    deltaBranches ξ z = {0} := by
  have hzc := (zCrit_lt_zCrit2_of_gt_xi2 hξ2).trans hz
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos, xi2_gt_xi1]
  ext y; simp [hzc.le, hzc.not_ge, hz.not_ge]

/-- Upper supercritical ($\xi_2 < \xi$, $z_c < z < z_{c2}$):
$\{0, \Delta_2 - \Delta_1, \Delta_3 - \Delta_1\}$. -/
theorem deltaBranches_of_Ioo_zCrit_zCrit2_of_gt_xi2 {ξ z : ℝ} (hξ2 : xi2 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < zCrit2 ξ) : deltaBranches ξ z =
      {0, deltaBranch2 ξ z - deltaBranch1 ξ z, deltaBranch3 ξ z - deltaBranch1 ξ z} := by
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos, xi2_gt_xi1]
  ext y; simp [hz1.le, hz1.not_ge, hz2.le]

/-- Upper supercritical ($\xi_2 < \xi$, $z_{c1} < z < z_c$): three branches. -/
theorem deltaBranches_of_Ioo_zCrit1_zCrit_of_gt_xi2 {ξ z : ℝ} (hξ2 : xi2 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit ξ) :
    deltaBranches ξ z = {deltaBranch1 ξ z, deltaBranch2 ξ z, deltaBranch3 ξ z} := by
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos, xi2_gt_xi1]
  ext y; simp [hz1.le, hz2.le, hz2.not_ge]

/-- Turning-point boundary $z = z_{c1}(\xi)$ ($\xi > \xi_1$): $\{\Delta_1, \Delta_3\}$. -/
theorem deltaBranches_at_zCrit1_of_gt_xi1 {ξ : ℝ} (hξ1 : xi1 < ξ) :
    deltaBranches ξ (zCrit1 ξ) = {deltaBranch1 ξ (zCrit1 ξ), deltaBranch3 ξ (zCrit1 ξ)} := by
  have hzc := zCrit1_lt_zCrit hξ1; have hzc2 := zCrit1_lt_zCrit2 hξ1
  have hcoal := deltaBranch1_eq_deltaBranch2_zCrit1 hξ1
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  · ext y; simp [hzc.not_ge, hzc.le, hzc2.le, hcoal]
  · ext y; simp [hzc.not_ge, hzc.le, hcoal]

/-- Turning-point boundary $z = z_{c2}(\xi)$ ($\xi_1 < \xi < \xi_2$): $\{\Delta_1, \Delta_2\}$. -/
theorem deltaBranches_at_zCrit2_of_Ioo {ξ : ℝ} (hξ1 : xi1 < ξ) (hξ2 : ξ < xi2) :
    deltaBranches ξ (zCrit2 ξ) = {deltaBranch1 ξ (zCrit2 ξ), deltaBranch2 ξ (zCrit2 ξ)} := by
  have hzc1 := zCrit1_lt_zCrit2 hξ1; have hzc := zCrit2_lt_zCrit_of_lt_xi2 hξ1 hξ2
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos]
  ext y; simp [hzc.not_ge, hzc.le, hzc1.le, deltaBranch2_eq_deltaBranch3_zCrit2 hξ1]

/-- Turning-point boundary $z = z_{c2}(\xi)$ ($\xi > \xi_2$): $\{0, \Delta_2 - \Delta_1\}$. -/
theorem deltaBranches_at_zCrit2_of_gt_xi2 {ξ : ℝ} (hξ2 : xi2 < ξ) : deltaBranches ξ (zCrit2 ξ) =
    {0, deltaBranch2 ξ (zCrit2 ξ) - deltaBranch1 ξ (zCrit2 ξ)} := by
  have hξ1 := xi2_gt_xi1.trans hξ2; have hzc := zCrit_lt_zCrit2_of_gt_xi2 hξ2
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos, xi2_gt_xi1]
  ext y; simp [hzc.le, hzc.not_ge, deltaBranch2_eq_deltaBranch3_zCrit2 hξ1]

/-- Branch-point boundary $z = z_c(\xi)$ ($\xi > \xi_2$): $\{0, \Delta_2, \Delta_3\}$. -/
theorem deltaBranches_at_zCrit_of_gt_xi2 {ξ : ℝ} (hξ2 : xi2 < ξ) :
    deltaBranches ξ (zCrit ξ) = {0, deltaBranch2 ξ (zCrit ξ), deltaBranch3 ξ (zCrit ξ)} := by
  have hξ1 := xi2_gt_xi1.trans hξ2; have hzc1 := zCrit1_lt_zCrit hξ1
  have hzc2 := zCrit_lt_zCrit2_of_gt_xi2 hξ2
  rw [deltaBranches_apply]; split_ifs <;> try linarith [xi1_pos, xi2_gt_xi1]
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, le_rfl, true_and,
    hzc1.le, hzc2.le, deltaBranch1_zCrit (xi1_pos.trans hξ1), sub_zero]
  tauto

/-! ### 3. Analytic Domain Guards, Profile Monotonicity, and Exact Derivatives -/

/-- Domain guard for `branchRoot1`: $-\xi / 2 < p_1(z, \xi)$ for $0 < \xi \le \xi_1$, $z < 0$. -/
theorem neg_half_lt_branchRoot1_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) : -ξ / 2 < branchRoot1 ξ z := (branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz).2

/-- Domain guard for `branchRoot1`: $-\xi / 2 < p_1(z, \xi)$ for $\xi > \xi_1$,
$z_{c1} \le z < 0$. -/
theorem neg_half_lt_branchRoot1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z < 0) : -ξ / 2 < branchRoot1 ξ z := by
  have hord := turningPoints_ordered hξ
  linarith [hord.1, hord.2.1, (branchRoot1_spec_of_gt_xi1 hξ hz1 hz2).2]

/-- Domain guard for `branchRoot2`: $-\xi / 2 < p_2(z, \xi)$ for $\xi > \xi_1$,
$z_{c1} \le z \le z_{c2}$. -/
theorem neg_half_lt_branchRoot2_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z ≤ zCrit2 ξ) : -ξ / 2 < branchRoot2 ξ z := by
  linarith [(turningPoints_ordered hξ).1, (branchRoot2_spec_of_gt_xi1 hξ hz1 hz2).2.1]

/-- Domain guard for `branchRoot3`: $-\xi / 2 < p_3(z, \xi)$ for $\xi > \xi_1$, $z \le z_{c2}$. -/
theorem neg_half_lt_branchRoot3_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z ≤ zCrit2 ξ) :
    -ξ / 2 < branchRoot3 ξ z := (branchRoot3_spec_of_gt_xi1 hξ hz).2.1

/-- Exact derivative of `hatDelta ξ` for $\xi > 0$ and $p > -\xi / 2$. -/
theorem hasDerivAt_hatDelta {ξ p : ℝ} (hξ : 0 < ξ) (hp : -ξ / 2 < p) :
    HasDerivAt (hatDelta ξ) (-(2 * p * (2 * p ^ 2 + ξ * p + 1)) / (ξ * (p + ξ / 2) ^ 2)) p := by
  have harg : 0 < ξ + 2 * p := by linarith
  have hx2 : HasDerivAt (fun x : ℝ ↦ ξ + 2 * x) 2 p := by
    simpa using ((hasDerivAt_id p).const_mul 2).const_add ξ
  have hterm1 := (((hasDerivAt_const p (Real.log ξ)).sub
    (hx2.log harg.ne')).const_mul (-(ξ ^ 2 + 2))).congr_deriv
    (by ring : -(ξ ^ 2 + 2) * (0 - 2 / (ξ + 2 * p)) = (ξ ^ 2 + 2) * (2 / (ξ + 2 * p)))
  have hterm2 : HasDerivAt (fun x : ℝ ↦ 2 * x * (x - ξ)) (4 * p - 2 * ξ) p :=
    (((hasDerivAt_id p).const_mul 2).mul ((hasDerivAt_id p).sub_const ξ)).congr_deriv
      (by simp; ring)
  have hterm3 : HasDerivAt (fun x : ℝ ↦ 4 * x / (ξ + 2 * x)) (4 * ξ / (ξ + 2 * p) ^ 2) p :=
    (((hasDerivAt_id p).const_mul 4).div hx2 harg.ne').congr_deriv
      (by simp; field_simp [harg.ne']; ring)
  refine (((((hterm1.add hterm2).sub hterm3).const_mul (1 / ξ)).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_))).congr_deriv ?_
  · rw [hatDelta_apply, hatDeltaPaper_apply]; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  · rw [show p + ξ / 2 = (ξ + 2 * p) / 2 by ring]; field_simp [hξ.ne', harg.ne']; ring

/-- Exact derivative of the printed kernel `hatDeltaPaper ξ` for $\xi > 0$ and $p > -\xi / 2$. -/
theorem hasDerivAt_hatDeltaPaper {ξ p : ℝ} (hξ : 0 < ξ) (hp : -ξ / 2 < p) :
    HasDerivAt (hatDeltaPaper ξ)
      ((2 * p * (2 * p ^ 2 + ξ * p + 1)) / (ξ * (p + ξ / 2) ^ 2)) p := by
  have hd := (hasDerivAt_hatDelta hξ hp).neg
  have hfn : -hatDelta ξ = hatDeltaPaper ξ := by ext x; rw [Pi.neg_apply, hatDelta_apply, neg_neg]
  rw [hfn] at hd; simpa [neg_div] using hd

/-- Continuity of `hatDelta ξ` on $(-\xi / 2, +\infty)$ for $\xi > 0$. -/
theorem continuousOn_hatDelta {ξ : ℝ} (hξ : 0 < ξ) : ContinuousOn (hatDelta ξ) (Ioi (-ξ / 2)) :=
  fun _ hp ↦ (hasDerivAt_hatDelta hξ hp).continuousAt.continuousWithinAt

/-- Derivative multiplier $\Delta'(z) = -(2 p) / (\xi e^{-p^2 + \xi^2 / 4})$ along any root
$p = p_\ell(z, \xi)$. -/
def deltaRootDeriv (ξ p : ℝ) : ℝ := -(2 * p) / (ξ * Real.exp (-p ^ 2 + ξ ^ 2 / 4))
/-- Definitional unfolding of `deltaRootDeriv`. -/
theorem deltaRootDeriv_def :
    deltaRootDeriv = fun ξ p ↦ -(2 * p) / (ξ * Real.exp (-p ^ 2 + ξ ^ 2 / 4)) := by
  unfold deltaRootDeriv; rfl
/-- Pointwise evaluation identity for `deltaRootDeriv`. -/
theorem deltaRootDeriv_apply (ξ p : ℝ) :
    deltaRootDeriv ξ p = -(2 * p) / (ξ * Real.exp (-p ^ 2 + ξ ^ 2 / 4)) := by
  unfold deltaRootDeriv; rfl

/-- Vanishing of `deltaRootDeriv` at $p = 0$. -/
@[simp] theorem deltaRootDeriv_zero (ξ : ℝ) : deltaRootDeriv ξ 0 = 0 := by
  rw [deltaRootDeriv_apply]; simp

/-- Rational form `2 * p / (ξ * z * (p + ξ / 2))` of `deltaRootDeriv ξ p` on the root locus
`branchCutLHS ξ z p = 0`. -/
theorem deltaRootDeriv_eq_of_branchCutLHS {ξ z p : ℝ} (hξ : ξ ≠ 0) (hz : z ≠ 0)
    (hp : p ≠ -ξ / 2) (hroot : branchCutLHS ξ z p = 0) :
    deltaRootDeriv ξ p = 2 * p / (ξ * z * (p + ξ / 2)) := by
  rw [branchCutLHS_apply] at hroot
  have hexp : Real.exp (-p ^ 2 + ξ ^ 2 / 4) = -z * (p + ξ / 2) := by linarith
  have hden : p + ξ / 2 ≠ 0 := fun h ↦ hp (by linarith)
  rw [deltaRootDeriv_apply, hexp]; field_simp [hξ, hz, hden]

private lemma quad_factor_local {ξ : ℝ} (hξ : xi1 < ξ) (p : ℝ) :
    2 * p ^ 2 + ξ * p + 1 =
      2 * (p - (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4) * (p - (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4) := by
  have hξsq : 8 < ξ ^ 2 := xi1_sq.symm.trans_lt (sq_lt_sq' (by linarith [xi1_pos]) hξ)
  have hs_sq : Real.sqrt (ξ ^ 2 - 8) ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  linear_combination (1 / 8 : ℝ) * hs_sq

private def negProfile (ξ p : ℝ) : ℝ := -Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2)

private lemma negProfile_eq_of_root {ξ z p : ℝ} (hp : -ξ / 2 < p)
    (hr : branchCutLHS ξ z p = 0) : negProfile ξ p = z := by
  rw [branchCutLHS_apply] at hr; dsimp [negProfile]; rw [div_eq_iff (by linarith)]; linarith

private lemma negProfile_zero (ξ : ℝ) : negProfile ξ 0 = zCrit ξ := by
  dsimp [negProfile]; rw [zCrit_apply]; ring_nf

private lemma continuousOn_negProfile (ξ : ℝ) : ContinuousOn (negProfile ξ) (Ioi (-ξ / 2)) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hp ↦ by linarith [mem_Ioi.mp hp]

private lemma deriv_negProfile_sign {ξ p : ℝ} (hp : p ≠ -ξ / 2) :
    (0 < 2 * p ^ 2 + ξ * p + 1 → 0 < deriv (negProfile ξ) p) ∧
    (2 * p ^ 2 + ξ * p + 1 < 0 → deriv (negProfile ξ) p < 0) := by
  have hfn : (-fun t ↦ Real.exp (-t ^ 2 + ξ ^ 2 / 4) / (t + ξ / 2)) = negProfile ξ := by
    ext t; dsimp [negProfile]; ring
  have hd : HasDerivAt (negProfile ξ)
      ((2 * p ^ 2 + ξ * p + 1) * Real.exp (-p ^ 2 + ξ ^ 2 / 4) / (p + ξ / 2) ^ 2) p := by
    rw [← hfn]; exact (hasDerivAt_branchCutProfile hp).neg.congr_deriv (by ring)
  rw [hd.deriv]
  have hden : 0 < (p + ξ / 2) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hp (by linarith))
  exact ⟨fun h ↦ div_pos (mul_pos h (Real.exp_pos _)) hden,
    fun h ↦ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (Real.exp_pos _)) hden⟩

private lemma strictMonoOn_negProfile_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    StrictMonoOn (negProfile ξ) (Ioi (-ξ / 2)) := by
  have hξsq : ξ ^ 2 ≤ 8 := (sq_le_sq' (by linarith [xi1_pos]) hξ1).trans_eq xi1_sq
  have hdp : ∀ p : ℝ, p ≠ -ξ / 2 → p ≠ -ξ / 4 → 0 < deriv (negProfile ξ) p := fun p h1 h2 ↦
    (deriv_negProfile_sign h1).1 (by
      have : 0 < (4 * p + ξ) ^ 2 := sq_pos_of_ne_zero (fun h ↦ h2 (by linarith)); nlinarith)
  have hL : StrictMonoOn (negProfile ξ) (Ioc (-ξ / 2) (-ξ / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      ((continuousOn_negProfile ξ).mono Ioc_subset_Ioi_self) fun p hp ↦
      by rw [interior_Ioc] at hp; exact hdp p (by linarith [hp.1]) (by linarith [hp.2])
  have hR : StrictMonoOn (negProfile ξ) (Ici (-ξ / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      ((continuousOn_negProfile ξ).mono fun _ hp ↦ by change -ξ / 2 < _; linarith [mem_Ici.mp hp])
      fun p hp ↦ by
        rw [interior_Ici] at hp
        exact hdp p (by linarith [mem_Ioi.mp hp]) (by linarith [mem_Ioi.mp hp])
  intro x hx y hy hxy
  rcases le_or_gt y (-ξ / 4) with hy_le | hy_gt
  · exact hL ⟨hx, hxy.le.trans hy_le⟩ ⟨hy, hy_le⟩ hxy
  · rcases le_or_gt (-ξ / 4) x with hx_ge | hx_lt
    · exact hR hx_ge (mem_Ici.mpr hy_gt.le) hxy
    · exact (hL ⟨hx, hx_lt.le⟩ ⟨by linarith, le_rfl⟩ hx_lt).trans
        (hR le_rfl (mem_Ici.mpr hy_gt.le) hy_gt)

private lemma strictMonoOn_negProfile_right {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (negProfile ξ) (Ici ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4)) := by
  have hord := turningPoints_ordered hξ
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ((continuousOn_negProfile ξ).mono fun _ hp ↦
    by change -ξ / 2 < _; linarith [mem_Ici.mp hp, hord.1, hord.2.1]) fun p hp ↦ ?_
  rw [interior_Ici] at hp
  refine (deriv_negProfile_sign (by linarith [mem_Ioi.mp hp, hord.1, hord.2.1])).1 ?_
  have h1 : 0 < p - (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 := by linarith [mem_Ioi.mp hp, hord.2.1]
  rw [quad_factor_local hξ]; nlinarith [sub_pos.mpr (mem_Ioi.mp hp)]

private lemma strictAntiOn_negProfile_turning {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictAntiOn (negProfile ξ)
      (Icc ((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4) ((-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4)) := by
  have hord := turningPoints_ordered hξ
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((continuousOn_negProfile ξ).mono fun _ hp ↦ lt_of_lt_of_le hord.1 hp.1) fun p hp ↦ ?_
  rw [interior_Icc] at hp; refine (deriv_negProfile_sign (hord.1.trans hp.1).ne').2 ?_
  rw [quad_factor_local hξ]; nlinarith [sub_pos.mpr hp.1, sub_neg.mpr hp.2]

private lemma strictMonoOn_negProfile_left {ξ : ℝ} (hξ : xi1 < ξ) :
    StrictMonoOn (negProfile ξ) (Ioc (-ξ / 2) ((-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4)) := by
  have hord := turningPoints_ordered hξ
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    ((continuousOn_negProfile ξ).mono Ioc_subset_Ioi_self) fun p hp ↦ ?_
  rw [interior_Ioc] at hp; refine (deriv_negProfile_sign hp.1.ne').1 ?_
  have h2 : p - (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < 0 := by linarith [hp.2, hord.2.1]
  rw [quad_factor_local hξ]; nlinarith [sub_neg.mpr hp.2]

private lemma hasDerivAt_hatDelta_comp_root {ξ z : ℝ} {g : ℝ → ℝ} (hξ : 0 < ξ) (hz : z ≠ 0)
    (hp_gt : -ξ / 2 < g z) (hroot : branchCutLHS ξ z (g z) = 0)
    (hquad : 2 * (g z) ^ 2 + ξ * g z + 1 ≠ 0)
    (hg : HasDerivAt g (-(g z + ξ / 2) / (z * (2 * (g z) ^ 2 + ξ * g z + 1))) z) :
    HasDerivAt (fun y ↦ hatDelta ξ (g y)) (deltaRootDeriv ξ (g z)) z := by
  refine ((hasDerivAt_hatDelta hξ hp_gt).comp z hg).congr_deriv ?_
  rw [deltaRootDeriv_eq_of_branchCutLHS hξ.ne' hz hp_gt.ne' hroot]
  have hden : g z + ξ / 2 ≠ 0 := by linarith
  rw [div_mul_div_comm, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hξ.ne' (pow_ne_zero 2 hden)) (mul_ne_zero hz hquad))
    (mul_ne_zero (mul_ne_zero hξ.ne' hz) hden)]; ring

private lemma quad_ne_zero_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) (hz : z < 0)
    (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) : 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 ≠ 0 := by
  have hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
  have h8 : 8 * (2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1) =
      (4 * branchRoot1 ξ z + ξ) ^ 2 + (8 - ξ ^ 2) := by ring
  intro hq
  rcases eq_or_lt_of_le hξ1 with rfl | hlt
  · have h4 : 4 * branchRoot1 xi1 z + xi1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [xi1_sq, sq_nonneg (4 * branchRoot1 xi1 z + xi1)])
    have hroot := hspec.1; rw [branchCutLHS_apply] at hroot
    rw [show branchRoot1 xi1 z = -xi1 / 4 by linarith,
      show -(-xi1 / 4) ^ 2 + xi1 ^ 2 / 4 = 3 / 2 by linear_combination (3 / 16 : ℝ) * xi1_sq,
      show -xi1 / 4 + xi1 / 2 = xi1 / 4 by ring, xi1_def, sqrt_eight] at hroot
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    exact hne.resolve_left (lt_irrefl _)
      (by rw [zCrit1_xi1]; linear_combination Real.sqrt 2 * hroot - (z / 2) * hsq2)
  · have : ξ ^ 2 < 8 := (sq_lt_sq' (by linarith [xi1_pos]) hlt).trans_eq xi1_sq
    linarith [sq_nonneg (4 * branchRoot1 ξ z + ξ)]

private lemma turningPlus_lt_branchRoot1_local {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) : (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < branchRoot1 ξ z := by
  have hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  refine lt_of_le_of_ne hspec.2 fun heq ↦ ?_
  have hp := branchCutProfile_turningPlus hξ; dsimp only at hp
  have hnp := negProfile_eq_of_root (neg_half_lt_branchRoot1_of_gt_xi1 hξ hz1.le hz2) hspec.1
  dsimp [negProfile] at hnp; rw [← heq, neg_div] at hnp; linarith

private lemma branchRoot3_lt_turningMinus_local {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    branchRoot3 ξ z < (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 := by
  have hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le
  refine lt_of_le_of_ne hspec.2.2 fun heq ↦ ?_
  have hm := branchCutProfile_turningMinus hξ; dsimp only at hm
  have hnp := negProfile_eq_of_root hspec.2.1 hspec.1
  dsimp [negProfile] at hnp; rw [heq, neg_div] at hnp; linarith

/-- Exact derivative of $\Delta_1(z)$ for $0 < \xi \le \xi_1$, $z < 0$
(away from $(\xi_1, z_{c1}(\xi_1))$). -/
theorem hasDerivAt_deltaBranch1_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    HasDerivAt (deltaBranch1 ξ) (deltaRootDeriv ξ (branchRoot1 ξ z)) z :=
  let hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
  hasDerivAt_hatDelta_comp_root hξ0 hz.ne hspec.2 hspec.1
    (quad_ne_zero_of_le_xi1 hξ0 hξ1 hz hne) (hasDerivAt_branchRoot1_of_le_xi1 hξ0 hξ1 hz hne)

/-- Rational derivative formula for $\Delta_1'(z)$ when $0 < \xi \le \xi_1$ and $z < 0$. -/
theorem deriv_deltaBranch1_eq_div_of_le_xi1 {ξ z : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1)
    (hz : z < 0) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    deriv (deltaBranch1 ξ) z = 2 * branchRoot1 ξ z / (ξ * z * (branchRoot1 ξ z + ξ / 2)) := by
  have hspec := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
  rw [(hasDerivAt_deltaBranch1_of_le_xi1 hξ0 hξ1 hz hne).deriv]
  exact deltaRootDeriv_eq_of_branchCutLHS hξ0.ne' hz.ne hspec.2.ne' hspec.1

/-- Exact derivative of $\Delta_1(z)$ for $\xi > \xi_1$ and $z_{c1}(\xi) < z < 0$. -/
theorem hasDerivAt_deltaBranch1_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < 0) :
    HasDerivAt (deltaBranch1 ξ) (deltaRootDeriv ξ (branchRoot1 ξ z)) z := by
  have hord := turningPoints_ordered hξ; have hspec := branchRoot1_spec_of_gt_xi1 hξ hz1.le hz2
  have hquad_pos : 0 < 2 * (branchRoot1 ξ z) ^ 2 + ξ * branchRoot1 ξ z + 1 := by
    rw [quad_factor_local hξ]
    nlinarith [sub_pos.mpr (turningPlus_lt_branchRoot1_local hξ hz1 hz2),
      show 0 < branchRoot1 ξ z - (-ξ - Real.sqrt (ξ ^ 2 - 8)) / 4 by linarith [hord.2.1, hspec.2]]
  exact hasDerivAt_hatDelta_comp_root (xi1_pos.trans hξ) hz2.ne
    (neg_half_lt_branchRoot1_of_gt_xi1 hξ hz1.le hz2) hspec.1 hquad_pos.ne'
    (hasDerivAt_branchRoot1_of_gt_xi1 hξ hz1 hz2)

/-- Vanishing derivative $\Delta_1'(z_c(\xi)) = 0$ at $z = z_c(\xi)$ for all $\xi > 0$. -/
theorem hasDerivAt_deltaBranch1_zCrit {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (deltaBranch1 ξ) 0 (zCrit ξ) := by
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · have hne := (eq_or_lt_of_le hξ1).elim (fun h ↦ Or.inr (h ▸ zCrit1_lt_zCrit_at_xi1.ne')) Or.inl
    simpa [branchRoot1_zCrit hξ] using hasDerivAt_deltaBranch1_of_le_xi1 hξ hξ1 (zCrit_neg hξ) hne
  · simpa [branchRoot1_zCrit hξ] using
      hasDerivAt_deltaBranch1_of_gt_xi1 hξ1 (zCrit1_lt_zCrit hξ1) (zCrit_neg hξ)

/-- Exact derivative of $\Delta_2(z)$ for $\xi > \xi_1$ and $z_{c1}(\xi) < z < z_{c2}(\xi)$. -/
theorem hasDerivAt_deltaBranch2_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    HasDerivAt (deltaBranch2 ξ) (deltaRootDeriv ξ (branchRoot2 ξ z)) z := by
  have hord := branchRoot_strict_order hξ hz1 hz2
  have hspec := branchRoot2_spec_of_gt_xi1 hξ hz1.le hz2.le
  have hquad_neg : 2 * (branchRoot2 ξ z) ^ 2 + ξ * branchRoot2 ξ z + 1 < 0 := by
    rw [quad_factor_local hξ]; nlinarith [sub_pos.mpr hord.2.2.1, sub_neg.mpr hord.2.2.2.1]
  exact hasDerivAt_hatDelta_comp_root (xi1_pos.trans hξ) (hz2.trans (zCrit2_neg hξ)).ne
    (neg_half_lt_branchRoot2_of_gt_xi1 hξ hz1.le hz2.le) hspec.1 hquad_neg.ne
    (hasDerivAt_branchRoot2_of_gt_xi1 hξ hz1 hz2)

/-- Exact derivative of $\Delta_3(z)$ for $\xi > \xi_1$ and $z < z_{c2}(\xi)$. -/
theorem hasDerivAt_deltaBranch3_of_gt_xi1 {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    HasDerivAt (deltaBranch3 ξ) (deltaRootDeriv ξ (branchRoot3 ξ z)) z := by
  have hord := turningPoints_ordered hξ; have hspec := branchRoot3_spec_of_gt_xi1 hξ hz.le
  have hquad_pos : 0 < 2 * (branchRoot3 ξ z) ^ 2 + ξ * branchRoot3 ξ z + 1 := by
    rw [quad_factor_local hξ]
    nlinarith [sub_neg.mpr (branchRoot3_lt_turningMinus_local hξ hz),
      show branchRoot3 ξ z - (-ξ + Real.sqrt (ξ ^ 2 - 8)) / 4 < 0 by
        linarith [hord.2.1, hspec.2.2]]
  exact hasDerivAt_hatDelta_comp_root (xi1_pos.trans hξ) (hz.trans (zCrit2_neg hξ)).ne
    (neg_half_lt_branchRoot3_of_gt_xi1 hξ hz.le) hspec.1 hquad_pos.ne'
    (hasDerivAt_branchRoot3_of_gt_xi1 hξ hz)

/-! ### 4. Asymptotics as `z → -∞` and Erratum 5 Counterexample -/

private lemma tendsto_root_atBot_of_eventually {ξ : ℝ} {g : ℝ → ℝ}
    (hroot : ∀ᶠ z in atBot, branchCutLHS ξ z (g z) = 0) : Tendsto g atBot (𝓝 (-ξ / 2)) := by
  have hbound : ∀ᶠ z in atBot, 0 ≤ g z + ξ / 2 ∧ g z + ξ / 2 ≤ Real.exp (ξ ^ 2 / 4) / (-z) := by
    filter_upwards [hroot, eventually_lt_atBot 0] with z hz_root hz0
    have hgt := neg_half_lt_of_branchCutLHS_eq_zero_of_neg hz0 hz_root
    rw [branchCutLHS_apply] at hz_root
    have : Real.exp (-(g z) ^ 2 + ξ ^ 2 / 4) ≤ Real.exp (ξ ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (g z)])
    exact ⟨by linarith, (le_div_iff₀ (neg_pos.mpr hz0)).mpr (by linarith)⟩
  simpa [neg_div] using (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop)
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)).sub_const (ξ / 2)

/-- Asymptotic limit $p_1(z, \xi) \to -\xi / 2$ as $z \to -\infty$ for $0 < \xi \le \xi_1$. -/
theorem tendsto_branchRoot1_atBot_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    Tendsto (branchRoot1 ξ) atBot (𝓝 (-ξ / 2)) :=
  tendsto_root_atBot_of_eventually <|
    (eventually_lt_atBot 0).mono fun _ hz ↦ (branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz).1

/-- Asymptotic limit $p_3(z, \xi) \to -\xi / 2$ as $z \to -\infty$ for $\xi > \xi_1$. -/
theorem tendsto_branchRoot3_atBot_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    Tendsto (branchRoot3 ξ) atBot (𝓝 (-ξ / 2)) :=
  tendsto_root_atBot_of_eventually <|
    (eventually_le_atBot (zCrit2 ξ)).mono fun _ hz ↦ (branchRoot3_spec_of_gt_xi1 hξ hz).1

/-- Evaluation `deltaRootDeriv ξ (-ξ / 2) = 1` for $\xi \neq 0$. -/
@[simp]
theorem deltaRootDeriv_neg_half {ξ : ℝ} (hξ : ξ ≠ 0) : deltaRootDeriv ξ (-ξ / 2) = 1 := by
  rw [deltaRootDeriv_apply, show -(-ξ / 2) ^ 2 + ξ ^ 2 / 4 = 0 by ring, Real.exp_zero, mul_one]
  field_simp [hξ]

private lemma continuous_deltaRootDeriv {ξ : ℝ} (hξ : ξ ≠ 0) : Continuous (deltaRootDeriv ξ) := by
  rw [deltaRootDeriv_def]
  exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ mul_ne_zero hξ (Real.exp_ne_zero _)

/-- Asymptotic slope $\Delta_1'(z) \to 1$ as $z \to -\infty$ for $0 < \xi \le \xi_1$. -/
theorem tendsto_deriv_deltaBranch1_atBot_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    Tendsto (deriv (deltaBranch1 ξ)) atBot (𝓝 1) := by
  have hlim : Tendsto (deltaRootDeriv ξ ∘ branchRoot1 ξ) atBot (𝓝 1) := by
    simpa [deltaRootDeriv_neg_half hξ0.ne'] using (continuous_deltaRootDeriv
      hξ0.ne').continuousAt.tendsto.comp (tendsto_branchRoot1_atBot_of_le_xi1 hξ0 hξ1)
  refine hlim.congr' <| (eventually_lt_atBot (min 0 (zCrit1 ξ))).mono fun z hz ↦ ?_
  exact (hasDerivAt_deltaBranch1_of_le_xi1 hξ0 hξ1 (hz.trans_le (min_le_left _ _))
    (Or.inr (hz.trans_le (min_le_right _ _)).ne)).deriv.symm

/-- Asymptotic slope $\Delta_3'(z) \to 1$ as $z \to -\infty$ for $\xi > \xi_1$. -/
theorem tendsto_deriv_deltaBranch3_atBot_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    Tendsto (deriv (deltaBranch3 ξ)) atBot (𝓝 1) := by
  have hlim : Tendsto (deltaRootDeriv ξ ∘ branchRoot3 ξ) atBot (𝓝 1) := by
    simpa [deltaRootDeriv_neg_half (xi1_pos.trans hξ).ne'] using (continuous_deltaRootDeriv
      (xi1_pos.trans hξ).ne').continuousAt.tendsto.comp (tendsto_branchRoot3_atBot_of_gt_xi1 hξ)
  exact hlim.congr' <| (eventually_lt_atBot (zCrit2 ξ)).mono fun _ hz ↦
    (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hz).deriv.symm

/-- Subcritical asymptotic counterexample: `hatDeltaPaper` along `branchRoot1` gives derivative
limit $-1$ as $z \to -\infty$. -/
theorem tendsto_deriv_hatDeltaPaper_branchRoot1_atBot_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ xi1) :
    Tendsto (deriv (fun z ↦ hatDeltaPaper ξ (branchRoot1 ξ z))) atBot (𝓝 (-1)) := by
  rw [show (fun z ↦ hatDeltaPaper ξ (branchRoot1 ξ z)) = -deltaBranch1 ξ from
    funext fun z ↦ by rw [Pi.neg_apply, deltaBranch1_apply, hatDelta_apply, neg_neg]]
  simpa using (tendsto_deriv_deltaBranch1_atBot_of_le_xi1 hξ0 hξ1).neg.congr
    fun z ↦ (deriv.neg : deriv (-deltaBranch1 ξ) z = -deriv (deltaBranch1 ξ) z).symm

/-- Supercritical asymptotic counterexample: `hatDeltaPaper` along `branchRoot3` gives derivative
limit $-1$ as $z \to -\infty$. -/
theorem tendsto_deriv_hatDeltaPaper_branchRoot3_atBot_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    Tendsto (deriv (fun z ↦ hatDeltaPaper ξ (branchRoot3 ξ z))) atBot (𝓝 (-1)) := by
  rw [show (fun z ↦ hatDeltaPaper ξ (branchRoot3 ξ z)) = -deltaBranch3 ξ from
    funext fun z ↦ by rw [Pi.neg_apply, deltaBranch3_apply, hatDelta_apply, neg_neg]]
  simpa using (tendsto_deriv_deltaBranch3_atBot_of_gt_xi1 hξ).neg.congr
    fun z ↦ (deriv.neg : deriv (-deltaBranch3 ξ) z = -deriv (deltaBranch3 ξ) z).symm

/-- Subcritical witness: `hatDeltaPaper` yields negative derivative along `branchRoot1` for all
sufficiently negative $z$. -/
theorem eventually_deriv_hatDeltaPaper_branchRoot1_neg_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ xi1) : ∀ᶠ z in atBot, deriv (fun z ↦ hatDeltaPaper ξ (branchRoot1 ξ z)) z < 0 :=
  (tendsto_deriv_hatDeltaPaper_branchRoot1_atBot_of_le_xi1 hξ0 hξ1).eventually
    (Iio_mem_nhds (by norm_num))

/-- Supercritical witness: `hatDeltaPaper` yields negative derivative along `branchRoot3` for all
sufficiently negative $z$. -/
theorem eventually_deriv_hatDeltaPaper_branchRoot3_neg_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ∀ᶠ z in atBot, deriv (fun z ↦ hatDeltaPaper ξ (branchRoot3 ξ z)) z < 0 :=
  (tendsto_deriv_hatDeltaPaper_branchRoot3_atBot_of_gt_xi1 hξ).eventually
    (Iio_mem_nhds (by norm_num))

/-! ### 5. Strict Derivative Ordering, Branch Continuity, and Jump Ordering -/

/-- Strict anti-monotonicity of $p \mapsto \mathrm{deltaRootDeriv}(\xi, p)$ on $\mathbb{R}$
for $\xi > 0$. -/
theorem strictAnti_deltaRootDeriv (ξ : ℝ) (hξ : 0 < ξ) : StrictAnti (deltaRootDeriv ξ) := by
  have hmono : StrictMono (fun p : ℝ ↦ p * Real.exp (p ^ 2)) :=
    strictMono_of_deriv_pos fun p ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ t * Real.exp (t ^ 2))
          ((1 + 2 * p ^ 2) * Real.exp (p ^ 2)) p :=
        ((hasDerivAt_id p).mul (hasDerivAt_pow 2 p).exp).congr_deriv (by simp; ring)
      rw [hd.deriv]; positivity
  have hfmt : ∀ p, deltaRootDeriv ξ p =
      -(2 / (ξ * Real.exp (ξ ^ 2 / 4))) * (p * Real.exp (p ^ 2)) := fun p ↦ by
    rw [deltaRootDeriv_apply, show -p ^ 2 + ξ ^ 2 / 4 = ξ ^ 2 / 4 - p ^ 2 by ring, Real.exp_sub]
    field_simp [hξ.ne', (Real.exp_pos (ξ ^ 2 / 4)).ne', (Real.exp_pos (p ^ 2)).ne']
  intro p₁ p₂ hp; rw [hfmt p₁, hfmt p₂]
  exact mul_lt_mul_of_neg_left (hmono hp) (neg_neg_of_pos (by positivity))

/-- Positivity of `deltaRootDeriv ξ p` for $p < 0$ when $\xi > 0$. -/
theorem deltaRootDeriv_pos_of_neg {ξ p : ℝ} (hξ : 0 < ξ) (hp : p < 0) :
    0 < deltaRootDeriv ξ p := deltaRootDeriv_zero ξ ▸ strictAnti_deltaRootDeriv ξ hξ hp

/-- Negativity of `deltaRootDeriv ξ p` for $p > 0$ when $\xi > 0$. -/
theorem deltaRootDeriv_neg_of_pos {ξ p : ℝ} (hξ : 0 < ξ) (hp : 0 < p) :
    deltaRootDeriv ξ p < 0 := deltaRootDeriv_zero ξ ▸ strictAnti_deltaRootDeriv ξ hξ hp

/-- Sign and boundary summary for `deltaRootDeriv ξ` when $\xi > 0$. -/
theorem deltaBranch_pos_deriv_neg {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ p < 0, 0 < deltaRootDeriv ξ p) ∧ deltaRootDeriv ξ 0 = 0 ∧
      (∀ p > 0, deltaRootDeriv ξ p < 0) ∧ deltaRootDeriv ξ (-ξ / 2) = 1 :=
  ⟨fun _ hp ↦ deltaRootDeriv_pos_of_neg hξ hp, deltaRootDeriv_zero ξ,
    fun _ hp ↦ deltaRootDeriv_neg_of_pos hξ hp, deltaRootDeriv_neg_half hξ.ne'⟩

/-- Strict derivative ordering $\Delta_1'(z) < \Delta_2'(z) < \Delta_3'(z)$ for $\xi > \xi_1$
and $z \in (z_{c1}(\xi), z_{c2}(\xi))$. -/
theorem deltaBranchDeriv_strictOrder {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) :
    deriv (deltaBranch1 ξ) z < deriv (deltaBranch2 ξ) z ∧
      deriv (deltaBranch2 ξ) z < deriv (deltaBranch3 ξ) z := by
  have hord := branchRoot_strict_order hξ hz1 hz2
  have hanti := strictAnti_deltaRootDeriv ξ (xi1_pos.trans hξ)
  rw [(hasDerivAt_deltaBranch1_of_gt_xi1 hξ hz1 (hz2.trans (zCrit2_neg hξ))).deriv,
    (hasDerivAt_deltaBranch2_of_gt_xi1 hξ hz1 hz2).deriv,
    (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hz2).deriv]
  exact ⟨hanti (hord.2.2.2.1.trans hord.2.2.2.2), hanti (hord.2.1.trans hord.2.2.1)⟩

/-- Sign classification $p_1(z, \xi) < 0$ for $z < z_c(\xi)$. -/
theorem branchRoot1_neg_of_lt_zCrit {ξ z : ℝ} (hξ : 0 < ξ)
    (hdom : ξ ≤ xi1 ∨ zCrit1 ξ ≤ z) (hz : z < zCrit ξ) : branchRoot1 ξ z < 0 := by
  have hz_neg := hz.trans (zCrit_neg hξ)
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · exact (branchCutLHS_root_neg_iff_of_le_xi1 hξ hξ1 hz_neg
      (branchRoot1_spec_of_le_xi1 hξ hξ1 hz_neg).1).mpr hz
  · have hz1 := hdom.resolve_left hξ1.not_ge
    have hspec := branchRoot1_spec_of_gt_xi1 hξ1 hz1 hz_neg
    have hnp := negProfile_eq_of_root (neg_half_lt_branchRoot1_of_gt_xi1 hξ1 hz1 hz_neg) hspec.1
    by_contra hge; push Not at hge
    linarith [(strictMonoOn_negProfile_right hξ1).monotoneOn
      (mem_Ici.mpr (turningPoints_ordered hξ1).2.2.le) hspec.2 hge, negProfile_zero ξ, hnp]

/-- Sign classification $0 < p_1(z, \xi)$ for $z_c(\xi) < z < 0$. -/
theorem branchRoot1_pos_of_zCrit_lt {ξ z : ℝ} (hξ : 0 < ξ) (hz1 : zCrit ξ < z) (hz2 : z < 0) :
    0 < branchRoot1 ξ z := by
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · exact (branchCutLHS_root_pos_iff_of_le_xi1 hξ hξ1 hz2
      (branchRoot1_spec_of_le_xi1 hξ hξ1 hz2).1).mpr hz1
  · have hzc1 := (zCrit1_lt_zCrit hξ1).trans hz1
    have hspec := branchRoot1_spec_of_gt_xi1 hξ1 hzc1.le hz2
    have hnp := negProfile_eq_of_root (neg_half_lt_branchRoot1_of_gt_xi1 hξ1 hzc1.le hz2) hspec.1
    by_contra hle; push Not at hle
    linarith [(strictMonoOn_negProfile_right hξ1).monotoneOn
      hspec.2 (mem_Ici.mpr (turningPoints_ordered hξ1).2.2.le) hle, negProfile_zero ξ, hnp]

/-- Positivity of $\Delta_1'(z)$ for $z < z_c(\xi)$ (with $z_{c1}(\xi) < z$ if $\xi > \xi_1$). -/
theorem deriv_deltaBranch1_pos_of_lt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z < zCrit ξ)
    (hdom : ξ ≤ xi1 ∨ zCrit1 ξ < z) (hne : ξ < xi1 ∨ z ≠ zCrit1 ξ) :
    0 < deriv (deltaBranch1 ξ) z := by
  have hz_neg := hz.trans (zCrit_neg hξ)
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · rw [(hasDerivAt_deltaBranch1_of_le_xi1 hξ hξ1 hz_neg hne).deriv]
    exact deltaRootDeriv_pos_of_neg hξ (branchRoot1_neg_of_lt_zCrit hξ (Or.inl hξ1) hz)
  · have hz1 := hdom.resolve_left hξ1.not_ge
    rw [(hasDerivAt_deltaBranch1_of_gt_xi1 hξ1 hz1 hz_neg).deriv]
    exact deltaRootDeriv_pos_of_neg hξ (branchRoot1_neg_of_lt_zCrit hξ (Or.inr hz1.le) hz)

/-- Negativity of $\Delta_1'(z)$ for $z_c(\xi) < z < 0$. -/
theorem deriv_deltaBranch1_neg_of_zCrit_lt {ξ z : ℝ} (hξ : 0 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < 0) : deriv (deltaBranch1 ξ) z < 0 := by
  rcases le_or_gt ξ xi1 with hξ1 | hξ1
  · have hne : ξ < xi1 ∨ z ≠ zCrit1 ξ := by
      rcases eq_or_lt_of_le hξ1 with rfl | hlt
      · exact Or.inr (zCrit1_lt_zCrit_at_xi1.trans hz1).ne'
      · exact Or.inl hlt
    rw [(hasDerivAt_deltaBranch1_of_le_xi1 hξ hξ1 hz2 hne).deriv]
    exact deltaRootDeriv_neg_of_pos hξ (branchRoot1_pos_of_zCrit_lt hξ hz1 hz2)
  · rw [(hasDerivAt_deltaBranch1_of_gt_xi1 hξ1 ((zCrit1_lt_zCrit hξ1).trans hz1) hz2).deriv]
    exact deltaRootDeriv_neg_of_pos hξ (branchRoot1_pos_of_zCrit_lt hξ hz1 hz2)

/-- Positivity of $\Delta_2'(z)$ on $(z_{c1}(\xi), z_{c2}(\xi))$ for $\xi > \xi_1$. -/
theorem deriv_deltaBranch2_pos {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z < zCrit2 ξ) : 0 < deriv (deltaBranch2 ξ) z := by
  rw [(hasDerivAt_deltaBranch2_of_gt_xi1 hξ hz1 hz2).deriv]
  exact deltaRootDeriv_pos_of_neg (xi1_pos.trans hξ)
    ((branchRoot_strict_order hξ hz1 hz2).2.2.2.1.trans (turningPoints_ordered hξ).2.2)

/-- Positivity of $\Delta_3'(z)$ on $(-\infty, z_{c2}(\xi))$ for $\xi > \xi_1$. -/
theorem deriv_deltaBranch3_pos {ξ z : ℝ} (hξ : xi1 < ξ) (hz : z < zCrit2 ξ) :
    0 < deriv (deltaBranch3 ξ) z := by
  have hturn := turningPoints_ordered hξ; rw [(hasDerivAt_deltaBranch3_of_gt_xi1 hξ hz).deriv]
  exact deltaRootDeriv_pos_of_neg (xi1_pos.trans hξ)
    ((branchRoot3_lt_turningMinus_local hξ hz).trans (hturn.2.1.trans hturn.2.2))

/-- Positivity and ordering of subtracted jump-branch derivatives
$0 < \Delta_2'(z) - \Delta_1'(z) < \Delta_3'(z) - \Delta_1'(z)$ for $\xi > \xi_2$,
$z \in (z_c(\xi), z_{c2}(\xi))$. -/
theorem deriv_sub_deltaBranch1_pos_and_lt {ξ z : ℝ} (hξ : xi2 < ξ)
    (hz1 : zCrit ξ < z) (hz2 : z < zCrit2 ξ) :
    0 < deriv (deltaBranch2 ξ) z - deriv (deltaBranch1 ξ) z ∧
      deriv (deltaBranch2 ξ) z - deriv (deltaBranch1 ξ) z <
        deriv (deltaBranch3 ξ) z - deriv (deltaBranch1 ξ) z := by
  have hξ1 := xi2_gt_xi1.trans hξ; have hz1' := (zCrit1_lt_zCrit hξ1).trans hz1
  have hord := deltaBranchDeriv_strictOrder hξ1 hz1' hz2
  have hd2 := deriv_deltaBranch2_pos hξ1 hz1' hz2
  have hd1 := deriv_deltaBranch1_neg_of_zCrit_lt
    (xi1_pos.trans hξ1) hz1 (hz2.trans (zCrit2_neg hξ1))
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_inv_of_strictMonoOn {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (hf : StrictMonoOn f s)
    (hg : ∀ z ∈ t, g z ∈ s ∧ f (g z) = z) : ContinuousOn g t := by
  intro z₀ hz₀; rw [Metric.continuousWithinAt_iff]; intro ε hε; obtain ⟨hg₀, hfg₀⟩ := hg z₀ hz₀
  have hlo : ∃ δ₁ > 0, ∀ z ∈ t, z₀ - δ₁ < z → g z₀ - ε < g z := by
    by_cases hq : ∃ q ∈ s, q < g z₀
    · obtain ⟨q, hqm, hql⟩ := hq; set p₁ := max q (g z₀ - ε / 2)
      have hp₁l : p₁ < g z₀ := max_lt hql (by linarith)
      have hp₁m : p₁ ∈ s := hs.ordConnected.out hqm hg₀ ⟨le_max_left _ _, hp₁l.le⟩
      refine ⟨z₀ - f p₁, sub_pos.mpr (hfg₀ ▸ hf hp₁m hg₀ hp₁l), fun z hz hlt ↦ ?_⟩
      by_contra hle; push Not at hle
      linarith [hf.monotoneOn (hg z hz).1 hp₁m
        (hle.trans (by linarith [le_max_right q (g z₀ - ε / 2)])), (hg z hz).2]
    · push Not at hq; exact ⟨1, one_pos, fun z hz _ ↦ by linarith [hq (g z) (hg z hz).1]⟩
  have hhi : ∃ δ₂ > 0, ∀ z ∈ t, z < z₀ + δ₂ → g z < g z₀ + ε := by
    by_cases hr : ∃ r ∈ s, g z₀ < r
    · obtain ⟨r, hrm, hrg⟩ := hr; set p₂ := min r (g z₀ + ε / 2)
      have hp₂g : g z₀ < p₂ := lt_min hrg (by linarith)
      have hp₂m : p₂ ∈ s := hs.ordConnected.out hg₀ hrm ⟨hp₂g.le, min_le_left _ _⟩
      refine ⟨f p₂ - z₀, sub_pos.mpr (hfg₀ ▸ hf hg₀ hp₂m hp₂g), fun z hz hlt ↦ ?_⟩
      by_contra hge; push Not at hge
      linarith [hf.monotoneOn hp₂m (hg z hz).1
        (by linarith [min_le_right r (g z₀ + ε / 2)] : p₂ ≤ g z), (hg z hz).2]
    · push Not at hr; exact ⟨1, one_pos, fun z hz _ ↦ by linarith [hr (g z) (hg z hz).1]⟩
  obtain ⟨δ₁, hδ₁, hlo'⟩ := hlo; obtain ⟨δ₂, hδ₂, hhi'⟩ := hhi
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hd ↦ ?_⟩; rw [Real.dist_eq, abs_lt] at hd ⊢
  exact ⟨by linarith [hlo' z hz (by linarith [min_le_left δ₁ δ₂])],
    by linarith [hhi' z hz (by linarith [min_le_right δ₁ δ₂])]⟩

private lemma continuousOn_inv_of_strictAntiOn {f g : ℝ → ℝ} {s t : Set ℝ}
    (hs : Convex ℝ s) (hf : StrictAntiOn f s)
    (hg : ∀ z ∈ t, g z ∈ s ∧ f (g z) = z) : ContinuousOn g t := by
  have hc : ContinuousOn (fun y : ℝ ↦ g (-y)) ((-·) ⁻¹' t) :=
    continuousOn_inv_of_strictMonoOn hs (fun _ h1 _ h2 hlt ↦ neg_lt_neg (hf h1 h2 hlt))
      fun y hy ↦ ⟨(hg (-y) hy).1, by simp [(hg (-y) hy).2]⟩
  simpa [Function.comp_def] using hc.comp continuousOn_neg fun _ hz ↦ by simpa using hz

/-- Continuity of `branchRoot1 ξ` on $(-\infty, 0)$ for $0 < \xi \le \xi_1$. -/
theorem continuousOn_branchRoot1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    ContinuousOn (branchRoot1 ξ) (Iio 0) :=
  continuousOn_inv_of_strictMonoOn (convex_Ioi _) (strictMonoOn_negProfile_of_le_xi1 hξ0 hξ1)
    fun _ hz ↦ let hs := branchRoot1_spec_of_le_xi1 hξ0 hξ1 hz
      ⟨hs.2, negProfile_eq_of_root hs.2 hs.1⟩

/-- Continuity of `branchRoot1 ξ` on $[z_{c1}(\xi), 0)$ for $\xi > \xi_1$. -/
theorem continuousOn_branchRoot1_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (branchRoot1 ξ) (Ico (zCrit1 ξ) 0) :=
  continuousOn_inv_of_strictMonoOn (convex_Ici _) (strictMonoOn_negProfile_right hξ)
    fun _ hz ↦ let hs := branchRoot1_spec_of_gt_xi1 hξ hz.1 hz.2
      ⟨hs.2, negProfile_eq_of_root (neg_half_lt_branchRoot1_of_gt_xi1 hξ hz.1 hz.2) hs.1⟩

/-- Continuity of `branchRoot2 ξ` on $[z_{c1}(\xi), z_{c2}(\xi)]$ for $\xi > \xi_1$. -/
theorem continuousOn_branchRoot2_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (branchRoot2 ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
  continuousOn_inv_of_strictAntiOn (convex_Icc _ _) (strictAntiOn_negProfile_turning hξ)
    fun _ hz ↦ let hs := branchRoot2_spec_of_gt_xi1 hξ hz.1 hz.2; ⟨⟨hs.2.1, hs.2.2⟩,
      negProfile_eq_of_root (neg_half_lt_branchRoot2_of_gt_xi1 hξ hz.1 hz.2) hs.1⟩

/-- Continuity of `branchRoot3 ξ` on $(-\infty, z_{c2}(\xi)]$ for $\xi > \xi_1$. -/
theorem continuousOn_branchRoot3_of_gt_xi1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (branchRoot3 ξ) (Iic (zCrit2 ξ)) :=
  continuousOn_inv_of_strictMonoOn (convex_Ioc _ _) (strictMonoOn_negProfile_left hξ)
    fun _ hz ↦ let hs := branchRoot3_spec_of_gt_xi1 hξ hz
      ⟨⟨hs.2.1, hs.2.2⟩, negProfile_eq_of_root hs.2.1 hs.1⟩

/-- Continuity of $\Delta_1$ on $(-\infty, 0)$ for $0 < \xi \le \xi_1$. -/
theorem continuousOn_deltaBranch1_of_le_xi1 {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ xi1) :
    ContinuousOn (deltaBranch1 ξ) (Iio 0) :=
  (continuousOn_hatDelta hξ0).comp (continuousOn_branchRoot1_of_le_xi1 hξ0 hξ1)
    fun _ hz ↦ neg_half_lt_branchRoot1_of_le_xi1 hξ0 hξ1 hz

/-- Continuity of $\Delta_1$ on $[z_{c1}(\xi), 0)$ for $\xi > \xi_1$. -/
theorem continuousOn_deltaBranch1 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (deltaBranch1 ξ) (Ico (zCrit1 ξ) 0) :=
  (continuousOn_hatDelta (xi1_pos.trans hξ)).comp (continuousOn_branchRoot1_of_gt_xi1 hξ)
    fun _ hz ↦ neg_half_lt_branchRoot1_of_gt_xi1 hξ hz.1 hz.2

/-- Continuity of $\Delta_1$ on $[z_{c1}(\xi), z_{c2}(\xi)]$ for $\xi > \xi_1$. -/
theorem continuousOn_deltaBranch1_Icc {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (deltaBranch1 ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
  (continuousOn_deltaBranch1 hξ).mono fun _ hz ↦ ⟨hz.1, hz.2.trans_lt (zCrit2_neg hξ)⟩

/-- Continuity of $\Delta_2$ on $[z_{c1}(\xi), z_{c2}(\xi)]$ for $\xi > \xi_1$. -/
theorem continuousOn_deltaBranch2 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (deltaBranch2 ξ) (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
  (continuousOn_hatDelta (xi1_pos.trans hξ)).comp (continuousOn_branchRoot2_of_gt_xi1 hξ)
    fun _ hz ↦ neg_half_lt_branchRoot2_of_gt_xi1 hξ hz.1 hz.2

/-- Continuity of $\Delta_3$ on $(-\infty, z_{c2}(\xi)]$ for $\xi > \xi_1$. -/
theorem continuousOn_deltaBranch3 {ξ : ℝ} (hξ : xi1 < ξ) :
    ContinuousOn (deltaBranch3 ξ) (Iic (zCrit2 ξ)) :=
  (continuousOn_hatDelta (xi1_pos.trans hξ)).comp (continuousOn_branchRoot3_of_gt_xi1 hξ)
    fun _ hz ↦ neg_half_lt_branchRoot3_of_gt_xi1 hξ hz

private lemma strictMonoOn_sub_of_deriv_lt {f₁ f₂ : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn (fun y ↦ f₂ y - f₁ y) (Icc a b))
    (hd : ∀ y ∈ Ioo a b,
      DifferentiableAt ℝ f₁ y ∧ DifferentiableAt ℝ f₂ y ∧ deriv f₁ y < deriv f₂ y) :
    StrictMonoOn (fun y ↦ f₂ y - f₁ y) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun y hy ↦ by
    obtain ⟨h₁, h₂, hlt⟩ := hd y (interior_Icc (a := a) (b := b) ▸ hy)
    have hsub : HasDerivAt (fun t ↦ f₂ t - f₁ t) (deriv f₂ y - deriv f₁ y) y :=
      h₂.hasDerivAt.sub h₁.hasDerivAt
    rw [hsub.deriv]; linarith

/-- Strict branch ordering $\Delta_1(z) < \Delta_2(z)$ for $\xi > \xi_1$,
$z \in (z_{c1}(\xi), z_{c2}(\xi)]$. -/
theorem deltaBranch1_lt_deltaBranch2 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ < z) (hz2 : z ≤ zCrit2 ξ) : deltaBranch1 ξ z < deltaBranch2 ξ z := by
  have hm := strictMonoOn_sub_of_deriv_lt
    (((continuousOn_deltaBranch2 hξ).mono (Icc_subset_Icc_right hz2)).sub
      ((continuousOn_deltaBranch1_Icc hξ).mono (Icc_subset_Icc_right hz2)))
    fun y hy ↦ ⟨(hasDerivAt_deltaBranch1_of_gt_xi1 hξ hy.1
        ((hy.2.trans_le hz2).trans (zCrit2_neg hξ))).differentiableAt,
      (hasDerivAt_deltaBranch2_of_gt_xi1 hξ hy.1 (hy.2.trans_le hz2)).differentiableAt,
      (deltaBranchDeriv_strictOrder hξ hy.1 (hy.2.trans_le hz2)).1⟩
  linarith [hm ⟨le_rfl, hz1.le⟩ ⟨hz1.le, le_rfl⟩ hz1, deltaBranch1_eq_deltaBranch2_zCrit1 hξ]

/-- Strict branch ordering $\Delta_3(z) < \Delta_2(z)$ for $\xi > \xi_1$,
$z \in [z_{c1}(\xi), z_{c2}(\xi))$. -/
theorem deltaBranch3_lt_deltaBranch2 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz1 : zCrit1 ξ ≤ z) (hz2 : z < zCrit2 ξ) : deltaBranch3 ξ z < deltaBranch2 ξ z := by
  have hm := strictMonoOn_sub_of_deriv_lt
    (((continuousOn_deltaBranch3 hξ).mono Icc_subset_Iic_self).sub
      ((continuousOn_deltaBranch2 hξ).mono (Icc_subset_Icc_left hz1)))
    fun y hy ↦ ⟨(hasDerivAt_deltaBranch2_of_gt_xi1 hξ (hz1.trans_lt hy.1) hy.2).differentiableAt,
      (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hy.2).differentiableAt,
      (deltaBranchDeriv_strictOrder hξ (hz1.trans_lt hy.1) hy.2).2⟩
  linarith [hm ⟨le_rfl, hz2.le⟩ ⟨hz2.le, le_rfl⟩ hz2, deltaBranch2_eq_deltaBranch3_zCrit2 hξ]

/-- Existence and uniqueness of the first-order transition fugacity
$z^* \in (z_{c1}(\xi), z_{c2}(\xi))$ solving $\Delta_1(z^*) = \Delta_3(z^*)$ for $\xi > \xi_1$. -/
theorem existsUnique_deltaBranch1_eq_deltaBranch3 {ξ : ℝ} (hξ : xi1 < ξ) :
    ∃! z ∈ Ioo (zCrit1 ξ) (zCrit2 ξ), deltaBranch1 ξ z = deltaBranch3 ξ z := by
  let d : ℝ → ℝ := fun z ↦ deltaBranch3 ξ z - deltaBranch1 ξ z
  have hd_cont : ContinuousOn d (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
    ((continuousOn_deltaBranch3 hξ).mono Icc_subset_Iic_self).sub
      (continuousOn_deltaBranch1_Icc hξ)
  have hd_mono : StrictMonoOn d (Icc (zCrit1 ξ) (zCrit2 ξ)) :=
    strictMonoOn_sub_of_deriv_lt hd_cont fun y hy ↦
      ⟨(hasDerivAt_deltaBranch1_of_gt_xi1 hξ hy.1 (hy.2.trans (zCrit2_neg hξ))).differentiableAt,
        (hasDerivAt_deltaBranch3_of_gt_xi1 hξ hy.2).differentiableAt,
        (deltaBranchDeriv_strictOrder hξ hy.1 hy.2).1.trans
          (deltaBranchDeriv_strictOrder hξ hy.1 hy.2).2⟩
  have hd_neg : d (zCrit1 ξ) < 0 := sub_neg.mpr <| deltaBranch1_eq_deltaBranch2_zCrit1 hξ ▸
    deltaBranch3_lt_deltaBranch2 hξ le_rfl (zCrit1_lt_zCrit2 hξ)
  have hd_pos : 0 < d (zCrit2 ξ) := sub_pos.mpr <| deltaBranch2_eq_deltaBranch3_zCrit2 hξ ▸
    deltaBranch1_lt_deltaBranch2 hξ (zCrit1_lt_zCrit2 hξ) le_rfl
  obtain ⟨z, hzm, hzeq⟩ := intermediate_value_Icc (zCrit1_lt_zCrit2 hξ).le hd_cont
    ⟨hd_neg.le, hd_pos.le⟩
  refine ⟨z, ⟨⟨(eq_or_lt_of_le hzm.1).resolve_left (fun h ↦ by linarith [h ▸ hzeq]),
    (eq_or_lt_of_le hzm.2).resolve_left (fun h ↦ by linarith [h ▸ hzeq])⟩,
      (sub_eq_zero.mp hzeq).symm⟩, fun y ⟨hym, hyeq⟩ ↦ hd_mono.injOn
    (Ioo_subset_Icc_self hym) hzm ((sub_eq_zero.mpr hyeq.symm).trans hzeq.symm)⟩

end Papers.arxiv_2307_15041
