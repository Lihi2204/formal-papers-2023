module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10971.RepCode
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic

/-!
# Staging, `[[4,1,2]]` Shor Comparison, and Boosting Limits

Formalization of Section 2.3 ("Staging", `main.tex:338-376`) and Section 2.4 ("Boosting",
`main.tex:378-407`) of Craig Gidney, *Tetrationally Compact Entanglement Purification*
(`arXiv:2311.10971`).

## Main definitions

* `Papers.arxiv_2311_10971.stageStep`: a single unboosted repetition-code stage `u ↦ u ⊕_B u`.
* `Papers.arxiv_2311_10971.twoStageXZ`: two-stage `X` followed by `Z` distillation.
* `Papers.arxiv_2311_10971.shor412AgreeMap`: concatenated single-stage `[[4,1,2]]` Shor
  distillation channel on four input EPR pairs (`main.tex:347-350`).
* `Papers.arxiv_2311_10971.altXZState`: `k` alternating `(X, Z)` stage pairs (`main.tex:354`).
* `Papers.arxiv_2311_10971.stagingNest3`, `boostFold`, `eq10Boost`: Equation (9) and
  streaming boosting / Equation (10) (`main.tex:386-397`).

## Main results

* `shor412_eq_twoStageXZ` and `twoStageXZ_expectedCost_lt_shor412`: two-stage `X → Z` produces
  the exact same post-selected state as single-stage `[[4,1,2]]`, while consuming strictly fewer
  expected input pairs whenever `0 < u ★_X u < 1` (`main.tex:347-350`).
* `altXZState_ratio_le` and `altXZ_space_loglog`: alternating `X` and `Z` stages suppress
  infidelity quadratically per pair and reach target infidelity `ε` in `O(log log (1/ε))` storage
  (`main.tex:356-359`).
* `boost_infidelity_floor` and `boost_restartProb_tendsto_one`: streaming boosting against a noisy
  depolarizing booster `A = [1, a, a, a]` (`0 < a ≤ 1`) has an infidelity floor `≥ a / (1 + a)`
  and restart probability tending to `1` as the number of boosts tends to `∞` (`main.tex:402-405`).
-/

public section

namespace Papers.arxiv_2311_10971

open Matrix Filter Topology
open scoped Kronecker

/-! ### Section 2.3: Staging and the `[[4,1,2]]` Shor Code (`main.tex:338-360`) -/

/-- A single unboosted stage combining two copies of `u` in basis `B`. -/
@[expose] def stageStep (B : RepBasis) (u : PosOdds) : PosOdds :=
  PosOdds.distill B u u

theorem stageStep_eq_distill (B : RepBasis) (u : PosOdds) :
    stageStep B u = PosOdds.distill B u u := by
  rw [stageStep]

/-- Two-stage distillation `u →^X v →^Z w` (`main.tex:345-346`). -/
def twoStageXZ (u : PosOdds) : PosOdds :=
  stageStep .Z (stageStep .X u)

/-- Unnormalized post-selected quantum channel of the single-stage `[[4,1,2]]` Shor distillation
code formed by concatenating two `X`-basis rep codes into one `Z`-basis rep code
(`main.tex:347-350`). -/
noncomputable def shor412AgreeMap (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  distillAgreeMap .Z (distillAgreeMap .X (ρ ⊗ₖ ρ) ⊗ₖ distillAgreeMap .X (ρ ⊗ₖ ρ))

/-- The single-stage `[[4,1,2]]` Shor code produces the exact same output state as the two-stage
distillation `u →^X v →^Z w`, with overall survival probability `(1 - p_X)^2 (1 - p_Z)`
(`main.tex:348`). -/
theorem shor412_eq_twoStageXZ (u : PosOdds) :
    shor412AgreeMap (errModelDensityMatrix u.toOddsVec) =
      (((1 - discardProb .X u.toOddsVec u.toOddsVec) ^ 2 *
        (1 - discardProb .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec) : ℝ) : ℂ) •
      errModelDensityMatrix (twoStageXZ u).toOddsVec := by
  have hX : discardProb .X u.toOddsVec u.toOddsVec < 1 :=
    discardProb_lt_one_of_w_pos .X u.w_pos u.w_pos
  have hZ : discardProb .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec < 1 :=
    discardProb_lt_one_of_w_pos .Z (stageStep .X u).w_pos (stageStep .X u).w_pos
  rw [shor412AgreeMap, distillAgreeMap_eq_smul_errModelDensityMatrix .X u.toOddsVec u.toOddsVec hX]
  have hstX : (stageStep .X u).toOddsVec = distillOdds .X u.toOddsVec u.toOddsVec hX :=
    PosOdds.distill_toOddsVec .X u u
  rw [← hstX, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
    distillAgreeMap_smul, distillAgreeMap_eq_smul_errModelDensityMatrix .Z _ _ hZ, smul_smul]
  have hstZ : (twoStageXZ u).toOddsVec =
      distillOdds .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec hZ :=
    PosOdds.distill_toOddsVec .Z (stageStep .X u) (stageStep .X u)
  rw [← hstZ]
  congr 1
  push_cast
  ring

/-- Expected number of input EPR pairs consumed per output pair by single-stage `[[4,1,2]]` Shor
distillation: `4 / ((1 - p_X)^2 (1 - p_Z))`. -/
noncomputable def shor412ExpectedCost (u : PosOdds) : ℝ :=
  4 / ((1 - discardProb .X u.toOddsVec u.toOddsVec) ^ 2 *
    (1 - discardProb .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec))

/-- Expected number of input EPR pairs consumed per output pair by two-stage `u →^X v →^Z w`
distillation: `(2 / (1 - p_X)) * (2 / (1 - p_Z)) = 4 / ((1 - p_X)(1 - p_Z))`. -/
noncomputable def twoStageXZExpectedCost (u : PosOdds) : ℝ :=
  (2 / (1 - discardProb .X u.toOddsVec u.toOddsVec)) *
    (2 / (1 - discardProb .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec))

/-- Two-stage `X → Z` distillation consumes strictly fewer expected input pairs than single-stage
`[[4,1,2]]` Shor distillation whenever `u ★_X u > 0` (`main.tex:348-350`). -/
theorem twoStageXZ_expectedCost_lt_shor412 (u : PosOdds)
    (hpX_pos : 0 < discardProb .X u.toOddsVec u.toOddsVec) :
    twoStageXZExpectedCost u < shor412ExpectedCost u := by
  set pX := discardProb .X u.toOddsVec u.toOddsVec
  set pZ := discardProb .Z (stageStep .X u).toOddsVec (stageStep .X u).toOddsVec
  have h1pX : 0 < 1 - pX := by linarith [discardProb_lt_one_of_w_pos .X u.w_pos u.w_pos]
  have h1pZ : 0 < 1 - pZ := by
    linarith [discardProb_lt_one_of_w_pos .Z (stageStep .X u).w_pos (stageStep .X u).w_pos]
  have hrew : twoStageXZExpectedCost u = 4 / ((1 - pX) * (1 - pZ)) := by
    change (2 / (1 - pX)) * (2 / (1 - pZ)) = 4 / ((1 - pX) * (1 - pZ))
    field_simp [ne_of_gt h1pX, ne_of_gt h1pZ]
    ring
  rw [hrew, shor412ExpectedCost]
  have hden_lt : (1 - pX) ^ 2 * (1 - pZ) < (1 - pX) * (1 - pZ) := by
    have : (1 - pX) ^ 2 < 1 - pX := by nlinarith
    exact mul_lt_mul_of_pos_right this h1pZ
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4)
    (mul_pos (sq_pos_of_pos h1pX) h1pZ) hden_lt

/-- `k` pairs of alternating `X`-basis and `Z`-basis unboosted stages (`main.tex:354`). -/
def altXZState (u : PosOdds) : ℕ → PosOdds
  | 0 => u
  | k + 1 => twoStageXZ (altXZState u k)

/-- Quadratic error suppression of one `(X, Z)` stage pair (`main.tex:356`): if all error ratios
of `u` are at most `r ∈ [0, 1/8]`, then all error ratios of `twoStageXZ u` are at most `5 r^2`. -/
theorem twoStageXZ_quadratic_suppression {u : PosOdds} {r : ℝ}
    (hr0 : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hx : u.xRatio ≤ r) (hy : u.yRatio ≤ r) (hz : u.zRatio ≤ r) :
    (twoStageXZ u).xRatio ≤ 5 * r ^ 2 ∧
    (twoStageXZ u).yRatio ≤ 5 * r ^ 2 ∧
    (twoStageXZ u).zRatio ≤ 5 * r ^ 2 := by
  have ⟨hx1, hy1, hz1⟩ := distill_X_ratio_bounds u u
  have ⟨hx2, hy2, hz2⟩ := distill_Z_ratio_bounds (stageStep .X u) (stageStep .X u)
  change (stageStep .X u).xRatio ≤ u.xRatio + u.xRatio at hx1
  change (stageStep .X u).yRatio ≤ u.yRatio * u.yRatio + u.zRatio * u.zRatio at hy1
  change (stageStep .X u).zRatio ≤ u.yRatio * u.zRatio + u.zRatio * u.yRatio at hz1
  change (twoStageXZ u).xRatio ≤
    (stageStep .X u).xRatio * (stageStep .X u).yRatio +
      (stageStep .X u).yRatio * (stageStep .X u).xRatio at hx2
  change (twoStageXZ u).yRatio ≤
    (stageStep .X u).xRatio * (stageStep .X u).xRatio +
      (stageStep .X u).yRatio * (stageStep .X u).yRatio at hy2
  change (twoStageXZ u).zRatio ≤ (stageStep .X u).zRatio + (stageStep .X u).zRatio at hz2
  have hX1 : (stageStep .X u).xRatio ≤ 2 * r := by linarith
  have hY1 : (stageStep .X u).yRatio ≤ 2 * r ^ 2 := by
    nlinarith [u.yRatio_nonneg, u.zRatio_nonneg]
  have hZ1 : (stageStep .X u).zRatio ≤ 2 * r ^ 2 := by
    nlinarith [u.yRatio_nonneg, u.zRatio_nonneg]
  have hX1_nn : 0 ≤ (stageStep .X u).xRatio := (stageStep .X u).xRatio_nonneg
  have hY1_nn : 0 ≤ (stageStep .X u).yRatio := (stageStep .X u).yRatio_nonneg
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (stageStep .X u).xRatio * (stageStep .X u).yRatio ≤ (2 * r) * (2 * r ^ 2) :=
      mul_le_mul hX1 hY1 hY1_nn (by linarith)
    nlinarith [sq_nonneg r]
  · have hsqX : (stageStep .X u).xRatio * (stageStep .X u).xRatio ≤ (2 * r) * (2 * r) :=
      mul_le_mul hX1 hX1 hX1_nn (by linarith)
    have hsqY : (stageStep .X u).yRatio * (stageStep .X u).yRatio ≤ (2 * r ^ 2) * (2 * r ^ 2) :=
      mul_le_mul hY1 hY1 hY1_nn (by positivity)
    have hr4 : 4 * r ^ 4 ≤ r ^ 2 := by
      have : 4 * r ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg r]
  · linarith

/-- Iterated doubly-exponential error suppression of alternating `(X, Z)` staging:
starting from error ratios `≤ r ≤ 1/10`, after `k` pairs all error ratios are at most
`(1/5) * (5 * r)^(2^k)` (`main.tex:356-359`). -/
theorem altXZState_ratio_le {u : PosOdds} {r : ℝ}
    (hr0 : 0 ≤ r) (hr10 : r ≤ 1 / 10)
    (hx : u.xRatio ≤ r) (hy : u.yRatio ≤ r) (hz : u.zRatio ≤ r) (k : ℕ) :
    (altXZState u k).xRatio ≤ (1 / 5 : ℝ) * (5 * r) ^ (2 ^ k) ∧
    (altXZState u k).yRatio ≤ (1 / 5 : ℝ) * (5 * r) ^ (2 ^ k) ∧
    (altXZState u k).zRatio ≤ (1 / 5 : ℝ) * (5 * r) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [altXZState, pow_zero, pow_one]
    exact ⟨by linarith, by linarith, by linarith⟩
  | succ k ih =>
    set rk : ℝ := (1 / 5 : ℝ) * (5 * r) ^ (2 ^ k)
    have h5r0 : 0 ≤ 5 * r := by linarith
    have h5r1 : 5 * r ≤ 1 / 2 := by linarith
    have hpow_le : (5 * r) ^ (2 ^ k) ≤ 1 / 2 := by
      have h1 : (5 * r) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := pow_le_pow_left₀ h5r0 h5r1 _
      have h2 : (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
      linarith
    have hrk0 : 0 ≤ rk := by positivity
    have hrk8 : rk ≤ 1 / 8 := by dsimp only [rk]; linarith
    have ⟨h1, h2, h3⟩ := twoStageXZ_quadratic_suppression hrk0 hrk8 ih.1 ih.2.1 ih.2.2
    have hsq : 5 * rk ^ 2 = (1 / 5 : ℝ) * (5 * r) ^ (2 ^ (k + 1)) := by
      dsimp only [rk]
      rw [pow_succ 2 k, pow_mul]
      ring
    rw [hsq] at h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- Alternating `X` and `Z` rep-code stages reach any target infidelity `ε ∈ (0, 1]` using
`2 * Nat.clog 2 (Nat.clog 2 ⌈1 / ε⌉₊) + 1 = O(log log (1/ε))` storage qubits (`main.tex:359`). -/
theorem altXZ_space_loglog {u : PosOdds} {r ε : ℝ}
    (hr0 : 0 ≤ r) (hr10 : r ≤ 1 / 10)
    (hx : u.xRatio ≤ r) (hy : u.yRatio ≤ r) (hz : u.zRatio ≤ r)
    (hε : 0 < ε) :
    let k := Nat.clog 2 (Nat.clog 2 ⌈1 / ε⌉₊)
    (altXZState u k).infidelity ≤ ε := by
  intro k
  have ⟨hxk, hyk, hzk⟩ := altXZState_ratio_le hr0 hr10 hx hy hz k
  have hinf := OddsVec.infidelity_le_sum_ratios (altXZState u k).w_pos
  have h5r : 5 * r ≤ 1 / 2 := by linarith
  have hpow : (5 * r) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by linarith) h5r _
  have hnat1 : Nat.clog 2 ⌈1 / ε⌉₊ ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two _
  have hnat2 : ⌈1 / ε⌉₊ ≤ 2 ^ (2 ^ k) :=
    (Nat.le_pow_clog Nat.one_lt_two _).trans (Nat.pow_le_pow_right Nat.two_pos hnat1)
  have hreal_ceil : 1 / ε ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hnat2)
  have hinv_le : (1 / 2 : ℝ) ^ (2 ^ k) ≤ ε := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
    rw [one_div, inv_pow, ← one_div]
    rw [div_le_iff₀ hpow_pos]
    have hreal_ceil' : 1 / ε ≤ (2 : ℝ) ^ (2 ^ k) := by simpa using hreal_ceil
    have hmul := mul_le_mul_of_nonneg_left hreal_ceil' (le_of_lt hε)
    rwa [mul_one_div_cancel (ne_of_gt hε)] at hmul
  linarith

/-! ### Section 2.4: Boosting (`main.tex:378-407`) -/

/-- Equation (9) (`main.tex:386-390`): three-level nested staging `Z ∘ X ∘ Z` on 8 copies of `u`. -/
def stagingNest3 (u : PosOdds) : PosOdds :=
  stageStep .Z (stageStep .X (stageStep .Z u))

/-- Left-associative streaming boosting fold: starting from `u`, sequentially fold in booster
states along a list of `(basis, booster)` steps (`main.tex:306, 396-399`). -/
def boostFold (u : PosOdds) (steps : List (RepBasis × PosOdds)) : PosOdds :=
  steps.foldl (fun acc s => PosOdds.distill s.1 acc s.2) u

/-- Equation (10) (`main.tex:396`): seven alternating `Z, X` streaming boosts starting from `b`. -/
def eq10Boost (b : PosOdds) : PosOdds :=
  boostFold b [(.Z, b), (.X, b), (.Z, b), (.X, b), (.Z, b), (.X, b), (.Z, b)]

theorem eq10Boost_eq (b : PosOdds) :
    eq10Boost b =
      PosOdds.distill .Z
        (PosOdds.distill .X
          (PosOdds.distill .Z
            (PosOdds.distill .X
              (PosOdds.distill .Z
                (PosOdds.distill .X
                  (PosOdds.distill .Z b b) b) b) b) b) b) b := by
  rw [eq10Boost, boostFold]
  rfl

/-- Single-step boosting floor: distilling any `u : PosOdds` against a depolarizing booster
`A = [1, a, a, a]` (`0 ≤ a ≤ 1`) in any basis `B` always produces infidelity at least
`a / (1 + a)` (`main.tex:402-404`). -/
theorem distill_depolarizing_infidelity_ge (B : RepBasis) (u : PosOdds) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a / (1 + a) ≤ (PosOdds.distill B u (PosOdds.depolarizing a ha0)).infidelity := by
  set A := PosOdds.depolarizing a ha0
  set v := PosOdds.distill B u A
  have h1a : 0 < 1 + a := by linarith
  -- In basis `B`, the `B`-coordinate satisfies `v_B ≥ a * v.w`.
  have herr_ge : a * v.w ≤ v.x + v.y + v.z := by
    cases B
    · have hw : v.w = u.w * 1 + u.x * a := by simp [v, A, PosOdds.distill_X_w]
      have hx : v.x = u.w * a + u.x * 1 := by simp [v, A, PosOdds.distill_X_x]
      have hsub : a * v.w ≤ v.x := by
        rw [hw, hx]
        have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
        nlinarith [mul_nonneg u.x_nonneg h1a2]
      linarith [v.y_nonneg, v.z_nonneg]
    · have hw : v.w = u.w * 1 + u.y * a := by simp [v, A, PosOdds.distill_Y_w]
      have hy : v.y = u.w * a + u.y * 1 := by simp [v, A, PosOdds.distill_Y_y]
      have hsub : a * v.w ≤ v.y := by
        rw [hw, hy]
        have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
        nlinarith [mul_nonneg u.y_nonneg h1a2]
      linarith [v.x_nonneg, v.z_nonneg]
    · have hw : v.w = u.w * 1 + u.z * a := by simp [v, A, PosOdds.distill_Z_w]
      have hz : v.z = u.w * a + u.z * 1 := by simp [v, A, PosOdds.distill_Z_z]
      have hsub : a * v.w ≤ v.z := by
        rw [hw, hz]
        have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
        nlinarith [mul_nonneg u.z_nonneg h1a2]
      linarith [v.x_nonneg, v.y_nonneg]
  rw [OddsVec.infidelity_eq, div_le_div_iff₀ h1a v.total_pos', OddsVec.total_eq]
  linarith

/-- Infidelity floor under arbitrary repeated streaming boosts (`main.tex:402-404`): for any
nonempty sequence of basis choices `bs`, repeatedly boosting `u` against `A = [1, a, a, a]`
(`0 ≤ a ≤ 1`) cannot push the infidelity below `a / (1 + a)`. -/
theorem boost_infidelity_floor (u : PosOdds) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (bs : List RepBasis) (hbs : bs ≠ []) :
    a / (1 + a) ≤ (boostFold u (bs.map fun B => (B, PosOdds.depolarizing a ha0))).infidelity := by
  induction bs using List.reverseRecOn with
  | nil => exact absurd rfl hbs
  | append_singleton l B _ =>
    rw [boostFold, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
      List.foldl_nil]
    exact distill_depolarizing_infidelity_ge B _ ha0 ha1

/-- Lower bound on per-boost discard probability against `A = [1, a, a, a]` (`0 ≤ a ≤ 1`):
every boost discards with probability at least `2a / (1 + 3a)`. -/
theorem discardProb_depolarizing_ge (B : RepBasis) (u : OddsVec) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    2 * a / (1 + 3 * a) ≤ discardProb B u (OddsVec.depolarizing a ha0) := by
  have h13a : 0 < 1 + 3 * a := by linarith
  have htotA : (OddsVec.depolarizing a ha0).total = 1 + 3 * a := by
    rw [OddsVec.total_eq]; simp; ring
  cases B
  · rw [discardProb_X, htotA, div_le_div_iff₀ h13a (mul_pos u.total_pos' h13a), OddsVec.total_eq]
    simp only [OddsVec.depolarizing_w, OddsVec.depolarizing_x, OddsVec.depolarizing_y,
      OddsVec.depolarizing_z]
    have hnn : 0 ≤ (u.y + u.z) * (1 - a) * (1 + 3 * a) :=
      mul_nonneg (mul_nonneg (by linarith [u.y_nonneg, u.z_nonneg]) (by linarith)) (by linarith)
    linarith
  · rw [discardProb_Y, htotA, div_le_div_iff₀ h13a (mul_pos u.total_pos' h13a), OddsVec.total_eq]
    simp only [OddsVec.depolarizing_w, OddsVec.depolarizing_x, OddsVec.depolarizing_y,
      OddsVec.depolarizing_z]
    have hnn : 0 ≤ (u.x + u.z) * (1 - a) * (1 + 3 * a) :=
      mul_nonneg (mul_nonneg (by linarith [u.x_nonneg, u.z_nonneg]) (by linarith)) (by linarith)
    linarith
  · rw [discardProb_Z, htotA, div_le_div_iff₀ h13a (mul_pos u.total_pos' h13a), OddsVec.total_eq]
    simp only [OddsVec.depolarizing_w, OddsVec.depolarizing_x, OddsVec.depolarizing_y,
      OddsVec.depolarizing_z]
    have hnn : 0 ≤ (u.x + u.y) * (1 - a) * (1 + 3 * a) :=
      mul_nonneg (mul_nonneg (by linarith [u.x_nonneg, u.y_nonneg]) (by linarith)) (by linarith)
    linarith

/-- Survival probability across a sequence of streaming boosts starting from `u`. -/
noncomputable def boostSurvProb : PosOdds → List (RepBasis × PosOdds) → ℝ
  | _, [] => 1
  | u, (B, A) :: rest =>
      (1 - discardProb B u.toOddsVec A.toOddsVec) * boostSurvProb (PosOdds.distill B u A) rest

theorem boostSurvProb_nonneg (u : PosOdds) (steps : List (RepBasis × PosOdds)) :
    0 ≤ boostSurvProb u steps := by
  induction steps generalizing u with
  | nil => exact zero_le_one
  | cons s rest ih =>
    rcases s with ⟨B, A⟩
    rw [boostSurvProb]
    exact mul_nonneg (by linarith [discardProb_le_one B u.toOddsVec A.toOddsVec]) (ih _)

theorem boostSurvProb_depolarizing_le (u : PosOdds) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (bs : List RepBasis) :
    boostSurvProb u (bs.map fun B => (B, PosOdds.depolarizing a ha0)) ≤
      (1 - 2 * a / (1 + 3 * a)) ^ bs.length := by
  induction bs generalizing u with
  | nil => simp [boostSurvProb]
  | cons B rest ih =>
    simp only [List.map_cons, boostSurvProb, List.length_cons, pow_succ']
    have hstep : 1 - discardProb B u.toOddsVec (PosOdds.depolarizing a ha0).toOddsVec ≤
        1 - 2 * a / (1 + 3 * a) := by
      rw [PosOdds.toOddsVec_depolarizing]
      linarith [discardProb_depolarizing_ge B u.toOddsVec ha0 ha1]
    have hnn1 : 0 ≤ 1 - discardProb B u.toOddsVec (PosOdds.depolarizing a ha0).toOddsVec := by
      linarith [discardProb_le_one B u.toOddsVec (PosOdds.depolarizing a ha0).toOddsVec]
    have hnn2 : 0 ≤ 1 - 2 * a / (1 + 3 * a) := by
      have hle : 2 * a / (1 + 3 * a) ≤ 1 :=
        (div_le_one (by linarith : 0 < 1 + 3 * a)).2 (by linarith)
      linarith
    exact mul_le_mul hstep (ih _) (boostSurvProb_nonneg _ _) hnn2

/-- Restart probability tends to `1` under infinite boosting (`main.tex:405`): for any basis
schedule `sched : ℕ → RepBasis` and any noisy booster `A = [1, a, a, a]` (`0 < a ≤ 1`), the
probability `1 - boostSurvProb` of discarding at least once during `n` boosts tends to `1` as
`n → ∞`. -/
theorem boost_restartProb_tendsto_one (u : PosOdds) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (sched : ℕ → RepBasis) :
    Tendsto
      (fun n => 1 - boostSurvProb u
        ((List.ofFn (fun i : Fin n => sched i.1)).map
          fun B => (B, PosOdds.depolarizing a (le_of_lt ha0))))
      atTop (𝓝 1) := by
  set r : ℝ := 1 - 2 * a / (1 + 3 * a)
  have hr_nonneg : 0 ≤ r := by
    have hle : 2 * a / (1 + 3 * a) ≤ 1 :=
      (div_le_one (by linarith : 0 < 1 + 3 * a)).2 (by linarith)
    linarith
  have hr_lt_one : r < 1 := by
    have hpos : 0 < 2 * a / (1 + 3 * a) := div_pos (by linarith) (by linarith)
    linarith
  have hsurv_zero :
      Tendsto
        (fun n => boostSurvProb u
          ((List.ofFn (fun i : Fin n => sched i.1)).map
            fun B => (B, PosOdds.depolarizing a (le_of_lt ha0))))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun n => boostSurvProb_nonneg _ _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one)
    simpa [List.length_ofFn] using
      boostSurvProb_depolarizing_le u (le_of_lt ha0) ha1 (List.ofFn (fun i : Fin n => sched i.1))
  simpa using tendsto_const_nhds.sub hsurv_zero

end Papers.arxiv_2311_10971
