module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. M. Poluektov, A. A. Soroka, "Quantum
   distribution functions in systems with an arbitrary number of particles", arXiv:2311.03003
   (v1), https://arxiv.org/abs/2311.03003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03003.AppendixGamma
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3: Entropy and Distribution Function of Bosons

Formalizes the single-level Bose distribution theory in Section 3 (`\label{20}`–`\label{30}`,
Fig. 2, `Q-distribution-functions_2.tex:348-496`) of `arXiv:2311.03003v1` under standard Lean
axioms: combinatorial and Gamma statistical weights and entropies, Stirling-based two-branch
equation, standard Bose–Einstein and `1 / z` distributions, exact digamma equilibrium equation,
cutoff parameter `boseThetaMax`, unique variational maximizer `boseExactDist`, small-`θ` scaling,
and `z → ∞` asymptotics.

## Main declarations

* `boseStatWeight`, `boseCombinatorialEntropy`, `boseStatWeight_eq_factorial_div`,
  `boseCombinatorialEntropy_eq_log_factorial`: combinatorial Bose statistical weight and entropy
  (`\label{20}`–`\label{21}`).
* `boseStirlingEntropy`, `boseStirlingTheta`, `hasDerivAt_boseStirlingEntropy`,
  `exists_two_roots_boseStirlingTheta`: Stirling-approximated Bose entropy and two-branch
  multi-valued equilibrium equation (`\label{22}`–`\label{23}`, Fig. 2).
* `boseEinsteinDist`, `boseApproxDist`, `boseEinsteinDist_isEquivalent_exp_neg`,
  `tendsto_mul_boseEinsteinDist_nhdsWithin_zero`, `boseStirlingTheta_boseApproxDist_sub_isBigO`,
  `tendsto_mul_sub_boseEinsteinDist_of_boseStirlingTheta`,
  `exists_root_boseStirlingTheta_tendsto`: standard Bose–Einstein distribution,
  `1 / z` perturbative correction, and Stirling root asymptotics.
* `boseGammaWeight`, `boseGammaEntropy`, `boseGammaTheta`, `boseThetaMax`,
  `boseApproxDist_boseThetaMax_pos`, `boseGammaTheta_nat`, `strictAntiOn_boseGammaTheta`,
  `strictConcaveOn_boseGammaEntropy`, `boseThetaMax_nat`: exact Gamma statistical weight and
  entropy (`\label{26}`–`\label{27}`), digamma equilibrium equation (`\label{28}`–`\label{29}`),
  and upper cutoff `θ_max`.
* `boseExactDist`, `boseExactDist_pos_iff`, `boseExactDist_isMaxOn`,
  `boseExactDist_unique_max`, `strictAntiOn_boseExactDist`, `continuousOn_boseExactDist`,
  `tendsto_mul_boseExactDist_nhdsWithin_zero`, `abs_boseGammaTheta_sub_boseStirlingTheta_le`,
  `abs_boseGammaEntropy_sub_boseStirlingEntropy_le`, `boseGammaTheta_boseApproxDist_sub_isBigO`,
  `tendsto_boseExactDist_atTop`, `tendsto_mul_boseExactDist_sub_boseEinsteinDist_atTop`: exact
  Bose distribution, global optimality, `θ → 0⁺` pole law, and `z → ∞` asymptotics.

## Source correspondence

* Section 3 (`\label{20}`–`\label{30}`, Fig. 2, `Q-distribution-functions_2.tex:348-496`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03003

open Filter Real Set Topology
open scoped Asymptotics Nat

private theorem hasDerivAt_linear (a b n : ℝ) : HasDerivAt (fun m : ℝ ↦ a * m + b) a n := by
  simpa using ((hasDerivAt_id n).const_mul a).add_const b

/-! ### Combinatorial Bose statistical weight and entropy -/

/-- Bose combinatorial statistical weight `ΔΓ = (z + N - 1)! / (N! (z - 1)!)`. -/
def boseStatWeight (z N : ℕ) : ℕ := Nat.choose (z + N - 1) N
/-- Definitional equality for `boseStatWeight`. -/
theorem boseStatWeight_def : boseStatWeight = fun z N ↦ Nat.choose (z + N - 1) N := by rfl
/-- Applied formula for `boseStatWeight`. -/
@[simp] theorem boseStatWeight_apply (z N : ℕ) :
    boseStatWeight z N = Nat.choose (z + N - 1) N := by rfl
/-- For unit degeneracy (`z = 1`), the combinatorial Bose weight equals `1`. -/
theorem boseStatWeight_one_left (N : ℕ) : boseStatWeight 1 N = 1 := by simp
/-- For zero particles (`N = 0`), the combinatorial Bose weight equals `1`. -/
theorem boseStatWeight_zero_right (z : ℕ) : boseStatWeight z 0 = 1 := by simp
/-- Positivity of the combinatorial Bose statistical weight for `1 ≤ z`. -/
theorem boseStatWeight_pos {z : ℕ} (hz : 1 ≤ z) (N : ℕ) : 0 < boseStatWeight z N :=
  Nat.choose_pos (by omega)
/-- Factorial quotient formula for `boseStatWeight` when `1 ≤ z`. -/
theorem boseStatWeight_eq_factorial_div {z N : ℕ} (hz : 1 ≤ z) :
    boseStatWeight z N = (z + N - 1)! / (N ! * (z - 1)!) := by
  rw [boseStatWeight_apply, Nat.choose_eq_factorial_div_factorial (by omega),
    show z + N - 1 - N = z - 1 by omega]
private theorem boseStatWeight_mul_fact {z N : ℕ} (hz : 1 ≤ z) :
    (boseStatWeight z N : ℝ) * ((N ! : ℝ) * ((z - 1)! : ℝ)) = ((z + N - 1)! : ℝ) := by
  exact_mod_cast (by simpa [boseStatWeight_apply, mul_assoc,
    show z + N - 1 - N = z - 1 by omega] using
    Nat.choose_mul_factorial_mul_factorial (by omega : N ≤ z + N - 1))
/-- Combinatorial Bose entropy `S = ln ΔΓ`. -/
noncomputable def boseCombinatorialEntropy (z N : ℕ) : ℝ := log (boseStatWeight z N : ℝ)
/-- Definitional equality for `boseCombinatorialEntropy`. -/
theorem boseCombinatorialEntropy_def :
    boseCombinatorialEntropy = fun z N ↦ log (boseStatWeight z N : ℝ) := by rfl
/-- Applied formula for `boseCombinatorialEntropy`. -/
@[simp] theorem boseCombinatorialEntropy_apply (z N : ℕ) :
    boseCombinatorialEntropy z N = log (Nat.choose (z + N - 1) N : ℝ) := by rfl
/-- A nondegenerate level (`z = 1`) has zero combinatorial Bose entropy. -/
theorem boseCombinatorialEntropy_one_left (N : ℕ) : boseCombinatorialEntropy 1 N = 0 := by simp
/-- An empty level (`N = 0`) has zero combinatorial Bose entropy. -/
theorem boseCombinatorialEntropy_zero_right (z : ℕ) : boseCombinatorialEntropy z 0 = 0 := by simp
/-- Log-factorial expansion of `boseCombinatorialEntropy` for `1 ≤ z`. -/
theorem boseCombinatorialEntropy_eq_log_factorial {z N : ℕ} (hz : 1 ≤ z) :
    boseCombinatorialEntropy z N =
      log ((z + N - 1)! : ℝ) - log (N ! : ℝ) - log ((z - 1)! : ℝ) := by
  have hlog := congrArg log (boseStatWeight_mul_fact (N := N) hz)
  rw [log_mul (by exact_mod_cast (boseStatWeight_pos hz N).ne') (by positivity),
    log_mul (by positivity) (by positivity)] at hlog
  rw [boseCombinatorialEntropy_apply, ← boseStatWeight_apply]; linarith

/-! ### Stirling Bose entropy and two-branch equation -/

/-- Stirling-approximated single-level Bose entropy. -/
noncomputable def boseStirlingEntropy (z n : ℝ) : ℝ :=
  (z + z * n - 1) * log (z + z * n - 1) - z * n * log (z * n) - (z - 1) * log (z - 1) +
    log (2 * π * (z + z * n - 1)) / 2 - log (2 * π * (z * n)) / 2 - log (2 * π * (z - 1)) / 2
/-- Definitional equality for `boseStirlingEntropy`. -/
theorem boseStirlingEntropy_def : boseStirlingEntropy = fun z n ↦
    (z + z * n - 1) * log (z + z * n - 1) - z * n * log (z * n) - (z - 1) * log (z - 1) +
      log (2 * π * (z + z * n - 1)) / 2 - log (2 * π * (z * n)) / 2 -
      log (2 * π * (z - 1)) / 2 := by rfl
/-- Applied formula for `boseStirlingEntropy`. -/
@[simp] theorem boseStirlingEntropy_apply (z n : ℝ) : boseStirlingEntropy z n =
    (z + z * n - 1) * log (z + z * n - 1) - z * n * log (z * n) - (z - 1) * log (z - 1) +
      log (2 * π * (z + z * n - 1)) / 2 - log (2 * π * (z * n)) / 2 -
      log (2 * π * (z - 1)) / 2 := by rfl
/-- Rewrites `boseStirlingEntropy` in logarithmic Stirling form for `1 < z` and `0 < n`. -/
theorem boseStirlingEntropy_eq_stirling {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    boseStirlingEntropy z n =
      ((z + z * n - 1 + 1 / 2) * log (z + z * n - 1) - (z + z * n - 1) + log (2 * π) / 2) -
        ((z * n + 1 / 2) * log (z * n) - z * n + log (2 * π) / 2) -
        ((z - 1 + 1 / 2) * log (z - 1) - (z - 1) + log (2 * π) / 2) := by
  rw [boseStirlingEntropy_apply, log_mul (by positivity) (by nlinarith : z + z * n - 1 ≠ 0),
    log_mul (by positivity) (by positivity : z * n ≠ 0),
    log_mul (by positivity) (by linarith : z - 1 ≠ 0)]; ring
/-- Rewrites `boseStirlingEntropy` in refined Stirling form with square-root prefactors for
`1 < z` and `0 < n`. -/
theorem boseStirlingEntropy_eq_stirlingRefined {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    boseStirlingEntropy z n =
      ((z + z * n - 1) * log ((z + z * n - 1) / exp 1) + log (sqrt (2 * π * (z + z * n - 1)))) -
        (z * n * log (z * n / exp 1) + log (sqrt (2 * π * (z * n)))) -
        ((z - 1) * log ((z - 1) / exp 1) + log (sqrt (2 * π * (z - 1)))) := by
  have hs (x : ℝ) (hx : 0 < x) : x * log (x / exp 1) + log (sqrt (2 * π * x)) =
      (x + 1 / 2) * log x - x + log (2 * π) / 2 := by
    rw [log_div hx.ne' (exp_pos 1).ne', log_exp, log_sqrt (by positivity),
      log_mul (by positivity) hx.ne']; ring
  rw [hs _ (by nlinarith), hs _ (by positivity), hs _ (by linarith),
    boseStirlingEntropy_eq_stirling hz hn]
/-- Left-hand side of the Stirling-based Bose equilibrium equation. -/
noncomputable def boseStirlingTheta (z n : ℝ) : ℝ :=
  log ((z + z * n - 1) / (z * n)) + (z / (z + z * n - 1) - n⁻¹) / (2 * z)
/-- Definitional equality for `boseStirlingTheta`. -/
theorem boseStirlingTheta_def : boseStirlingTheta = fun z n ↦
    log ((z + z * n - 1) / (z * n)) + (z / (z + z * n - 1) - n⁻¹) / (2 * z) := by rfl
/-- Applied formula for `boseStirlingTheta`. -/
@[simp] theorem boseStirlingTheta_apply (z n : ℝ) : boseStirlingTheta z n =
    log ((z + z * n - 1) / (z * n)) + (z / (z + z * n - 1) - n⁻¹) / (2 * z) := by rfl
private theorem hasDerivAt_stirlingBlock {a b n : ℝ} (hab : 0 < a * n + b) :
    HasDerivAt (fun m : ℝ ↦ (a * m + b + 1 / 2) * log (a * m + b) - (a * m + b))
      (a * log (a * n + b) + a / (2 * (a * n + b))) n := by
  have hl := hasDerivAt_linear a b n
  convert ((hl.add_const (1 / 2 : ℝ)).fun_mul (hl.log hab.ne')).fun_sub hl using 1
  field_simp [hab.ne']; ring
/-- Derivative of `boseStirlingEntropy z` at `0 < n` equals `z * boseStirlingTheta z n` for
`1 < z`. -/
theorem hasDerivAt_boseStirlingEntropy {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    HasDerivAt (boseStirlingEntropy z) (z * boseStirlingTheta z n) n := by
  refine ((((hasDerivAt_stirlingBlock (a := z) (b := z - 1) (n := n) (by nlinarith)).fun_sub
    (hasDerivAt_stirlingBlock (a := z) (b := 0) (n := n) (by positivity))).sub_const
      ((z - 1 + 1 / 2) * log (z - 1) - (z - 1) + log (2 * π) / 2)).congr_of_eventuallyEq
    ((eventually_gt_nhds hn).mono fun m (hm : 0 < m) ↦ by
      rw [boseStirlingEntropy_eq_stirling hz hm]; ring_nf)).congr_deriv ?_
  rw [boseStirlingTheta_apply, log_div (by nlinarith) (by positivity), add_zero,
    show z * n + (z - 1) = z + z * n - 1 by ring]
  field_simp [(by linarith : z ≠ 0), hn.ne', (by nlinarith : z + z * n - 1 ≠ 0)]; ring
private theorem hasDerivAt_lagrangian {S : ℝ → ℝ} {S' z α β ε n : ℝ} (hS : HasDerivAt S S' n) :
    HasDerivAt (fun m : ℝ ↦ S m - α * (z * m) - β * (ε * z * m)) (S' - z * (α + β * ε)) n := by
  convert (hS.fun_sub (by simpa using ((hasDerivAt_id n).const_mul z).const_mul α)).fun_sub
    (by simpa using ((hasDerivAt_id n).const_mul (ε * z)).const_mul β) using 1; ring
/-- Derivative of the single-level Stirling Bose Lagrangian at `0 < n` for `1 < z`. -/
theorem hasDerivAt_boseStirlingLagrangian {z α β ε n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    HasDerivAt (fun m : ℝ ↦ boseStirlingEntropy z m - α * (z * m) - β * (ε * z * m))
      (z * (boseStirlingTheta z n - (α + β * ε))) n := by
  simpa [mul_sub] using hasDerivAt_lagrangian (hasDerivAt_boseStirlingEntropy hz hn)
/-- Explicit derivative of `boseStirlingTheta z` at `0 < n` for `1 < z`. -/
theorem hasDerivAt_boseStirlingTheta {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    HasDerivAt (boseStirlingTheta z) (-(z - 1) / (n * (z + z * n - 1)) +
      (-z ^ 2 / (z + z * n - 1) ^ 2 + n ^ (-2 : ℤ)) / (2 * z)) n := by
  have h3 : 0 < z + z * n - 1 := by nlinarith
  have hl : HasDerivAt (fun m : ℝ ↦ z + z * m - 1) z n := by
    simpa using (((hasDerivAt_id n).const_mul z).const_add z).sub_const 1
  convert ((hl.fun_div (by simpa using (hasDerivAt_id n).const_mul z)
    (by positivity : z * n ≠ 0)).log (div_pos h3 (by positivity)).ne').fun_add
      (((hasDerivAt_const n z).fun_div hl h3.ne').fun_sub
        (hasDerivAt_inv hn.ne') |>.div_const (2 * z)) using 1
  · ext m; simp [boseStirlingTheta_apply]
  · rw [zpow_neg, zpow_two]; field_simp [(by linarith : z ≠ 0), hn.ne', h3.ne']; ring
/-- Continuity of `boseStirlingTheta z` on `(0, ∞)` for `1 < z`. -/
theorem continuousOn_boseStirlingTheta {z : ℝ} (hz : 1 < z) :
    ContinuousOn (boseStirlingTheta z) (Ioi 0) := fun _ (hn : 0 < _) ↦
  (hasDerivAt_boseStirlingTheta hz hn).continuousAt.continuousWithinAt
/-- Divergence `boseStirlingTheta z n → -∞` as `n → 0⁺` for `1 < z`. -/
theorem tendsto_boseStirlingTheta_nhdsWithin_zero {z : ℝ} (hz : 1 < z) :
    Tendsto (boseStirlingTheta z) (𝓝[>] 0) atBot := by
  have hz0 : 0 < z := by linarith
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_
    ((tendsto_const_nhds (x := log (8 * z) - 1 + 1 / (2 * (z - 1)))).add_atBot
      ((tendsto_neg_atTop_atBot (G := ℝ)).comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : (0 : ℝ) < (4 * z)⁻¹))))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with n ⟨hn0, hn1⟩
  have hzm : z + z * n - 1 ≤ 2 * z := by nlinarith
  have hle := (log_le_log (div_pos (by nlinarith) (by positivity)) (show
    (z + z * n - 1) / (z * n) ≤ 8 * z * ((4 * z)⁻¹ * n⁻¹) from by
      rw [show 8 * z * ((4 * z)⁻¹ * n⁻¹) = 2 / n by field_simp [hz0.ne', hn0.ne']; ring]
      exact (div_le_div_iff₀ (by positivity) hn0).mpr (by nlinarith))).trans_eq
    (log_mul (by positivity) (by positivity))
  rw [boseStirlingTheta_apply, show (z / (z + z * n - 1) - n⁻¹) / (2 * z) =
    1 / (2 * (z + z * n - 1)) - 2 * ((4 * z)⁻¹ * n⁻¹) by
      field_simp [hz0.ne', hn0.ne', (by nlinarith : z + z * n - 1 ≠ 0)]; ring]
  dsimp only [Function.comp_apply]
  linarith [hle, log_le_sub_one_of_pos (by positivity : 0 < (4 * z)⁻¹ * n⁻¹),
    show 1 / (2 * (z + z * n - 1)) ≤ 1 / (2 * (z - 1)) by gcongr; nlinarith]
/-- Strict positivity of `boseStirlingTheta z n` for `1 < z` and `1 / (2 * z) < n`. -/
theorem boseStirlingTheta_pos_of_gt {z n : ℝ} (hz : 1 < z) (hn : 1 / (2 * z) < n) :
    0 < boseStirlingTheta z n := by
  have hn0 : 0 < n := lt_trans (by positivity) hn; have h3 : 0 < z + z * n - 1 := by nlinarith
  have hr : 1 < (z + z * n - 1) / (z * n) := (one_lt_div (by positivity)).mpr (by linarith)
  have h1 := log_lt_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hr)) (inv_ne_one.mpr hr.ne')
  rw [log_inv, inv_div, div_sub_one h3.ne', show z * n - (z + z * n - 1) = -(z - 1) by ring,
    neg_div] at h1
  rw [boseStirlingTheta_apply, show (z / (z + z * n - 1) - n⁻¹) / (2 * z) =
    -((z - 1) / (z + z * n - 1) / (2 * z * n)) by
      rw [← one_div, div_sub_div z 1 h3.ne' hn0.ne', div_div, div_div, ← neg_div,
        div_eq_div_iff (by positivity) (by positivity)]; ring]
  linarith [div_lt_self (div_pos (by linarith : 0 < z - 1) h3)
    ((div_lt_iff₀' (by positivity : 0 < 2 * z)).mp hn)]
private theorem tendsto_linear_ratio (a b : ℝ) {c d : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ ↦ (a * x + b) / (c * x + d)) atTop (𝓝 (a / c)) := by
  have ht (p q : ℝ) : Tendsto (fun x : ℝ ↦ p + q / x) atTop (𝓝 p) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := q)).div_atTop tendsto_id)
  refine ((ht a b).div (ht c d) hc).congr' ((eventually_gt_atTop (0 : ℝ)).and
    ((ht c d).eventually_ne hc) |>.mono fun x ⟨hx, hcx⟩ ↦ ?_)
  have hden : c * x + d ≠ 0 := fun h ↦
    hcx (by rw [show c + d / x = (c * x + d) / x by field_simp [hx.ne'], h, zero_div])
  dsimp only [Pi.div_apply]; field_simp [hx.ne', hcx, hden]
/-- Asymptotic limit `boseStirlingTheta z n → 0` as `n → +∞` for `1 < z`. -/
theorem tendsto_boseStirlingTheta_atTop {z : ℝ} (hz : 1 < z) :
    Tendsto (boseStirlingTheta z) atTop (𝓝 0) := by
  have hz' : z ≠ 0 := by linarith
  have hr : Tendsto (fun n : ℝ ↦ (z + z * n - 1) / (z * n)) atTop (𝓝 1) := by
    simpa [div_self hz'] using (tendsto_linear_ratio z (z - 1) (d := 0) hz').congr
      fun n ↦ congrArg₂ (· / ·) (by ring) (by ring)
  have ht1 : Tendsto (fun n : ℝ ↦ z / (z + z * n - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_linear_ratio 0 z (d := z - 1) hz').congr
      fun n ↦ congrArg₂ (· / ·) (by ring) (by ring)
  rw [boseStirlingTheta_def]
  simpa [log_one] using ((continuousAt_log one_ne_zero).tendsto.comp hr).add
    ((ht1.sub tendsto_inv_atTop_zero).div_const (2 * z))
/-- Convergence `boseStirlingTheta z n → 0⁺` from above as `n → +∞` for `1 < z`. -/
theorem tendsto_boseStirlingTheta_atTop_nhdsGT {z : ℝ} (hz : 1 < z) :
    Tendsto (boseStirlingTheta z) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_boseStirlingTheta_atTop hz)
    ((eventually_gt_atTop (1 / (2 * z))).mono fun _ hn ↦ boseStirlingTheta_pos_of_gt hz hn)
/-- Two-branch multi-valuedness for `1 < z`: for every sufficiently small `θ > 0`,
`boseStirlingTheta z n = θ` admits two distinct positive roots `n₁ < n₂`. -/
theorem exists_two_roots_boseStirlingTheta {z : ℝ} (hz : 1 < z) :
    ∃ δ > 0, ∀ θ ∈ Ioo (0 : ℝ) δ, ∃ n₁ ∈ Ioi (0 : ℝ), ∃ n₂ ∈ Ioi (0 : ℝ),
        n₁ < n₂ ∧ boseStirlingTheta z n₁ = θ ∧ boseStirlingTheta z n₂ = θ := by
  refine ⟨boseStirlingTheta z 1, boseStirlingTheta_pos_of_gt hz
    ((div_lt_one (by linarith)).mpr (by linarith)), fun θ ⟨hθ0, hθδ⟩ ↦ ?_⟩
  obtain ⟨a, ha_lt, ha0⟩ := (((tendsto_boseStirlingTheta_nhdsWithin_zero hz).eventually_lt_atBot
    θ).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_lt, hb1⟩ := (((tendsto_boseStirlingTheta_atTop hz).eventually
    (eventually_lt_nhds hθ0)).and (eventually_gt_atTop 1)).exists
  obtain ⟨n₁, hn₁, hr₁⟩ := intermediate_value_Icc ha0.2.le
    ((continuousOn_boseStirlingTheta hz).mono fun _ hx ↦ ha0.1.trans_le hx.1) ⟨ha_lt.le, hθδ.le⟩
  obtain ⟨n₂, hn₂, hr₂⟩ := intermediate_value_Icc' hb1.le
    ((continuousOn_boseStirlingTheta hz).mono fun _ hx ↦ zero_lt_one.trans_le hx.1)
    ⟨hb_lt.le, hθδ.le⟩
  have h1 : 1 < n₂ := lt_of_le_of_ne hn₂.1 fun h ↦ hθδ.ne (h ▸ hr₂).symm
  exact ⟨n₁, ha0.1.trans_le hn₁.1, n₂, zero_lt_one.trans h1,
    (lt_of_le_of_ne hn₁.2 fun h ↦ hθδ.ne (h ▸ hr₁.symm)).trans h1, hr₁, hr₂⟩

/-! ### Standard Bose–Einstein distribution and `1 / z` approximation -/

/-- Standard Bose–Einstein distribution `n^(0)(θ) = (e^θ - 1)⁻¹`. -/
noncomputable def boseEinsteinDist (θ : ℝ) : ℝ := (exp θ - 1)⁻¹
/-- Definitional equality for `boseEinsteinDist`. -/
theorem boseEinsteinDist_def : boseEinsteinDist = fun θ ↦ (exp θ - 1)⁻¹ := by rfl
/-- Applied formula for `boseEinsteinDist`. -/
@[simp] theorem boseEinsteinDist_apply (θ : ℝ) : boseEinsteinDist θ = (exp θ - 1)⁻¹ := by rfl
/-- Strict positivity of `boseEinsteinDist θ` for `0 < θ`. -/
theorem boseEinsteinDist_pos {θ : ℝ} (hθ : 0 < θ) : 0 < boseEinsteinDist θ := by
  rw [boseEinsteinDist_apply, inv_pos, sub_pos, one_lt_exp_iff]; exact hθ
/-- Strict monotonicity (decreasing) of `boseEinsteinDist` on `(0, ∞)`. -/
theorem strictAntiOn_boseEinsteinDist : StrictAntiOn boseEinsteinDist (Ioi 0) :=
  fun _ hθ₁ _ _ hlt ↦ inv_strictAnti₀ (sub_pos.mpr (one_lt_exp_iff.mpr hθ₁))
    (sub_lt_sub_right (exp_lt_exp.mpr hlt) 1)
/-- Continuity of `boseEinsteinDist` on `(0, ∞)`. -/
theorem continuousOn_boseEinsteinDist : ContinuousOn boseEinsteinDist (Ioi 0) := fun _ hθ ↦
  ((continuous_exp.continuousAt.sub continuousAt_const).inv₀
    (sub_ne_zero.mpr (one_lt_exp_iff.mpr hθ).ne')).continuousWithinAt
/-- Logarithmic inversion `ln ((1 + boseEinsteinDist θ) / boseEinsteinDist θ) = θ` for
`0 < θ`. -/
theorem log_one_add_div_boseEinsteinDist {θ : ℝ} (hθ : 0 < θ) :
    log ((1 + boseEinsteinDist θ) / boseEinsteinDist θ) = θ := by
  rw [boseEinsteinDist_apply, show (1 + (exp θ - 1)⁻¹) / (exp θ - 1)⁻¹ = exp θ by
    field_simp [(sub_pos.mpr (one_lt_exp_iff.mpr hθ)).ne']; ring, log_exp]
/-- Equivalence between `boseEinsteinDist θ = n` and `ln ((1 + n) / n) = θ` for `0 < θ`
and `0 < n`. -/
theorem eq_boseEinsteinDist_iff {θ n : ℝ} (hθ : 0 < θ) (hn : 0 < n) :
    boseEinsteinDist θ = n ↔ log ((1 + n) / n) = θ := by
  refine ⟨fun h ↦ h ▸ log_one_add_div_boseEinsteinDist hθ, fun hlog ↦ ?_⟩
  have hexp : 1 + n⁻¹ = exp θ := by
    rw [show 1 + n⁻¹ = (1 + n) / n by field_simp [hn.ne']; ring, ← hlog, exp_log (by positivity)]
  rw [boseEinsteinDist_apply, show exp θ - 1 = n⁻¹ by linarith, inv_inv]
/-- Exponential asymptotic equivalence `boseEinsteinDist θ ~ exp (-θ)` as `θ → +∞`. -/
theorem boseEinsteinDist_isEquivalent_exp_neg :
    boseEinsteinDist ~[atTop] fun θ : ℝ ↦ exp (-θ) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun θ ↦ (exp_pos (-θ)).ne')]
  refine ((((tendsto_const_nhds (x := (1 : ℝ))).sub
    tendsto_exp_neg_atTop_nhds_zero).inv₀ (by norm_num)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun θ hθ ↦ ?_)).trans_eq (by simp)
  dsimp only [Pi.div_apply]; rw [boseEinsteinDist_apply, exp_neg]
  field_simp [(exp_pos θ).ne', (sub_pos.mpr (one_lt_exp_iff.mpr hθ)).ne']
/-- Small-parameter pole scaling `θ * boseEinsteinDist θ → 1` as `θ → 0⁺`. -/
theorem tendsto_mul_boseEinsteinDist_nhdsWithin_zero :
    Tendsto (fun θ : ℝ ↦ θ * boseEinsteinDist θ) (𝓝[>] 0) (𝓝 1) := by
  have hsl : Tendsto (fun θ : ℝ ↦ (exp θ - 1) / θ) (𝓝[≠] 0) (𝓝 1) := by
    simpa [zero_add, exp_zero, smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_exp 0).tendsto_slope_zero
  refine ((((hsl.inv₀ one_ne_zero).mono_left (nhdsWithin_mono (s := Ioi 0) 0 fun _ hx ↦
    ne_of_gt hx)).congr' (Eventually.mono self_mem_nhdsWithin fun θ _ ↦ ?_))).trans_eq (by simp)
  rw [boseEinsteinDist_apply, inv_div, div_eq_mul_inv]

/-- First-order `1 / z` approximate Bose distribution. -/
noncomputable def boseApproxDist (z θ : ℝ) : ℝ :=
  boseEinsteinDist θ - (1 + 2 * boseEinsteinDist θ) / (2 * z)
/-- Definitional equality for `boseApproxDist`. -/
theorem boseApproxDist_def : boseApproxDist = fun z θ ↦
    boseEinsteinDist θ - (1 + 2 * boseEinsteinDist θ) / (2 * z) := by rfl
/-- Applied formula for `boseApproxDist`. -/
@[simp] theorem boseApproxDist_apply (z θ : ℝ) : boseApproxDist z θ =
    (exp θ - 1)⁻¹ - (1 + 2 * (exp θ - 1)⁻¹) / (2 * z) := by rfl
private theorem log_one_add_sq_bound {u : ℝ} (hu : |u| ≤ 1 / 4) :
    0 < 1 + u ∧ |log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hgt : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hgt); rw [log_inv] at hi
  have hdiff : 1 - (1 + u)⁻¹ - u = -(u ^ 2 / (1 + u)) := by field_simp [hgt.ne']; ring
  have hle : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 :=
    (div_le_iff₀ hgt).mpr (by nlinarith [sq_nonneg u, (abs_le.mp hu).1])
  exact ⟨hgt, abs_le.mpr ⟨by linarith, by linarith [log_le_sub_one_of_pos hgt, sq_nonneg u]⟩⟩
private theorem approx_term_err {a b z : ℝ} (hz : 0 < z) (hb : 0 < b) (h4 : 4 * |a| ≤ z * b) :
    0 < 1 + a / (z * b) ∧
      |log (1 + a / (z * b)) - a / (z * b)| ≤ 2 * (|a| / b) ^ 2 * (1 / z ^ 2) ∧
      |1 / (b * (1 + a / (z * b))) - 1 / b| ≤ 2 * |a| / b ^ 2 / z := by
  have hzb : 0 < z * b := mul_pos hz hb
  have habs : |a / (z * b)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hzb, div_le_div_iff₀ hzb (by norm_num)]; linarith
  obtain ⟨hgt, hlog⟩ := log_one_add_sq_bound habs
  refine ⟨hgt, hlog.trans_eq (by rw [div_pow, mul_pow, div_pow, sq_abs]; field_simp), ?_⟩
  have hne : b * z + a ≠ 0 := fun h ↦
    hgt.ne' (by rw [show 1 + a / (z * b) = (b * z + a) / (z * b) by field_simp [hzb.ne'], h,
      zero_div])
  rw [show 1 / (b * (1 + a / (z * b))) - 1 / b = -((a / (z * b)) / (b * (1 + a / (z * b)))) by
    field_simp [hb.ne', hgt.ne', hzb.ne', hne]; ring, abs_neg, abs_div, abs_div, abs_of_pos hzb,
    abs_of_pos (mul_pos hb hgt)]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
    have := (abs_le.mp habs).1; nlinarith : b * (1 / 2) ≤ b * (1 + a / (z * b)))).trans_eq
    (by ring)
private theorem tendsto_boseStirlingTheta_z_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun z : ℝ ↦ boseStirlingTheta z m) atTop (𝓝 (log ((1 + m) / m))) := by
  have hr : Tendsto (fun z : ℝ ↦ (z + z * m - 1) / (z * m)) atTop (𝓝 ((1 + m) / m)) :=
    (tendsto_linear_ratio (1 + m) (-1) (d := 0) hm.ne').congr
      fun z ↦ congrArg₂ (· / ·) (by ring) (by ring)
  have hz1 : Tendsto (fun z : ℝ ↦ z / (z + z * m - 1)) atTop (𝓝 (1 / (1 + m))) :=
    (tendsto_linear_ratio 1 0 (c := 1 + m) (d := -1) (by linarith)).congr
      fun z ↦ congrArg₂ (· / ·) (by ring) (by ring)
  simpa [boseStirlingTheta_apply, one_div, add_zero] using
    ((continuousAt_log (by positivity)).tendsto.comp hr).add
      ((hz1.sub (tendsto_const_nhds (x := m⁻¹))).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
/-- Residual estimate `boseStirlingTheta z (boseApproxDist z θ) - θ = O(1 / z^2)` as
`z → +∞` for fixed `0 < θ`. -/
theorem boseStirlingTheta_boseApproxDist_sub_isBigO {θ : ℝ} (hθ : 0 < θ) :
    (fun z : ℝ ↦ boseStirlingTheta z (boseApproxDist z θ) - θ) =O[atTop]
      fun z : ℝ ↦ (1 : ℝ) / z ^ 2 := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have h1n0 : 0 < 1 + n0 := by linarith
  let c : ℝ := -(1 + 2 * n0) / 2
  refine Asymptotics.IsBigO.of_bound (2 * (|c - 1| / (1 + n0)) ^ 2 + 2 * (|c| / n0) ^ 2 +
    (|c - 1| / (1 + n0) ^ 2 + |c| / n0 ^ 2)) ?_
  filter_upwards [eventually_ge_atTop (max 4 (max (4 * |c| / n0) (4 * |c - 1| / (1 + n0))))]
    with z hz
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hz)
  obtain ⟨hu1_gt, hb1, ha1⟩ := approx_term_err hz0 h1n0
    ((div_le_iff₀ h1n0).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hz)))
  obtain ⟨hu2_gt, hb2, ha2⟩ := approx_term_err hz0 hn0
    ((div_le_iff₀ hn0).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hz)))
  let u1 : ℝ := (c - 1) / (z * (1 + n0)); let u2 : ℝ := c / (z * n0)
  have hn_eq : boseApproxDist z θ = n0 + c / z := by simp [n0, c, boseEinsteinDist_apply]; ring
  have hnz : boseApproxDist z θ = n0 * (1 + u2) := by
    rw [hn_eq]; dsimp [u2]; field_simp [hz0.ne', hn0.ne']
  have htop : z + z * boseApproxDist z θ - 1 = z * (1 + n0) * (1 + u1) := by
    rw [hn_eq]; dsimp [u1]; field_simp [hz0.ne', h1n0.ne']; ring
  have hlog : log ((z + z * boseApproxDist z θ - 1) / (z * boseApproxDist z θ)) - θ =
      log (1 + u1) - log (1 + u2) := by
    rw [show (z + z * boseApproxDist z θ - 1) / (z * boseApproxDist z θ) =
      ((1 + n0) / n0) * ((1 + u1) / (1 + u2)) by
        rw [htop, hnz]; field_simp [hz0.ne', hn0.ne', h1n0.ne', hu2_gt.ne'],
      log_mul (by positivity) (div_pos hu1_gt hu2_gt).ne',
      log_one_add_div_boseEinsteinDist hθ, log_div hu1_gt.ne' hu2_gt.ne']; ring
  let rem : ℝ := ((1 / ((1 + n0) * (1 + u1)) - 1 / (1 + n0)) -
    (1 / (n0 * (1 + u2)) - 1 / n0)) / (2 * z)
  have hrem : (z / (z + z * boseApproxDist z θ - 1) - (boseApproxDist z θ)⁻¹) / (2 * z) =
      (u2 - u1) + rem := by
    have hu1_ne : 1 + u1 ≠ 0 := hu1_gt.ne'; have hu2_ne : 1 + u2 ≠ 0 := hu2_gt.ne'
    rw [htop, hnz]; dsimp [u1, u2, c, rem]
    field_simp [hz0.ne', hn0.ne', h1n0.ne', hu1_ne, hu2_ne]; ring
  have hb3 : |rem| ≤ (|c - 1| / (1 + n0) ^ 2 + |c| / n0 ^ 2) * (1 / z ^ 2) := by
    rw [show rem = ((1 / ((1 + n0) * (1 + u1)) - 1 / (1 + n0)) -
      (1 / (n0 * (1 + u2)) - 1 / n0)) / (2 * z) from rfl,
      abs_div, abs_of_pos (by positivity : 0 < 2 * z)]
    exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha1 ha2))
      (by positivity)).trans_eq (by ring)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / z ^ 2),
    boseStirlingTheta_apply, add_sub_right_comm, hlog, hrem, show log (1 + u1) - log (1 + u2) +
      ((u2 - u1) + rem) = (log (1 + u1) - u1) - (log (1 + u2) - u2) + rem by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith)
private theorem tendsto_mul_log_one_add {u : ℝ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hzu : Tendsto (fun z : ℝ ↦ z * u z) atTop (𝓝 L)) :
    Tendsto (fun z : ℝ ↦ z * log (1 + u z)) atTop (𝓝 L) := by
  have herr : Tendsto (fun z : ℝ ↦ z * (log (1 + u z) - u z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hzu.abs.const_mul (2 : ℝ)).mul hu.abs)
    filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))]
      with z hz
    rw [Real.dist_eq, sub_zero] at hz; rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (log_one_add_sq_bound hz.le).2 (abs_nonneg z)).trans_eq
      (by rw [← sq_abs (u z)]; ring)
  simpa using (hzu.add herr).congr fun z ↦ by ring
private theorem tendsto_mul_sub_of_hasDerivAt {f : ℝ → ℝ} {x₀ f' L : ℝ} {u : ℝ → ℝ}
    (hf : HasDerivAt f f' x₀) (hf' : f' ≠ 0) (hu : Tendsto u atTop (𝓝 x₀))
    (hL : Tendsto (fun z : ℝ ↦ z * (f (u z) - f x₀)) atTop (𝓝 L)) :
    Tendsto (fun z : ℝ ↦ z * (u z - x₀)) atTop (𝓝 (L / f')) := by
  let sl : ℝ → ℝ := fun x ↦ if x = x₀ then f' else (f x - f x₀) / (x - x₀)
  have hslx : sl x₀ = f' := by simp [sl]
  have hsl0 : Tendsto sl (𝓝[≠] x₀) (𝓝 (sl x₀)) := hslx ▸ hf.tendsto_slope.congr'
    (Eventually.mono self_mem_nhdsWithin fun x (hx : x ≠ x₀) ↦ by
      dsimp [sl]; rw [slope_def_field]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx).symm)
  have hsl : Tendsto (fun z ↦ sl (u z)) atTop (𝓝 f') := hslx ▸ (by
    rw [ContinuousAt, ← nhdsNE_sup_pure x₀, tendsto_sup]
    exact ⟨hsl0, tendsto_pure_nhds sl x₀⟩ : ContinuousAt sl x₀).tendsto.comp hu
  refine (hL.div hsl hf').congr' (hsl.eventually_ne hf' |>.mono fun z hne ↦ ?_)
  have heq : f (u z) - f x₀ = sl (u z) * (u z - x₀) := by
    by_cases h : u z = x₀ <;> simp [sl, h, sub_ne_zero.mpr]
  dsimp only [Pi.div_apply]
  rw [heq, mul_comm (sl (u z)), ← mul_assoc, mul_div_cancel_right₀ _ hne]
private theorem tendsto_mul_sub_boseEinsteinDist_of_residual {θ : ℝ} (hθ : 0 < θ)
    {n : ℝ → ℝ} (hn_lim : Tendsto n atTop (𝓝 (boseEinsteinDist θ)))
    (hres : Tendsto (fun z : ℝ ↦ z * (boseStirlingTheta z (n z) - θ)) atTop (𝓝 0)) :
    Tendsto (fun z : ℝ ↦ z * (n z - boseEinsteinDist θ)) atTop
      (𝓝 (-(1 + 2 * boseEinsteinDist θ) / 2)) := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have h1n0 : 0 < 1 + n0 := by linarith
  have hg_deriv : HasDerivAt (fun x : ℝ ↦ log ((1 + x) / x)) (-(1 / (n0 * (1 + n0)))) n0 := by
    refine (((((hasDerivAt_id n0).const_add 1).log (by dsimp; exact h1n0.ne')).fun_sub
      (hasDerivAt_log hn0.ne')).congr_of_eventuallyEq ((eventually_gt_nhds hn0).mono
        fun x (hx : 0 < x) ↦ log_div (by dsimp [id]; linarith) hx.ne')).congr_deriv ?_
    dsimp; field_simp [hn0.ne', h1n0.ne']; ring
  have h1p : Tendsto (fun z : ℝ ↦ 1 + n z) atTop (𝓝 (1 + n0)) := tendsto_const_nhds.add hn_lim
  have hlog_sub_lim : Tendsto (fun z : ℝ ↦ z * log (1 - 1 / (z * (1 + n z))))
      atTop (𝓝 (-(1 / (1 + n0)))) := by
    simpa [sub_eq_add_neg, neg_div] using tendsto_mul_log_one_add
      ((tendsto_const_nhds (x := (-1 : ℝ))).div_atTop (tendsto_id.atTop_mul_pos h1n0 h1p))
      (((tendsto_const_nhds (x := (-1 : ℝ))).div h1p h1n0.ne').congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun z hz0 ↦ by
          dsimp only [Pi.div_apply, id_eq]; rw [mul_div_assoc', mul_div_mul_left _ _ hz0.ne']))
  have hcorr_lim : Tendsto (fun z : ℝ ↦ (1 / (1 + n z - 1 / z) - (n z)⁻¹) / 2) atTop
      (𝓝 ((1 / (1 + n0) - n0⁻¹) / 2)) :=
    ((tendsto_const_nhds.div (by simpa using h1p.sub ((tendsto_const_nhds
      (x := (1 : ℝ))).div_atTop tendsto_id)) h1n0.ne').sub (hn_lim.inv₀ hn0.ne')).div_const 2
  have hg_diff_lim : Tendsto (fun z : ℝ ↦ z * (log ((1 + n z) / n z) - log ((1 + n0) / n0)))
      atTop (𝓝 ((2 * n0 + 1) / (2 * n0 * (1 + n0)))) := by
    refine (((hres.sub hlog_sub_lim).sub hcorr_lim).congr' (EventuallyEq.symm ?_)).trans_eq
      (congrArg 𝓝 (by field_simp [hn0.ne', h1n0.ne']; ring))
    filter_upwards [eventually_gt_atTop (2 : ℝ),
      hn_lim.eventually (eventually_gt_nhds (half_lt_self hn0))] with z hz2 hnz
    have hz0 : 0 < z := zero_lt_two.trans hz2; have hnz0 : 0 < n z := (half_pos hn0).trans hnz
    rw [log_one_add_div_boseEinsteinDist hθ, boseStirlingTheta_apply,
      show (z + z * n z - 1) / (z * n z) = ((1 + n z) / n z) * (1 - 1 / (z * (1 + n z))) by
        field_simp [hz0.ne', hnz0.ne', (by linarith : 1 + n z ≠ 0)],
      log_mul (by positivity) (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))).ne',
      show 1 + n z - 1 / z = (z + z * n z - 1) / z by field_simp [hz0.ne']]
    field_simp [hz0.ne', hnz0.ne', (by nlinarith : 0 < z + z * n z - 1).ne']; ring
  exact (tendsto_mul_sub_of_hasDerivAt hg_deriv (neg_ne_zero.mpr (by positivity)) hn_lim
    hg_diff_lim).trans_eq (congrArg 𝓝 (by field_simp [hn0.ne', h1n0.ne']; ring))
/-- First-order `1 / z` asymptotic expansion for any convergent family of positive roots of
`boseStirlingTheta z (n z) = θ` at fixed `0 < θ`. -/
theorem tendsto_mul_sub_boseEinsteinDist_of_boseStirlingTheta {θ : ℝ} (hθ : 0 < θ)
    {n : ℝ → ℝ} (hroot : ∀ᶠ z : ℝ in atTop, 0 < n z ∧ boseStirlingTheta z (n z) = θ)
    (hn_lim : Tendsto n atTop (𝓝 (boseEinsteinDist θ))) :
    Tendsto (fun z : ℝ ↦ z * (n z - boseEinsteinDist θ)) atTop
      (𝓝 (-(1 + 2 * boseEinsteinDist θ) / 2)) :=
  tendsto_mul_sub_boseEinsteinDist_of_residual hθ hn_lim
    ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (hroot.mono fun z ⟨_, hz⟩ ↦ by dsimp only; rw [hz, sub_self, mul_zero]))
private theorem log_one_add_div_sandwiched {θ δ : ℝ} (hθ : 0 < θ) (hδ0 : 0 < δ)
    (hδn : δ < boseEinsteinDist θ) :
    θ < log ((1 + (boseEinsteinDist θ - δ)) / (boseEinsteinDist θ - δ)) ∧
      log ((1 + (boseEinsteinDist θ + δ)) / (boseEinsteinDist θ + δ)) < θ := by
  have hn0 := boseEinsteinDist_pos hθ; have hlog := log_one_add_div_boseEinsteinDist hθ
  have hanti (a b : ℝ) (ha : 0 < a) (hab : a < b) : log ((1 + b) / b) < log ((1 + a) / a) :=
    log_lt_log (div_pos (by linarith) (ha.trans hab))
      ((div_lt_div_iff₀ (ha.trans hab) ha).mpr (by nlinarith))
  exact ⟨hlog.symm.trans_lt (hanti _ _ (by linarith) (sub_lt_self _ hδ0)),
    (hanti _ _ hn0 (lt_add_of_pos_right _ hδ0)).trans_eq hlog⟩
/-- For every `0 < θ`, there exists a family of positive roots of `boseStirlingTheta z (n z) = θ`
converging to `boseEinsteinDist θ` as `z → +∞`. -/
theorem exists_root_boseStirlingTheta_tendsto {θ : ℝ} (hθ : 0 < θ) :
    ∃ n : ℝ → ℝ, (∀ᶠ z : ℝ in atTop, 0 < n z ∧ boseStirlingTheta z (n z) = θ) ∧
      Tendsto n atTop (𝓝 (boseEinsteinDist θ)) := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have hivt (δ : ℝ) (hδ0 : 0 < δ) (hδn : δ < n0) :
      ∀ᶠ z : ℝ in atTop, ∃ x ∈ Icc (n0 - δ) (n0 + δ), 0 < x ∧ boseStirlingTheta z x = θ := by
    have hsw := log_one_add_div_sandwiched hθ hδ0 hδn
    filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_boseStirlingTheta_z_atTop
      (by linarith : 0 < n0 - δ)).eventually (eventually_gt_nhds hsw.1),
      (tendsto_boseStirlingTheta_z_atTop (by linarith : 0 < n0 + δ)).eventually
        (eventually_lt_nhds hsw.2)] with z hz1 hz_lo hz_hi
    obtain ⟨x, hx, hr⟩ := intermediate_value_Icc' (by linarith : n0 - δ ≤ n0 + δ)
      ((continuousOn_boseStirlingTheta hz1).mono fun _ h ↦ lt_of_lt_of_le (by linarith) h.1)
      ⟨hz_hi.le, hz_lo.le⟩
    exact ⟨x, hx, by linarith [hx.1], hr⟩
  let S (z : ℝ) : Set ℝ :=
    {δ : ℝ | 0 < δ ∧ ∃ x ∈ Icc (n0 - δ) (n0 + δ), 0 < x ∧ boseStirlingTheta z x = θ}
  let d (z : ℝ) : ℝ := sInf (S z)
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ := min (ε / 2) (n0 / 2); have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hn0)
    filter_upwards [hivt δ hδ ((min_le_right _ _).trans_lt (half_lt_self hn0))] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sInf_nonneg (s := S z) fun _ h ↦ h.1.le)]
    exact (csInf_le (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow (S z)) ⟨hδ, hz⟩).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  let Q (z x : ℝ) : Prop := 0 < x ∧ boseStirlingTheta z x = θ ∧ |x - n0| ≤ d z + 1 / z
  have hex : ∀ᶠ z : ℝ in atTop, ∃ x : ℝ, Q z x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hivt (n0 / 2) (half_pos hn0) (half_lt_self hn0)] with z hz0 hne
    by_contra h
    have hle := le_csInf (s := S z) ⟨n0 / 2, half_pos hn0, hne⟩ fun δ ⟨_, x, hx, hx0, hxq⟩ ↦
      not_lt.mp fun hδ ↦
        h ⟨x, hx0, hxq, (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hδ.le⟩
    linarith [one_div_pos.mpr hz0]
  classical
  let n : ℝ → ℝ := fun z ↦ if h : ∃ x, Q z x then Classical.choose h else 0
  have hn : ∀ᶠ z : ℝ in atTop, Q z (n z) :=
    hex.mono fun z hz ↦ by dsimp only [n]; split_ifs; exact Classical.choose_spec hz
  refine ⟨n, hn.mono fun z hz ↦ ⟨hz.1, hz.2.1⟩, ?_⟩
  simpa [n0] using (squeeze_zero_norm' (hn.mono fun z hz ↦ hz.2.2) (by
    simpa using hd_lim.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id))).add
    (tendsto_const_nhds (x := n0))

/-! ### Exact Gamma-function weight, entropy, equilibrium equation, and cutoff -/

/-- Gamma-function Bose statistical weight `ΔΓ = Γ(z + N) / (Γ(N + 1) Γ(z))`. -/
noncomputable def boseGammaWeight (z N : ℝ) : ℝ := Gamma (z + N) / (Gamma (N + 1) * Gamma z)
/-- Definitional equality for `boseGammaWeight`. -/
theorem boseGammaWeight_def :
    boseGammaWeight = fun z N ↦ Gamma (z + N) / (Gamma (N + 1) * Gamma z) := by rfl
/-- Applied formula for `boseGammaWeight`. -/
@[simp] theorem boseGammaWeight_apply (z N : ℝ) :
    boseGammaWeight z N = Gamma (z + N) / (Gamma (N + 1) * Gamma z) := by rfl
/-- On natural numbers `z, N` with `1 ≤ z`, `boseGammaWeight` equals `boseStatWeight`. -/
theorem boseGammaWeight_natCast {z N : ℕ} (hz : 1 ≤ z) :
    boseGammaWeight z N = (boseStatWeight z N : ℝ) := by
  rw [boseGammaWeight_apply, show (z : ℝ) + N = ((z + N - 1 : ℕ) : ℝ) + 1 by exact_mod_cast
      (by omega : z + N = z + N - 1 + 1), show (z : ℝ) = ((z - 1 : ℕ) : ℝ) + 1 by exact_mod_cast
      (Nat.sub_add_cancel hz).symm, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    Gamma_nat_eq_factorial, ← boseStatWeight_mul_fact hz]
  field_simp [(by positivity : (N ! : ℝ) ≠ 0), (by positivity : ((z - 1)! : ℝ) ≠ 0)]
/-- Exact Gamma-function single-level Bose entropy. -/
noncomputable def boseGammaEntropy (z n : ℝ) : ℝ :=
  log (Gamma (z * n + z)) - log (Gamma (z * n + 1)) - log (Gamma z)
/-- Definitional equality for `boseGammaEntropy`. -/
theorem boseGammaEntropy_def : boseGammaEntropy = fun z n ↦
    log (Gamma (z * n + z)) - log (Gamma (z * n + 1)) - log (Gamma z) := by rfl
/-- Applied formula for `boseGammaEntropy`. -/
@[simp] theorem boseGammaEntropy_apply (z n : ℝ) : boseGammaEntropy z n =
    log (Gamma (z * n + z)) - log (Gamma (z * n + 1)) - log (Gamma z) := by rfl
/-- An empty level (`n = 0`) has zero exact Gamma-function Bose entropy. -/
theorem boseGammaEntropy_zero (z : ℝ) : boseGammaEntropy z 0 = 0 := by simp
/-- A nondegenerate level (`z = 1`) has zero exact Gamma-function Bose entropy. -/
theorem boseGammaEntropy_one_left (n : ℝ) : boseGammaEntropy 1 n = 0 := by simp
/-- Relates `boseGammaEntropy z n` to `ln (boseGammaWeight z (z * n))` for `0 < z` and
`0 ≤ n`. -/
theorem boseGammaEntropy_eq_log_boseGammaWeight {z n : ℝ} (hz : 0 < z) (hn : 0 ≤ n) :
    boseGammaEntropy z n = log (boseGammaWeight z (z * n)) := by
  have hg1 := (Gamma_pos_of_pos (by nlinarith : 0 < z * n + z)).ne'
  have hg2 := (Gamma_pos_of_pos (by nlinarith : 0 < z * n + 1)).ne'
  rw [boseGammaEntropy_apply, boseGammaWeight_apply, add_comm z (z * n),
    log_div hg1 (mul_ne_zero hg2 (Gamma_pos_of_pos hz).ne'),
    log_mul hg2 (Gamma_pos_of_pos hz).ne']; ring
/-- On rational occupations `N / z` with `1 ≤ z`, `boseGammaEntropy` equals
`boseCombinatorialEntropy z N`. -/
theorem boseGammaEntropy_natCast_div {z N : ℕ} (hz : 1 ≤ z) :
    boseGammaEntropy z ((N : ℝ) / z) = boseCombinatorialEntropy z N := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  rw [boseGammaEntropy_eq_log_boseGammaWeight hz0 (by positivity), mul_div_cancel₀ _ hz0.ne',
    boseGammaWeight_natCast hz, boseCombinatorialEntropy_apply, ← boseStatWeight_apply]
/-- Left-hand side of the exact digamma Bose equilibrium equation. -/
noncomputable def boseGammaTheta (z n : ℝ) : ℝ := digamma (z * n + z) - digamma (z * n + 1)
/-- Definitional equality for `boseGammaTheta`. -/
theorem boseGammaTheta_def :
    boseGammaTheta = fun z n ↦ digamma (z * n + z) - digamma (z * n + 1) := by rfl
/-- Applied formula for `boseGammaTheta`. -/
@[simp] theorem boseGammaTheta_apply (z n : ℝ) :
    boseGammaTheta z n = digamma (z * n + z) - digamma (z * n + 1) := by rfl
/-- Upper cutoff `θ_max(z) = ψ(z) - ψ(1)` of the exact Bose distribution. -/
noncomputable def boseThetaMax (z : ℝ) : ℝ := digamma z - digamma 1
/-- Definitional equality for `boseThetaMax`. -/
theorem boseThetaMax_def : boseThetaMax = fun z ↦ digamma z - digamma 1 := by rfl
/-- Applied formula for `boseThetaMax`. -/
@[simp] theorem boseThetaMax_apply (z : ℝ) : boseThetaMax z = digamma z - digamma 1 := by rfl
/-- At unit degeneracy (`z = 1`), the cutoff `boseThetaMax 1` vanishes. -/
theorem boseThetaMax_one : boseThetaMax 1 = 0 := by simp
/-- Strict positivity of `boseThetaMax z` for `1 < z`. -/
theorem boseThetaMax_pos {z : ℝ} (hz : 1 < z) : 0 < boseThetaMax z :=
  sub_pos.mpr (strictMonoOn_digamma zero_lt_one (by linarith : (0 : ℝ) < z) hz)
/-- Harmonic sum formula `∑ k ∈ Icc 1 (z - 1), k⁻¹` for `boseThetaMax z` when `z : ℕ`
satisfies `2 ≤ z`. -/
theorem boseThetaMax_nat {z : ℕ} (hz : 2 ≤ z) :
    boseThetaMax z = ∑ k ∈ Finset.Icc 1 (z - 1), (k : ℝ)⁻¹ := by
  rw [boseThetaMax_apply, digamma_nat (by omega), digamma_one_eq]; ring
/-- Divergence `boseThetaMax z → +∞` as `z → +∞`. -/
theorem tendsto_boseThetaMax_atTop : Tendsto boseThetaMax atTop atTop :=
  (tendsto_digamma_atTop.atTop_add (tendsto_const_nhds (x := -digamma 1))).congr fun z ↦ by
    rw [boseThetaMax_apply, sub_eq_add_neg]
/-- For every integer degeneracy `2 ≤ z`, `boseApproxDist z` remains strictly positive at
the exact cutoff `boseThetaMax z`. -/
theorem boseApproxDist_boseThetaMax_pos {z : ℕ} (hz : 2 ≤ z) :
    0 < boseApproxDist z (boseThetaMax z) := by
  have hlog_step {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 2 * x < log (1 + x) - log (1 - x) := by
    let f : ℝ → ℝ := fun t ↦ log (1 + t) - log (1 - t) - 2 * t
    have hd (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := by
      refine (((((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)).fun_sub
        (((hasDerivAt_const t 1).fun_sub (hasDerivAt_id t)).log (by dsimp; linarith))).fun_sub
        ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
      simp only [id_eq]; field_simp [(by linarith : 1 + t ≠ 0), (by linarith : 1 - t ≠ 0),
        (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring
    have h0x := strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (fun t ht ↦ (hd t ht.1 (ht.2.trans_lt hx1)).continuousAt.continuousWithinAt) (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hd t ht.1.le (ht.2.trans hx1)).deriv]
        exact div_pos (mul_pos zero_lt_two (sq_pos_of_pos ht.1))
          (by nlinarith [ht.1, ht.2.trans hx1]))
      (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le) hx0
    simp only [f, add_zero, sub_zero, log_one, mul_zero] at h0x; linarith
  have hlt_log : ∀ m : ℕ, 2 ≤ m → boseThetaMax m < log (2 * (m : ℝ) - 1) := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      rw [boseThetaMax_nat le_rfl]; norm_num; rw [lt_log_iff_exp_lt (by norm_num)]
      linarith [exp_one_lt_d9]
    | succ k hk ih =>
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hstep := hlog_step (by positivity : 0 < 1 / (2 * (k : ℝ)))
        ((div_lt_one (by linarith)).mpr (by linarith))
      rw [show 1 + 1 / (2 * (k : ℝ)) = (2 * k + 1) / (2 * k) by field_simp,
        show 1 - 1 / (2 * (k : ℝ)) = (2 * k - 1) / (2 * k) by field_simp,
        log_div (by linarith) (by linarith), log_div (by linarith) (by linarith),
        sub_sub_sub_cancel_right] at hstep
      rw [Nat.cast_add_one, boseThetaMax_apply, digamma_add_one (by linarith), add_sub_right_comm,
        ← boseThetaMax_apply, show 2 * ((k : ℝ) + 1) - 1 = 2 * k + 1 by ring]
      linarith [show 2 * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) by field_simp]
  have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hexp_pos := sub_pos.mpr (one_lt_exp_iff.mpr (boseThetaMax_pos (by linarith)))
  rw [boseApproxDist_apply, sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [(exp_lt_exp.mpr (hlt_log z hz)).trans_eq (exp_log (by linarith)),
    inv_pos.mpr hexp_pos, mul_inv_cancel₀ hexp_pos.ne']
/-- Boundary value `boseGammaTheta z 0 = boseThetaMax z` at zero occupation. -/
theorem boseGammaTheta_zero (z : ℝ) : boseGammaTheta z 0 = boseThetaMax z := by simp
/-- At unit degeneracy (`z = 1`), `boseGammaTheta 1 n` vanishes identically. -/
theorem boseGammaTheta_one_left (n : ℝ) : boseGammaTheta 1 n = 0 := by simp
/-- Strict positivity of `boseGammaTheta z n` for `1 < z` and `0 ≤ n`. -/
theorem boseGammaTheta_pos {z n : ℝ} (hz : 1 < z) (hn : 0 ≤ n) : 0 < boseGammaTheta z n :=
  sub_pos.mpr (strictMonoOn_digamma (by nlinarith : (0 : ℝ) < z * n + 1)
    (by nlinarith : (0 : ℝ) < z * n + z) (by linarith))
/-- Finite rational sum representation of `boseGammaTheta z n` for integer degeneracy
`2 ≤ z` and `0 ≤ n`. -/
theorem boseGammaTheta_nat {z : ℕ} (hz : 2 ≤ z) {n : ℝ} (hn : 0 ≤ n) :
    boseGammaTheta z n = ∑ k ∈ Finset.Icc 1 (z - 1), 1 / ((z : ℝ) * n + z - k) := by
  rw [boseGammaTheta_apply, digamma_add_nat_eq_sum (by nlinarith : -1 < (z : ℝ) * n)
    (by omega : 1 ≤ z), show (z : ℝ) * n + 1 = 1 + (z : ℝ) * n by ring, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.cast_sub (le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le z 1))]; ring_nf
/-- Derivative of `boseGammaEntropy z` at `0 ≤ n` equals `z * boseGammaTheta z n` for
`0 < z`. -/
theorem hasDerivAt_boseGammaEntropy {z n : ℝ} (hz : 0 < z) (hn : 0 ≤ n) :
    HasDerivAt (boseGammaEntropy z) (z * boseGammaTheta z n) n := by
  convert (((hasDerivAt_log_gamma_of_pos (by nlinarith : 0 < z * n + z)).comp n
    (hasDerivAt_linear z z n)).fun_sub ((hasDerivAt_log_gamma_of_pos
    (by nlinarith : 0 < z * n + 1)).comp n (hasDerivAt_linear z 1 n))).sub_const
    (log (Gamma z)) using 1
  · ext m; simp [boseGammaEntropy_apply]
  · rw [boseGammaTheta_apply]; ring
/-- Derivative of the single-level exact Bose Lagrangian at `0 ≤ n` for `0 < z`. -/
theorem hasDerivAt_boseGammaLagrangian {z α β ε n : ℝ} (hz : 0 < z) (hn : 0 ≤ n) :
    HasDerivAt (fun m : ℝ ↦ boseGammaEntropy z m - α * (z * m) - β * (ε * z * m))
      (z * (boseGammaTheta z n - (α + β * ε))) n := by
  simpa [mul_sub] using hasDerivAt_lagrangian (hasDerivAt_boseGammaEntropy hz hn)
/-- Derivative of `boseGammaTheta z` in terms of trigamma at `0 ≤ n` for `0 < z`. -/
theorem hasDerivAt_boseGammaTheta {z n : ℝ} (hz : 0 < z) (hn : 0 ≤ n) :
    HasDerivAt (boseGammaTheta z)
      (z * (polygamma 1 (z * n + z) - polygamma 1 (z * n + 1))) n := by
  convert ((hasDerivAt_digamma_of_pos (by nlinarith : 0 < z * n + z)).comp n
    (hasDerivAt_linear z z n)).fun_sub ((hasDerivAt_digamma_of_pos
    (by nlinarith : 0 < z * n + 1)).comp n (hasDerivAt_linear z 1 n)) using 1
  · ext m; simp [boseGammaTheta_apply]
  · ring
/-- Continuity of `boseGammaTheta z` on `[0, ∞)` for `0 < z`. -/
theorem continuousOn_boseGammaTheta {z : ℝ} (hz : 0 < z) :
    ContinuousOn (boseGammaTheta z) (Ici 0) := fun _ (hn : 0 ≤ _) ↦
  (hasDerivAt_boseGammaTheta hz hn).continuousAt.continuousWithinAt
/-- Strict monotonicity (decreasing) of `boseGammaTheta z` on `[0, ∞)` for `1 < z`. -/
theorem strictAntiOn_boseGammaTheta {z : ℝ} (hz : 1 < z) :
    StrictAntiOn (boseGammaTheta z) (Ici 0) := by
  have hz0 : 0 < z := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (continuousOn_boseGammaTheta hz0) fun n hn ↦ ?_
  rw [interior_Ici, mem_Ioi] at hn; rw [(hasDerivAt_boseGammaTheta hz0 hn.le).deriv]
  exact mul_neg_of_pos_of_neg hz0 (sub_neg.mpr (strictAntiOn_trigamma_Ioi
    (by nlinarith : (0 : ℝ) < z * n + 1) (by nlinarith : (0 : ℝ) < z * n + z) (by linarith)))
/-- Asymptotic limit `boseGammaTheta z n → 0` as `n → +∞` for `0 < z`. -/
theorem tendsto_boseGammaTheta_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (boseGammaTheta z) atTop (𝓝 0) := by
  have hratio : Tendsto (fun n : ℝ ↦ log ((z * n + z) / (z * n + 1))) atTop (𝓝 0) := by
    simpa [log_one, Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp
      ((tendsto_linear_ratio z z (d := 1) hz.ne').trans_eq (congrArg 𝓝 (div_self hz.ne')))
  have hdig (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℝ ↦ digamma (z * n + c) - log (z * n + c)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun n _ ↦ by
        dsimp only [id_eq]; rw [Real.norm_eq_abs]; exact abs_digamma_sub_log_le (by nlinarith))
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_id.const_mul_atTop hz).atTop_add (tendsto_const_nhds (x := c))))
  exact ((((hdig z hz).sub (hdig 1 one_pos)).add (hratio.congr' ((eventually_gt_atTop
    (0 : ℝ)).mono fun n _ ↦ log_div (by nlinarith) (by nlinarith)))).congr fun n ↦ by
    rw [boseGammaTheta_apply]; ring).trans_eq (by simp)
/-- Strict concavity of `boseGammaEntropy z` on `[0, ∞)` for `1 < z`. -/
theorem strictConcaveOn_boseGammaEntropy {z : ℝ} (hz : 1 < z) :
    StrictConcaveOn ℝ (Ici 0) (boseGammaEntropy z) := by
  have hz0 : 0 < z := by linarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) (fun _ hn ↦
    (hasDerivAt_boseGammaEntropy hz0 hn).continuousAt.continuousWithinAt)
    fun n₁ hn₁ n₂ hn₂ hlt ↦ ?_
  rw [(hasDerivAt_boseGammaEntropy hz0 (interior_subset hn₁)).deriv,
    (hasDerivAt_boseGammaEntropy hz0 (interior_subset hn₂)).deriv]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_boseGammaTheta hz (interior_subset hn₁) (interior_subset hn₂) hlt) hz0
/-- Strict monotonicity (increasing) of `boseGammaEntropy z` on `[0, ∞)` for `1 < z`. -/
theorem strictMonoOn_boseGammaEntropy {z : ℝ} (hz : 1 < z) :
    StrictMonoOn (boseGammaEntropy z) (Ici 0) := by
  have hz0 : 0 < z := by linarith
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun _ hn ↦
    (hasDerivAt_boseGammaEntropy hz0 hn).continuousAt.continuousWithinAt) fun n hn ↦ ?_
  rw [(hasDerivAt_boseGammaEntropy hz0 (interior_subset hn)).deriv]
  exact mul_pos hz0 (boseGammaTheta_pos hz (interior_subset hn))
/-- Strict positivity of `boseGammaEntropy z n` for `1 < z` and `0 < n`. -/
theorem boseGammaEntropy_pos {z n : ℝ} (hz : 1 < z) (hn : 0 < n) : 0 < boseGammaEntropy z n := by
  simpa [boseGammaEntropy_zero] using
    strictMonoOn_boseGammaEntropy hz (mem_Ici.mpr le_rfl) hn.le hn

/-! ### Exact Bose distribution and asymptotics -/

/-- Existence of a positive root `n > 0` to `boseGammaTheta z n = θ` when `1 < z` and
`0 < θ < boseThetaMax z`. -/
theorem exists_boseGammaTheta_eq {z θ : ℝ} (hz : 1 < z) (hθ0 : 0 < θ)
    (hθm : θ < boseThetaMax z) : ∃ n ∈ Ioi (0 : ℝ), boseGammaTheta z n = θ := by
  obtain ⟨b, hb_lt, hb0⟩ := (((tendsto_boseGammaTheta_atTop (z := z) (by linarith)).eventually
    (eventually_lt_nhds hθ0)).and (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨n, hn, hroot⟩ := intermediate_value_Icc' hb0.le ((continuousOn_boseGammaTheta
    (z := z) (by linarith)).mono fun _ h ↦ h.1) ⟨hb_lt.le, (boseGammaTheta_zero z).symm ▸ hθm.le⟩
  exact ⟨n, lt_of_le_of_ne hn.1 fun h ↦
    hθm.ne (by rw [← h, boseGammaTheta_zero] at hroot; exact hroot.symm), hroot⟩
/-- Exact Bose distribution `n(z, θ)`: unique maximizer of `boseGammaEntropy z n - θ * z * n`
on `[0, ∞)` (`0` outside `1 < z` and `0 < θ < θ_max(z)`). -/
noncomputable def boseExactDist (z θ : ℝ) : ℝ :=
  sSup {n : ℝ | 1 < z ∧ 0 < θ ∧ θ < boseThetaMax z ∧ 0 < n ∧ boseGammaTheta z n = θ}
/-- Definitional equality for `boseExactDist`. -/
theorem boseExactDist_def : boseExactDist = fun z θ ↦
    sSup {n : ℝ | 1 < z ∧ 0 < θ ∧ θ < boseThetaMax z ∧ 0 < n ∧ boseGammaTheta z n = θ} := by rfl
/-- Applied formula for `boseExactDist`. -/
theorem boseExactDist_apply (z θ : ℝ) : boseExactDist z θ =
    sSup {n : ℝ | 1 < z ∧ 0 < θ ∧ θ < boseThetaMax z ∧ 0 < n ∧ boseGammaTheta z n = θ} := by rfl
private theorem boseExactDist_eq_of_root {z θ n : ℝ} (hz : 1 < z) (hθ0 : 0 < θ)
    (hθm : θ < boseThetaMax z) (hn0 : 0 < n) (hn_eq : boseGammaTheta z n = θ) :
    boseExactDist z θ = n := by
  rw [boseExactDist_apply, show {m : ℝ | 1 < z ∧ 0 < θ ∧ θ < boseThetaMax z ∧ 0 < m ∧
      boseGammaTheta z m = θ} = {n} from Set.ext fun m ↦ ⟨fun ⟨_, _, _, hm0, hme⟩ ↦
    (strictAntiOn_boseGammaTheta hz).injOn hm0.le hn0.le (hme.trans hn_eq.symm),
    fun hm ↦ by rw [mem_singleton_iff.mp hm]; exact ⟨hz, hθ0, hθm, hn0, hn_eq⟩⟩, csSup_singleton]
private theorem boseExactDist_eq_zero_of_not {z θ : ℝ}
    (h : ¬(1 < z ∧ 0 < θ ∧ θ < boseThetaMax z)) : boseExactDist z θ = 0 := by
  rw [boseExactDist_apply, show {n : ℝ | 1 < z ∧ 0 < θ ∧ θ < boseThetaMax z ∧ 0 < n ∧
    boseGammaTheta z n = θ} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2, h3, _⟩ ↦
      h ⟨h1, h2, h3⟩, Real.sSup_empty]
/-- Nonnegativity of `boseExactDist z θ` for all `z, θ : ℝ`. -/
theorem boseExactDist_nonneg (z θ : ℝ) : 0 ≤ boseExactDist z θ :=
  Real.sSup_nonneg fun _ hm ↦ hm.2.2.2.1.le
/-- Vanishing of `boseExactDist z θ` whenever `z ≤ 1`. -/
theorem boseExactDist_eq_zero_of_le_one {z : ℝ} (hz : z ≤ 1) (θ : ℝ) : boseExactDist z θ = 0 :=
  boseExactDist_eq_zero_of_not fun h ↦ absurd h.1 (not_lt_of_ge hz)
/-- Vanishing of `boseExactDist z θ` whenever `θ ≤ 0`. -/
theorem boseExactDist_eq_zero_of_nonpos (z : ℝ) {θ : ℝ} (hθ : θ ≤ 0) : boseExactDist z θ = 0 :=
  boseExactDist_eq_zero_of_not fun h ↦ absurd h.2.1 (not_lt_of_ge hθ)
/-- Vanishing of `boseExactDist z θ` when `boseThetaMax z ≤ θ`. -/
theorem boseExactDist_eq_zero_of_boseThetaMax_le (z : ℝ) {θ : ℝ} (hθ : boseThetaMax z ≤ θ) :
    boseExactDist z θ = 0 := boseExactDist_eq_zero_of_not fun h ↦ absurd h.2.2 (not_lt_of_ge hθ)
/-- For `1 < z`, `boseExactDist z θ` is strictly positive iff `0 < θ` and
`θ < boseThetaMax z`. -/
theorem boseExactDist_pos_iff {z θ : ℝ} (hz : 1 < z) :
    0 < boseExactDist z θ ↔ 0 < θ ∧ θ < boseThetaMax z := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ lt_irrefl (0 : ℝ) ?_, fun ⟨hθ0, hθm⟩ ↦ ?_⟩
  · rwa [boseExactDist_eq_zero_of_not fun h ↦ hnot ⟨h.2.1, h.2.2⟩] at hpos
  · obtain ⟨n, hn0, hn_eq⟩ := exists_boseGammaTheta_eq hz hθ0 hθm
    rwa [boseExactDist_eq_of_root hz hθ0 hθm hn0 hn_eq]
/-- For `1 < z`, `boseExactDist z θ` vanishes iff `θ ≤ 0` or `boseThetaMax z ≤ θ`. -/
theorem boseExactDist_eq_zero_iff {z θ : ℝ} (hz : 1 < z) :
    boseExactDist z θ = 0 ↔ θ ≤ 0 ∨ boseThetaMax z ≤ θ := by
  rw [← not_iff_not, not_or, not_le, not_le, ← boseExactDist_pos_iff hz]
  exact ⟨fun h ↦ lt_of_le_of_ne (boseExactDist_nonneg z θ) (Ne.symm h), ne_of_gt⟩
/-- Right-inverse identity `boseGammaTheta z (boseExactDist z θ) = θ` for `1 < z` and
`0 < θ < boseThetaMax z`. -/
theorem boseGammaTheta_boseExactDist {z θ : ℝ} (hz : 1 < z) (hθ0 : 0 < θ)
    (hθm : θ < boseThetaMax z) : boseGammaTheta z (boseExactDist z θ) = θ := by
  obtain ⟨n, hn0, hn_eq⟩ := exists_boseGammaTheta_eq hz hθ0 hθm
  rwa [boseExactDist_eq_of_root hz hθ0 hθm hn0 hn_eq]
/-- Left-inverse identity `boseExactDist z (boseGammaTheta z n) = n` for `1 < z` and
`0 ≤ n`. -/
theorem boseExactDist_boseGammaTheta {z n : ℝ} (hz : 1 < z) (hn : 0 ≤ n) :
    boseExactDist z (boseGammaTheta z n) = n := by
  rcases eq_or_lt_of_le hn with rfl | hn0
  · rw [boseGammaTheta_zero, boseExactDist_eq_zero_of_boseThetaMax_le z le_rfl]
  · exact boseExactDist_eq_of_root hz (boseGammaTheta_pos hz hn) ((boseGammaTheta_zero z).symm ▸
      strictAntiOn_boseGammaTheta hz (mem_Ici.mpr le_rfl) hn hn0) hn0 rfl
private theorem boseExactDist_lt_of_gt {z θ m : ℝ} (hz : 1 < z) (hm : 0 < m)
    (hlt : boseGammaTheta z m < θ) : boseExactDist z θ < m := by
  by_cases h : 0 < θ ∧ θ < boseThetaMax z
  · by_contra hge
    linarith [(strictAntiOn_boseGammaTheta hz).antitoneOn hm.le (boseExactDist_nonneg z θ)
      (not_lt.mp hge), boseGammaTheta_boseExactDist hz h.1 h.2]
  · rwa [boseExactDist_eq_zero_of_not fun hx ↦ h ⟨hx.2.1, hx.2.2⟩]
private theorem lt_boseExactDist_of_lt {z θ m : ℝ} (hz : 1 < z) (hθ : 0 < θ) (hm : 0 ≤ m)
    (hlt : θ < boseGammaTheta z m) : m < boseExactDist z θ := by
  have hθm : θ < boseThetaMax z := hlt.trans_le <| (boseGammaTheta_zero z).symm ▸
    (strictAntiOn_boseGammaTheta hz).antitoneOn (mem_Ici.mpr le_rfl) hm hm
  by_contra hle
  linarith [(strictAntiOn_boseGammaTheta hz).antitoneOn (boseExactDist_nonneg z θ) hm
    (not_lt.mp hle), boseGammaTheta_boseExactDist hz hθ hθm]
private theorem boseExactDist_strictMax {z θ n : ℝ} (hz : 1 < z) (hθ : 0 < θ)
    (hn : 0 ≤ n) (hne : n ≠ boseExactDist z θ) :
    boseGammaEntropy z n - θ * z * n <
      boseGammaEntropy z (boseExactDist z θ) - θ * z * boseExactDist z θ := by
  have hz0 : 0 < z := by linarith
  let L : ℝ → ℝ := fun m ↦ boseGammaEntropy z m - θ * z * m
  have hL_der (m : ℝ) (hm : 0 ≤ m) : HasDerivAt L (z * (boseGammaTheta z m - θ)) m := by
    convert (hasDerivAt_boseGammaEntropy hz0 hm).fun_sub
      (by simpa using (hasDerivAt_id m).const_mul (θ * z)) using 1; ring
  let nS : ℝ := boseExactDist z θ; have hnS : 0 ≤ nS := boseExactDist_nonneg z θ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hθeq := boseGammaTheta_boseExactDist hz hθ
      ((boseExactDist_pos_iff hz).mp (lt_of_le_of_lt hn hlt)).2
    refine (strictMonoOn_of_deriv_pos (convex_Icc n nS) (fun m hm ↦
      (hL_der m (hn.trans hm.1)).continuousAt.continuousWithinAt) fun x hx ↦ ?_)
      (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    rw [interior_Icc] at hx; rw [(hL_der x (hn.trans hx.1.le)).deriv]
    exact mul_pos hz0
      (sub_pos.mpr (hθeq ▸ strictAntiOn_boseGammaTheta hz (hn.trans hx.1.le) hnS hx.2))
  · refine (strictAntiOn_of_deriv_neg (convex_Icc nS n) (fun m hm ↦
      (hL_der m (hnS.trans hm.1)).continuousAt.continuousWithinAt) fun x hx ↦ ?_)
      (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    rw [interior_Icc] at hx; rw [(hL_der x (hnS.trans hx.1.le)).deriv]
    refine mul_neg_of_pos_of_neg hz0 (sub_neg.mpr ?_)
    by_cases hθm : θ < boseThetaMax z
    · exact (boseGammaTheta_boseExactDist hz hθ hθm) ▸
        strictAntiOn_boseGammaTheta hz hnS (hnS.trans hx.1.le) hx.1
    · exact ((boseGammaTheta_zero z).symm ▸ strictAntiOn_boseGammaTheta hz (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (hnS.trans hx.1.le)) (hnS.trans_lt hx.1)).trans_le (le_of_not_gt hθm)
/-- Global optimality: for `1 < z` and `0 < θ`, `boseExactDist z θ` maximizes
`boseGammaEntropy z n - θ * z * n` over `n ∈ [0, ∞)`. -/
theorem boseExactDist_isMaxOn {z θ : ℝ} (hz : 1 < z) (hθ : 0 < θ) :
    IsMaxOn (fun n : ℝ ↦ boseGammaEntropy z n - θ * z * n) (Ici 0) (boseExactDist z θ) :=
  fun n hn ↦ (eq_or_ne n (boseExactDist z θ)).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ (boseExactDist_strictMax hz hθ hn h).le
/-- Uniqueness of the global maximizer of `boseGammaEntropy z m - θ * z * m` on `[0, ∞)`
for `1 < z` and `0 < θ`. -/
theorem boseExactDist_unique_max {z θ n : ℝ} (hz : 1 < z) (hθ : 0 < θ) (hn : 0 ≤ n)
    (hmax : IsMaxOn (fun m : ℝ ↦ boseGammaEntropy z m - θ * z * m) (Ici 0) n) :
    n = boseExactDist z θ :=
  by_contra fun hne ↦ not_lt_of_ge (hmax (boseExactDist_nonneg z θ))
    (boseExactDist_strictMax hz hθ hn hne)
/-- Strict monotonicity (decreasing) of `boseExactDist z` on `(0, boseThetaMax z]` for
`1 < z`. -/
theorem strictAntiOn_boseExactDist {z : ℝ} (hz : 1 < z) :
    StrictAntiOn (boseExactDist z) (Ioc 0 (boseThetaMax z)) := by
  intro θ₁ ⟨hθ₁0, _⟩ θ₂ ⟨hθ₂0, hθ₂m⟩ hlt
  rcases eq_or_lt_of_le hθ₂m with rfl | hθ₂lt
  · rw [boseExactDist_eq_zero_of_boseThetaMax_le z le_rfl]
    exact (boseExactDist_pos_iff hz).mpr ⟨hθ₁0, hlt⟩
  · have h := (strictAntiOn_boseGammaTheta hz).lt_iff_gt
      (boseExactDist_nonneg z θ₁) (boseExactDist_nonneg z θ₂)
    rw [boseGammaTheta_boseExactDist hz hθ₁0 (hlt.trans hθ₂lt),
      boseGammaTheta_boseExactDist hz hθ₂0 hθ₂lt] at h; exact h.mp hlt
/-- Monotonicity (nonincreasing) of `boseExactDist z` on `(0, ∞)` for `1 < z`. -/
theorem antitoneOn_boseExactDist {z : ℝ} (hz : 1 < z) : AntitoneOn (boseExactDist z) (Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  by_cases h1 : θ₁ < boseThetaMax z
  · by_cases h2 : θ₂ ≤ boseThetaMax z
    · exact (strictAntiOn_boseExactDist hz).antitoneOn ⟨hθ₁, h1.le⟩ ⟨hθ₂, h2⟩ hle
    · rw [boseExactDist_eq_zero_of_boseThetaMax_le z (le_of_not_ge h2)]
      exact boseExactDist_nonneg z θ₁
  · rw [boseExactDist_eq_zero_of_boseThetaMax_le z (le_of_not_gt h1),
      boseExactDist_eq_zero_of_boseThetaMax_le z ((le_of_not_gt h1).trans hle)]
/-- Continuity of `boseExactDist z` on `(0, ∞)` for every `z : ℝ`. -/
theorem continuousOn_boseExactDist (z : ℝ) : ContinuousOn (boseExactDist z) (Ioi 0) := by
  by_cases hz : 1 < z
  · intro θ (hθ : 0 < θ); rw [Metric.continuousWithinAt_iff]; intro ε hε
    let n : ℝ := boseExactDist z θ; have hn : 0 ≤ n := boseExactDist_nonneg z θ
    have hθ_lo : boseGammaTheta z (n + ε) < θ := (strictAntiOn_boseGammaTheta hz hn
      (mem_Ici.mpr (by linarith : 0 ≤ n + ε)) (by linarith)).trans_le <| by
        by_cases hm : θ < boseThetaMax z
        · exact (boseGammaTheta_boseExactDist hz hθ hm).le
        · rw [show n = 0 from boseExactDist_eq_zero_of_boseThetaMax_le z (le_of_not_gt hm),
            boseGammaTheta_zero]; exact le_of_not_gt hm
    let δ₁ : ℝ := θ - boseGammaTheta z (n + ε)
    by_cases hn0 : n = 0
    · refine ⟨δ₁, sub_pos.mpr hθ_lo, fun θ' _ hd ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd ⊢
      have hub : boseExactDist z θ' < n + ε := boseExactDist_lt_of_gt hz (by linarith) (by linarith)
      exact ⟨by linarith [boseExactDist_nonneg z θ'], by linarith⟩
    · have hn_pos : 0 < n := lt_of_le_of_ne hn (Ne.symm hn0)
      let ε' : ℝ := min ε (n / 2)
      have hε'n : 0 < n - ε' := by linarith [min_le_right ε (n / 2)]
      have hθ_hi : θ < boseGammaTheta z (n - ε') :=
        (boseGammaTheta_boseExactDist hz hθ ((boseExactDist_pos_iff hz).mp hn_pos).2) ▸
          strictAntiOn_boseGammaTheta hz hε'n.le hn (by linarith [lt_min hε (half_pos hn_pos)])
      refine ⟨min δ₁ (boseGammaTheta z (n - ε') - θ),
        lt_min (sub_pos.mpr hθ_lo) (sub_pos.mpr hθ_hi), fun θ' hθ' hd ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd ⊢
      have h1 := min_le_left δ₁ (boseGammaTheta z (n - ε') - θ)
      have h2 := min_le_right δ₁ (boseGammaTheta z (n - ε') - θ)
      have hlb : n - ε' < boseExactDist z θ' := lt_boseExactDist_of_lt hz hθ' hε'n.le (by linarith)
      have hub : boseExactDist z θ' < n + ε := boseExactDist_lt_of_gt hz (by linarith) (by linarith)
      exact ⟨by linarith [min_le_left ε (n / 2)], by linarith⟩
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 0)).congr
      fun θ _ ↦ boseExactDist_eq_zero_of_le_one (le_of_not_gt hz) θ
/-- Divergence `boseExactDist z θ → +∞` as `θ → 0⁺` for `1 < z`. -/
theorem tendsto_boseExactDist_nhdsWithin_zero {z : ℝ} (hz : 1 < z) :
    Tendsto (boseExactDist z) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  have hM' : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [Ioo_mem_nhdsGT (boseGammaTheta_pos hz hM'.le)] with θ ⟨hθ0, hθM'⟩
  exact (le_max_left M 1).trans (lt_boseExactDist_of_lt hz hθ0 hM'.le hθM').le
/-- Explicit `4 / (z * n)^2` error bound between `boseGammaTheta` and `boseStirlingTheta`
for `1 ≤ z` and `0 < n`. -/
theorem abs_boseGammaTheta_sub_boseStirlingTheta_le {z n : ℝ} (hz : 1 ≤ z) (hn : 0 < n) :
    |boseGammaTheta z n - boseStirlingTheta z n| ≤ 4 / (z * n) ^ 2 := by
  have hzn : 0 < z * n := by positivity
  have htop : 0 < z + z * n - 1 := by nlinarith
  rw [show boseGammaTheta z n - boseStirlingTheta z n =
    (digamma (z + z * n - 1 + 1) - (log (z + z * n - 1) + 1 / (2 * (z + z * n - 1)))) -
    (digamma (z * n + 1) - (log (z * n) + 1 / (2 * (z * n)))) by
      rw [boseGammaTheta_apply, boseStirlingTheta_apply, log_div htop.ne' hzn.ne',
        show z + z * n - 1 + 1 = z * n + z by ring]
      field_simp [(by linarith : (0 : ℝ) < z).ne', hn.ne', htop.ne']; ring]
  exact (abs_sub _ _).trans ((add_le_add ((abs_digamma_add_one_sub_log_sub_inv_two_mul_le
    htop).trans (show 2 / (z + z * n - 1) ^ 2 ≤ 2 / (z * n) ^ 2 by gcongr; linarith))
    (abs_digamma_add_one_sub_log_sub_inv_two_mul_le hzn)).trans_eq (by ring))
private theorem abs_gamma_stirling_theta_of_half {n0 z u : ℝ} (hn0 : 0 < n0) (hz : 1 ≤ z)
    (hu : n0 / 2 < u) : |boseGammaTheta z u - boseStirlingTheta z u| ≤ 16 / n0 ^ 2 / z ^ 2 :=
  (abs_boseGammaTheta_sub_boseStirlingTheta_le hz ((half_pos hn0).trans hu)).trans
    ((div_le_div_of_nonneg_left zero_le_four (by positivity)
      (show (z * (n0 / 2)) ^ 2 ≤ (z * u) ^ 2 by gcongr)).trans_eq (by ring))
/-- Large-occupation limit `n * boseGammaTheta z n → (z - 1) / z` as `n → +∞` for
`0 < z`. -/
theorem tendsto_mul_boseGammaTheta_atTop {z : ℝ} (hz : 0 < z) :
    Tendsto (fun n : ℝ ↦ n * boseGammaTheta z n) atTop (𝓝 ((z - 1) / z)) := by
  have hdig (c : ℝ) (hc : 0 < c) : Tendsto (fun n : ℝ ↦
      n * (digamma (z * n + c) - (log (z * n + c) - 1 / (2 * (z * n + c))))) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
      exact (mul_le_mul_of_nonneg_left
        ((abs_digamma_sub_log_add_inv_two_mul_le (by nlinarith)).trans
          (show 2 / (z * n + c) ^ 2 ≤ 2 / (z * n) ^ 2 by gcongr; linarith)) hn.le).trans_eq
        (by dsimp [id_eq]; field_simp [hz.ne', hn.ne']))
      ((tendsto_const_nhds (x := 2 / z ^ 2)).div_atTop tendsto_id)
  have h3 : Tendsto (fun n : ℝ ↦ n * (1 / (2 * (z * n + 1)) - 1 / (2 * (z * n + z))))
      atTop (𝓝 0) :=
    (((tendsto_linear_ratio 1 0 (c := 2 * z) (d := 2) (by positivity)).sub
      (tendsto_linear_ratio 1 0 (c := 2 * z) (d := 2 * z) (by positivity))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun n _ ↦ by
        field_simp [(by nlinarith : (2 * z) * n + 2 ≠ 0),
          (by nlinarith : (2 * z) * n + 2 * z ≠ 0),
          (by nlinarith : z * n + 1 ≠ 0), (by nlinarith : z * n + z ≠ 0)]; ring)).trans_eq
      (by simp [sub_self])
  have hlog : Tendsto (fun n : ℝ ↦ n * (log (z * n + z) - log (z * n + 1)))
      atTop (𝓝 ((z - 1) / z)) := by
    have hnu : Tendsto (fun n : ℝ ↦ n * ((z - 1) / (z * n + 1))) atTop (𝓝 ((z - 1) / z)) := by
      simpa using (tendsto_linear_ratio (z - 1) 0 (c := z) (d := 1) hz.ne').congr fun n ↦ by ring
    refine (tendsto_mul_log_one_add ((tendsto_const_nhds (x := z - 1)).div_atTop
      ((tendsto_id.const_mul_atTop hz).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))) hnu).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun n _ ↦ by
        have h1 : 0 < z * n + 1 := by nlinarith
        dsimp only [id_eq]; rw [show 1 + (z - 1) / (z * n + 1) = (z * n + z) / (z * n + 1) by
          field_simp [h1.ne']; ring, log_div (by nlinarith : 0 < z * n + z).ne' h1.ne'])
  exact (((((hdig z hz).sub (hdig 1 one_pos)).add h3).add hlog).congr fun n ↦ by
    rw [boseGammaTheta_apply]; ring).trans_eq (by simp)
/-- Small-parameter pole scaling `θ * boseExactDist z θ → (z - 1) / z` as `θ → 0⁺` for
`1 < z`. -/
theorem tendsto_mul_boseExactDist_nhdsWithin_zero {z : ℝ} (hz : 1 < z) :
    Tendsto (fun θ : ℝ ↦ θ * boseExactDist z θ) (𝓝[>] 0) (𝓝 ((z - 1) / z)) :=
  ((tendsto_mul_boseGammaTheta_atTop (by linarith)).comp
    (tendsto_boseExactDist_nhdsWithin_zero hz)).congr'
    (Filter.Eventually.mono (Ioo_mem_nhdsGT (boseThetaMax_pos hz)) fun θ ⟨hθ0, hθm⟩ ↦ by
      dsimp only [Function.comp_apply]; rw [boseGammaTheta_boseExactDist hz hθ0 hθm, mul_comm])
/-- Explicit Binet error bound between `boseGammaEntropy z n` and
`boseStirlingEntropy z n` for `1 < z` and `0 < n`. -/
theorem abs_boseGammaEntropy_sub_boseStirlingEntropy_le {z n : ℝ} (hz : 1 < z) (hn : 0 < n) :
    |boseGammaEntropy z n - boseStirlingEntropy z n| ≤
      (1 / 12) * (1 / (z + z * n - 1) + 1 / (z * n) + 1 / (z - 1)) := by
  rw [boseGammaEntropy_apply, boseStirlingEntropy_eq_stirling hz hn,
    show z * n + z = z + z * n - 1 + 1 by ring, show Gamma z = Gamma (z - 1 + 1) by ring_nf,
    show (1 / 12 : ℝ) * (1 / (z + z * n - 1) + 1 / (z * n) + 1 / (z - 1)) =
      1 / (12 * (z + z * n - 1)) + 1 / (12 * (z * n)) + 1 / (12 * (z - 1)) by
        field_simp [(by nlinarith : z + z * n - 1 ≠ 0), (by positivity : z * n ≠ 0),
          (by linarith : z - 1 ≠ 0)], abs_le]
  have b1 := log_gamma_add_one_sub_stirling_bounds (by nlinarith : 0 < z + z * n - 1)
  have b2 := log_gamma_add_one_sub_stirling_bounds (by positivity : 0 < z * n)
  have b3 := log_gamma_add_one_sub_stirling_bounds (by linarith : 0 < z - 1)
  exact ⟨by linarith, by linarith⟩
/-- For fixed `0 < n`, `boseGammaEntropy z n - boseStirlingEntropy z n = O(1 / z)` as
`z → +∞`. -/
theorem boseGammaEntropy_sub_boseStirlingEntropy_isBigO {n : ℝ} (hn : 0 < n) :
    (fun z : ℝ ↦ boseGammaEntropy z n - boseStirlingEntropy z n) =O[atTop]
      fun z : ℝ ↦ (1 : ℝ) / z :=
  Asymptotics.IsBigO.of_bound ((4 + 1 / n) / 12) ((eventually_ge_atTop (2 : ℝ)).mono fun z hz ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / z)]
    exact (abs_boseGammaEntropy_sub_boseStirlingEntropy_le (by linarith : 1 < z) hn).trans
      (by linarith [show 1 / (z - 1) ≤ 2 / z from (div_le_div_iff₀ (by linarith)
        (by linarith)).mpr (by nlinarith), show 1 / (z + z * n - 1) ≤ 2 / z from
        (div_le_div_iff₀ (by nlinarith) (by linarith)).mpr (by nlinarith),
        show (1 / 12) * (2 / z + 1 / (z * n) + 2 / z) = (4 + 1 / n) / 12 * (1 / z) by ring]))
/-- For fixed `0 < n`, `boseGammaTheta z n - boseStirlingTheta z n = O(1 / z^2)` as
`z → +∞`. -/
theorem boseGammaTheta_sub_boseStirlingTheta_isBigO {n : ℝ} (hn : 0 < n) :
    (fun z : ℝ ↦ boseGammaTheta z n - boseStirlingTheta z n) =O[atTop]
      fun z : ℝ ↦ (1 : ℝ) / z ^ 2 :=
  Asymptotics.IsBigO.of_bound (4 / n ^ 2) ((eventually_ge_atTop (1 : ℝ)).mono fun z hz ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / z ^ 2)]
    exact (abs_boseGammaTheta_sub_boseStirlingTheta_le hz hn).trans_eq (by ring))
/-- For fixed `0 < θ`, `boseGammaTheta z (boseApproxDist z θ) - θ = O(1 / z^2)` as
`z → +∞`. -/
theorem boseGammaTheta_boseApproxDist_sub_isBigO {θ : ℝ} (hθ : 0 < θ) :
    (fun z : ℝ ↦ boseGammaTheta z (boseApproxDist z θ) - θ) =O[atTop]
      fun z : ℝ ↦ (1 : ℝ) / z ^ 2 := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have hlim : Tendsto (fun z : ℝ ↦ boseApproxDist z θ) atTop (𝓝 n0) := by
    simpa [boseApproxDist_apply, boseEinsteinDist_apply, n0] using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := 1 + 2 * n0)).div_atTop
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  have hdiff : (fun z : ℝ ↦ boseGammaTheta z (boseApproxDist z θ) -
      boseStirlingTheta z (boseApproxDist z θ)) =O[atTop] fun z : ℝ ↦ (1 : ℝ) / z ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (16 / n0 ^ 2) ((eventually_ge_atTop (1 : ℝ)).and
      (hlim.eventually (eventually_gt_nhds (half_lt_self hn0))) |>.mono fun z ⟨hz, hnz⟩ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / z ^ 2)]
    exact (abs_gamma_stirling_theta_of_half hn0 hz hnz).trans_eq (by ring)
  simpa using hdiff.add (boseStirlingTheta_boseApproxDist_sub_isBigO hθ)
/-- Large-degeneracy convergence `boseExactDist z θ → boseEinsteinDist θ` as `z → +∞` for
`0 < θ`. -/
theorem tendsto_boseExactDist_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun z : ℝ ↦ boseExactDist z θ) atTop (𝓝 (boseEinsteinDist θ)) := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have hm_lim (m : ℝ) (hm : 0 < m) :
      Tendsto (fun z : ℝ ↦ boseGammaTheta z m) atTop (𝓝 (log ((1 + m) / m))) := by
    simpa using ((boseGammaTheta_sub_boseStirlingTheta_isBigO hm).trans_tendsto
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).add (tendsto_boseStirlingTheta_z_atTop hm)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (n0 / 2); have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos hn0)
  have hδ_le : δ ≤ n0 / 2 := min_le_right _ _
  have hsw := log_one_add_div_sandwiched hθ hδ0 (by linarith)
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_boseThetaMax_atTop.eventually_gt_atTop θ,
    (hm_lim (n0 - δ) (by linarith)).eventually (eventually_gt_nhds hsw.1),
    (hm_lim (n0 + δ) (by linarith)).eventually (eventually_lt_nhds hsw.2)]
    with z hz1 _ hz_lo hz_hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [lt_boseExactDist_of_lt hz1 hθ (by linarith) hz_lo,
    min_le_left (ε / 2) (n0 / 2), half_lt_self hε],
    by linarith [boseExactDist_lt_of_gt hz1 (by linarith) hz_hi,
      min_le_left (ε / 2) (n0 / 2), half_lt_self hε]⟩
/-- First-order `1 / z` asymptotic expansion of `boseExactDist z θ` around
`boseEinsteinDist θ` as `z → +∞` for `0 < θ`. -/
theorem tendsto_mul_boseExactDist_sub_boseEinsteinDist_atTop {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun z : ℝ ↦ z * (boseExactDist z θ - boseEinsteinDist θ)) atTop
      (𝓝 (-(1 + 2 * boseEinsteinDist θ) / 2)) := by
  let n0 : ℝ := boseEinsteinDist θ; have hn0 : 0 < n0 := boseEinsteinDist_pos hθ
  have hlim := tendsto_boseExactDist_atTop hθ
  refine tendsto_mul_sub_boseEinsteinDist_of_residual hθ hlim (squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := 16 / n0 ^ 2)).div_atTop tendsto_id))
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_boseThetaMax_atTop.eventually_gt_atTop θ,
    hlim.eventually (eventually_gt_nhds (half_lt_self hn0))] with z hz1 hθm hnz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_one.trans hz1)]
  nth_rw 2 [← boseGammaTheta_boseExactDist hz1 hθ hθm]; rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (abs_gamma_stirling_theta_of_half hn0 hz1.le hnz)
    (zero_lt_one.trans hz1).le).trans_eq
    (by dsimp [id_eq]; field_simp [(zero_lt_one.trans hz1).ne', hn0.ne'])

end Papers.arxiv_2311_03003
