module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangxin Qian, Jun Zhao, "User Association
   and Resource Allocation in Large Language Model Based Mobile Edge Computing System over 6G
   Wireless Communications", arXiv:2310.17872 (v3), https://arxiv.org/abs/2310.17872v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticTransform
public import Papers.arxiv_2310_17872.AoPart2Concavity
public import Papers.arxiv_2310_17872.SystemModel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Optimization Part 2: Quadratic-Transform Fractional Programming

This module formalizes the fractional-programming reformulation of Section III-B in
`arXiv:2310.17872v3` (Qian and Zhao, 2023), covering:

1. Fractional-programming numerators `χ_1`, `χ_2`, the AO Part 2 objective `aoPart2Objective`,
   and its exact equality with `dinkelbachObjective` under `\sum_m x_{n,m} = 1`.
2. The literal quadratic-transform surrogate `aoPart2SurrogateObj` from eq. (`\ref{fp_trans_prob}`)
   and Problem (`\ref{prob9}`), its global minorization, exact tightness when all numerators are
   strictly positive, joint concavity, and the general multi-server counterexample
   `aoPart2SurrogateObj_lt_aoPart2Objective_of_two_servers` showing that for `M ≥ 2` and `y > 0`,
   the literal surrogate is strictly below the true objective for every choice of positive weights
   `z1, z2` (because inactive pairs `x_{n,m} = 0` carry a strictly positive penalty
   `1 / (4 r^2 z) > 0`), together with `aoPart2SurrogateObj_lt_aoPart2Objective_of_boundary_offload`
   showing the same strict gap whenever any user `n₀` chooses a boundary offloading ratio
   `φ_{n₀} ∈ {0, 1}` (even when `M = 1`).
3. The sharp repaired active-pair surrogate `aoPart2ActiveSurrogateObj`, which omits zero-numerator
   terms (`x_{n,m} φ_n = 0` or `x_{n,m} (1 - φ_n) = 0`), achieves global minorization, exact
   optimal-weight tightness for every `IsFeasiblePositiveRates` allocation (all `N, M` and all
   `φ_n ∈ [0, 1]`), joint concavity on `PositiveResourceDomain` and `IsFeasibleAoPart2`, and
   non-vacuous monotone ascent across one AO Part 2 update step under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_17872.fpNumerator1`, `Papers.arxiv_2310_17872.fpNumerator2`,
  `Papers.arxiv_2310_17872.energyT2_eq_fpNumerator1_div_uplinkRate`,
  `Papers.arxiv_2310_17872.energyT4_eq_fpNumerator2_div_downlinkRate`,
  `Papers.arxiv_2310_17872.aoPart2Objective`,
  `Papers.arxiv_2310_17872.aoPart2Objective_eq_dinkelbachObjective`.
- `Papers.arxiv_2310_17872.aoPart2SurrogateObj`,
  `Papers.arxiv_2310_17872.fpOptWeight1`, `Papers.arxiv_2310_17872.fpOptWeight2`,
  `Papers.arxiv_2310_17872.aoPart2SurrogateObj_le_aoPart2Objective`,
  `Papers.arxiv_2310_17872.aoPart2SurrogateObj_eq_aoPart2Objective_opt`,
  `Papers.arxiv_2310_17872.aoPart2SurrogateObj_lt_aoPart2Objective_of_two_servers`,
  `Papers.arxiv_2310_17872.aoPart2SurrogateObj_lt_aoPart2Objective_of_boundary_offload`,
  `Papers.arxiv_2310_17872.concaveOn_aoPart2SurrogateObj`.
- `Papers.arxiv_2310_17872.aoPart2ActiveSurrogateObj`,
  `Papers.arxiv_2310_17872.aoPart2ActiveSurrogateObj_le_aoPart2Objective`,
  `Papers.arxiv_2310_17872.aoPart2ActiveSurrogateObj_eq_aoPart2Objective_opt`,
  `Papers.arxiv_2310_17872.aoPart2ActiveSurrogateObj_eq_aoPart2Objective_iff`,
  `Papers.arxiv_2310_17872.concaveOn_aoPart2ActiveSurrogateObj`,
  `Papers.arxiv_2310_17872.concaveOn_aoPart2ActiveSurrogateObj_feasible`,
  `Papers.arxiv_2310_17872.aoPart2_iteration_monotone`.

## Source correspondence

- Section III-B, numerators `χ_1, χ_2` (`main.tex` line 326),
  Problem (`\ref{prob8}`) (`main.tex` lines 331–335), auxiliary weights and transformed objective
  eq. (`\ref{fp_trans_prob}`) (`main.tex` lines 336–339), and Problem (`\ref{prob9}`)
  (`main.tex` lines 340–346) in `main.tex` (`arXiv:2310.17872v3`).
-/

public section

namespace Papers.arxiv_2310_17872

/-! ### Fractional Programming Numerators and AO Part 2 Objective -/

/-- Uplink fractional-programming numerator `χ_1(p_n) := p_n x_{n,m} φ_n d_n ω_b`. -/
noncomputable def fpNumerator1 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.userPower n * a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth

/-- Unapplied definitional equation for `fpNumerator1`. -/
lemma fpNumerator1_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    fpNumerator1 P a = fun n m ↦
      a.userPower n * a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth := by rfl

/-- Evaluation lemma for `fpNumerator1`. -/
@[simp] lemma fpNumerator1_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    fpNumerator1 P a n m =
      a.userPower n * a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth := by rfl

/-- Downlink fractional-programming numerator
`χ_2(p_{n,m}) := p_{n,m} x_{n,m} (1 - φ_n) d_n ω_b`. -/
noncomputable def fpNumerator2 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  a.serverPower n m * a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth

/-- Unapplied definitional equation for `fpNumerator2`. -/
lemma fpNumerator2_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    fpNumerator2 P a = fun n m ↦
      a.serverPower n m * a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth := by rfl

/-- Evaluation lemma for `fpNumerator2`. -/
@[simp] lemma fpNumerator2_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    fpNumerator2 P a n m =
      a.serverPower n m * a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth := by rfl

/-- Nonnegativity of `fpNumerator1` under nonnegative power, association, and offloading ratio. -/
theorem fpNumerator1_nonneg {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (hpu : 0 ≤ a.userPower n)
    (hx : 0 ≤ a.assoc n m) (hφ : 0 ≤ a.offload n) : 0 ≤ fpNumerator1 P a n m := by
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hd0 := hd n; rw [fpNumerator1_apply]; positivity

/-- Nonnegativity of `fpNumerator2` under nonnegative server power, association, and `φ_n ≤ 1`. -/
theorem fpNumerator2_nonneg {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (hps : 0 ≤ a.serverPower n m)
    (hx : 0 ≤ a.assoc n m) (hφ : a.offload n ≤ 1) : 0 ≤ fpNumerator2 P a n m := by
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hd0 := hd n; have hφ1 : 0 ≤ 1 - a.offload n := by linarith
  rw [fpNumerator2_apply]; positivity

/-- Uplink transmission energy `E^{(t_2)}_{n,m}` expressed as `χ_1(p_n) / r_{n,m}`. -/
theorem energyT2_eq_fpNumerator1_div_uplinkRate {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) (n : Fin N) (m : Fin M) :
    energyT2 P a n m = fpNumerator1 P a n m / uplinkRate P a n m := by
  rw [energyT2_apply, timeT2_apply, fpNumerator1_apply]; ring

/-- Downlink transmission energy `E^{(t_4)}_{n,m}` expressed as `χ_2(p_{n,m}) / r_{m,n}`. -/
theorem energyT4_eq_fpNumerator2_div_downlinkRate {N M : ℕ} (P : SystemParams N M)
    (a : Allocation N M) (n : Fin N) (m : Fin M) :
    energyT4 P a n m = fpNumerator2 P a n m / downlinkRate P a n m := by
  rw [energyT4_apply, timeT4_apply, fpNumerator2_apply]; ring

/-- Objective function of the AO Part 2 continuous resource optimization subproblem. -/
noncomputable def aoPart2Objective {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) : ℝ :=
  aoPart2ConcavePart P y a - y * P.energyWeight *
    ∑ n, ∑ m, (fpNumerator1 P a n m / uplinkRate P a n m +
      fpNumerator2 P a n m / downlinkRate P a n m)

/-- Unapplied definitional equation for `aoPart2Objective`. -/
lemma aoPart2Objective_def {N M : ℕ} (P : SystemParams N M) (y : ℝ) :
    aoPart2Objective P y = fun a : Allocation N M ↦
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m, (fpNumerator1 P a n m / uplinkRate P a n m +
          fpNumerator2 P a n m / downlinkRate P a n m) := by rfl

/-- Evaluation lemma for `aoPart2Objective`. -/
@[simp] lemma aoPart2Objective_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) :
    aoPart2Objective P y a =
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m, (fpNumerator1 P a n m / uplinkRate P a n m +
          fpNumerator2 P a n m / downlinkRate P a n m) := by rfl

/-- Exact equality between `aoPart2Objective` and `dinkelbachObjective` when
`∑ m, x_{n,m} = 1` for every user `n`. -/
theorem aoPart2Objective_eq_dinkelbachObjective {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M) (hsum : ∀ n, ∑ m, a.assoc n m = 1) :
    aoPart2Objective P y a = dinkelbachObjective P y a := by
  have he1 : ∑ n : Fin N, ∑ m : Fin M, a.assoc n m * energyT1 P a n =
      ∑ n : Fin N, energyT1 P a n :=
    Finset.sum_congr rfl fun n _ ↦ by rw [← Finset.sum_mul, hsum n, one_mul]
  rw [aoPart2Objective_apply, aoPart2ConcavePart_apply, dinkelbachObjective_apply, ← he1]
  have hterm : ∀ n m,
      a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (userEnergyAssigned P a n m + serverEnergy P a n m) =
      a.assoc n m * serviceScore P a n m -
        y * P.energyWeight * (a.assoc n m * energyT1 P a n) -
        y * P.energyWeight * energyT3 P a n m -
        y * P.energyWeight *
          (fpNumerator1 P a n m / uplinkRate P a n m +
            fpNumerator2 P a n m / downlinkRate P a n m) := by
    intro n m
    rw [userEnergyAssigned_apply, serverEnergy_apply,
      energyT2_eq_fpNumerator1_div_uplinkRate, energyT4_eq_fpNumerator2_div_downlinkRate]
    ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-! ### Literal Quadratic-Transform Surrogate and Multi-Server Strict-Gap Counterexample -/

/-- Literal fractional-programming surrogate objective formulated via
`Optimization.quadraticTransformTerm` summed over all pairs `(n, m)`. -/
noncomputable def aoPart2SurrogateObj {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) (a : Allocation N M) : ℝ :=
  aoPart2ConcavePart P y a - y * P.energyWeight *
    ∑ n, ∑ m,
      (Optimization.quadraticTransformTerm (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
       Optimization.quadraticTransformTerm (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m))

/-- Unapplied definitional equation for `aoPart2SurrogateObj`. -/
lemma aoPart2SurrogateObj_def {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) :
    aoPart2SurrogateObj P y z1 z2 = fun a : Allocation N M ↦
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m,
          (Optimization.quadraticTransformTerm
              (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
           Optimization.quadraticTransformTerm
              (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m)) := by rfl

/-- Evaluation lemma for `aoPart2SurrogateObj`. -/
@[simp] lemma aoPart2SurrogateObj_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) (a : Allocation N M) :
    aoPart2SurrogateObj P y z1 z2 a =
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m,
          (Optimization.quadraticTransformTerm
              (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
           Optimization.quadraticTransformTerm
              (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m)) := by rfl

/-- Optimal uplink quadratic-transform multiplier `z_{1,n,m} = 1 / (2 χ_1(p_n) r_{n,m})`. -/
noncomputable def fpOptWeight1 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  1 / (2 * fpNumerator1 P a n m * uplinkRate P a n m)

/-- Unapplied definitional equation for `fpOptWeight1`. -/
lemma fpOptWeight1_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    fpOptWeight1 P a = fun n m ↦ 1 / (2 * fpNumerator1 P a n m * uplinkRate P a n m) := by rfl

/-- Evaluation lemma for `fpOptWeight1`. -/
@[simp] lemma fpOptWeight1_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    fpOptWeight1 P a n m = 1 / (2 * fpNumerator1 P a n m * uplinkRate P a n m) := by rfl

/-- Optimal downlink quadratic-transform multiplier `z_{2,n,m} = 1 / (2 χ_2(p_{n,m}) r_{m,n})`. -/
noncomputable def fpOptWeight2 {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) : ℝ :=
  1 / (2 * fpNumerator2 P a n m * downlinkRate P a n m)

/-- Unapplied definitional equation for `fpOptWeight2`. -/
lemma fpOptWeight2_def {N M : ℕ} (P : SystemParams N M) (a : Allocation N M) :
    fpOptWeight2 P a = fun n m ↦ 1 / (2 * fpNumerator2 P a n m * downlinkRate P a n m) := by rfl

/-- Evaluation lemma for `fpOptWeight2`. -/
@[simp] lemma fpOptWeight2_apply {N M : ℕ} (P : SystemParams N M) (a : Allocation N M)
    (n : Fin N) (m : Fin M) :
    fpOptWeight2 P a n m = 1 / (2 * fpNumerator2 P a n m * downlinkRate P a n m) := by rfl

/-- Positivity of `fpOptWeight1` when `χ_1(p_n) > 0` and `r_{n,m} > 0`. -/
theorem fpOptWeight1_pos {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hχ1 : 0 < fpNumerator1 P a n m)
    (hr1 : 0 < uplinkRate P a n m) : 0 < fpOptWeight1 P a n m := by
  rw [fpOptWeight1_apply]; positivity

/-- Positivity of `fpOptWeight2` when `χ_2(p_{n,m}) > 0` and `r_{m,n} > 0`. -/
theorem fpOptWeight2_pos {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hχ2 : 0 < fpNumerator2 P a n m)
    (hr2 : 0 < downlinkRate P a n m) : 0 < fpOptWeight2 P a n m := by
  rw [fpOptWeight2_apply]; positivity

/-- Global lower bound: `aoPart2SurrogateObj` minorizes `aoPart2Objective` for all `z1, z2 > 0`. -/
theorem aoPart2SurrogateObj_le_aoPart2Objective {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {y : ℝ} (hy : 0 ≤ y) {a : Allocation N M}
    (hbw : ∀ n m, 0 < a.bandwidth n m) (hpu : ∀ n, 0 < a.userPower n)
    (hps : ∀ n m, 0 < a.serverPower n m)
    {z1 z2 : Fin N → Fin M → ℝ} (hz1 : ∀ n m, 0 < z1 n m) (hz2 : ∀ n m, 0 < z2 n m) :
    aoPart2SurrogateObj P y z1 z2 a ≤ aoPart2Objective P y a := by
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  rw [aoPart2SurrogateObj_apply, aoPart2Objective_apply]
  have hsum_le : ∑ n : Fin N, ∑ m : Fin M,
      (fpNumerator1 P a n m / uplinkRate P a n m +
        fpNumerator2 P a n m / downlinkRate P a n m) ≤
      ∑ n : Fin N, ∑ m : Fin M,
        (Optimization.quadraticTransformTerm (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
         Optimization.quadraticTransformTerm (fpNumerator2 P a n m)
           (downlinkRate P a n m) (z2 n m)) :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ add_le_add
      (Optimization.div_le_quadraticTransformTerm
        (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)) (hz1 n m))
      (Optimization.div_le_quadraticTransformTerm
        (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)) (hz2 n m))
  have hye : 0 ≤ y * P.energyWeight := by positivity
  nlinarith

/-- Exact tightness of the literal surrogate when every pair has strictly positive numerators
`χ_1, χ_2 > 0` and strictly positive transmission rates `r_{n,m}, r_{m,n} > 0`. -/
theorem aoPart2SurrogateObj_eq_aoPart2Objective_opt {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (a : Allocation N M)
    (hχ1 : ∀ n m, 0 < fpNumerator1 P a n m) (hχ2 : ∀ n m, 0 < fpNumerator2 P a n m)
    (hr1 : ∀ n m, 0 < uplinkRate P a n m) (hr2 : ∀ n m, 0 < downlinkRate P a n m) :
    aoPart2SurrogateObj P y (fpOptWeight1 P a) (fpOptWeight2 P a) a =
      aoPart2Objective P y a := by
  rw [aoPart2SurrogateObj_apply, aoPart2Objective_apply]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [fpOptWeight1_apply, fpOptWeight2_apply,
    ← Optimization.div_eq_quadraticTransformTerm_opt (hχ1 n m) (hr1 n m),
    ← Optimization.div_eq_quadraticTransformTerm_opt (hχ2 n m) (hr2 n m)]

/-- General multi-server strict-gap counterexample for the literal quadratic-transform surrogate:
whenever `N ≥ 1`, `M ≥ 2`, and `y > 0`, every feasible positive-rate allocation has an unassigned
pair `(n₀, m₀)` with `x_{n₀,m₀} = 0`, where `χ_1 = 0` contributes a strictly positive surrogate
penalty `1 / (4 r_{n₀,m₀}^2 z_{1,n₀,m₀}) > 0`, so `aoPart2SurrogateObj < aoPart2Objective` for
every choice of positive weights `z1, z2`. -/
theorem aoPart2SurrogateObj_lt_aoPart2Objective_of_two_servers {N M : ℕ} [NeZero N]
    (hM : 2 ≤ M) {P : SystemParams N M} (hP : P.Valid) {y : ℝ} (hy : 0 < y)
    {a : Allocation N M} (ha : IsFeasiblePositiveRates P a)
    {z1 z2 : Fin N → Fin M → ℝ} (hz1 : ∀ n m, 0 < z1 n m) (hz2 : ∀ n m, 0 < z2 n m) :
    aoPart2SurrogateObj P y z1 z2 a < aoPart2Objective P y a := by
  obtain ⟨ha1, hbw, hpu, hps, _, _⟩ := ha
  obtain ⟨hx01, hxsum, _, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  let n₀ : Fin N := 0
  have hex : ∃ m₀ : Fin M, a.assoc n₀ m₀ = 0 := by
    by_contra! hall
    have hone : ∀ m : Fin M, a.assoc n₀ m = 1 := fun m ↦ (hx01 n₀ m).resolve_left (hall m)
    have hsumM : ∑ m : Fin M, a.assoc n₀ m = (M : ℝ) := by simp [hone]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith [hxsum n₀]
  obtain ⟨m₀, hm₀⟩ := hex
  have hle : ∀ n m,
      fpNumerator1 P a n m / uplinkRate P a n m +
        fpNumerator2 P a n m / downlinkRate P a n m ≤
      Optimization.quadraticTransformTerm (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
        Optimization.quadraticTransformTerm
          (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m) := fun n m ↦
    add_le_add
      (Optimization.div_le_quadraticTransformTerm
        (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)) (hz1 n m))
      (Optimization.div_le_quadraticTransformTerm
        (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)) (hz2 n m))
  have hlt0 :
      fpNumerator1 P a n₀ m₀ / uplinkRate P a n₀ m₀ +
        fpNumerator2 P a n₀ m₀ / downlinkRate P a n₀ m₀ <
      Optimization.quadraticTransformTerm
          (fpNumerator1 P a n₀ m₀) (uplinkRate P a n₀ m₀) (z1 n₀ m₀) +
        Optimization.quadraticTransformTerm
          (fpNumerator2 P a n₀ m₀) (downlinkRate P a n₀ m₀) (z2 n₀ m₀) := by
    have hnum1 : fpNumerator1 P a n₀ m₀ = 0 := by rw [fpNumerator1_apply, hm₀]; ring
    have hr1 : 0 < uplinkRate P a n₀ m₀ := uplinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hpu n₀)
    have hlt1 : fpNumerator1 P a n₀ m₀ / uplinkRate P a n₀ m₀ <
        Optimization.quadraticTransformTerm
          (fpNumerator1 P a n₀ m₀) (uplinkRate P a n₀ m₀) (z1 n₀ m₀) := by
      rw [Optimization.quadraticTransformTerm_apply, hnum1, zero_div, zero_pow two_ne_zero,
        zero_mul, zero_add]
      have hz10 := hz1 n₀ m₀; positivity
    have hle2 := Optimization.div_le_quadraticTransformTerm (a := fpNumerator2 P a n₀ m₀)
      (downlinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hps n₀ m₀)) (hz2 n₀ m₀)
    linarith
  have hrow_lt := Finset.sum_lt_sum (fun m _ ↦ hle n₀ m) ⟨m₀, Finset.mem_univ m₀, hlt0⟩
  have hsum_lt := Finset.sum_lt_sum (fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hle n m)
    ⟨n₀, Finset.mem_univ n₀, hrow_lt⟩
  rw [aoPart2SurrogateObj_apply, aoPart2Objective_apply]
  have hye : 0 < y * P.energyWeight := by positivity
  nlinarith

/-- Boundary-offloading strict-gap theorem for the literal quadratic-transform surrogate: whenever
`M ≥ 1`, `y > 0`, and some user `n₀` chooses a boundary offloading ratio `φ_{n₀} ∈ {0, 1}`, either
`χ_1 = 0` or `χ_2 = 0` on `(n₀, 0)` and contributes a strictly positive surrogate penalty
`1 / (4 r^2 z) > 0`, so `aoPart2SurrogateObj < aoPart2Objective` for all `z1, z2 > 0` (even for
`M = 1`). -/
theorem aoPart2SurrogateObj_lt_aoPart2Objective_of_boundary_offload {N M : ℕ} [NeZero M]
    {P : SystemParams N M} (hP : P.Valid) {y : ℝ} (hy : 0 < y)
    {a : Allocation N M} (ha : IsFeasiblePositiveRates P a)
    {n₀ : Fin N} (hφ : a.offload n₀ = 0 ∨ a.offload n₀ = 1)
    {z1 z2 : Fin N → Fin M → ℝ} (hz1 : ∀ n m, 0 < z1 n m) (hz2 : ∀ n m, 0 < z2 n m) :
    aoPart2SurrogateObj P y z1 z2 a < aoPart2Objective P y a := by
  obtain ⟨_, hbw, hpu, hps, _, _⟩ := ha
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  let m₀ : Fin M := 0
  have hle : ∀ n m,
      fpNumerator1 P a n m / uplinkRate P a n m +
        fpNumerator2 P a n m / downlinkRate P a n m ≤
      Optimization.quadraticTransformTerm (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m) +
        Optimization.quadraticTransformTerm
          (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m) := fun n m ↦
    add_le_add
      (Optimization.div_le_quadraticTransformTerm
        (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)) (hz1 n m))
      (Optimization.div_le_quadraticTransformTerm
        (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)) (hz2 n m))
  have hlt0 :
      fpNumerator1 P a n₀ m₀ / uplinkRate P a n₀ m₀ +
        fpNumerator2 P a n₀ m₀ / downlinkRate P a n₀ m₀ <
      Optimization.quadraticTransformTerm
          (fpNumerator1 P a n₀ m₀) (uplinkRate P a n₀ m₀) (z1 n₀ m₀) +
        Optimization.quadraticTransformTerm
          (fpNumerator2 P a n₀ m₀) (downlinkRate P a n₀ m₀) (z2 n₀ m₀) := by
    rcases hφ with hφ0 | hφ1
    · have hnum1 : fpNumerator1 P a n₀ m₀ = 0 := by rw [fpNumerator1_apply, hφ0]; ring
      have hr1 : 0 < uplinkRate P a n₀ m₀ := uplinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hpu n₀)
      have hlt1 : fpNumerator1 P a n₀ m₀ / uplinkRate P a n₀ m₀ <
          Optimization.quadraticTransformTerm
            (fpNumerator1 P a n₀ m₀) (uplinkRate P a n₀ m₀) (z1 n₀ m₀) := by
        rw [Optimization.quadraticTransformTerm_apply, hnum1, zero_div, zero_pow two_ne_zero,
          zero_mul, zero_add]
        have hz10 := hz1 n₀ m₀; positivity
      have hle2 := Optimization.div_le_quadraticTransformTerm (a := fpNumerator2 P a n₀ m₀)
        (downlinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hps n₀ m₀)) (hz2 n₀ m₀)
      linarith
    · have hnum2 : fpNumerator2 P a n₀ m₀ = 0 := by rw [fpNumerator2_apply, hφ1]; ring
      have hr2 : 0 < downlinkRate P a n₀ m₀ :=
        downlinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hps n₀ m₀)
      have hle1 := Optimization.div_le_quadraticTransformTerm (a := fpNumerator1 P a n₀ m₀)
        (uplinkRate_pos (hg n₀ m₀) hσ (hbw n₀ m₀) (hpu n₀)) (hz1 n₀ m₀)
      have hlt2 : fpNumerator2 P a n₀ m₀ / downlinkRate P a n₀ m₀ <
          Optimization.quadraticTransformTerm
            (fpNumerator2 P a n₀ m₀) (downlinkRate P a n₀ m₀) (z2 n₀ m₀) := by
        rw [Optimization.quadraticTransformTerm_apply, hnum2, zero_div, zero_pow two_ne_zero,
          zero_mul, zero_add]
        have hz20 := hz2 n₀ m₀; positivity
      linarith
  have hrow_lt := Finset.sum_lt_sum (fun m _ ↦ hle n₀ m) ⟨m₀, Finset.mem_univ m₀, hlt0⟩
  have hsum_lt := Finset.sum_lt_sum (fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hle n m)
    ⟨n₀, Finset.mem_univ n₀, hrow_lt⟩
  rw [aoPart2SurrogateObj_apply, aoPart2Objective_apply]
  have hye : 0 < y * P.energyWeight := by positivity
  nlinarith

private def uplinkPairProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 n m, v.2.1 n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def downlinkPairProj {N M : ℕ} (n : Fin N) (m : Fin M) : ResourceVars N M →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 n m, v.2.2.1 n m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma concaveOn_comp_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {S : Set E} {T : Set F} {g : F → ℝ}
    (hS : Convex ℝ S) (hg : ConcaveOn ℝ T g) (L : E →ₗ[ℝ] F) (hmap : ∀ x ∈ S, L x ∈ T) :
    ConcaveOn ℝ S (fun x ↦ g (L x)) := by
  refine ⟨hS, fun x hx y hy u w hu hw huw ↦ ?_⟩
  dsimp only; rw [map_add, map_smul, map_smul]; exact hg.2 (hmap x hx) (hmap y hy) hu hw huw

private lemma convexOn_fpTerm1_comp {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m) {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n)
    {z : ℝ} (hz : 0 < z) (n : Fin N) (m : Fin M) :
    ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ Optimization.quadraticTransformTerm
        (fpNumerator1 P (mkAllocation x φ v) n m) (uplinkRate P (mkAllocation x φ v) n m) z) := by
  have hS := convex_positiveResourceDomain N M
  have ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  refine Optimization.convexOn_quadraticTransformTerm_comp hz ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_positiveResourceDomain_iff] at hv
    exact fpNumerator1_nonneg hP (by simpa only [mkAllocation_userPower] using le_of_lt (hv.2.1 n))
      (by simpa only [mkAllocation_assoc] using hx n m)
      (by simpa only [mkAllocation_offload] using hφ n)
  · refine ⟨hS, fun v₁ _ v₂ _ u w _ _ _ ↦ ?_⟩
    simp only [fpNumerator1_apply, mkAllocation_assoc, mkAllocation_offload, mkAllocation_userPower,
      Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith [show (u * v₁.2.1 n + w * v₂.2.1 n) * x n m * φ n * P.adapterSize n * P.bitWidth =
      u * (v₁.2.1 n * x n m * φ n * P.adapterSize n * P.bitWidth) +
      w * (v₂.2.1 n * x n m * φ n * P.adapterSize n * P.bitWidth) by ring]
  · intro v hv
    rw [mem_positiveResourceDomain_iff] at hv
    exact uplinkRate_pos (hg n m) hσ (by simpa only [mkAllocation_bandwidth] using hv.1 n m)
      (by simpa only [mkAllocation_userPower] using hv.2.1 n)
  · simpa only [uplinkRate_eq_uplinkRateOfPair, uplinkPairProj, LinearMap.coe_mk,
      AddHom.coe_mk, mkAllocation_bandwidth, mkAllocation_userPower] using
      concaveOn_comp_linear hS (concaveOn_uplinkRate hP n m) (uplinkPairProj n m)
        fun v hv ↦ by rw [mem_positiveResourceDomain_iff] at hv; exact ⟨hv.1 n m, hv.2.1 n⟩

private lemma convexOn_fpTerm2_comp {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m) {φ : Fin N → ℝ} (hφ : ∀ n, φ n ≤ 1)
    {z : ℝ} (hz : 0 < z) (n : Fin N) (m : Fin M) :
    ConvexOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ Optimization.quadraticTransformTerm
        (fpNumerator2 P (mkAllocation x φ v) n m) (downlinkRate P (mkAllocation x φ v) n m) z) := by
  have hS := convex_positiveResourceDomain N M
  have ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  refine Optimization.convexOn_quadraticTransformTerm_comp hz ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_positiveResourceDomain_iff] at hv
    exact fpNumerator2_nonneg hP
      (by simpa only [mkAllocation_serverPower] using le_of_lt (hv.2.2.1 n m))
      (by simpa only [mkAllocation_assoc] using hx n m)
      (by simpa only [mkAllocation_offload] using hφ n)
  · refine ⟨hS, fun v₁ _ v₂ _ u w _ _ _ ↦ ?_⟩
    simp only [fpNumerator2_apply, mkAllocation_assoc, mkAllocation_offload,
      mkAllocation_serverPower, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [show (u * v₁.2.2.1 n m + w * v₂.2.2.1 n m) * x n m * (1 - φ n) *
      P.adapterSize n * P.bitWidth =
      u * (v₁.2.2.1 n m * x n m * (1 - φ n) * P.adapterSize n * P.bitWidth) +
      w * (v₂.2.2.1 n m * x n m * (1 - φ n) * P.adapterSize n * P.bitWidth) by ring]
  · intro v hv
    rw [mem_positiveResourceDomain_iff] at hv
    exact downlinkRate_pos (hg n m) hσ (by simpa only [mkAllocation_bandwidth] using hv.1 n m)
      (by simpa only [mkAllocation_serverPower] using hv.2.2.1 n m)
  · simpa only [downlinkRate_eq_downlinkRateOfPair, downlinkPairProj, LinearMap.coe_mk,
      AddHom.coe_mk, mkAllocation_bandwidth, mkAllocation_serverPower] using
      concaveOn_comp_linear hS (concaveOn_downlinkRate hP n m) (downlinkPairProj n m)
        fun v hv ↦ by rw [mem_positiveResourceDomain_iff] at hv; exact ⟨hv.1 n m, hv.2.2.1 n m⟩

private lemma concaveOn_sub_doubleSum_convex {N M : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {F : E → ℝ} {G₁ G₂ : Fin N → Fin M → E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hF : ConcaveOn ℝ S F)
    (hG₁ : ∀ n m, ConvexOn ℝ S (G₁ n m)) (hG₂ : ∀ n m, ConvexOn ℝ S (G₂ n m)) :
    ConcaveOn ℝ S (fun v ↦ F v - c * ∑ n : Fin N, ∑ m : Fin M, (G₁ n m v + G₂ n m v)) := by
  refine ⟨hF.1, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
  have hFc := hF.2 hv₁ hv₂ hu hw huw
  have hsum : ∑ n : Fin N, ∑ m : Fin M, (G₁ n m (u • v₁ + w • v₂) + G₂ n m (u • v₁ + w • v₂)) ≤
      u * (∑ n : Fin N, ∑ m : Fin M, (G₁ n m v₁ + G₂ n m v₁)) +
      w * (∑ n : Fin N, ∑ m : Fin M, (G₁ n m v₂ + G₂ n m v₂)) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hc1 := (hG₁ n m).2 hv₁ hv₂ hu hw huw
    have hc2 := (hG₂ n m).2 hv₁ hv₂ hu hw huw
    simp only [smul_eq_mul] at hc1 hc2; linarith
  simp only [smul_eq_mul] at hFc ⊢; nlinarith

/-- Joint concavity of the literal transformed surrogate objective for fixed positive weights
`z1, z2 > 0`. -/
theorem concaveOn_aoPart2SurrogateObj {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {y : ℝ} (hy : 0 ≤ y) {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    {z1 z2 : Fin N → Fin M → ℝ} (hz1 : ∀ n m, 0 < z1 n m) (hz2 : ∀ n m, 0 < z2 n m) :
    ConcaveOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ aoPart2SurrogateObj P y z1 z2 (mkAllocation x φ v)) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  simpa only [aoPart2SurrogateObj_apply] using concaveOn_sub_doubleSum_convex (by positivity)
    (concaveOn_aoPart2ConcavePart hP hy hx hφ)
    (fun n m ↦ convexOn_fpTerm1_comp hP hx (fun k ↦ (hφ k).1) (hz1 n m) n m)
    (fun n m ↦ convexOn_fpTerm2_comp hP hx (fun k ↦ (hφ k).2) (hz2 n m) n m)

/-! ### Sharp Repaired Active-Pair Surrogate and Non-Vacuous Monotone Ascent -/

/-- Repaired active-pair quadratic-transform surrogate for AO Part 2, applying the quadratic
transform only on active uplink pairs (`x_{n,m} φ_n ≠ 0`) and active downlink pairs
(`x_{n,m} (1 - φ_n) ≠ 0`) while setting inactive terms identically to `0`. -/
noncomputable def aoPart2ActiveSurrogateObj {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) (a : Allocation N M) : ℝ :=
  aoPart2ConcavePart P y a - y * P.energyWeight *
    ∑ n, ∑ m,
      ((if a.assoc n m * a.offload n = 0 then 0
        else Optimization.quadraticTransformTerm (fpNumerator1 P a n m)
          (uplinkRate P a n m) (z1 n m)) +
       (if a.assoc n m * (1 - a.offload n) = 0 then 0
        else Optimization.quadraticTransformTerm (fpNumerator2 P a n m)
          (downlinkRate P a n m) (z2 n m)))

/-- Unapplied definitional equation for `aoPart2ActiveSurrogateObj`. -/
lemma aoPart2ActiveSurrogateObj_def {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) :
    aoPart2ActiveSurrogateObj P y z1 z2 = fun a : Allocation N M ↦
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m,
          ((if a.assoc n m * a.offload n = 0 then 0
            else Optimization.quadraticTransformTerm (fpNumerator1 P a n m)
              (uplinkRate P a n m) (z1 n m)) +
           (if a.assoc n m * (1 - a.offload n) = 0 then 0
            else Optimization.quadraticTransformTerm (fpNumerator2 P a n m)
              (downlinkRate P a n m) (z2 n m))) := by rfl

/-- Evaluation lemma for `aoPart2ActiveSurrogateObj`. -/
@[simp] lemma aoPart2ActiveSurrogateObj_apply {N M : ℕ} (P : SystemParams N M) (y : ℝ)
    (z1 z2 : Fin N → Fin M → ℝ) (a : Allocation N M) :
    aoPart2ActiveSurrogateObj P y z1 z2 a =
      aoPart2ConcavePart P y a - y * P.energyWeight *
        ∑ n, ∑ m,
          ((if a.assoc n m * a.offload n = 0 then 0
            else Optimization.quadraticTransformTerm (fpNumerator1 P a n m)
              (uplinkRate P a n m) (z1 n m)) +
           (if a.assoc n m * (1 - a.offload n) = 0 then 0
            else Optimization.quadraticTransformTerm (fpNumerator2 P a n m)
              (downlinkRate P a n m) (z2 n m))) := by rfl

private lemma fpNumerator1_eq_zero_of_inactive {N M : ℕ} {P : SystemParams N M}
    {a : Allocation N M} {n : Fin N} {m : Fin M} (h : a.assoc n m * a.offload n = 0) :
    fpNumerator1 P a n m = 0 := by
  rw [fpNumerator1_apply]
  linear_combination a.userPower n * P.adapterSize n * P.bitWidth * h

private lemma fpNumerator2_eq_zero_of_inactive {N M : ℕ} {P : SystemParams N M}
    {a : Allocation N M} {n : Fin N} {m : Fin M} (h : a.assoc n m * (1 - a.offload n) = 0) :
    fpNumerator2 P a n m = 0 := by
  rw [fpNumerator2_apply]
  linear_combination a.serverPower n m * P.adapterSize n * P.bitWidth * h

private lemma fpNumerator1_pos_of_active {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a)
    (hact : a.assoc n m * a.offload n ≠ 0) : 0 < fpNumerator1 P a n m := by
  obtain ⟨ha1, _, hpu, _, _, _⟩ := ha
  obtain ⟨hx01, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
  have hprod_pos : 0 < a.assoc n m * a.offload n :=
    lt_of_le_of_ne (mul_nonneg hx_nonneg (hφ n).1) (Ne.symm hact)
  have hpu0 := hpu n; have hd0 := hd n; rw [fpNumerator1_apply]
  rw [show a.userPower n * a.assoc n m * a.offload n * P.adapterSize n * P.bitWidth =
    a.userPower n * (a.assoc n m * a.offload n) * P.adapterSize n * P.bitWidth by ring]
  positivity

private lemma fpNumerator2_pos_of_active {N M : ℕ} {P : SystemParams N M} {a : Allocation N M}
    {n : Fin N} {m : Fin M} (hP : P.Valid) (ha : IsFeasiblePositiveRates P a)
    (hact : a.assoc n m * (1 - a.offload n) ≠ 0) : 0 < fpNumerator2 P a n m := by
  obtain ⟨ha1, _, _, hps, _, _⟩ := ha
  obtain ⟨hx01, _, hφ, _, _, _, _, _, _, _, _, _, _, _⟩ := ha1
  obtain ⟨_, _, _, _, _, _, _, hd, _, _, _, _, _, _, _, hωb, _, _, _, _⟩ := hP
  have hx_nonneg : 0 ≤ a.assoc n m := by rcases hx01 n m with h0 | h1 <;> linarith
  have hφ1_nonneg : 0 ≤ 1 - a.offload n := by linarith [(hφ n).2]
  have hprod_pos : 0 < a.assoc n m * (1 - a.offload n) :=
    lt_of_le_of_ne (mul_nonneg hx_nonneg hφ1_nonneg) (Ne.symm hact)
  have hps0 := hps n m; have hd0 := hd n; rw [fpNumerator2_apply]
  rw [show a.serverPower n m * a.assoc n m * (1 - a.offload n) * P.adapterSize n * P.bitWidth =
    a.serverPower n m * (a.assoc n m * (1 - a.offload n)) * P.adapterSize n * P.bitWidth by ring]
  positivity

/-- Global minorization of `aoPart2Objective` by the active-pair surrogate whenever the auxiliary
weights are strictly positive on active uplink and downlink pairs. -/
theorem aoPart2ActiveSurrogateObj_le_aoPart2Objective {N M : ℕ} {P : SystemParams N M}
    (hP : P.Valid) {y : ℝ} (hy : 0 ≤ y) {a : Allocation N M}
    (hbw : ∀ n m, 0 < a.bandwidth n m) (hpu : ∀ n, 0 < a.userPower n)
    (hps : ∀ n m, 0 < a.serverPower n m)
    {z1 z2 : Fin N → Fin M → ℝ}
    (hz1 : ∀ n m, a.assoc n m * a.offload n ≠ 0 → 0 < z1 n m)
    (hz2 : ∀ n m, a.assoc n m * (1 - a.offload n) ≠ 0 → 0 < z2 n m) :
    aoPart2ActiveSurrogateObj P y z1 z2 a ≤ aoPart2Objective P y a := by
  classical
  obtain ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  rw [aoPart2ActiveSurrogateObj_apply, aoPart2Objective_apply]
  have hsum_le :
      ∑ n : Fin N, ∑ m : Fin M,
        (fpNumerator1 P a n m / uplinkRate P a n m +
          fpNumerator2 P a n m / downlinkRate P a n m) ≤
      ∑ n : Fin N, ∑ m : Fin M,
        ((if a.assoc n m * a.offload n = 0 then 0 else
          Optimization.quadraticTransformTerm (fpNumerator1 P a n m)
            (uplinkRate P a n m) (z1 n m)) +
         (if a.assoc n m * (1 - a.offload n) = 0 then 0 else
          Optimization.quadraticTransformTerm (fpNumerator2 P a n m)
            (downlinkRate P a n m) (z2 n m))) := by
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ add_le_add ?_ ?_
    · split_ifs with h1
      · rw [fpNumerator1_eq_zero_of_inactive h1, zero_div]
      · exact Optimization.div_le_quadraticTransformTerm
          (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)) (hz1 n m h1)
    · split_ifs with h2
      · rw [fpNumerator2_eq_zero_of_inactive h2, zero_div]
      · exact Optimization.div_le_quadraticTransformTerm
          (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)) (hz2 n m h2)
  have hye : 0 ≤ y * P.energyWeight := by positivity
  nlinarith

/-- Exact optimal-weight tightness of the repaired active-pair surrogate for every allocation
satisfying `IsFeasiblePositiveRates`, valid for all `N, M` (including `M ≥ 2`) and all boundary
offloading ratios `φ_n ∈ {0, 1}`. -/
theorem aoPart2ActiveSurrogateObj_eq_aoPart2Objective_opt {N M : ℕ} {P : SystemParams N M}
    (hP : P.Valid) (y : ℝ) {a : Allocation N M} (ha : IsFeasiblePositiveRates P a) :
    aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a) (fpOptWeight2 P a) a =
      aoPart2Objective P y a := by
  classical
  have ⟨_, hbw, hpu, hps, _, _⟩ := ha
  have ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  rw [aoPart2ActiveSurrogateObj_apply, aoPart2Objective_apply]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  · split_ifs with h1
    · rw [fpNumerator1_eq_zero_of_inactive h1, zero_div]
    · rw [fpOptWeight1_apply, ← Optimization.div_eq_quadraticTransformTerm_opt
        (fpNumerator1_pos_of_active hP ha h1) (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n))]
  · split_ifs with h2
    · rw [fpNumerator2_eq_zero_of_inactive h2, zero_div]
    · rw [fpOptWeight2_apply, ← Optimization.div_eq_quadraticTransformTerm_opt
        (fpNumerator2_pos_of_active hP ha h2) (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m))]

/-- Uniqueness of optimal quadratic-transform multipliers (`main.tex` line 336): when `0 < y`,
`P.Valid`, `IsFeasiblePositiveRates P a`, and `z1, z2` are positive on active pairs, exact equality
`aoPart2ActiveSurrogateObj P y z1 z2 a = aoPart2Objective P y a` holds if and only if `z1 n m` and
`z2 n m` coincide with `fpOptWeight1 P a n m` and `fpOptWeight2 P a n m` on all active uplink and
downlink pairs. -/
theorem aoPart2ActiveSurrogateObj_eq_aoPart2Objective_iff {N M : ℕ} {P : SystemParams N M}
    (hP : P.Valid) {y : ℝ} (hy : 0 < y) {a : Allocation N M} (ha : IsFeasiblePositiveRates P a)
    {z1 z2 : Fin N → Fin M → ℝ}
    (hz1 : ∀ n m, a.assoc n m * a.offload n ≠ 0 → 0 < z1 n m)
    (hz2 : ∀ n m, a.assoc n m * (1 - a.offload n) ≠ 0 → 0 < z2 n m) :
    aoPart2ActiveSurrogateObj P y z1 z2 a = aoPart2Objective P y a ↔
      (∀ n m, a.assoc n m * a.offload n ≠ 0 → z1 n m = fpOptWeight1 P a n m) ∧
      (∀ n m, a.assoc n m * (1 - a.offload n) ≠ 0 → z2 n m = fpOptWeight2 P a n m) := by
  classical
  have ⟨_, hbw, hpu, hps, _, _⟩ := ha
  have ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  let g1 : Fin N → Fin M → ℝ := fun n m ↦
    fpNumerator1 P a n m / uplinkRate P a n m
  let g2 : Fin N → Fin M → ℝ := fun n m ↦
    fpNumerator2 P a n m / downlinkRate P a n m
  let s1 : Fin N → Fin M → ℝ := fun n m ↦
    if a.assoc n m * a.offload n = 0 then 0
    else Optimization.quadraticTransformTerm (fpNumerator1 P a n m) (uplinkRate P a n m) (z1 n m)
  let s2 : Fin N → Fin M → ℝ := fun n m ↦
    if a.assoc n m * (1 - a.offload n) = 0 then 0
    else Optimization.quadraticTransformTerm
      (fpNumerator2 P a n m) (downlinkRate P a n m) (z2 n m)
  have hle1 : ∀ n m, g1 n m ≤ s1 n m := by
    intro n m
    dsimp only [g1, s1]
    split_ifs with h1
    · rw [fpNumerator1_eq_zero_of_inactive h1, zero_div]
    · exact Optimization.div_le_quadraticTransformTerm
        (uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)) (hz1 n m h1)
  have hle2 : ∀ n m, g2 n m ≤ s2 n m := by
    intro n m
    dsimp only [g2, s2]
    split_ifs with h2
    · rw [fpNumerator2_eq_zero_of_inactive h2, zero_div]
    · exact Optimization.div_le_quadraticTransformTerm
        (downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)) (hz2 n m h2)
  have hle_pair : ∀ n m, g1 n m + g2 n m ≤ s1 n m + s2 n m := fun n m ↦
    add_le_add (hle1 n m) (hle2 n m)
  have hle_row : ∀ n, (∑ m : Fin M, (g1 n m + g2 n m)) ≤ ∑ m : Fin M, (s1 n m + s2 n m) :=
    fun n ↦ Finset.sum_le_sum fun m _ ↦ hle_pair n m
  have hye : y * P.energyWeight ≠ 0 := mul_ne_zero (ne_of_gt hy) (ne_of_gt hωe)
  have hobj_iff :
      aoPart2ActiveSurrogateObj P y z1 z2 a = aoPart2Objective P y a ↔
        (∑ n : Fin N, ∑ m : Fin M, (s1 n m + s2 n m)) =
          ∑ n : Fin N, ∑ m : Fin M, (g1 n m + g2 n m) := by
    rw [aoPart2ActiveSurrogateObj_apply, aoPart2Objective_apply]
    change aoPart2ConcavePart P y a - y * P.energyWeight *
        (∑ n : Fin N, ∑ m : Fin M, (s1 n m + s2 n m)) =
      aoPart2ConcavePart P y a - y * P.energyWeight *
        (∑ n : Fin N, ∑ m : Fin M, (g1 n m + g2 n m)) ↔ _
    constructor
    · intro h
      have hmul : y * P.energyWeight * (∑ n : Fin N, ∑ m : Fin M, (s1 n m + s2 n m)) =
          y * P.energyWeight * (∑ n : Fin N, ∑ m : Fin M, (g1 n m + g2 n m)) := by linarith
      exact mul_left_cancel₀ hye hmul
    · intro h
      rw [h]
  have hsum_iff :
      (∑ n : Fin N, ∑ m : Fin M, (s1 n m + s2 n m)) =
        (∑ n : Fin N, ∑ m : Fin M, (g1 n m + g2 n m)) ↔
      (∀ n m, s1 n m = g1 n m) ∧ (∀ n m, s2 n m = g2 n m) := by
    constructor
    · intro hsum
      have hrow_eq : ∀ n ∈ Finset.univ,
          (∑ m : Fin M, (g1 n m + g2 n m)) = ∑ m : Fin M, (s1 n m + s2 n m) :=
        (Finset.sum_eq_sum_iff_of_le (fun n _ ↦ hle_row n)).mp hsum.symm
      have hpair_eq : ∀ n m, g1 n m + g2 n m = s1 n m + s2 n m := fun n m ↦
        (Finset.sum_eq_sum_iff_of_le (fun m' _ ↦ hle_pair n m')).mp
          (hrow_eq n (Finset.mem_univ n)) m (Finset.mem_univ m)
      refine ⟨fun n m ↦ ?_, fun n m ↦ ?_⟩ <;> linarith [hle1 n m, hle2 n m, hpair_eq n m]
    · rintro ⟨hs1, hs2⟩
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hs1 n m, hs2 n m]
  have hs1_iff :
      (∀ n m, s1 n m = g1 n m) ↔
        ∀ n m, a.assoc n m * a.offload n ≠ 0 → z1 n m = fpOptWeight1 P a n m := by
    refine ⟨fun h n m hact ↦ ?_, fun h n m ↦ ?_⟩
    · have hnm := (h n m).symm
      dsimp only [g1, s1] at hnm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hact] at hnm
      have hr1 := uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)
      have hχ1 := fpNumerator1_pos_of_active hP ha hact
      have hmul : 2 * fpNumerator1 P a n m * uplinkRate P a n m * z1 n m = 1 :=
        (Optimization.div_eq_quadraticTransformTerm_iff hr1 (hz1 n m hact)).mp hnm
      have hden_ne : 2 * fpNumerator1 P a n m * uplinkRate P a n m ≠ 0 := by positivity
      rw [fpOptWeight1_apply, eq_div_iff hden_ne]
      linarith
    · dsimp only [g1, s1]
      split_ifs with hact
      · rw [fpNumerator1_eq_zero_of_inactive hact, zero_div]
      · have hr1 := uplinkRate_pos (hg n m) hσ (hbw n m) (hpu n)
        have hχ1 := fpNumerator1_pos_of_active hP ha hact
        refine (Optimization.div_eq_quadraticTransformTerm_iff hr1 (hz1 n m hact)).mpr ?_ |>.symm
        rw [h n m hact, fpOptWeight1_apply]
        have hden_ne : 2 * fpNumerator1 P a n m * uplinkRate P a n m ≠ 0 := by positivity
        exact mul_one_div_cancel hden_ne
  have hs2_iff :
      (∀ n m, s2 n m = g2 n m) ↔
        ∀ n m, a.assoc n m * (1 - a.offload n) ≠ 0 → z2 n m = fpOptWeight2 P a n m := by
    refine ⟨fun h n m hact ↦ ?_, fun h n m ↦ ?_⟩
    · have hnm := (h n m).symm
      dsimp only [g2, s2] at hnm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hact] at hnm
      have hr2 := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
      have hχ2 := fpNumerator2_pos_of_active hP ha hact
      have hmul : 2 * fpNumerator2 P a n m * downlinkRate P a n m * z2 n m = 1 :=
        (Optimization.div_eq_quadraticTransformTerm_iff hr2 (hz2 n m hact)).mp hnm
      have hden_ne : 2 * fpNumerator2 P a n m * downlinkRate P a n m ≠ 0 := by positivity
      rw [fpOptWeight2_apply, eq_div_iff hden_ne]
      linarith
    · dsimp only [g2, s2]
      split_ifs with hact
      · rw [fpNumerator2_eq_zero_of_inactive hact, zero_div]
      · have hr2 := downlinkRate_pos (hg n m) hσ (hbw n m) (hps n m)
        have hχ2 := fpNumerator2_pos_of_active hP ha hact
        refine (Optimization.div_eq_quadraticTransformTerm_iff hr2 (hz2 n m hact)).mpr ?_ |>.symm
        rw [h n m hact, fpOptWeight2_apply]
        have hden_ne : 2 * fpNumerator2 P a n m * downlinkRate P a n m ≠ 0 := by positivity
        exact mul_one_div_cancel hden_ne
  rw [hobj_iff, hsum_iff, hs1_iff, hs2_iff]

private lemma convexOn_ite_const_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {p : Prop} [Decidable p] {f : E → ℝ}
    (hf : ¬p → ConvexOn ℝ S f) :
    ConvexOn ℝ S (fun v ↦ if p then 0 else f v) := by
  refine ⟨hS, fun v₁ hv₁ v₂ hv₂ u w hu hw huw ↦ ?_⟩
  split_ifs with hp
  · simp
  · exact (hf hp).2 hv₁ hv₂ hu hw huw

/-- Joint concavity of the repaired active-pair surrogate on `PositiveResourceDomain N M` whenever
the auxiliary weights are strictly positive on active uplink and downlink pairs. -/
theorem concaveOn_aoPart2ActiveSurrogateObj {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {y : ℝ} (hy : 0 ≤ y) {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    {z1 z2 : Fin N → Fin M → ℝ}
    (hz1 : ∀ n m, x n m * φ n ≠ 0 → 0 < z1 n m)
    (hz2 : ∀ n m, x n m * (1 - φ n) ≠ 0 → 0 < z2 n m) :
    ConcaveOn ℝ (PositiveResourceDomain N M)
      (fun v ↦ aoPart2ActiveSurrogateObj P y z1 z2 (mkAllocation x φ v)) := by
  classical
  have hS := convex_positiveResourceDomain N M
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hωe⟩ := hP
  simpa only [aoPart2ActiveSurrogateObj_apply, mkAllocation_assoc, mkAllocation_offload] using
    concaveOn_sub_doubleSum_convex (by positivity)
      (concaveOn_aoPart2ConcavePart hP hy hx hφ)
      (fun n m ↦ convexOn_ite_const_zero hS fun h1 ↦
        convexOn_fpTerm1_comp hP hx (fun k ↦ (hφ k).1) (hz1 n m h1) n m)
      (fun n m ↦ convexOn_ite_const_zero hS fun h2 ↦
        convexOn_fpTerm2_comp hP hx (fun k ↦ (hφ k).2) (hz2 n m h2) n m)

/-- Joint concavity of the repaired active-pair surrogate restricted to the convex AO Part 2
feasible set `IsFeasibleAoPart2 P x φ`. -/
theorem concaveOn_aoPart2ActiveSurrogateObj_feasible {N M : ℕ} {P : SystemParams N M}
    (hP : P.Valid) {y : ℝ} (hy : 0 ≤ y) {x : Fin N → Fin M → ℝ} (hx : ∀ n m, 0 ≤ x n m)
    {φ : Fin N → ℝ} (hφ : ∀ n, 0 ≤ φ n ∧ φ n ≤ 1)
    {z1 z2 : Fin N → Fin M → ℝ}
    (hz1 : ∀ n m, x n m * φ n ≠ 0 → 0 < z1 n m)
    (hz2 : ∀ n m, x n m * (1 - φ n) ≠ 0 → 0 < z2 n m) :
    ConcaveOn ℝ (IsFeasibleAoPart2 P x φ)
      (fun v ↦ aoPart2ActiveSurrogateObj P y z1 z2 (mkAllocation x φ v)) :=
  (concaveOn_aoPart2ActiveSurrogateObj hP hy hx hφ hz1 hz2).subset
    (isFeasibleAoPart2_subset_positiveResourceDomain P x φ)
    (convex_isFeasibleAoPart2 hP hx hφ)

/-- Non-vacuous monotone non-decreasing ascent of `aoPart2Objective` across one AO Part 2 update
step using the repaired active-pair surrogate: holding `(x, φ)` fixed, evaluating the optimal
auxiliary weights at any feasible positive-rate iterate `a₀` and improving the concave active-pair
surrogate to `a₁` yields `aoPart2Objective P y a₀ ≤ aoPart2Objective P y a₁`. -/
theorem aoPart2_iteration_monotone {N M : ℕ} {P : SystemParams N M} (hP : P.Valid)
    {y : ℝ} (hy : 0 ≤ y) {a₀ a₁ : Allocation N M}
    (ha₀ : IsFeasiblePositiveRates P a₀) (ha₁ : IsFeasiblePositiveRates P a₁)
    (hx : a₁.assoc = a₀.assoc) (hφ : a₁.offload = a₀.offload)
    (hstep : aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a₀) (fpOptWeight2 P a₀) a₀ ≤
      aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a₀) (fpOptWeight2 P a₀) a₁) :
    aoPart2Objective P y a₀ ≤ aoPart2Objective P y a₁ := by
  have ⟨_, hbw₀, hpu₀, hps₀, _, _⟩ := ha₀
  have ⟨_, hbw₁, hpu₁, hps₁, _, _⟩ := ha₁
  have ⟨hσ, _, _, _, _, _, hg, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP
  have heq₀ : aoPart2Objective P y a₀ =
      aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a₀) (fpOptWeight2 P a₀) a₀ :=
    (aoPart2ActiveSurrogateObj_eq_aoPart2Objective_opt hP y ha₀).symm
  have hz1 : ∀ n m, a₁.assoc n m * a₁.offload n ≠ 0 → 0 < fpOptWeight1 P a₀ n m := by
    intro n m hact; rw [hx, hφ] at hact
    exact fpOptWeight1_pos (fpNumerator1_pos_of_active hP ha₀ hact)
      (uplinkRate_pos (hg n m) hσ (hbw₀ n m) (hpu₀ n))
  have hz2 : ∀ n m, a₁.assoc n m * (1 - a₁.offload n) ≠ 0 → 0 < fpOptWeight2 P a₀ n m := by
    intro n m hact; rw [hx, hφ] at hact
    exact fpOptWeight2_pos (fpNumerator2_pos_of_active hP ha₀ hact)
      (downlinkRate_pos (hg n m) hσ (hbw₀ n m) (hps₀ n m))
  have hle₁ : aoPart2ActiveSurrogateObj P y (fpOptWeight1 P a₀) (fpOptWeight2 P a₀) a₁ ≤
      aoPart2Objective P y a₁ :=
    aoPart2ActiveSurrogateObj_le_aoPart2Objective hP hy hbw₁ hpu₁ hps₁ hz1 hz2
  linarith

end Papers.arxiv_2310_17872
