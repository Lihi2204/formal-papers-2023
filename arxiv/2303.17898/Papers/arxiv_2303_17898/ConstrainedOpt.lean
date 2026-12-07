module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v2), https://arxiv.org/abs/2303.17898v2. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_17898.UnconstrainedOpt
public import Papers.arxiv_2303_17898.SingleUserAsymptotics

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Finite-Frame Peak-Power Constrained Allocation

Formalization of the finite-frame peak-power constrained single-user optimization problem
(`eq:basic_problem` under `(As5)`) for François Rottenberg (`arXiv:2303.17898v2`), under standard
Lean axioms.

## Main declarations
- `IsConstrainedFeasible.isRateFeasible`, `twoLevelAlloc`, `avgRate_twoLevelAlloc`,
  `loadDepPower_twoLevelAlloc`, `avgConsPower_twoLevelAlloc`,
  `isConstrainedFeasible_twoLevelAlloc`, `avgConsPower_clamped_eq_unconstrainedSlotCost`.
- `algMaxLoop`, `algMaxResult`, `algMaxActiveCount`, `algMaxAlloc`, `algMaxConsPower`,
  `algMaxAlloc_isConstrainedFeasible`, `algMaxAlloc_optimal_of_unconstrained_le`
  (`alg:max_constraint`).
- `prop_optimal_counterexample`, `two_level_of_peak_optimal`, `exists_two_level_optimal`,
  `twoLevelMidPower`, `twoLevelGridAlloc`, `optConstrainedPower_eq_twoLevelGridAlloc`
  (`prop:optimal`, `Appendix:proof_prop_optimal`).

## Formalization Notes
- Statement discrepancy in `prop:optimal` (`arXiv:2303.17898v2`, `Section/Opt_allocation.tex` and
  `Section/Appendix.tex`): greedy clipping (`alg:max_constraint`) need not be globally optimal
  (`prop_optimal_counterexample`). Every peak-constrained minimizer is uniform on strictly
  interior slots (`two_level_of_peak_optimal`), and a two-level allocation attains the global
  minimum (`exists_two_level_optimal`).
-/

public section
noncomputable section

open Finset Set MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2303_17898

/-! ### Two-Level Allocations and Clamped-Frame Objective (`eq:basic_problem`) -/

private lemma card_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun n : Fin N ↦ n.1 < m).card = m := by
  let e : {n : Fin N // n.1 < m} ≃ Fin m :=
    ⟨fun n ↦ ⟨n.1.1, n.2⟩, fun i ↦ ⟨⟨i.1, i.2.trans_le hm⟩, i.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.card_coe]; simpa using Fintype.card_congr e

/-- Forgetting the peak bound maps `IsConstrainedFeasible` to `IsRateFeasible`. -/
theorem IsConstrainedFeasible.isRateFeasible {N activeCount : ℕ} {σSq pMax R : ℝ}
    {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p) :
    IsRateFeasible N σSq R activeCount p := by
  obtain ⟨h1, h2, _, h4, h5⟩ := (isConstrainedFeasible_iff N σSq pMax R activeCount p).mp hf
  exact (isRateFeasible_iff N σSq R activeCount p).mpr ⟨h1, h2, h4, h5⟩

/-- Two-level slot power allocation (`pMax` on `0 .. nMax - 1`, `pMid` on
`nMax .. nMax + nMid - 1`, and `0` elsewhere). -/
@[nolint defsWithUnderscore]
def twoLevelAlloc (N nMax nMid : ℕ) (pMax pMid : ℝ) : Fin N → ℝ :=
  fun n ↦ if n.1 < nMax then pMax else if n.1 < nMax + nMid then pMid else 0

/-- Definitional unfolding of `twoLevelAlloc`. -/
theorem twoLevelAlloc_def (N nMax nMid : ℕ) (pMax pMid : ℝ) :
    twoLevelAlloc N nMax nMid pMax pMid =
      fun n ↦ if n.1 < nMax then pMax else if n.1 < nMax + nMid then pMid else 0 := by rfl

/-- Pointwise evaluation of `twoLevelAlloc`. -/
@[simp] theorem twoLevelAlloc_apply (N nMax nMid : ℕ) (pMax pMid : ℝ) (n : Fin N) :
    twoLevelAlloc N nMax nMid pMax pMid n =
      if n.1 < nMax then pMax else if n.1 < nMax + nMid then pMid else 0 := by rfl

/-- With zero second-block slots, `twoLevelAlloc` reduces to a single-block prefix allocation. -/
theorem twoLevelAlloc_zero_right (N nMax : ℕ) (pMax pMid : ℝ) :
    twoLevelAlloc N nMax 0 pMax pMid = fun n ↦ if n.1 < nMax then pMax else 0 := by
  ext n; rw [twoLevelAlloc_apply]; split_ifs <;> [rfl; omega; rfl]

private lemma sum_twoLevelAlloc {N nMax nMid : ℕ} (hle : nMax + nMid ≤ N)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (pMax pMid : ℝ) :
    ∑ n : Fin N, f (twoLevelAlloc N nMax nMid pMax pMid n) =
      (nMax : ℝ) * f pMax + (nMid : ℝ) * f pMid := by
  let S₁ : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ n.1 < nMax
  let S₂ : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ nMax ≤ n.1 ∧ n.1 < nMax + nMid
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_le.mpr h1 h2.1
  have hunion : S₁ ∪ S₂ = Finset.univ.filter fun n : Fin N ↦ n.1 < nMax + nMid := by
    ext n; simp [S₁, S₂]; omega
  have hsub : ∑ n : Fin N, f (twoLevelAlloc N nMax nMid pMax pMid n) =
      ∑ n ∈ S₁ ∪ S₂, f (twoLevelAlloc N nMax nMid pMax pMid n) :=
    (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ by
      have hge := Nat.not_lt.mp fun h ↦ hn (hunion ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ n, h⟩)
      rw [twoLevelAlloc_apply, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), hf0]).symm
  have hcard1 : S₁.card = nMax := card_filter_lt (le_trans (Nat.le_add_right nMax nMid) hle)
  have hcard2 : S₂.card = nMid := by
    have hu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard1, card_filter_lt hle] at hu; omega
  rw [hsub, Finset.sum_union hdisj,
    Finset.sum_congr rfl fun n hn ↦ show f (twoLevelAlloc N nMax nMid pMax pMid n) = f pMax by
      simp [twoLevelAlloc_apply, (Finset.mem_filter.mp hn).2],
    Finset.sum_const, hcard1, nsmul_eq_mul,
    Finset.sum_congr rfl fun n hn ↦ show f (twoLevelAlloc N nMax nMid pMax pMid n) = f pMid by
      have hm := (Finset.mem_filter.mp hn).2
      simp [twoLevelAlloc_apply, not_lt.mpr hm.1, hm.2],
    Finset.sum_const, hcard2, nsmul_eq_mul]

/-- Frame-averaged rate of `twoLevelAlloc` when `nMax + nMid ≤ N`. -/
theorem avgRate_twoLevelAlloc {N nMax nMid : ℕ} (hle : nMax + nMid ≤ N) (σSq pMax pMid : ℝ) :
    avgRate N σSq (twoLevelAlloc N nMax nMid pMax pMid) =
      ((nMax : ℝ) * slotRate σSq pMax + (nMid : ℝ) * slotRate σSq pMid) / N := by
  rw [avgRate_def, sum_twoLevelAlloc hle (slotRate_zero σSq)]

/-- Load-dependent power of `twoLevelAlloc` when `nMax + nMid ≤ N` and `0 < alpha`. -/
theorem loadDepPower_twoLevelAlloc {N nMax nMid : ℕ} (hle : nMax + nMid ≤ N)
    {γ alpha : ℝ} (hα : 0 < alpha) (pMax pMid : ℝ) :
    loadDepPower N γ alpha (twoLevelAlloc N nMax nMid pMax pMid) =
      (γ / N) * ((nMax : ℝ) * pMax ^ alpha + (nMid : ℝ) * pMid ^ alpha) := by
  rw [loadDepPower_def,
    sum_twoLevelAlloc (f := fun t : ℝ ↦ t ^ alpha) hle (Real.zero_rpow hα.ne')]

/-- Average consumed power of `twoLevelAlloc` when `nMax + nMid ≤ N` and `0 < alpha`. -/
theorem avgConsPower_twoLevelAlloc {N nMax nMid : ℕ} (hle : nMax + nMid ≤ N)
    {T p0 γ alpha : ℝ} (hα : 0 < alpha) (eSleep : ℝ → ℝ) (pMax pMid : ℝ) :
    avgConsPower N T p0 γ alpha eSleep (nMax + nMid) (twoLevelAlloc N nMax nMid pMax pMid) =
      ((nMax + nMid : ℕ) : ℝ) / N * p0 +
        (γ / N) * ((nMax : ℝ) * pMax ^ alpha + (nMid : ℝ) * pMid ^ alpha) +
        eSleep (((N - (nMax + nMid) : ℕ) : ℝ) * T) / (N * T) := by
  rw [avgConsPower_def, loadDepPower_twoLevelAlloc hle hα]

/-- Swapping the two active blocks of `twoLevelAlloc` preserves `avgConsPower`. -/
theorem avgConsPower_twoLevelAlloc_comm {N a b : ℕ} (hle : a + b ≤ N)
    {T p0 γ alpha : ℝ} (hα : 0 < alpha) (eSleep : ℝ → ℝ) (pA pB : ℝ) :
    avgConsPower N T p0 γ alpha eSleep (a + b) (twoLevelAlloc N a b pA pB) =
      avgConsPower N T p0 γ alpha eSleep (b + a) (twoLevelAlloc N b a pB pA) := by
  rw [avgConsPower_twoLevelAlloc hle hα, avgConsPower_twoLevelAlloc (by omega) hα,
    Nat.add_comm a b]; ring

private lemma isConstrainedFeasible_of_twoLevel {N a b : ℕ} (hN : 0 < N) (hle : a + b ≤ N)
    {σSq pMax pA pB R : ℝ} (hpMax : 0 ≤ pMax) (hpA0 : 0 ≤ pA) (hpAMax : pA ≤ pMax)
    (hpB0 : 0 ≤ pB) (hpBMax : pB ≤ pMax)
    (hrate : (a : ℝ) * slotRate σSq pA + (b : ℝ) * slotRate σSq pB = (N : ℝ) * R) :
    IsConstrainedFeasible N σSq pMax R (a + b) (twoLevelAlloc N a b pA pB) :=
  (isConstrainedFeasible_iff N σSq pMax R (a + b) _).mpr ⟨hle,
    fun n ↦ by rw [twoLevelAlloc_apply]; split_ifs <;> [exact hpA0; exact hpB0; exact le_rfl],
    fun n ↦ by rw [twoLevelAlloc_apply]; split_ifs <;> [exact hpAMax; exact hpBMax; exact hpMax],
    fun n _ ↦ by rw [twoLevelAlloc_apply]; split_ifs <;> [omega; omega; rfl],
    by rw [avgRate_twoLevelAlloc hle, hrate, mul_div_cancel_left₀ R (Nat.cast_pos.mpr hN).ne']⟩

/-- Feasibility criterion for `twoLevelAlloc N nMax nMid pMax pMid` when `0 < N`. -/
theorem isConstrainedFeasible_twoLevelAlloc {N nMax nMid : ℕ} (hN : 0 < N)
    (hle : nMax + nMid ≤ N) {σSq pMax pMid R : ℝ} (hpMax : 0 ≤ pMax)
    (hpMid0 : 0 ≤ pMid) (hpMidMax : pMid ≤ pMax)
    (hrate : (nMax : ℝ) * slotRate σSq pMax + (nMid : ℝ) * slotRate σSq pMid = (N : ℝ) * R) :
    IsConstrainedFeasible N σSq pMax R (nMax + nMid) (twoLevelAlloc N nMax nMid pMax pMid) :=
  isConstrainedFeasible_of_twoLevel hN hle hpMax hpMax le_rfl hpMid0 hpMidMax hrate

/-- Decomposition of full-frame `avgConsPower` when `nMax` slots are clamped to `pMax` and `k`
of the remaining `nRem` slots (`nMax + nRem = N`) receive uniform residual-rate power. -/
theorem avgConsPower_clamped_eq_unconstrainedSlotCost {N nMax nRem k : ℕ}
    (hsum : nMax + nRem = N) (hnRem : 0 < nRem) (hk : k ≤ nRem)
    {T p0 γ σSq alpha pMax rRem : ℝ} (hT : 0 < T) (hσ : 0 ≤ σSq) (hα : 0 < alpha)
    (hrRem : 0 ≤ rRem) (eSleep : ℝ → ℝ) :
    let q := (2 ^ (rRem * nRem / k) - 1) * σSq
    avgConsPower N T p0 γ alpha eSleep (nMax + k) (twoLevelAlloc N nMax k pMax q) =
      (nMax : ℝ) / N * (p0 + γ * pMax ^ alpha) +
        (nRem : ℝ) / N * unconstrainedSlotCost nRem T p0 γ σSq alpha rRem eSleep k := by
  intro q; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnRem_pos : (0 : ℝ) < nRem := Nat.cast_pos.mpr hnRem
  rw [avgConsPower_twoLevelAlloc (by omega) hα, unconstrainedSlotCost_def,
    show N - (nMax + k) = nRem - k by omega]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero, zero_mul, add_zero, zero_div]
    field_simp [hNpos.ne', hnRem_pos.ne', hT.ne']; ring
  · rw [show q ^ alpha = (2 ^ (rRem * nRem / k) - 1) ^ alpha * σSq ^ alpha from Real.mul_rpow
      (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ, Nat.cast_add]
    field_simp [hNpos.ne', hnRem_pos.ne', hT.ne']; ring

/-! ### Iterative Peak-Clipping Procedure (`alg:max_constraint`) -/

/-- Recursive loop for the iterative peak-clipping procedure, indexed by remaining un-clamped
slot count `nRem`, returning `(nMax, kRem, qRem)`. -/
@[nolint defsWithUnderscore]
def algMaxLoop (T p0 γ σSq alpha pMax : ℝ) (eSleep : ℝ → ℝ) : ℕ → ℕ → ℝ → ℕ × ℕ × ℝ
  | 0, nMax, _ => (nMax, 0, 0)
  | nRem + 1, nMax, rRem =>
    if rRem ≤ 0 then (nMax, 0, 0) else
      let m := nRem + 1; let k := unconstrainedOptSlots m T p0 γ σSq alpha rRem eSleep
      let q := (2 ^ (rRem * m / k) - 1) * σSq
      if q ≤ pMax ∨ nRem = 0 then (nMax, k, min q pMax)
      else algMaxLoop T p0 γ σSq alpha pMax eSleep nRem (nMax + 1)
        (((m : ℝ) * rRem - maxSlotRate σSq pMax) / nRem)

/-- Base case `nRem = 0` of `algMaxLoop`. -/
@[simp] theorem algMaxLoop_zero (T p0 γ σSq alpha pMax : ℝ) (eSleep : ℝ → ℝ) (nMax : ℕ)
    (rRem : ℝ) : algMaxLoop T p0 γ σSq alpha pMax eSleep 0 nMax rRem = (nMax, 0, 0) := by rfl

/-- Non-positive residual rate termination step of `algMaxLoop`. -/
theorem algMaxLoop_succ_of_nonpos (T p0 γ σSq alpha pMax : ℝ) (eSleep : ℝ → ℝ)
    (nRem nMax : ℕ) {rRem : ℝ} (hr : rRem ≤ 0) :
    algMaxLoop T p0 γ σSq alpha pMax eSleep (nRem + 1) nMax rRem = (nMax, 0, 0) := by
  rw [algMaxLoop, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Positive residual rate step of `algMaxLoop`. -/
theorem algMaxLoop_succ_of_pos (T p0 γ σSq alpha pMax : ℝ) (eSleep : ℝ → ℝ)
    (nRem nMax : ℕ) {rRem : ℝ} (hr : 0 < rRem) :
    let m := nRem + 1; let k := unconstrainedOptSlots m T p0 γ σSq alpha rRem eSleep
    let q := (2 ^ (rRem * m / k) - 1) * σSq
    algMaxLoop T p0 γ σSq alpha pMax eSleep (nRem + 1) nMax rRem =
      if q ≤ pMax ∨ nRem = 0 then (nMax, k, min q pMax)
      else algMaxLoop T p0 γ σSq alpha pMax eSleep nRem (nMax + 1)
        (((m : ℝ) * rRem - maxSlotRate σSq pMax) / nRem) := by
  dsimp only; rw [algMaxLoop, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]

/-- Output triple `(nMax, kRem, qRem)` of the iterative peak-clipping procedure at `(N, 0, R)`. -/
@[nolint defsWithUnderscore]
def algMaxResult (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) : ℕ × ℕ × ℝ :=
  algMaxLoop T p0 γ σSq alpha pMax eSleep N 0 R

/-- Definitional unfolding of `algMaxResult`. -/
theorem algMaxResult_def (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) :
    algMaxResult N T p0 γ σSq alpha pMax R eSleep =
      algMaxLoop T p0 γ σSq alpha pMax eSleep N 0 R := by rfl

/-- Total active-slot count `kRem + nMax` produced by the iterative peak-clipping procedure. -/
@[nolint defsWithUnderscore]
def algMaxActiveCount (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) : ℕ :=
  (algMaxResult N T p0 γ σSq alpha pMax R eSleep).2.1 +
    (algMaxResult N T p0 γ σSq alpha pMax R eSleep).1

/-- Definitional unfolding of `algMaxActiveCount`. -/
theorem algMaxActiveCount_def (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) :
    algMaxActiveCount N T p0 γ σSq alpha pMax R eSleep =
      (algMaxResult N T p0 γ σSq alpha pMax R eSleep).2.1 +
        (algMaxResult N T p0 γ σSq alpha pMax R eSleep).1 := by rfl

/-- Slot power vector produced by the iterative peak-clipping procedure. -/
@[nolint defsWithUnderscore]
def algMaxAlloc (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) : Fin N → ℝ :=
  let res := algMaxResult N T p0 γ σSq alpha pMax R eSleep
  twoLevelAlloc N res.2.1 res.1 res.2.2 pMax

/-- Definitional unfolding of `algMaxAlloc`. -/
theorem algMaxAlloc_def (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) :
    algMaxAlloc N T p0 γ σSq alpha pMax R eSleep =
      let res := algMaxResult N T p0 γ σSq alpha pMax R eSleep
      twoLevelAlloc N res.2.1 res.1 res.2.2 pMax := by rfl

/-- Average consumed power achieved by `(algMaxActiveCount, algMaxAlloc)`. -/
@[nolint defsWithUnderscore]
def algMaxConsPower (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) : ℝ :=
  avgConsPower N T p0 γ alpha eSleep (algMaxActiveCount N T p0 γ σSq alpha pMax R eSleep)
    (algMaxAlloc N T p0 γ σSq alpha pMax R eSleep)

/-- Definitional unfolding of `algMaxConsPower`. -/
theorem algMaxConsPower_def (N : ℕ) (T p0 γ σSq alpha pMax R : ℝ) (eSleep : ℝ → ℝ) :
    algMaxConsPower N T p0 γ σSq alpha pMax R eSleep =
      avgConsPower N T p0 γ alpha eSleep (algMaxActiveCount N T p0 γ σSq alpha pMax R eSleep)
        (algMaxAlloc N T p0 γ σSq alpha pMax R eSleep) := by rfl

private lemma algMaxLoop_invariant (T p0 γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ)
    {pMax : ℝ} (hpMax : 0 ≤ pMax) (eSleep : ℝ → ℝ) :
    ∀ (nRem nMax : ℕ) (rRem : ℝ), 0 ≤ rRem → rRem ≤ maxSlotRate σSq pMax →
      let res := algMaxLoop T p0 γ σSq alpha pMax eSleep nRem nMax rRem
      res.1 + res.2.1 ≤ nMax + nRem ∧ 0 ≤ res.2.2 ∧ res.2.2 ≤ pMax ∧
        (res.1 : ℝ) * maxSlotRate σSq pMax + (res.2.1 : ℝ) * slotRate σSq res.2.2 =
          (nMax : ℝ) * maxSlotRate σSq pMax + (nRem : ℝ) * rRem := by
  intro nRem; induction nRem with
  | zero => intro nMax rRem _ _; simp [algMaxLoop_zero, hpMax]
  | succ nRem ih =>
    intro nMax rRem hr0 hrMax; rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · rw [algMaxLoop_succ_of_nonpos _ _ _ _ _ _ _ _ _ le_rfl]; simp [hpMax]
    · rw [algMaxLoop_succ_of_pos _ _ _ _ _ _ _ _ _ hr_pos]
      set m := nRem + 1; set k := unconstrainedOptSlots m T p0 γ σSq alpha rRem eSleep
      set q := (2 ^ (rRem * m / k) - 1) * σSq
      have hk_mem : k ∈ Set.Icc 1 m := unconstrainedOptSlots_mem_Icc (Nat.succ_pos nRem) hr_pos _
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_mem.1
      have hq_nn : 0 ≤ q :=
        mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by positivity))) hσ.le
      split_ifs with hstop
      · have hq_le : q ≤ pMax := hstop.elim id fun hn0 ↦ by
          have hm1 : m = 1 := by dsimp [m]; omega
          rw [show q = (2 ^ rRem - 1) * σSq by
            dsimp [q]; rw [hm1, le_antisymm (hm1 ▸ hk_mem.2) hk_mem.1]; norm_num]
          exact (le_maxSlotRate_iff hσ hpMax).mp hrMax
        dsimp only; rw [min_eq_left hq_le]
        refine ⟨Nat.add_le_add_left hk_mem.2 nMax, hq_nn, hq_le, ?_⟩
        rw [(slotRate_eq_iff hσ hq_nn).mpr rfl]; field_simp [hk_pos.ne']
      · push Not at hstop; obtain ⟨hq_gt, hn_ne⟩ := hstop
        have hn_real : (0 : ℝ) < nRem := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
        set rMax := maxSlotRate σSq pMax; set rNext := ((m : ℝ) * rRem - rMax) / nRem
        have hr_gt : rMax < rRem * m / k := by
          by_contra hle; exact not_le.mpr hq_gt ((le_maxSlotRate_iff hσ hpMax).mp (not_lt.mp hle))
        have hmr_gt : rMax < (m : ℝ) * rRem := by
          have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk_mem.1
          have h1 := mul_lt_mul_of_pos_left hr_gt hk_pos
          have h2 : (k : ℝ) * (rRem * m / k) = (m : ℝ) * rRem := by field_simp [hk_pos.ne']
          nlinarith [maxSlotRate_nonneg hσ hpMax]
        have hrNext_le : rNext ≤ rMax := by
          dsimp [rNext, m]; rw [div_le_iff₀ hn_real, Nat.cast_add, Nat.cast_one]; nlinarith
        have hrec := ih (nMax + 1) rNext (div_nonneg (by linarith) hn_real.le) hrNext_le
        dsimp only at hrec ⊢; refine ⟨by omega, hrec.2.1, hrec.2.2.1, ?_⟩
        rw [hrec.2.2.2]; dsimp [rNext, m]; rw [Nat.cast_add, Nat.cast_one]
        field_simp [hn_real.ne']; ring

/-- Soundness of the iterative peak-clipping procedure: for `N > 0`, `σSq > 0`, `pMax ≥ 0`, and
`0 ≤ R ≤ maxSlotRate σSq pMax`, `(algMaxActiveCount, algMaxAlloc)` is feasible. -/
theorem algMaxAlloc_isConstrainedFeasible {N : ℕ} (hN : 0 < N)
    (T p0 γ : ℝ) {σSq : ℝ} (hσ : 0 < σSq) (alpha : ℝ) {pMax R : ℝ}
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) (eSleep : ℝ → ℝ) :
    IsConstrainedFeasible N σSq pMax R
      (algMaxActiveCount N T p0 γ σSq alpha pMax R eSleep)
      (algMaxAlloc N T p0 γ σSq alpha pMax R eSleep) := by
  have hinv := algMaxLoop_invariant T p0 γ hσ alpha hpMax eSleep N 0 R hR0 hRMax
  rw [algMaxActiveCount_def, algMaxAlloc_def, algMaxResult_def]
  refine isConstrainedFeasible_of_twoLevel hN (by omega) hpMax hinv.2.1 hinv.2.2.1 hpMax le_rfl ?_
  have hrate := hinv.2.2.2; rw [maxSlotRate_def, Nat.cast_zero, zero_mul, zero_add] at hrate
  linarith

/-- Non-binding optimality of the iterative peak-clipping procedure when `R = 0` or the initial
unconstrained active-slot power does not exceed `pMax`. -/
theorem algMaxAlloc_optimal_of_unconstrained_le {N : ℕ} (hN : 0 < N)
    {T p0 γ σSq alpha pMax R : ℝ} (hT : 0 < T) (hσ : 0 < σSq) (hγ : 0 ≤ γ)
    (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R)
    {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) (hp0 : pSleep 0 ≤ p0)
    (hpeak : R = 0 ∨
      (2 ^ (R * N / unconstrainedOptSlots N T p0 γ σSq alpha R (sleepEnergy pSleep)) - 1) * σSq ≤
        pMax) :
    let eS := sleepEnergy pSleep; let k₀ := unconstrainedOptSlots N T p0 γ σSq alpha R eS
    algMaxActiveCount N T p0 γ σSq alpha pMax R eS = k₀ ∧
      algMaxAlloc N T p0 γ σSq alpha pMax R eS = uniformActivePower N k₀ σSq R ∧
      IsConstrainedFeasible N σSq pMax R (algMaxActiveCount N T p0 γ σSq alpha pMax R eS)
        (algMaxAlloc N T p0 γ σSq alpha pMax R eS) ∧
      ∀ (activeCount : ℕ) (p : Fin N → ℝ), IsConstrainedFeasible N σSq pMax R activeCount p →
        algMaxConsPower N T p0 γ σSq alpha pMax R eS ≤
          avgConsPower N T p0 γ alpha eS activeCount p := by
  intro eS k₀; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hstep : algMaxActiveCount (m + 1) T p0 γ σSq alpha pMax R eS = k₀ ∧
      algMaxAlloc (m + 1) T p0 γ σSq alpha pMax R eS = uniformActivePower (m + 1) k₀ σSq R ∧
      R ≤ maxSlotRate σSq pMax := by
    rcases eq_or_lt_of_le hR0 with rfl | hR_pos
    · have hk0 : k₀ = 0 := unconstrainedOptSlots_rate_zero (m + 1) T p0 γ σSq alpha eS
      have hres : algMaxResult (m + 1) T p0 γ σSq alpha pMax 0 eS = (0, 0, 0) :=
        algMaxLoop_succ_of_nonpos T p0 γ σSq alpha pMax eS m 0 le_rfl
      refine ⟨by simp [algMaxActiveCount_def, hres, hk0], ?_, maxSlotRate_nonneg hσ hpMax⟩
      rw [algMaxAlloc_def, hres, hk0]; ext n; simp [twoLevelAlloc_apply, uniformActivePower_apply]
    · have hq_le := hpeak.resolve_left hR_pos.ne'
      have hres : algMaxResult (m + 1) T p0 γ σSq alpha pMax R eS =
          (0, k₀, (2 ^ (R * (m + 1 : ℕ) / k₀) - 1) * σSq) := by
        rw [algMaxResult_def, algMaxLoop_succ_of_pos T p0 γ σSq alpha pMax eS m 0 hR_pos]
        change (if (2 ^ (R * (m + 1 : ℕ) / k₀) - 1) * σSq ≤ pMax ∨ m = 0 then
            (0, k₀, min ((2 ^ (R * (m + 1 : ℕ) / k₀) - 1) * σSq) pMax) else _) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hq_le) h, min_eq_left hq_le]
      have hk_mem : k₀ ∈ Set.Icc 1 (m + 1) := unconstrainedOptSlots_mem_Icc hN hR_pos eS
      refine ⟨by rw [algMaxActiveCount_def, hres, Nat.add_zero],
        by rw [algMaxAlloc_def, hres, twoLevelAlloc_zero_right, uniformActivePower_def],
        ((le_div_iff₀ (Nat.cast_pos.mpr hk_mem.1)).mpr
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_mem.2) hR0)).trans
          ((le_maxSlotRate_iff hσ hpMax).mpr hq_le)⟩
  refine ⟨hstep.1, hstep.2.1,
    algMaxAlloc_isConstrainedFeasible hN T p0 γ hσ alpha hpMax hR0 hstep.2.2 eS, fun k p hf ↦ ?_⟩
  rw [algMaxConsPower_def, hstep.1, hstep.2.1]
  exact (lemma_no_max_problem_general hN hT hσ hγ hα0 hα1 hR0 hanti hp0).2.2 k p hf.isRateFeasible

/-! ### Counterexample to Greedy Peak Clipping (`prop:optimal`) -/

private lemma two_rpow_three_halves : (2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 8 := by
  rw [← show (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 by
      rw [← Real.rpow_add zero_lt_two]; norm_num,
    Real.sqrt_mul_self (Real.rpow_nonneg zero_le_two _)]

private lemma counterexample_sqrt_eight_bounds :
    (11 / 4 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < 23 / 8 := by
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  exact ⟨(mul_self_lt_mul_self_iff (by norm_num) hs).mpr (by linarith),
    (mul_self_lt_mul_self_iff hs (by norm_num)).mpr (by linarith)⟩

private lemma counterexample_unconstrainedOptSlots_eq_one :
    unconstrainedOptSlots 2 1 0 1 1 (1 / 2) (3 / 2) (sleepEnergy (fun _ ↦ 0)) = 1 := by
  set e0 := sleepEnergy (fun _ : ℝ ↦ (0 : ℝ))
  have he0 : ∀ t, e0 t = 0 := fun t ↦ by simpa [e0] using sleepEnergy_const 0 t
  refine eq_unconstrainedOptSlots_of_unique_min (by decide) (by norm_num) e0 ⟨le_rfl, by decide⟩
    fun k hk hne ↦ ?_
  rw [show k = 2 by have := hk.1; have := hk.2; omega, unconstrainedSlotCost_def,
    unconstrainedSlotCost_def, he0, he0,
    show (2 : ℝ) ^ ((3 / 2 : ℝ) * (2 : ℕ) / (1 : ℕ)) - 1 = 7 by norm_num,
    show (3 / 2 : ℝ) * (2 : ℕ) / (2 : ℕ) = 3 / 2 by norm_num, two_rpow_three_halves,
    ← Real.sqrt_eq_rpow 7, ← Real.sqrt_eq_rpow (Real.sqrt 8 - 1)]
  refine (mul_self_lt_mul_self_iff (by positivity) (by positivity)).mpr ?_
  norm_num; rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
  linarith [counterexample_sqrt_eight_bounds.1]

private lemma counterexample_algMaxResult_eq :
    algMaxResult 2 1 0 1 1 (1 / 2) 6 (3 / 2) (sleepEnergy (fun _ ↦ 0)) = (1, 1, 1 / 7) := by
  set e0 := sleepEnergy (fun _ : ℝ ↦ (0 : ℝ))
  rw [algMaxResult_def, algMaxLoop_succ_of_pos 1 0 1 1 (1 / 2) 6 e0 1 0 (by norm_num),
    counterexample_unconstrainedOptSlots_eq_one,
    show ((2 : ℝ) ^ ((3 / 2 : ℝ) * (1 + 1 : ℕ) / (1 : ℕ)) - 1) * 1 = 7 by norm_num,
    ite_eq_right_iff.mpr fun h ↦ by norm_num at h]
  set r₁ : ℝ := (((1 + 1 : ℕ) : ℝ) * (3 / 2) - maxSlotRate 1 6) / (1 : ℕ)
  have hmax_eq : (2 : ℝ) ^ maxSlotRate 1 6 = 7 := by
    linarith [(maxSlotRate_eq_iff (σSq := 1) (pMax := 6) zero_lt_one (by norm_num)).mp rfl]
  have hr₁_pos : 0 < r₁ := by
    have hlt : maxSlotRate 1 6 < 3 := by
      rw [maxSlotRate_def, ← (slotRate_eq_iff (σSq := 1) (p := 7) (r := 3) zero_lt_one
        (by norm_num)).mpr (by norm_num)]
      exact slotRate_strictMonoOn zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    dsimp [r₁]; linarith
  rw [algMaxLoop_succ_of_pos 1 0 1 1 (1 / 2) 6 e0 0 1 hr₁_pos]
  have hm := unconstrainedOptSlots_mem_Icc (N := 1) (T := 1) (p0 := 0) (γ := 1) (σSq := 1)
    (alpha := 1 / 2) zero_lt_one hr₁_pos e0
  rw [le_antisymm hm.2 hm.1, show ((2 : ℝ) ^ (r₁ * (0 + 1 : ℕ) / (1 : ℕ)) - 1) * 1 = 1 / 7 by
      rw [mul_one, show (0 + 1 : ℕ) = 1 from rfl, Nat.cast_one, mul_one, div_one,
        show r₁ = 3 - maxSlotRate 1 6 by dsimp [r₁]; norm_num,
        Real.rpow_sub zero_lt_two, hmax_eq]; norm_num,
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by norm_num : (1 / 7 : ℝ) ≤ 6)) h,
    min_eq_left (by norm_num)]

/-- Counterexample showing that greedy iterative peak clipping need not solve the finite-frame
peak-constrained problem (`N = 2`, `T = 1`, `p0 = 0`, `pSleep = 0`, `γ = 1`, `σSq = 1`,
`alpha = 1 / 2`, `pMax = 6`, `R = 3 / 2`): all system hypotheses hold, `algMaxAlloc` clamps one
slot to `6` with consumed power `(√6 + √(1 / 7)) / 2`, whereas the feasible uniform allocation
`q = fun _ ↦ √8 - 1` achieves strictly smaller consumed power `√(√8 - 1)`. -/
theorem prop_optimal_counterexample :
    let pSleep : ℝ → ℝ := fun _ ↦ 0; let e0 : ℝ → ℝ := sleepEnergy pSleep
    let q : Fin 2 → ℝ := fun _ ↦ Real.sqrt 8 - 1
    AntitoneOn pSleep (Set.Ici 0) ∧ pSleep 0 ≤ 0 ∧ (∀ t, 0 ≤ pSleep t) ∧
      (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1) ∧ (0 ≤ (3 / 2 : ℝ) ∧ (3 / 2 : ℝ) ≤ maxSlotRate 1 6) ∧
      unconstrainedOptSlots 2 1 0 1 1 (1 / 2) (3 / 2) e0 = 1 ∧
      algMaxResult 2 1 0 1 1 (1 / 2) 6 (3 / 2) e0 = (1, 1, 1 / 7) ∧
      algMaxConsPower 2 1 0 1 1 (1 / 2) 6 (3 / 2) e0 = (Real.sqrt 6 + Real.sqrt (1 / 7)) / 2 ∧
      IsConstrainedFeasible 2 1 6 (3 / 2) 2 q ∧
      avgConsPower 2 1 0 1 (1 / 2) e0 2 q = Real.sqrt (Real.sqrt 8 - 1) ∧
      avgConsPower 2 1 0 1 (1 / 2) e0 2 q < algMaxConsPower 2 1 0 1 1 (1 / 2) 6 (3 / 2) e0 := by
  intro pSleep e0 q
  have he0 : ∀ t, e0 t = 0 := fun t ↦ by simpa [e0, pSleep] using sleepEnergy_const 0 t
  have ⟨h8_lb, h8_ub⟩ := counterexample_sqrt_eight_bounds
  have hR_le : (3 / 2 : ℝ) ≤ maxSlotRate 1 6 := by
    rw [le_maxSlotRate_iff zero_lt_one (by norm_num), two_rpow_three_halves]; linarith
  have halg_pow : algMaxConsPower 2 1 0 1 1 (1 / 2) 6 (3 / 2) e0 =
      (Real.sqrt 6 + Real.sqrt (1 / 7)) / 2 := by
    rw [algMaxConsPower_def, algMaxActiveCount_def, algMaxAlloc_def,
      counterexample_algMaxResult_eq, avgConsPower_twoLevelAlloc (by decide) (by norm_num),
      he0, ← Real.sqrt_eq_rpow (1 / 7), ← Real.sqrt_eq_rpow 6]; norm_num; ring
  have hq_unif : q = uniformActivePower 2 2 1 (3 / 2) := by
    ext n; rw [uniformActivePower_apply, ite_eq_left_iff.mpr fun h ↦ absurd n.2 h,
      show (3 / 2 : ℝ) * (2 : ℕ) / (2 : ℕ) = 3 / 2 by norm_num, two_rpow_three_halves, mul_one]
  have hq_feas : IsConstrainedFeasible 2 1 6 (3 / 2) 2 q :=
    (isConstrainedFeasible_iff 2 1 6 (3 / 2) 2 q).mpr
      ⟨le_rfl, fun _ ↦ by dsimp [q]; linarith, fun _ ↦ by dsimp [q]; linarith,
        fun n hn ↦ False.elim (Nat.not_le.mpr n.2 hn),
        hq_unif ▸ avgRate_uniformActivePower (by decide) le_rfl zero_lt_one (by norm_num)⟩
  have hq_pow : avgConsPower 2 1 0 1 (1 / 2) e0 2 q = Real.sqrt (Real.sqrt 8 - 1) := by
    rw [hq_unif, avgConsPower_uniformActivePower_eq le_rfl zero_le_one (by norm_num)
      (by norm_num), unconstrainedSlotCost_def, he0,
      show (3 / 2 : ℝ) * (2 : ℕ) / (2 : ℕ) = 3 / 2 by norm_num,
      two_rpow_three_halves, ← Real.sqrt_eq_rpow (Real.sqrt 8 - 1)]; norm_num
  refine ⟨antitoneOn_const, le_rfl, fun _ ↦ le_rfl, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, hR_le⟩, counterexample_unconstrainedOptSlots_eq_one,
    counterexample_algMaxResult_eq, halg_pow, hq_feas, hq_pow, ?_⟩
  rw [hq_pow, halg_pow]
  refine (mul_self_lt_mul_self_iff (Real.sqrt_nonneg _) (by positivity)).mpr ?_
  have h67_gt : (9 / 10 : ℝ) < Real.sqrt (6 / 7) :=
    (mul_self_lt_mul_self_iff (by norm_num) (Real.sqrt_nonneg _)).mpr
      (by rw [Real.mul_self_sqrt (by norm_num)]; norm_num)
  have hprod : Real.sqrt 6 * Real.sqrt (1 / 7) = Real.sqrt (6 / 7) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]; congr 1; norm_num
  rw [Real.mul_self_sqrt (by linarith : 0 ≤ Real.sqrt 8 - 1),
    show ((Real.sqrt 6 + Real.sqrt (1 / 7)) / 2) * ((Real.sqrt 6 + Real.sqrt (1 / 7)) / 2) =
      (Real.sqrt 6 * Real.sqrt 6 + Real.sqrt (1 / 7) * Real.sqrt (1 / 7) +
        2 * (Real.sqrt 6 * Real.sqrt (1 / 7))) / 4 by ring,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6),
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 7), hprod]; linarith

/-! ### Repaired Peak-Constrained Two-Level Optimality (`prop:optimal`) -/

private lemma sum_update_pair {N : ℕ} (f : ℝ → ℝ) (p : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (a b : ℝ) :
    (∑ n : Fin N, f (if n = i then a else if n = j then b else p n)) =
      (∑ n : Fin N, f (p n)) - f (p i) - f (p j) + f a + f b := by
  have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  conv_rhs => rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj]
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj,
    Finset.sum_congr rfl fun n hn ↦
      show f (if n = i then a else if n = j then b else p n) = f (p n) by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1, (Finset.mem_erase.mp hn).1]]
  simp [hij.symm]; ring

private lemma twoSlot_partner_improvement {N activeCount : ℕ} (hN : 0 < N)
    {σSq γ alpha pMax R : ℝ} (hσ : 0 < σSq) (hγ : 0 < γ)
    {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p)
    {i j : Fin N} (hij : i ≠ j) (hi_act : i.1 < activeCount) (hj_act : j.1 < activeCount)
    {z : ℝ} (hz0 : 0 ≤ z) (hzB : z ≤ pMax / σSq)
    (hw0 : 0 ≤ twoSlotPartner ((1 + p i / σSq) * (1 + p j / σSq) - 1) z)
    (hwB : twoSlotPartner ((1 + p i / σSq) * (1 + p j / σSq) - 1) z ≤ pMax / σSq)
    (hlt : twoSlotObj ((1 + p i / σSq) * (1 + p j / σSq) - 1) alpha z <
      twoSlotObj ((1 + p i / σSq) * (1 + p j / σSq) - 1) alpha (p i / σSq)) :
    ∃ q : Fin N → ℝ, IsConstrainedFeasible N σSq pMax R activeCount q ∧
      loadDepPower N γ alpha q < loadDepPower N γ alpha p := by
  obtain ⟨hle, hp_nn, hp_max, hp_zero, hp_rate⟩ :=
    (isConstrainedFeasible_iff N σSq pMax R activeCount p).mp hf
  set x₀ : ℝ := p i / σSq; set x₁ : ℝ := p j / σSq
  have hx₀_nn : 0 ≤ x₀ := div_nonneg (hp_nn i) hσ.le
  have hx₁_nn : 0 ≤ x₁ := div_nonneg (hp_nn j) hσ.le
  set M : ℝ := (1 + x₀) * (1 + x₁) - 1; have hM_nn : 0 ≤ M := by dsimp [M]; nlinarith
  have hx₁_eq : x₁ = twoSlotPartner M x₀ := by
    rw [twoSlotPartner_def]; dsimp [M]; field_simp [(by linarith : (0 : ℝ) < 1 + x₀).ne']; ring
  set w : ℝ := twoSlotPartner M z
  let q : Fin N → ℝ := fun n ↦ if n = i then z * σSq else if n = j then w * σSq else p n
  have hB_mul : pMax / σSq * σSq = pMax := div_mul_cancel₀ pMax hσ.ne'
  refine ⟨q, (isConstrainedFeasible_iff N σSq pMax R activeCount q).mpr ⟨hle,
    fun n ↦ by dsimp [q]; split_ifs <;>
      [exact mul_nonneg hz0 hσ.le; exact mul_nonneg hw0 hσ.le; exact hp_nn n],
    fun n ↦ by dsimp [q]; split_ifs <;>
      [exact hB_mul ▸ mul_le_mul_of_nonneg_right hzB hσ.le;
        exact hB_mul ▸ mul_le_mul_of_nonneg_right hwB hσ.le; exact hp_max n],
    fun n hn ↦ by dsimp [q]; split_ifs <;> [omega; omega; exact hp_zero n hn], ?_⟩, ?_⟩
  · rw [← hp_rate, avgRate_def, avgRate_def]; congr 1
    have hlog1 := log_one_add_twoSlotPartner (M := M) (x := z) (by linarith) (by linarith)
    have hlog2 := log_one_add_twoSlotPartner (M := M) (x := x₀) (by linarith) (by linarith)
    rw [← hx₁_eq] at hlog2
    dsimp [q]; rw [sum_update_pair (slotRate σSq) p hij (z * σSq) (w * σSq)]
    simp only [slotRate_def, Real.logb, mul_div_cancel_right₀ _ hσ.ne']
    have hdiv_eq : (Real.log (1 + z) + Real.log (1 + w)) / Real.log 2 =
        (Real.log (1 + x₀) + Real.log (1 + x₁)) / Real.log 2 := by
      congr 1; dsimp [w]; linarith
    rw [add_div, add_div] at hdiv_eq; linarith
  · rw [loadDepPower_def, loadDepPower_def]
    refine mul_lt_mul_of_pos_left ?_ (div_pos hγ (Nat.cast_pos.mpr hN))
    dsimp [q]; rw [sum_update_pair (fun t : ℝ ↦ t ^ alpha) p hij (z * σSq) (w * σSq),
      Real.mul_rpow hz0 hσ.le, Real.mul_rpow hw0 hσ.le,
      show p i = x₀ * σSq from (div_mul_cancel₀ (p i) hσ.ne').symm,
      show p j = x₁ * σSq from (div_mul_cancel₀ (p j) hσ.ne').symm,
      Real.mul_rpow hx₀_nn hσ.le, Real.mul_rpow hx₁_nn hσ.le]
    have hdiff := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hσ alpha)
    rw [twoSlotObj_def, twoSlotObj_def, ← hx₁_eq, add_mul, add_mul] at hdiff
    dsimp [w]; linarith

private lemma interior_uniform_of_loadDepPower_min {N activeCount : ℕ} (hN : 0 < N)
    {σSq γ alpha pMax R : ℝ} (hσ : 0 < σSq) (hγ : 0 < γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 < pMax) {p : Fin N → ℝ} (hf : IsConstrainedFeasible N σSq pMax R activeCount p)
    (hmin : ∀ q : Fin N → ℝ, IsConstrainedFeasible N σSq pMax R activeCount q →
      loadDepPower N γ alpha p ≤ loadDepPower N γ alpha q) :
    (∀ i j : Fin N, 0 < p i → p i < pMax → 0 < p j → p j < pMax → p i = p j) ∧
      (alpha = 1 → ∀ i j : Fin N, i.1 < activeCount → j.1 < activeCount → p i = p j) := by
  obtain ⟨_, hp_nn, hp_max, hp_zero, _⟩ :=
    (isConstrainedFeasible_iff N σSq pMax R activeCount p).mp hf
  set B : ℝ := pMax / σSq; have hB_pos : 0 < B := div_pos hpMax hσ
  have hstep : ∀ i j : Fin N, i.1 < activeCount → j.1 < activeCount →
      (alpha = 1 ∨ (0 < p i ∧ p i < pMax ∧ 0 < p j ∧ p j < pMax)) → p i = p j := by
    intro i j hi_act hj_act hcond; by_contra hij_val
    have hij : i ≠ j := fun h ↦ hij_val (by subst h; rfl)
    set x₀ : ℝ := p i / σSq; set x₁ : ℝ := p j / σSq
    have hx₀_nn : 0 ≤ x₀ := div_nonneg (hp_nn i) hσ.le
    have hx₁_nn : 0 ≤ x₁ := div_nonneg (hp_nn j) hσ.le
    have hx_ne : x₀ ≠ x₁ := fun h ↦ hij_val ((div_left_inj₀ hσ.ne').mp h)
    set M : ℝ := (1 + x₀) * (1 + x₁) - 1
    have hM_pos : 0 < M := by rcases lt_or_gt_of_ne hx_ne with _ | _ <;> (dsimp [M]; nlinarith)
    have hx₁_eq : x₁ = twoSlotPartner M x₀ := by
      rw [twoSlotPartner_def]; dsimp [M]; field_simp [(by linarith : (0 : ℝ) < 1 + x₀).ne']; ring
    have ⟨z, hz0, hzB, hw0, hwB, hlt⟩ : ∃ z, 0 ≤ z ∧ z ≤ B ∧ 0 ≤ twoSlotPartner M z ∧
        twoSlotPartner M z ≤ B ∧ twoSlotObj M alpha z < twoSlotObj M alpha x₀ := by
      rcases eq_or_lt_of_le hα1 with rfl | hα_lt
      · set xStar : ℝ := Real.sqrt (M + 1) - 1
        have hxStar_nn : 0 ≤ xStar := by
          dsimp [xStar]; linarith [Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ M + 1),
            Real.sqrt_one]
        have hself : twoSlotPartner M xStar = xStar := twoSlotPartner_self (by linarith)
        have hsq : (1 + xStar) * (1 + xStar) < (1 + (x₀ + x₁) / 2) * (1 + (x₀ + x₁) / 2) := by
          have hs : (1 + xStar) * (1 + xStar) = M + 1 := by
            dsimp [xStar]; linarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ M + 1)]
          rw [hs]; dsimp [M]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)]
        have hlt_avg : xStar < (x₀ + x₁) / 2 := by
          linarith [(mul_self_lt_mul_self_iff (by linarith : 0 ≤ 1 + xStar)
            (by linarith : 0 ≤ 1 + (x₀ + x₁) / 2)).mpr hsq]
        have hxStar_B : xStar ≤ B := by
          linarith [div_le_div_of_nonneg_right (hp_max i) hσ.le,
            div_le_div_of_nonneg_right (hp_max j) hσ.le]
        refine ⟨xStar, hxStar_nn, hxStar_B, hself.symm ▸ hxStar_nn, hself.symm ▸ hxStar_B, ?_⟩
        rw [twoSlotObj_def, twoSlotObj_def, hself, ← hx₁_eq, Real.rpow_one, Real.rpow_one,
          Real.rpow_one]; linarith
      · obtain ⟨hpi_pos, hpi_lt, hpj_pos, hpj_lt⟩ := hcond.resolve_left hα_lt.ne
        have hx₀_pos : 0 < x₀ := div_pos hpi_pos hσ; have hx₁_pos : 0 < x₁ := div_pos hpj_pos hσ
        have hx₀_lt : x₀ < B := div_lt_div_of_pos_right hpi_lt hσ
        have hx₁_lt : x₁ < B := div_lt_div_of_pos_right hpj_lt hσ
        set u : ℝ := max 0 ((M - B) / (1 + B)); set v : ℝ := min M B
        have hu0 : 0 ≤ u := le_max_left 0 _; have hvM : v ≤ M := min_le_left M B
        have hu_lt : u < x₀ :=
          max_lt hx₀_pos ((div_lt_iff₀ (by linarith : 0 < 1 + B)).mpr (by dsimp [M]; nlinarith))
        have hv_gt : x₀ < v := lt_min (by dsimp [M]; nlinarith) hx₀_lt
        have hne_s : x₀ ≠ Real.sqrt (M + 1) - 1 := fun heq ↦
          hx_ne ((hx₁_eq.trans (heq ▸ twoSlotPartner_self (by linarith))).symm)
        obtain ⟨z, hz_mem, hz_lt, _⟩ :=
          (twoSlotObj_box_min hM_pos hα0 hα_lt hu0 hvM hu_lt.le hv_gt.le).2 ⟨hu_lt, hv_gt, hne_s⟩
        have hz_nn : 0 ≤ z := le_trans hu0 hz_mem.1; have hz_M : z ≤ M := le_trans hz_mem.2 hvM
        have hmul := (div_le_iff₀ (by linarith : 0 < 1 + B)).mp
          (le_trans (le_max_right 0 _) hz_mem.1)
        exact ⟨z, hz_nn, le_trans hz_mem.2 (min_le_right M B),
          by rw [twoSlotPartner_def]; exact div_nonneg (by linarith) (by linarith),
          by rw [twoSlotPartner_def, div_le_iff₀ (by linarith : 0 < 1 + z)]; linarith, hz_lt⟩
    obtain ⟨q, hq_feas, hq_lt⟩ := twoSlot_partner_improvement hN hσ hγ hf hij hi_act hj_act
      hz0 hzB hw0 hwB hlt
    linarith [hmin q hq_feas]
  exact ⟨fun i j h1 h2 h3 h4 ↦ hstep i j (by by_contra h; linarith [hp_zero i (not_lt.mp h)])
    (by by_contra h; linarith [hp_zero j (not_lt.mp h)]) (Or.inr ⟨h1, h2, h3, h4⟩),
    fun hα i j hi hj ↦ hstep i j hi hj (Or.inl hα)⟩

/-- Interior uniformity of any peak-constrained minimizer: if `(activeCount, p)` minimizes
`avgConsPower` over `IsConstrainedFeasible N σSq pMax R` (`N > 0`, `σSq > 0`, `γ > 0`,
`0 < alpha ≤ 1`, `pMax > 0`), strictly interior slots `0 < p n < pMax` share a single value. -/
theorem two_level_of_peak_optimal {N activeCount : ℕ} (hN : 0 < N)
    {T p0 γ σSq alpha pMax R : ℝ} (hσ : 0 < σSq) (hγ : 0 < γ) (hα0 : 0 < alpha)
    (hα1 : alpha ≤ 1) (hpMax : 0 < pMax) {eSleep : ℝ → ℝ} {p : Fin N → ℝ}
    (hf : IsConstrainedFeasible N σSq pMax R activeCount p)
    (hmin : ∀ q : Fin N → ℝ, IsConstrainedFeasible N σSq pMax R activeCount q →
      avgConsPower N T p0 γ alpha eSleep activeCount p ≤
        avgConsPower N T p0 γ alpha eSleep activeCount q) :
    (∀ i j : Fin N, 0 < p i → p i < pMax → 0 < p j → p j < pMax → p i = p j) ∧
      (alpha = 1 → ∀ i j : Fin N, i.1 < activeCount → j.1 < activeCount → p i = p j) := by
  refine interior_uniform_of_loadDepPower_min hN hσ hγ hα0 hα1 hpMax hf fun q hq ↦ ?_
  have h := hmin q hq; rw [avgConsPower_def, avgConsPower_def] at h; linarith

private lemma sleepEnergy_mono_slots {N k m : ℕ} (hN : 0 < N) {T p0 : ℝ} (hT : 0 < T)
    {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) (hp0 : pSleep 0 ≤ p0)
    (hkm : k ≤ m) (hmN : m ≤ N) :
    (k : ℝ) / N * p0 + sleepEnergy pSleep (((N - k : ℕ) : ℝ) * T) / (N * T) ≤
      (m : ℝ) / N * p0 + sleepEnergy pSleep (((N - m : ℕ) : ℝ) * T) / (N * T) := by
  let t₁ : ℝ := ((N - m : ℕ) : ℝ) * T; let t₂ : ℝ := ((N - k : ℕ) : ℝ) * T
  have ht₁_nn : 0 ≤ t₁ := by dsimp [t₁]; positivity
  have ht₁₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hkm N)) hT.le
  have hint1 : IntervalIntegrable pSleep volume 0 t₁ :=
    (hanti.mono fun _ ht ↦ (Set.uIcc_of_le ht₁_nn ▸ ht).1).intervalIntegrable
  have hint2 : IntervalIntegrable pSleep volume t₁ t₂ :=
    (hanti.mono fun _ ht ↦ le_trans ht₁_nn (Set.uIcc_of_le ht₁₂ ▸ ht).1).intervalIntegrable
  have hsplit : sleepEnergy pSleep t₂ - sleepEnergy pSleep t₁ = ∫ x in t₁..t₂, pSleep x := by
    rw [sleepEnergy_def, sleepEnergy_def,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]; ring
  have hint_ub : ∫ x in t₁..t₂, pSleep x ≤ (t₂ - t₁) * p0 := by
    rw [← show ∫ _x in t₁..t₂, p0 = (t₂ - t₁) * p0 by simp [smul_eq_mul]]
    exact intervalIntegral.integral_mono_on ht₁₂ hint2 intervalIntegrable_const fun x hx ↦
      le_trans (hanti le_rfl (le_trans ht₁_nn hx.1) (le_trans ht₁_nn hx.1)) hp0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv := div_le_div_of_nonneg_right (hsplit.le.trans hint_ub) (mul_pos hNpos hT).le
  rw [show (t₂ - t₁) * p0 / ((N : ℝ) * T) = (m : ℝ) / N * p0 - (k : ℝ) / N * p0 by
    dsimp [t₁, t₂]; rw [Nat.cast_sub (le_trans hkm hmN), Nat.cast_sub hmN]
    field_simp [hNpos.ne', hT.ne']; ring, sub_div] at hdiv; dsimp [t₁, t₂] at hdiv; linarith

private lemma exists_constrained_minimizer {N : ℕ} (hN : 0 < N)
    {T p0 γ σSq alpha pMax R : ℝ} (hσ : 0 < σSq) (hα0 : 0 < alpha) (hpMax : 0 ≤ pMax)
    (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) (eSleep : ℝ → ℝ) :
    ∃ (mStar : ℕ) (pStar : Fin N → ℝ), IsConstrainedFeasible N σSq pMax R mStar pStar ∧
      ∀ (m : ℕ) (p : Fin N → ℝ), IsConstrainedFeasible N σSq pMax R m p →
        avgConsPower N T p0 γ alpha eSleep mStar pStar ≤
          avgConsPower N T p0 γ alpha eSleep m p := by
  classical
  let S : ℕ → Set (Fin N → ℝ) := fun m ↦ {p : Fin N → ℝ | IsConstrainedFeasible N σSq pMax R m p}
  let B : Set (Fin N → ℝ) := Set.pi Set.univ fun _ : Fin N ↦ Set.Icc 0 pMax
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have havg : ContinuousOn (avgRate N σSq) B := by
    rw [show avgRate N σSq =
        fun q : Fin N → ℝ ↦ (∑ n : Fin N, Real.log (1 + q n / σSq) / Real.log 2) / N by
      ext q; simp [avgRate_def, slotRate_def, Real.logb]]
    refine (continuousOn_finsetSum Finset.univ fun n _ ↦ ?_).div_const (N : ℝ)
    refine ContinuousOn.div_const (ContinuousOn.log ?_ fun q hq ↦
      ne_of_gt (by linarith [div_nonneg (hq n (Set.mem_univ n)).1 hσ.le])) (Real.log 2)
    exact (continuous_const.add
      ((continuous_apply n : Continuous fun q : Fin N → ℝ ↦ q n).div_const σSq)).continuousOn
  have hslice : ∀ m, (S m).Nonempty →
      ∃ pm ∈ S m, ∀ q ∈ S m, avgConsPower N T p0 γ alpha eSleep m pm ≤
        avgConsPower N T p0 γ alpha eSleep m q := fun m hne ↦ by
    have hm : m ≤ N := ((isConstrainedFeasible_iff N σSq pMax R m hne.some).mp hne.some_mem).1
    let Z : Set (Fin N → ℝ) := ⋂ n : {n : Fin N // m ≤ n.1}, (fun q : Fin N → ℝ ↦ q n.1) ⁻¹' {0}
    have hZ : IsClosed Z :=
      isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_apply _)
    have heq : S m = (B ∩ (avgRate N σSq) ⁻¹' {R}) ∩ Z := by
      ext p; simp only [S, B, Z, Set.mem_ofPred_eq, isConstrainedFeasible_iff, Set.mem_inter_iff,
        Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_iInter, Set.mem_Icc, Subtype.forall]
      exact ⟨fun h ↦ ⟨⟨fun n ↦ ⟨h.2.1 n, h.2.2.1 n⟩, h.2.2.2.2⟩, h.2.2.2.1⟩,
        fun ⟨⟨hb, hr⟩, hz⟩ ↦ ⟨hm, fun n ↦ (hb n).1, fun n ↦ (hb n).2, hz, hr⟩⟩
    have hcomp : IsCompact (S m) := heq ▸ hB.of_isClosed_subset
      ((havg.preimage_isClosed_of_isClosed hB.isClosed isClosed_singleton).inter hZ)
      (Set.inter_subset_left.trans Set.inter_subset_left)
    have hcont : ContinuousOn (avgConsPower N T p0 γ alpha eSleep m) (S m) := by
      rw [show avgConsPower N T p0 γ alpha eSleep m = fun q : Fin N → ℝ ↦
          (m : ℝ) / N * p0 + ((γ / N) * ∑ n : Fin N, (q n) ^ alpha) +
            eSleep (((N - m : ℕ) : ℝ) * T) / (N * T) by
        ext q; rw [avgConsPower_def, loadDepPower_def]]
      exact (continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum Finset.univ
        fun n _ ↦ (continuous_apply n).continuousOn.rpow_const fun _ _ ↦ Or.inr hα0.le))).add
        continuousOn_const
    obtain ⟨pm, hpm, hmin⟩ := hcomp.exists_isMinOn hne hcont; exact ⟨pm, hpm, fun q hq ↦ hmin hq⟩
  let F : Finset ℕ := (Finset.Iic N).filter fun m ↦ (S m).Nonempty
  obtain ⟨m0, p0_f, hp0_f⟩ :=
    (isConstrainedFeasible_iff_rate_mem_Icc hN hσ hpMax).mpr ⟨hR0, hRMax⟩
  have hF_ne : F.attach.Nonempty := Finset.attach_nonempty_iff.mpr ⟨m0, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr ((isConstrainedFeasible_iff _ _ _ _ _ _).mp hp0_f).1, p0_f, hp0_f⟩⟩
  let best (x : {m // m ∈ F}) : Fin N → ℝ := (hslice x.1 (Finset.mem_filter.mp x.2).2).choose
  have hbest (x : {m // m ∈ F}) := (hslice x.1 (Finset.mem_filter.mp x.2).2).choose_spec
  obtain ⟨xStar, _, hxMin⟩ :=
    F.attach.exists_min_image (fun x ↦ avgConsPower N T p0 γ alpha eSleep x.1 (best x)) hF_ne
  refine ⟨xStar.1, best xStar, (hbest xStar).1, fun m p hp ↦ ?_⟩
  let xm : {k // k ∈ F} := ⟨m, Finset.mem_filter.mpr
    ⟨Finset.mem_Iic.mpr ((isConstrainedFeasible_iff N σSq pMax R m p).mp hp).1, p, hp⟩⟩
  exact le_trans (hxMin xm (Finset.mem_attach F xm)) ((hbest xm).2 p hp)

/-- Existence of a global peak-constrained minimizer in two-level form: for antitone sleep power
bounded by `p0` and feasible target rate `0 ≤ R ≤ maxSlotRate σSq pMax`, there exist `nMax`,
`nMid` (`nMax + nMid ≤ N`) and `0 ≤ pMid ≤ pMax` such that `twoLevelAlloc` is feasible and
globally minimizes `avgConsPower` over all peak-constrained feasible allocations. -/
theorem exists_two_level_optimal {N : ℕ} (hN : 0 < N) {T p0 γ σSq alpha pMax R : ℝ}
    (hT : 0 < T) (hσ : 0 < σSq) (hγ : 0 ≤ γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    (hpMax : 0 ≤ pMax) (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax)
    {pSleep : ℝ → ℝ} (hanti : AntitoneOn pSleep (Set.Ici 0)) (hp0 : pSleep 0 ≤ p0) :
    ∃ (nMax nMid : ℕ) (pMid : ℝ),
      nMax + nMid ≤ N ∧ 0 ≤ pMid ∧ pMid ≤ pMax ∧ (nMid = 0 → pMid = 0) ∧
      (0 < nMid →
        pMid = (2 ^ (((N : ℝ) * R - (nMax : ℝ) * maxSlotRate σSq pMax) / nMid) - 1) * σSq) ∧
      IsConstrainedFeasible N σSq pMax R (nMax + nMid) (twoLevelAlloc N nMax nMid pMax pMid) ∧
      ∀ (activeCount : ℕ) (p : Fin N → ℝ), IsConstrainedFeasible N σSq pMax R activeCount p →
        avgConsPower N T p0 γ alpha (sleepEnergy pSleep) (nMax + nMid)
            (twoLevelAlloc N nMax nMid pMax pMid) ≤
          avgConsPower N T p0 γ alpha (sleepEnergy pSleep) activeCount p := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · refine ⟨0, 0, 0, Nat.zero_le N, le_rfl, hpMax, fun _ ↦ rfl,
      fun h ↦ absurd h (Nat.lt_irrefl 0),
      isConstrainedFeasible_twoLevelAlloc hN (Nat.zero_le N) hpMax le_rfl hpMax (by simp),
      fun k p hf ↦ ?_⟩
    have hgen := (lemma_no_max_problem_general hN hT hσ hγ hα0 hα1 le_rfl hanti hp0).2.2
      k p hf.isRateFeasible
    rw [unconstrainedOptSlots_rate_zero] at hgen
    simpa [show twoLevelAlloc N 0 0 pMax 0 = uniformActivePower N 0 σSq 0 by
      ext n; simp [twoLevelAlloc_apply, uniformActivePower_apply]] using hgen
  · have hpMax_pos : 0 < pMax := lt_of_le_of_ne hpMax fun h ↦ by
      rw [← h, maxSlotRate_def, slotRate_zero] at hRMax; linarith
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · set rMax := maxSlotRate σSq pMax; have hrMax_pos : 0 < rMax := maxSlotRate_pos hσ hpMax_pos
      set k := ⌈(N : ℝ) * R / rMax⌉₊; have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
      have hk_le_N : k ≤ N := Nat.ceil_le.mpr
        ((div_le_iff₀ hrMax_pos).mpr (mul_le_mul_of_nonneg_left hRMax (Nat.cast_nonneg N)))
      set nMax := k - 1; have hk_eq : nMax + 1 = k := Nat.sub_add_cancel hk_pos
      have hnMax_lt := (lt_div_iff₀ hrMax_pos).mp (Nat.lt_ceil.mp (by omega : nMax < k))
      have hrRem_le : (N : ℝ) * R - (nMax : ℝ) * rMax ≤ rMax := by
        have hle : (N : ℝ) * R ≤ (k : ℝ) * rMax := (div_le_iff₀ hrMax_pos).mp (Nat.le_ceil _)
        rw [← hk_eq, Nat.cast_add, Nat.cast_one] at hle; linarith
      set rRem := (N : ℝ) * R - (nMax : ℝ) * rMax; set pMid := (2 ^ rRem - 1) * σSq
      have hpMid_nn : 0 ≤ pMid := mul_nonneg
        (sub_nonneg.mpr (Real.one_le_rpow one_le_two (by dsimp [rRem]; linarith))) hσ.le
      have hpMid_max : pMid ≤ pMax := (le_maxSlotRate_iff hσ hpMax).mp hrRem_le
      have hrate_k : (nMax : ℝ) * slotRate σSq pMax + (1 : ℕ) * slotRate σSq pMid = (N : ℝ) * R :=
        by rw [← maxSlotRate_def, (slotRate_eq_iff hσ hpMid_nn).mpr rfl]; dsimp [rRem, rMax]; ring
      refine ⟨nMax, 1, pMid, hk_eq ▸ hk_le_N, hpMid_nn, hpMid_max,
        fun h ↦ False.elim (Nat.one_ne_zero h), fun _ ↦ by simp [pMid, rRem],
        isConstrainedFeasible_twoLevelAlloc hN (hk_eq ▸ hk_le_N) hpMax hpMid_nn hpMid_max hrate_k,
        fun m p hfp ↦ ?_⟩
      have hf := (isConstrainedFeasible_iff N σSq pMax R m p).mp hfp
      have hm_rate : (N : ℝ) * R ≤ (m : ℝ) * rMax := by
        have hr :=
          (div_eq_iff hNpos.ne').mp ((avgRate_eq_sum_lt hf.2.2.2.1).symm.trans hf.2.2.2.2)
        have hub : (∑ n with n.1 < m, slotRate σSq (p n)) ≤ (m : ℝ) * rMax :=
          (Finset.sum_le_sum fun n _ ↦ (slotRate_strictMonoOn hσ).monotoneOn
            (hf.2.1 n) hpMax (hf.2.2.1 n)).trans_eq
            (by rw [Finset.sum_const, card_filter_lt hf.1, nsmul_eq_mul, ← maxSlotRate_def])
        linarith
      have hk_le_m : nMax + 1 ≤ m := hk_eq ▸ Nat.ceil_le.mpr ((div_le_iff₀ hrMax_pos).mpr hm_rate)
      simp only [avgConsPower_def, loadDepPower_def, zero_div, zero_mul, add_zero]
      exact sleepEnergy_mono_slots hN hT hanti hp0 hk_le_m hf.1
    · classical
      obtain ⟨mStar, pStar, hpStar_feas, hpStar_min⟩ := exists_constrained_minimizer hN
        (T := T) (p0 := p0) (γ := γ) hσ hα0 hpMax hRpos.le hRMax (sleepEnergy pSleep)
      have hunif := (two_level_of_peak_optimal hN hσ hγ_pos hα0 hα1 hpMax_pos hpStar_feas
        fun q hq ↦ hpStar_min mStar q hq).1
      have hf := (isConstrainedFeasible_iff N σSq pMax R mStar pStar).mp hpStar_feas
      let Apos : Finset (Fin N) := Finset.univ.filter fun n : Fin N ↦ 0 < pStar n
      let Amax : Finset (Fin N) := Apos.filter fun n ↦ pStar n = pMax
      let Amid : Finset (Fin N) := Apos.filter fun n ↦ pStar n ≠ pMax
      have hdisj : Disjoint Amax Amid := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : Amax ∪ Amid = Apos := Finset.filter_union_filter_not_eq _ Apos
      set nMax := Amax.card; set nMid := Amid.card
      have hsum_le_m : nMax + nMid ≤ mStar := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, ← card_filter_lt hf.1]
        exact Finset.card_le_card fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ n, by
          by_contra hge; exact (Finset.mem_filter.mp hn).2.ne' (hf.2.2.2.1 n (not_lt.mp hge))⟩
      have hle_N : nMax + nMid ≤ N := le_trans hsum_le_m hf.1
      have hAmid_mem : ∀ n ∈ Amid, 0 < pStar n ∧ pStar n < pMax := fun n hn ↦
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2,
          lt_of_le_of_ne (hf.2.2.1 n) (Finset.mem_filter.mp hn).2⟩
      let pMid : ℝ := if hne : Amid.Nonempty then pStar hne.choose else 0
      have hpMid_bounds : 0 ≤ pMid ∧ pMid ≤ pMax := by
        dsimp [pMid]; split_ifs with hne
        · exact ⟨(hAmid_mem _ hne.choose_spec).1.le, (hAmid_mem _ hne.choose_spec).2.le⟩
        · exact ⟨le_rfl, hpMax⟩
      have hsum_pStar : ∀ f : ℝ → ℝ, f 0 = 0 →
          ∑ n : Fin N, f (pStar n) = (nMax : ℝ) * f pMax + (nMid : ℝ) * f pMid := fun f hf0 ↦ by
        have hsub : ∑ n : Fin N, f (pStar n) = ∑ n ∈ Amax ∪ Amid, f (pStar n) :=
          (Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ by
            rw [hunion, Finset.mem_filter] at hn
            rw [le_antisymm (not_lt.mp fun h ↦ hn ⟨Finset.mem_univ n, h⟩) (hf.2.1 n), hf0]).symm
        have hmid : ∀ n ∈ Amid, pStar n = pMid := fun n hn ↦ by
          dsimp [pMid]; split_ifs with hne
          · exact hunif n hne.choose (hAmid_mem n hn).1 (hAmid_mem n hn).2
              (hAmid_mem _ hne.choose_spec).1 (hAmid_mem _ hne.choose_spec).2
          · exact False.elim (hne ⟨n, hn⟩)
        rw [hsub, Finset.sum_union hdisj,
          Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2],
          Finset.sum_const, nsmul_eq_mul,
          Finset.sum_congr rfl fun n hn ↦ by rw [hmid n hn], Finset.sum_const, nsmul_eq_mul]
      have hrate_eq :
          (nMax : ℝ) * slotRate σSq pMax + (nMid : ℝ) * slotRate σSq pMid = (N : ℝ) * R := by
        have hr := hf.2.2.2.2
        rw [avgRate_def, hsum_pStar (slotRate σSq) (slotRate_zero σSq)] at hr
        linarith [(div_eq_iff hNpos.ne').mp hr]
      have hpMid_zero : nMid = 0 → pMid = 0 := fun h0 ↦ by
        have hemp : Amid = ∅ := Finset.card_eq_zero.mp h0; dsimp [pMid]
        split_ifs with hne <;> [exact absurd (hemp ▸ hne) Finset.not_nonempty_empty; rfl]
      have hpMid_pos_eq : 0 < nMid →
          pMid = (2 ^ (((N : ℝ) * R - (nMax : ℝ) * maxSlotRate σSq pMax) / nMid) - 1) * σSq :=
        fun hpos ↦ (slotRate_eq_iff hσ hpMid_bounds.1).mp
          ((eq_div_iff (Nat.cast_pos.mpr hpos).ne').mpr (by rw [maxSlotRate_def]; linarith))
      refine ⟨nMax, nMid, pMid, hle_N, hpMid_bounds.1, hpMid_bounds.2, hpMid_zero, hpMid_pos_eq,
        isConstrainedFeasible_twoLevelAlloc hN hle_N hpMax hpMid_bounds.1 hpMid_bounds.2 hrate_eq,
        fun activeCount p hfeas ↦ le_trans ?_ (hpStar_min activeCount p hfeas)⟩
      rw [avgConsPower_def, avgConsPower_def, loadDepPower_twoLevelAlloc hle_N hα0,
        loadDepPower_def, hsum_pStar (fun t : ℝ ↦ t ^ alpha) (Real.zero_rpow hα0.ne')]
      linarith [sleepEnergy_mono_slots hN hT hanti hp0 hsum_le_m hf.1]

/-- Mid-level slot power determined by residual rate `(N R - nMax R_max) / nMid` when `nMid > 0`,
and `0` when `nMid = 0`. -/
@[nolint defsWithUnderscore]
def twoLevelMidPower (N nMax nMid : ℕ) (σSq pMax R : ℝ) : ℝ :=
  if nMid = 0 then 0
  else (2 ^ (((N : ℝ) * R - (nMax : ℝ) * maxSlotRate σSq pMax) / nMid) - 1) * σSq

/-- Definitional unfolding of `twoLevelMidPower`. -/
theorem twoLevelMidPower_def (N nMax nMid : ℕ) (σSq pMax R : ℝ) :
    twoLevelMidPower N nMax nMid σSq pMax R = if nMid = 0 then 0
      else (2 ^ (((N : ℝ) * R - (nMax : ℝ) * maxSlotRate σSq pMax) / nMid) - 1) * σSq := by rfl

/-- Canonical two-level candidate allocation indexed by `(nMax, nMid)`. -/
@[nolint defsWithUnderscore]
def twoLevelGridAlloc (N nMax nMid : ℕ) (σSq pMax R : ℝ) : Fin N → ℝ :=
  twoLevelAlloc N nMax nMid pMax (twoLevelMidPower N nMax nMid σSq pMax R)

/-- Definitional unfolding of `twoLevelGridAlloc`. -/
theorem twoLevelGridAlloc_def (N nMax nMid : ℕ) (σSq pMax R : ℝ) :
    twoLevelGridAlloc N nMax nMid σSq pMax R =
      twoLevelAlloc N nMax nMid pMax (twoLevelMidPower N nMax nMid σSq pMax R) := by rfl

/-- Under constant sleep power (`pSleep ≤ p0`), `optConstrainedPower` is attained on the finite
grid of allocations `twoLevelGridAlloc N nMax nMid σSq pMax R` with `nMax + nMid ≤ N`. -/
theorem optConstrainedPower_eq_twoLevelGridAlloc {N : ℕ} (hN : 0 < N)
    {p0 pSleep γ σSq alpha pMax R : ℝ} (hpSleep : pSleep ≤ p0) (hγ : 0 ≤ γ)
    (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) (hpMax : 0 ≤ pMax)
    (hR0 : 0 ≤ R) (hRMax : R ≤ maxSlotRate σSq pMax) :
    ∃ nMax nMid : ℕ, nMax + nMid ≤ N ∧
      IsConstrainedFeasible N σSq pMax R (nMax + nMid)
        (twoLevelGridAlloc N nMax nMid σSq pMax R) ∧
      optConstrainedPower N p0 pSleep γ σSq alpha pMax R =
        avgConsPowerConstSleep N p0 pSleep γ alpha (nMax + nMid)
          (twoLevelGridAlloc N nMax nMid σSq pMax R) := by
  obtain ⟨nMax, nMid, pMid, hle, _, _, hz, hpos, hfeas, hmin⟩ :=
    exists_two_level_optimal hN (T := 1) zero_lt_one hσ hγ hα0 hα1 hpMax hR0 hRMax
      (pSleep := fun _ ↦ pSleep) antitoneOn_const hpSleep
  have halloc_eq : twoLevelAlloc N nMax nMid pMax pMid =
      twoLevelGridAlloc N nMax nMid σSq pMax R := by
    rw [twoLevelGridAlloc_def]; congr 1; rw [twoLevelMidPower_def]
    rcases Nat.eq_zero_or_pos nMid with rfl | hn_pos
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hz rfl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne', hpos hn_pos]
  rw [halloc_eq] at hfeas hmin
  refine ⟨nMax, nMid, hle, hfeas, le_antisymm (optConstrainedPower_le hγ hfeas)
    (le_optConstrainedPower ⟨nMax + nMid, _, hfeas⟩ fun k p hkp ↦ ?_)⟩
  have h := hmin k p hkp
  rwa [funext (sleepEnergy_const pSleep), avgConsPower_constSleep_eq N zero_lt_one,
    avgConsPower_constSleep_eq N zero_lt_one] at h

end Papers.arxiv_2303_17898
