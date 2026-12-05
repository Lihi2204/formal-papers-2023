module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.HittingTime

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Hitting Times and Lorden's Overshoot Integral Inequality

This module defines the delayed partial sums `delayedPartialSum`, the delayed hitting time
`delayedHittingTime`, and the deterministic sequence overshoot `seqOvershoot`, together with
their `@[simp]`/`_def` API, stopping-time measurability, `MemLp` stability, and the
deterministic Lorden overshoot integral inequality used in the Appendix proposition of
*Quickest Change Detection with Controlled Sensing*.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2310.17223».delayedPartialSum`: cumulative partial sum `∑_{i=w+1}^n Y_i`.
* `Papers.«arxiv-2310.17223».delayedHittingTime`: first time `n > w` with `b ≤ S_n`.
* `Papers.«arxiv-2310.17223».isStoppingTime_delayedHittingTime`: stopping-time property for
  adapted real sequences.
* `Papers.«arxiv-2310.17223».seqPartialSum`, `Papers.«arxiv-2310.17223».seqHittingTime`,
  `Papers.«arxiv-2310.17223».seqOvershoot`: deterministic sequence partial sums, hitting times,
  and overshoots.
* `Papers.«arxiv-2310.17223».lorden_overshoot_integral_le`: deterministic Lorden overshoot
  integral inequality `0 ≤ 2 * ∫_0^b R_c dc ≤ ∑_{n=w+1}^{τ_b} y_n^2 - R_b^2`.
* `Papers.«arxiv-2310.17223».overshoot_sq_le_sum_sq_of_ne_top`: pathwise squared-overshoot
  domination by the stopped sum of squares.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2310_17223

/-! ### Delayed partial sums -/

section DelayedPartialSum

variable {Ω : Type*}

/-- The delayed cumulative partial sum `∑ i ∈ Finset.Icc (w + 1) n, Y i ω` starting after
window index `w`. -/
def delayedPartialSum (Y : ℕ → Ω → ℝ) (w n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc (w + 1) n, Y i ω

/-- Definitional formula for `delayedPartialSum`. -/
theorem delayedPartialSum_def (Y : ℕ → Ω → ℝ) (w n : ℕ) :
    delayedPartialSum Y w n = fun ω ↦ ∑ i ∈ Finset.Icc (w + 1) n, Y i ω := by
  rfl

/-- Pointwise evaluation of `delayedPartialSum`. -/
@[simp, grind =]
theorem delayedPartialSum_apply (Y : ℕ → Ω → ℝ) (w n : ℕ) (ω : Ω) :
    delayedPartialSum Y w n ω = ∑ i ∈ Finset.Icc (w + 1) n, Y i ω := by
  rfl

/-- For `n ≤ w`, the delayed partial sum vanishes identically. -/
theorem delayedPartialSum_of_le (Y : ℕ → Ω → ℝ) {w n : ℕ} (hn : n ≤ w) (ω : Ω) :
    delayedPartialSum Y w n ω = 0 := by
  simp [delayedPartialSum, Nat.lt_succ_of_le hn]

/-- At `n = w`, the delayed partial sum is zero. -/
theorem delayedPartialSum_self (Y : ℕ → Ω → ℝ) (w : ℕ) (ω : Ω) :
    delayedPartialSum Y w w ω = 0 :=
  delayedPartialSum_of_le Y le_rfl ω

/-- Step-one recursion `S_{n+1}(ω) = S_n(ω) + Y_{n+1}(ω)` when `w ≤ n`. -/
theorem delayedPartialSum_succ_of_le (Y : ℕ → Ω → ℝ) {w n : ℕ} (hn : w ≤ n) (ω : Ω) :
    delayedPartialSum Y w (n + 1) ω = delayedPartialSum Y w n ω + Y (n + 1) ω := by
  simp only [delayedPartialSum_apply]
  have hsub : Finset.Icc (w + 1) (n + 1) = insert (n + 1) (Finset.Icc (w + 1) n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsub, Finset.sum_insert (by simp), add_comm]

/-- Shifted range representation of `delayedPartialSum` at `w + m`. -/
theorem delayedPartialSum_eq_sum_range (Y : ℕ → Ω → ℝ) (w m : ℕ) (ω : Ω) :
    delayedPartialSum Y w (w + m) ω = ∑ k ∈ Finset.range m, Y (k + w + 1) ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, delayedPartialSum_succ_of_le Y (Nat.le_add_right w m), Finset.sum_range_succ,
      ih, add_comm m w]

/-- Monotonicity of `delayedPartialSum` in the increment sequence. -/
theorem delayedPartialSum_mono {Y₁ Y₂ : ℕ → Ω → ℝ} (hle : ∀ n ω, Y₁ n ω ≤ Y₂ n ω)
    (w n : ℕ) (ω : Ω) :
    delayedPartialSum Y₁ w n ω ≤ delayedPartialSum Y₂ w n ω :=
  Finset.sum_le_sum fun i _ ↦ hle i ω

end DelayedPartialSum

section DelayedPartialSumMeasurability

variable {Ω : Type*} {mΩ₀ : MeasurableSpace Ω}

/-- If `Y n` is `𝒢 n`-strongly measurable for `1 ≤ n`, then `delayedPartialSum Y w` is
strongly adapted to `𝒢`. -/
theorem stronglyAdapted_delayedPartialSum {𝒢 : Filtration ℕ mΩ₀} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n)) (w : ℕ) :
    StronglyAdapted 𝒢 (delayedPartialSum Y w) := by
  intro n
  change StronglyMeasurable[𝒢 n] (fun ω ↦ ∑ i ∈ Finset.Icc (w + 1) n, Y i ω)
  let _ : MeasurableSpace Ω := 𝒢 n
  refine Finset.stronglyMeasurable_fun_sum (Finset.Icc (w + 1) n) fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact (hY i (by omega)).mono (𝒢.mono hi.2)

/-- If each increment `Y n` (`1 ≤ n`) belongs to `L^p(P)`, then so does
`delayedPartialSum Y w n`. -/
theorem memLp_delayedPartialSum {P : Measure Ω} {p : ℝ≥0∞} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, 1 ≤ n → MemLp (Y n) p P) (w n : ℕ) :
    MemLp (delayedPartialSum Y w n) p P := by
  rw [delayedPartialSum_def]
  exact memLp_finsetSum (Finset.Icc (w + 1) n) fun i hi ↦ hY i (by
    rw [Finset.mem_Icc] at hi; omega)

/-- If each increment `Y n` (`1 ≤ n`) is `P`-integrable, then so is
`delayedPartialSum Y w n`. -/
theorem integrable_delayedPartialSum {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, 1 ≤ n → Integrable (Y n) P) (w n : ℕ) :
    Integrable (delayedPartialSum Y w n) P := by
  rw [delayedPartialSum_def]
  exact integrable_finsetSum (Finset.Icc (w + 1) n) fun i hi ↦ hY i (by
    rw [Finset.mem_Icc] at hi; omega)

end DelayedPartialSumMeasurability

/-! ### Delayed hitting times -/

section DelayedHittingTime

variable {Ω : Type*}

/-- The first index `n > w` at which `delayedPartialSum Y w n ω ≥ b`, valued in `WithTop ℕ`
(`⊤` if never reached). -/
noncomputable def delayedHittingTime (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ delayedPartialSum Y w n ω})

/-- Definitional formula for `delayedHittingTime`. -/
theorem delayedHittingTime_def (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) :
    delayedHittingTime Y w b = fun ω ↦
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ delayedPartialSum Y w n ω}) := by
  rfl

/-- Pointwise evaluation of `delayedHittingTime`. -/
@[simp]
theorem delayedHittingTime_apply (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y w b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ b ≤ delayedPartialSum Y w n ω}) := by
  rfl

/-- Equivalence between `delayedHittingTime` and Mathlib's `hittingAfter`. -/
theorem delayedHittingTime_eq_hittingAfter (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y w b ω = hittingAfter (delayedPartialSum Y w) (Set.Ici b) (w + 1) ω := by
  classical
  rw [delayedHittingTime_apply, hittingAfter_def]
  dsimp only
  set S : Set ℕ := {n : ℕ | w < n ∧ b ≤ delayedPartialSum Y w n ω}
  have hS_eq : {i : ℕ | w + 1 ≤ i ∧ delayedPartialSum Y w i ω ∈ Set.Ici b} = S := by
    ext i
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ici, Nat.succ_le_iff]
  rw [hS_eq]
  by_cases hne : S.Nonempty
  · have hex : ∃ j, w + 1 ≤ j ∧ delayedPartialSum Y w j ω ∈ Set.Ici b := by
      rcases hne with ⟨j, hj⟩
      exact ⟨j, Nat.succ_le_of_lt hj.1, hj.2⟩
    split_ifs with h_hit
    · refine le_antisymm ?_ ?_
      · exact sInf_le ⟨sInf S, Nat.sInf_mem hne, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨k, hk, rfl⟩
        exact WithTop.coe_le_coe.mpr (Nat.sInf_le hk)
    · exact absurd hex h_hit
  · have hn : ¬ ∃ j, w + 1 ≤ j ∧ delayedPartialSum Y w j ω ∈ Set.Ici b := by
      rintro ⟨j, hj₁, hj₂⟩
      exact hne ⟨j, hj₁, hj₂⟩
    split_ifs with h_hit
    · exact absurd h_hit hn
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, sInf_empty]

/-- `delayedHittingTime` is a `𝒢`-stopping time when `Y` is adapted for `n ≥ 1`. -/
theorem isStoppingTime_delayedHittingTime {mΩ₀ : MeasurableSpace Ω} {𝒢 : Filtration ℕ mΩ₀}
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, 1 ≤ n → StronglyMeasurable[𝒢 n] (Y n)) (w : ℕ) (b : ℝ) :
    IsStoppingTime 𝒢 (delayedHittingTime Y w b) := by
  have heq : delayedHittingTime Y w b = hittingAfter (delayedPartialSum Y w) (Set.Ici b) (w + 1) :=
    funext (delayedHittingTime_eq_hittingAfter Y w b)
  rw [heq]
  exact (stronglyAdapted_delayedPartialSum hY w).adapted.isStoppingTime_hittingAfter
    measurableSet_Ici

/-- `delayedHittingTime` is always at least `w + 1`. -/
theorem succ_le_delayedHittingTime (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) :
    ((w + 1 : ℕ) : WithTop ℕ) ≤ delayedHittingTime Y w b ω := by
  rw [delayedHittingTime_eq_hittingAfter]
  exact le_hittingAfter ω

/-- `delayedHittingTime` is strictly greater than `w` in `WithTop ℕ`. -/
theorem lt_delayedHittingTime (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) :
    (w : WithTop ℕ) < delayedHittingTime Y w b ω :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self w))
    (succ_le_delayedHittingTime Y w b ω)

/-- Whenever `delayedHittingTime` is finite, its untopped integer value is strictly greater
than `w`. -/
theorem lt_untopA_delayedHittingTime {Y : ℕ → Ω → ℝ} {w : ℕ} {b : ℝ} {ω : Ω}
    (hfin : delayedHittingTime Y w b ω ≠ ⊤) :
    w < (delayedHittingTime Y w b ω).untopA := by
  have hle := succ_le_delayedHittingTime Y w b ω
  lift delayedHittingTime Y w b ω to ℕ using hfin with m
  exact Nat.lt_of_succ_le (WithTop.coe_le_coe.mp hle)

/-- Characterization of `delayedHittingTime Y w b ω ≤ i`. -/
theorem delayedHittingTime_le_iff (Y : ℕ → Ω → ℝ) (w i : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y w b ω ≤ i ↔ ∃ j ∈ Set.Icc (w + 1) i, b ≤ delayedPartialSum Y w j ω := by
  rw [delayedHittingTime_eq_hittingAfter]
  exact hittingAfter_le_iff

/-- Characterization of `delayedHittingTime Y w b ω < i`. -/
theorem delayedHittingTime_lt_iff (Y : ℕ → Ω → ℝ) (w i : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y w b ω < i ↔ ∃ j ∈ Set.Ico (w + 1) i, b ≤ delayedPartialSum Y w j ω := by
  rw [delayedHittingTime_eq_hittingAfter]
  exact hittingAfter_lt_iff

/-- Characterization of `delayedHittingTime Y w b ω = ⊤`. -/
theorem delayedHittingTime_eq_top_iff (Y : ℕ → Ω → ℝ) (w : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y w b ω = ⊤ ↔ ∀ j, w < j → delayedPartialSum Y w j ω < b := by
  rw [delayedHittingTime_eq_hittingAfter, hittingAfter_eq_top_iff]
  simp only [Set.mem_Ici, not_le, Nat.succ_le_iff]

/-- At a finite hitting time, the delayed partial sum is at least `b`. -/
theorem le_delayedPartialSum_delayedHittingTime {Y : ℕ → Ω → ℝ} {w : ℕ} {b : ℝ} {ω : Ω}
    (hfin : delayedHittingTime Y w b ω ≠ ⊤) :
    b ≤ delayedPartialSum Y w (delayedHittingTime Y w b ω).untopA ω := by
  rw [delayedHittingTime_eq_hittingAfter] at hfin ⊢
  exact hittingAfter_mem_set_of_ne_top hfin

/-- Prior to `delayedHittingTime`, every delayed partial sum after `w` is strictly below `b`. -/
theorem delayedPartialSum_lt_of_lt_delayedHittingTime {Y : ℕ → Ω → ℝ} {w k : ℕ} {b : ℝ} {ω : Ω}
    (hk₁ : w < k) (hk₂ : (k : WithTop ℕ) < delayedHittingTime Y w b ω) :
    delayedPartialSum Y w k ω < b := by
  rw [delayedHittingTime_eq_hittingAfter] at hk₂
  have hnot := notMem_of_lt_hittingAfter hk₂ (Nat.succ_le_of_lt hk₁)
  exact not_le.mp hnot

/-- Larger increments yield smaller or equal hitting times. -/
theorem delayedHittingTime_anti_process {Y₁ Y₂ : ℕ → Ω → ℝ} (hle : ∀ n ω, Y₁ n ω ≤ Y₂ n ω)
    (w : ℕ) (b : ℝ) (ω : Ω) :
    delayedHittingTime Y₂ w b ω ≤ delayedHittingTime Y₁ w b ω := by
  by_cases htop : delayedHittingTime Y₁ w b ω = ⊤
  · rw [htop]; exact le_top
  · have hmem := le_delayedPartialSum_delayedHittingTime htop
    have hlt := lt_untopA_delayedHittingTime htop
    have hle_sum := hmem.trans (delayedPartialSum_mono hle w _ ω)
    have hle_i : delayedHittingTime Y₂ w b ω ≤ ((delayedHittingTime Y₁ w b ω).untopA : ℕ) :=
      (delayedHittingTime_le_iff Y₂ w _ b ω).mpr
        ⟨(delayedHittingTime Y₁ w b ω).untopA, ⟨hlt, le_rfl⟩, hle_sum⟩
    lift delayedHittingTime Y₁ w b ω to ℕ using htop with m
    exact hle_i

/-- Monotonicity of `delayedHittingTime` in the threshold `b`. -/
theorem delayedHittingTime_mono_threshold (Y : ℕ → Ω → ℝ) (w : ℕ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    (ω : Ω) :
    delayedHittingTime Y w b₁ ω ≤ delayedHittingTime Y w b₂ ω := by
  simp_rw [delayedHittingTime_eq_hittingAfter]
  exact hittingAfter_anti (delayedPartialSum Y w) (w + 1) (Set.Ici_subset_Ici.mpr hb) ω

end DelayedHittingTime

/-! ### Deterministic partial sums, hitting times, and Lorden's overshoot integral inequality -/

section DeterministicLorden

/-- Deterministic partial sum `∑ i ∈ Finset.Icc (w + 1) n, y i`. -/
def seqPartialSum (y : ℕ → ℝ) (w n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (w + 1) n, y i

/-- Definitional formula for `seqPartialSum`. -/
theorem seqPartialSum_def (y : ℕ → ℝ) (w : ℕ) :
    seqPartialSum y w = fun n ↦ ∑ i ∈ Finset.Icc (w + 1) n, y i := by
  rfl

/-- Pointwise evaluation of `seqPartialSum`. -/
@[simp, grind =]
theorem seqPartialSum_apply (y : ℕ → ℝ) (w n : ℕ) :
    seqPartialSum y w n = ∑ i ∈ Finset.Icc (w + 1) n, y i := by
  rfl

/-- For `n ≤ w`, `seqPartialSum y w n = 0`. -/
theorem seqPartialSum_of_le (y : ℕ → ℝ) {w n : ℕ} (hn : n ≤ w) :
    seqPartialSum y w n = 0 :=
  delayedPartialSum_of_le (fun i (_ : Unit) ↦ y i) hn ()

/-- Step-one recursion for `seqPartialSum` when `w ≤ n`. -/
theorem seqPartialSum_succ_of_le (y : ℕ → ℝ) {w n : ℕ} (hn : w ≤ n) :
    seqPartialSum y w (n + 1) = seqPartialSum y w n + y (n + 1) :=
  delayedPartialSum_succ_of_le (fun i (_ : Unit) ↦ y i) hn ()

/-- Deterministic hitting time `inf {n > w : c ≤ seqPartialSum y w n}` in `WithTop ℕ`. -/
noncomputable def seqHittingTime (y : ℕ → ℝ) (w : ℕ) (c : ℝ) : WithTop ℕ :=
  delayedHittingTime (fun i (_ : Unit) ↦ y i) w c ()

/-- Definitional formula for `seqHittingTime`. -/
theorem seqHittingTime_def (y : ℕ → ℝ) (w : ℕ) (c : ℝ) :
    seqHittingTime y w c =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {n : ℕ | w < n ∧ c ≤ seqPartialSum y w n}) := by
  rfl

/-- Deterministic overshoot `R_c = s_{τ_c} - c`. -/
noncomputable def seqOvershoot (y : ℕ → ℝ) (w : ℕ) (c : ℝ) : ℝ :=
  seqPartialSum y w (seqHittingTime y w c).untopA - c

/-- Definitional formula for `seqOvershoot`. -/
theorem seqOvershoot_def (y : ℕ → ℝ) (w : ℕ) :
    seqOvershoot y w = fun c ↦ seqPartialSum y w (seqHittingTime y w c).untopA - c := by
  rfl

/-- Pointwise evaluation of `seqOvershoot`. -/
@[simp]
theorem seqOvershoot_apply (y : ℕ → ℝ) (w : ℕ) (c : ℝ) :
    seqOvershoot y w c = seqPartialSum y w (seqHittingTime y w c).untopA - c := by
  rfl

private def runningMax (s : ℕ → ℝ) (w : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k < w then 0 else max (runningMax s w k) (s (k + 1))

private lemma runningMax_of_le (s : ℕ → ℝ) {w k : ℕ} (hk : k ≤ w) :
    runningMax s w k = 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [runningMax, show k < w by omega]

private lemma runningMax_succ_of_le (s : ℕ → ℝ) {w k : ℕ} (hk : w ≤ k) :
    runningMax s w (k + 1) = max (runningMax s w k) (s (k + 1)) := by
  simp [runningMax, show ¬ (k < w) by omega]

private lemma runningMax_monotone (s : ℕ → ℝ) (w : ℕ) : Monotone (runningMax s w) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk : k < w
  · rw [runningMax_of_le s hk.le, runningMax_of_le s hk]
  · rw [runningMax_succ_of_le s (not_lt.mp hk)]
    exact le_max_left _ _

private lemma le_runningMax_of_le (y : ℕ → ℝ) {w k : ℕ} (hk : w ≤ k) :
    seqPartialSum y w k ≤ runningMax (seqPartialSum y w) w k := by
  cases k with
  | zero => simp [show w = 0 by omega, runningMax]
  | succ k =>
    have hkw : w = k + 1 ∨ w ≤ k := by omega
    rcases hkw with rfl | hkw
    · rw [seqPartialSum_of_le y le_rfl, runningMax_of_le _ le_rfl]
    · rw [runningMax_succ_of_le _ hkw]
      exact le_max_right _ _

private lemma exists_gt_le_ge_iff_le_runningMax (y : ℕ → ℝ) (w : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, (∃ j, w < j ∧ j ≤ k ∧ c ≤ seqPartialSum y w j) ↔
      c ≤ runningMax (seqPartialSum y w) w k := by
  intro k
  induction k with
  | zero =>
    constructor
    · rintro ⟨j, hj₁, hj₂, _⟩; omega
    · intro h; simp [runningMax] at h; linarith
  | succ k ih =>
    by_cases hk : k < w
    · constructor
      · rintro ⟨j, hj₁, hj₂, _⟩; omega
      · intro h
        rw [runningMax_of_le _ (Nat.succ_le_of_lt hk)] at h
        linarith
    · have hwk : w ≤ k := not_lt.mp hk
      rw [runningMax_succ_of_le _ hwk]
      constructor
      · rintro ⟨j, hj₁, hj₂, hj₃⟩
        rcases eq_or_lt_of_le hj₂ with rfl | hjk
        · exact le_max_of_le_right hj₃
        · exact le_max_of_le_left (ih.mp ⟨j, hj₁, Nat.lt_succ_iff.mp hjk, hj₃⟩)
      · intro h
        rcases le_max_iff.mp h with hleft | hright
        · obtain ⟨j, hj₁, hj₂, hj₃⟩ := ih.mpr hleft
          exact ⟨j, hj₁, hj₂.trans (Nat.le_succ k), hj₃⟩
        · exact ⟨k + 1, Nat.lt_succ_of_le hwk, le_rfl, hright⟩

private lemma seqHittingTime_untopA_eq_of_interval (y : ℕ → ℝ) {w n : ℕ} (_hn : w < n) {c : ℝ}
    (hc_pos : 0 < c) (hc_gt : runningMax (seqPartialSum y w) w (n - 1) < c)
    (hc_le : c ≤ runningMax (seqPartialSum y w) w n) :
    seqHittingTime y w c = (n : WithTop ℕ) := by
  have hex : ∃ j, w < j ∧ j ≤ n ∧ c ≤ seqPartialSum y w j :=
    (exists_gt_le_ge_iff_le_runningMax y w hc_pos n).mpr hc_le
  obtain ⟨j, hj₁, hj₂, hj₃⟩ := hex
  have hle : seqHittingTime y w c ≤ (n : WithTop ℕ) :=
    (delayedHittingTime_le_iff _ w n c ()).mpr ⟨j, ⟨hj₁, hj₂⟩, hj₃⟩
  have hne : seqHittingTime y w c ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hle
  have hnot_lt : ¬ seqHittingTime y w c < (n : WithTop ℕ) := by
    intro hlt
    rw [seqHittingTime, delayedHittingTime_lt_iff] at hlt
    obtain ⟨m, hm₁, hm₂⟩ := hlt
    have hm_le : m ≤ n - 1 := by simp only [Set.mem_Ico] at hm₁; omega
    have hm_gt : w < m := by simp only [Set.mem_Ico] at hm₁; omega
    have hc_le' := (exists_gt_le_ge_iff_le_runningMax y w hc_pos (n - 1)).mp
      ⟨m, hm_gt, hm_le, hm₂⟩
    exact hc_gt.not_ge hc_le'
  exact le_antisymm hle (not_lt.mp hnot_lt)

private lemma runningMax_eq_seqPartialSum_of_lt (y : ℕ → ℝ) {w n : ℕ} (hn : w < n)
    (hlt : runningMax (seqPartialSum y w) w (n - 1) < runningMax (seqPartialSum y w) w n) :
    runningMax (seqPartialSum y w) w n = seqPartialSum y w n := by
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hwk : w ≤ n - 1 := by omega
  have hrm : runningMax (seqPartialSum y w) w n =
      max (runningMax (seqPartialSum y w) w (n - 1)) (seqPartialSum y w n) := by
    conv_lhs => rw [← hpred]
    rw [runningMax_succ_of_le _ hwk, hpred]
  rw [hrm] at hlt ⊢
  exact max_eq_right_of_lt ((lt_max_iff.mp hlt).resolve_left (lt_irrefl _))

private lemma two_mul_integral_sub_eq (H a b : ℝ) :
    2 * ∫ c in a..b, (H - c) = (H - a) ^ 2 - (H - b) ^ 2 := by
  let F : ℝ → ℝ := fun c ↦ (2⁻¹ : ℝ) * -((H - c) ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (H - x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun c : ℝ ↦ H - c) (-1) x := (hasDerivAt_id x).const_sub H
    have h2 : HasDerivAt (fun c : ℝ ↦ (H - c) ^ 2) (2 * (H - x) ^ (2 - 1) * (-1)) x :=
      HasDerivAt.pow h1 2
    convert (HasDerivAt.neg h2).const_mul (2⁻¹ : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun c : ℝ ↦ H - c) volume a b :=
    (continuous_const.sub continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

private lemma runningMax_diff_sq_le (y : ℕ → ℝ) {w n : ℕ} (hn : w < n)
    (hlt : runningMax (seqPartialSum y w) w (n - 1) < runningMax (seqPartialSum y w) w n) :
    (runningMax (seqPartialSum y w) w n - runningMax (seqPartialSum y w) w (n - 1)) ^ 2 ≤
      y n ^ 2 := by
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hwk : w ≤ n - 1 := by omega
  have hseq : seqPartialSum y w n = seqPartialSum y w (n - 1) + y n := by
    conv_lhs => rw [← hpred]
    rw [seqPartialSum_succ_of_le y hwk, hpred]
  have hs_le := le_runningMax_of_le y hwk
  have htop := runningMax_eq_seqPartialSum_of_lt y hn hlt
  have hpos : 0 < runningMax (seqPartialSum y w) w n -
      runningMax (seqPartialSum y w) w (n - 1) := sub_pos.mpr hlt
  have hle_y : runningMax (seqPartialSum y w) w n -
      runningMax (seqPartialSum y w) w (n - 1) ≤ y n := by
    linarith
  nlinarith

/-- **Deterministic Lorden Overshoot Integral Inequality.** For any real sequence `y : ℕ → ℝ`,
delay `w : ℕ`, and threshold `b > 0` that is eventually reached (`∃ m, w < m ∧ b ≤ s_m`), the
overshoot `c ↦ R_c = s_{τ_c} - c` is interval-integrable on `[0, b]` and satisfies
`0 ≤ 2 * ∫ c in (0 : ℝ)..b, R_c ≤ ∑_{n=w+1}^{τ_b} y_n^2 - R_b^2`. -/
theorem lorden_overshoot_integral_le (y : ℕ → ℝ) (w : ℕ) {b : ℝ} (hb : 0 < b)
    (hm : ∃ m, w < m ∧ b ≤ seqPartialSum y w m) :
    IntervalIntegrable (seqOvershoot y w) volume 0 b ∧
      0 ≤ 2 * ∫ c in (0 : ℝ)..b, seqOvershoot y w c ∧
      2 * ∫ c in (0 : ℝ)..b, seqOvershoot y w c ≤
        (∑ n ∈ Finset.Icc (w + 1) (seqHittingTime y w b).untopA, y n ^ 2) -
          seqOvershoot y w b ^ 2 := by
  have hhit_le : seqHittingTime y w b ≤ (hm.choose : WithTop ℕ) :=
    (delayedHittingTime_le_iff _ w hm.choose b ()).mpr
      ⟨hm.choose, ⟨hm.choose_spec.1, le_rfl⟩, hm.choose_spec.2⟩
  have hhit_ne_top : seqHittingTime y w b ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le
  set M : ℕ := (seqHittingTime y w b).untopA
  have hM_gt : w < M := lt_untopA_delayedHittingTime hhit_ne_top
  have hb_le_sM : b ≤ seqPartialSum y w M :=
    le_delayedPartialSum_delayedHittingTime hhit_ne_top
  have hrm_def : ∀ k, runningMax (seqPartialSum y w) w k ≥ 0 := fun k ↦ by
    rw [← runningMax_of_le (seqPartialSum y w) (Nat.zero_le w)]
    exact runningMax_monotone _ w (Nat.zero_le k)
  let h : ℕ → ℝ := fun k ↦ min (runningMax (seqPartialSum y w) w k) b
  have hh_w : h w = 0 := by
    simp [h, runningMax_of_le _ le_rfl, hb.le]
  have hh_M : h M = b := by
    simp [h, hb_le_sM.trans (le_runningMax_of_le y hM_gt.le)]
  have hM_coe : seqHittingTime y w b = (M : WithTop ℕ) := by
    dsimp [M]
    cases hτ : seqHittingTime y w b with
    | top => exact absurd hτ hhit_ne_top
    | coe k => rfl
  have hrm_lt_b : ∀ k < M, runningMax (seqPartialSum y w) w k < b := by
    intro k hkM
    by_contra hge
    push Not at hge
    obtain ⟨j, hj₁, hj₂, hj₃⟩ := (exists_gt_le_ge_iff_le_runningMax y w hb k).mpr hge
    have hlt_j : (j : WithTop ℕ) < seqHittingTime y w b := by
      rw [hM_coe]
      exact_mod_cast hj₂.trans_lt hkM
    exact (delayedPartialSum_lt_of_lt_delayedHittingTime hj₁ hlt_j).not_ge hj₃
  have h_piece : ∀ k ∈ Finset.Ico w M,
      IntervalIntegrable (seqOvershoot y w) volume (h k) (h (k + 1)) ∧
      0 ≤ 2 * ∫ c in h k..h (k + 1), seqOvershoot y w c ∧
      2 * ∫ c in h k..h (k + 1), seqOvershoot y w c ≤
        y (k + 1) ^ 2 - (if k + 1 = M then seqOvershoot y w b ^ 2 else 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkle : h k ≤ h (k + 1) := min_le_min_right b (runningMax_monotone _ w (Nat.le_succ k))
    have hhk_eq : h k = runningMax (seqPartialSum y w) w k :=
      min_eq_left (hrm_lt_b k hk.2).le
    rcases eq_or_lt_of_le hkle with heq | hlt
    · have hk1_ne_M : k + 1 ≠ M := by
        intro hEq
        rw [hEq, hh_M, hhk_eq] at heq
        exact (hrm_lt_b k hk.2).ne heq
      rw [heq]
      simp [hk1_ne_M, sq_nonneg]
    · have hrm_lt : runningMax (seqPartialSum y w) w k <
          runningMax (seqPartialSum y w) w (k + 1) := by
        rw [hhk_eq] at hlt
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hrm_succ : runningMax (seqPartialSum y w) w (k + 1) = seqPartialSum y w (k + 1) := by
        have := runningMax_eq_seqPartialSum_of_lt y (Nat.lt_succ_of_le hk.1)
        simpa [Nat.add_sub_cancel] using this hrm_lt
      have h_eq_on : Set.EqOn (seqOvershoot y w) (fun c ↦ seqPartialSum y w (k + 1) - c)
          (Set.Ioo (h k) (h (k + 1))) := by
        intro c hc
        have hc_pos : 0 < c := lt_of_le_of_lt (by rw [hhk_eq]; exact hrm_def k) hc.1
        have hc_gt : runningMax (seqPartialSum y w) w k < c := hhk_eq ▸ hc.1
        have hc_le : c ≤ runningMax (seqPartialSum y w) w (k + 1) :=
          hc.2.le.trans (min_le_left _ _)
        have hτ : seqHittingTime y w c = ((k + 1 : ℕ) : WithTop ℕ) := by
          have := seqHittingTime_untopA_eq_of_interval y (Nat.lt_succ_of_le hk.1) hc_pos
          simpa [Nat.add_sub_cancel] using this hc_gt hc_le
        rw [seqOvershoot_apply, hτ]
        rfl
      have hint_affine : IntervalIntegrable (fun c : ℝ ↦ seqPartialSum y w (k + 1) - c)
          volume (h k) (h (k + 1)) :=
        (continuous_const.sub continuous_id).intervalIntegrable _ _
      have hint_piece : IntervalIntegrable (seqOvershoot y w) volume (h k) (h (k + 1)) := by
        refine hint_affine.congr_uIoo ?_
        rw [Set.uIoo, min_eq_left hlt.le, max_eq_right hlt.le]
        exact h_eq_on.symm
      have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (h k) (h (k + 1)) →
          seqOvershoot y w x = seqPartialSum y w (k + 1) - x := by
        rw [Set.uIoc_of_le hlt.le]
        have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ h (k + 1) := by
          rw [ae_iff]
          simp
        filter_upwards [hne] with x hx hmem
        exact h_eq_on ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
      have hint_eq : ∫ c in h k..h (k + 1), seqOvershoot y w c =
          ∫ c in h k..h (k + 1), (seqPartialSum y w (k + 1) - c) :=
        intervalIntegral.integral_congr_ae hae
      have h2int : 2 * ∫ c in h k..h (k + 1), seqOvershoot y w c =
          (seqPartialSum y w (k + 1) - h k) ^ 2 -
            (seqPartialSum y w (k + 1) - h (k + 1)) ^ 2 := by
        rw [hint_eq, two_mul_integral_sub_eq]
      have h_sub_ge : seqPartialSum y w (k + 1) - h (k + 1) ≤
          seqPartialSum y w (k + 1) - h k :=
        sub_le_sub_left hlt.le _
      have h_sub_nn : 0 ≤ seqPartialSum y w (k + 1) - h (k + 1) := by
        rw [← hrm_succ]
        exact sub_nonneg.mpr (min_le_left _ _)
      have h_nonneg : 0 ≤ 2 * ∫ c in h k..h (k + 1), seqOvershoot y w c := by
        rw [h2int]
        have hsq : (seqPartialSum y w (k + 1) - h (k + 1)) ^ 2 ≤
            (seqPartialSum y w (k + 1) - h k) ^ 2 :=
          pow_le_pow_left₀ h_sub_nn h_sub_ge 2
        linarith
      have h_diff_y : (seqPartialSum y w (k + 1) - h k) ^ 2 ≤ y (k + 1) ^ 2 := by
        rw [hhk_eq, ← hrm_succ]
        have := runningMax_diff_sq_le y (Nat.lt_succ_of_le hk.1)
        simpa [Nat.add_sub_cancel] using this hrm_lt
      have h_tail_eq : (seqPartialSum y w (k + 1) - h (k + 1)) ^ 2 =
          if k + 1 = M then seqOvershoot y w b ^ 2 else 0 := by
        split_ifs with hEq
        · rw [hEq, hh_M, seqOvershoot_apply, hM_coe]
          rfl
        · have hk1_lt : k + 1 < M := lt_of_le_of_ne (Nat.succ_le_of_lt hk.2) hEq
          have hh1 : h (k + 1) = runningMax (seqPartialSum y w) w (k + 1) :=
            min_eq_left (hrm_lt_b (k + 1) hk1_lt).le
          rw [hh1, hrm_succ, sub_self, sq, zero_mul]
      refine ⟨hint_piece, h_nonneg, ?_⟩
      linarith
  have hint_total : IntervalIntegrable (seqOvershoot y w) volume 0 b := by
    rw [← hh_w, ← hh_M]
    exact IntervalIntegrable.trans_iterate_Ico hM_gt.le
      fun k hk ↦ (h_piece k (Finset.mem_Ico.mpr hk)).1
  have hsum_int :
      ∑ k ∈ Finset.Ico w M, ∫ c in h k..h (k + 1), seqOvershoot y w c =
        ∫ c in (0 : ℝ)..b, seqOvershoot y w c := by
    rw [← hh_w, ← hh_M]
    exact intervalIntegral.sum_integral_adjacent_intervals_Ico hM_gt.le
      fun k hk ↦ (h_piece k (Finset.mem_Ico.mpr hk)).1
  have hsum_nonneg : 0 ≤ 2 * ∫ c in (0 : ℝ)..b, seqOvershoot y w c := by
    rw [← hsum_int, Finset.mul_sum]
    exact Finset.sum_nonneg fun k hk ↦ (h_piece k hk).2.1
  have hsum_y : ∑ k ∈ Finset.Ico w M, y (k + 1) ^ 2 =
      ∑ n ∈ Finset.Icc (w + 1) M, y n ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ hEq
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum_err : ∑ k ∈ Finset.Ico w M,
      (if k + 1 = M then seqOvershoot y w b ^ 2 else 0) = seqOvershoot y w b ^ 2 := by
    rw [Finset.sum_eq_single (M - 1)]
    · simp [show M - 1 + 1 = M by omega]
    · intro k _ hk
      simp [show k + 1 ≠ M by omega]
    · intro hnot
      exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
  have hsum_le : 2 * ∫ c in (0 : ℝ)..b, seqOvershoot y w c ≤
      (∑ n ∈ Finset.Icc (w + 1) M, y n ^ 2) - seqOvershoot y w b ^ 2 := by
    calc 2 * ∫ c in (0 : ℝ)..b, seqOvershoot y w c
        = ∑ k ∈ Finset.Ico w M, 2 * ∫ c in h k..h (k + 1), seqOvershoot y w c := by
          rw [← hsum_int, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Ico w M,
            (y (k + 1) ^ 2 - if k + 1 = M then seqOvershoot y w b ^ 2 else 0) :=
          Finset.sum_le_sum fun k hk ↦ (h_piece k hk).2.2
      _ = (∑ k ∈ Finset.Ico w M, y (k + 1) ^ 2) -
            ∑ k ∈ Finset.Ico w M, (if k + 1 = M then seqOvershoot y w b ^ 2 else 0) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ n ∈ Finset.Icc (w + 1) M, y n ^ 2) - seqOvershoot y w b ^ 2 := by
          rw [hsum_y, hsum_err]
  exact ⟨hint_total, hsum_nonneg, hsum_le⟩

/-- Pathwise squared overshoot bound at threshold `b > 0`: whenever `seqHittingTime y w b ≠ ⊤`,
`seqOvershoot y w b ^ 2 ≤ ∑ n ∈ Finset.Icc (w + 1) (seqHittingTime y w b).untopA, y n ^ 2`. -/
theorem overshoot_sq_le_sum_sq_of_ne_top (y : ℕ → ℝ) (w : ℕ) {b : ℝ} (hb : 0 < b)
    (hfin : seqHittingTime y w b ≠ ⊤) :
    seqOvershoot y w b ^ 2 ≤
      ∑ n ∈ Finset.Icc (w + 1) (seqHittingTime y w b).untopA, y n ^ 2 := by
  have hm : ∃ m, w < m ∧ b ≤ seqPartialSum y w m :=
    ⟨(seqHittingTime y w b).untopA, lt_untopA_delayedHittingTime hfin,
      le_delayedPartialSum_delayedHittingTime hfin⟩
  obtain ⟨_, h0, hle⟩ := lorden_overshoot_integral_le y w hb hm
  linarith

end DeterministicLorden

end Papers.arxiv_2310_17223
