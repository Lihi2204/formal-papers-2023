module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2301_05633.Transition
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probability Generating Functions for the Dym–Luks Ball and Cell Game

This module formalizes the exact round-termination distribution, its connection to the hitting-time
events of the Dym–Luks Markov chain, the formal power series and rational probability generating
function recurrences, and the explicit closed-form generating functions `F_{r, n}(x)` and
`F_{r, r}(x)` for `1 ≤ r ≤ 5` from Shalosh B. Ekhad and Doron Zeilberger, *Experimenting with the
Dym-Luks Ball and Cell Game (almost) Sixty Years Later* (`arXiv:2301.05633v1`).

All results are proved under standard Lean axioms.

## Main definitions and results

* `durationRoundProb`, `durationRoundProbReal`: exact probability that the Dym–Luks game with `n`
  cells and `r` initial balls terminates in `i` rounds.
* `dymLuksChainLaw_hitting_toReal`, `dymLuksChainLaw_eval_zero_toReal`: identification of
  `durationRoundProbReal` and its cumulative sums with the path-space hitting and absorption
  probabilities under `dymLuksChainLaw`.
* `dymLuksPGFSeries`, `dymLuksPGFSeries_eq_X_mul_sum_range`, `dymLuksPGFSeries_mul_one_sub`:
  formal power series probability generating function and its linear recurrence.
* `dymLuksPGF`, `dymLuksPGF_eq_sum_range`, `hasSum_durationRoundProbReal_mul_pow`: rational
  probability generating function `F_{r, n}(x)`, its recurrence, and its Maclaurin series on
  `|x| < 1`.
* `dymLuksPGF_one` .. `dymLuksPGF_five` and `dymLuksPGF_diag_one` .. `dymLuksPGF_diag_five`:
  closed-form rational expressions for `F_{r, n}(x)` (`1 ≤ r ≤ 5`, `n ≥ 1`) and the diagonal
  specializations `F_{r, r}(x)`.

## Source correspondence

* `arXiv:2301.05633v1`, `main.tex` lines 100–129 (PGF recurrence and diagonal formulas
  `F_{1, 1}, ..., F_{5, 5}`) and lines 144–173 (general-`n` PGFs `F_{1, n}, ..., F_{5, n}`).
-/

public section

namespace Papers.arxiv_2301_05633

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M]
    (r : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range (r + 1), f t = f 0 + ∑ t ∈ Finset.Icc 1 r, f t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-! ### Section 1: Exact round distribution and Markov chain hitting probabilities -/

/-- Exact rational probability that the Dym–Luks game with `n` cells and `r` initial balls
terminates in `i` rounds. -/
def durationRoundProb (n r i : ℕ) : ℚ :=
  match i with
  | 0 => if r = 0 then 1 else 0
  | i + 1 =>
    if r = 0 then 0
    else ∑ t ∈ Finset.range (r + 1), dymLuksProb n r t * durationRoundProb n (r - t) i

theorem durationRoundProb_def (n r i : ℕ) :
    durationRoundProb n r i =
      match i with
      | 0 => if r = 0 then 1 else 0
      | i + 1 =>
        if r = 0 then 0
        else ∑ t ∈ Finset.range (r + 1), dymLuksProb n r t * durationRoundProb n (r - t) i := by
  cases i <;> rfl

theorem durationRoundProb_zero (n r : ℕ) :
    durationRoundProb n r 0 = if r = 0 then 1 else 0 := by
  rfl

theorem durationRoundProb_succ (n r i : ℕ) :
    durationRoundProb n r (i + 1) =
      if r = 0 then 0
      else ∑ t ∈ Finset.range (r + 1), dymLuksProb n r t * durationRoundProb n (r - t) i := by
  rfl

@[simp]
theorem durationRoundProb_zero_zero (n : ℕ) : durationRoundProb n 0 0 = 1 := by
  rfl

@[simp]
theorem durationRoundProb_zero_succ (n i : ℕ) : durationRoundProb n 0 (i + 1) = 0 := by
  rfl

@[simp]
theorem durationRoundProb_succ_zero (n r : ℕ) : durationRoundProb n (r + 1) 0 = 0 := by
  rfl

theorem durationRoundProb_pos_zero {n r : ℕ} (hr : 1 ≤ r) :
    durationRoundProb n r 0 = 0 := by
  rw [durationRoundProb_zero, ite_eq_right_iff.mpr (by omega)]

/-- One-step recurrence for `durationRoundProb` from `r + 1` balls in `i + 1` rounds. -/
theorem durationRoundProb_succ_succ (n r i : ℕ) :
    durationRoundProb n (r + 1) (i + 1) =
      ∑ t ∈ Finset.range (r + 2),
        dymLuksProb n (r + 1) t * durationRoundProb n (r + 1 - t) i := by
  rw [durationRoundProb_succ, ite_eq_right_iff.mpr (by omega)]

theorem durationRoundProb_pos_succ {n r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    durationRoundProb n r (i + 1) =
      ∑ t ∈ Finset.range (r + 1), dymLuksProb n r t * durationRoundProb n (r - t) i := by
  rw [durationRoundProb_succ, ite_eq_right_iff.mpr (by omega)]

/-- `durationRoundProb n r i` is nonnegative for all `n, r, i : ℕ`. -/
theorem durationRoundProb_nonneg (n r i : ℕ) : 0 ≤ durationRoundProb n r i := by
  induction i generalizing r with
  | zero =>
    rw [durationRoundProb_zero]
    split_ifs <;> norm_num
  | succ i ih =>
    rw [durationRoundProb_succ]
    split_ifs
    · norm_num
    · exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (dymLuksProb_nonneg n r t) (ih (r - t))

/-- Real-valued exact probability that the Dym–Luks game with `n` cells and `r` initial balls
terminates in `i` rounds. -/
def durationRoundProbReal (n r i : ℕ) : ℝ :=
  (durationRoundProb n r i : ℝ)

theorem durationRoundProbReal_def :
    durationRoundProbReal = fun n r i ↦ (durationRoundProb n r i : ℝ) := by
  rfl

@[simp]
theorem durationRoundProbReal_apply (n r i : ℕ) :
    durationRoundProbReal n r i = (durationRoundProb n r i : ℝ) := by
  rfl

theorem durationRoundProbReal_zero (n r : ℕ) :
    durationRoundProbReal n r 0 = if r = 0 then 1 else 0 := by
  rw [durationRoundProbReal_apply, durationRoundProb_zero]
  split_ifs <;> norm_num

theorem durationRoundProbReal_succ (n r i : ℕ) :
    durationRoundProbReal n r (i + 1) =
      if r = 0 then 0
      else ∑ t ∈ Finset.range (r + 1),
        dymLuksProbReal n r t * durationRoundProbReal n (r - t) i := by
  rw [durationRoundProbReal_apply, durationRoundProb_succ]
  split_ifs
  · norm_num
  · simp [dymLuksProbReal_apply]

theorem durationRoundProbReal_zero_zero (n : ℕ) : durationRoundProbReal n 0 0 = 1 := by
  simp

theorem durationRoundProbReal_zero_succ (n i : ℕ) : durationRoundProbReal n 0 (i + 1) = 0 := by
  simp

theorem durationRoundProbReal_succ_zero (n r : ℕ) : durationRoundProbReal n (r + 1) 0 = 0 := by
  simp

theorem durationRoundProbReal_pos_zero {n r : ℕ} (hr : 1 ≤ r) :
    durationRoundProbReal n r 0 = 0 := by
  rw [durationRoundProbReal_apply, durationRoundProb_pos_zero hr, Rat.cast_zero]

theorem durationRoundProbReal_succ_succ (n r i : ℕ) :
    durationRoundProbReal n (r + 1) (i + 1) =
      ∑ t ∈ Finset.range (r + 2),
        dymLuksProbReal n (r + 1) t * durationRoundProbReal n (r + 1 - t) i := by
  rw [durationRoundProbReal_apply, durationRoundProb_succ_succ]
  simp [dymLuksProbReal_apply]

theorem durationRoundProbReal_pos_succ {n r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    durationRoundProbReal n r (i + 1) =
      ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t * durationRoundProbReal n (r - t) i := by
  rw [durationRoundProbReal_apply, durationRoundProb_pos_succ hr]
  simp [dymLuksProbReal_apply]

theorem durationRoundProbReal_nonneg (n r i : ℕ) : 0 ≤ durationRoundProbReal n r i := by
  rw [durationRoundProbReal_apply]
  exact_mod_cast durationRoundProb_nonneg n r i

/-- First-step Markov decomposition of finite-horizon prefix laws under `dymLuksChainLaw`. -/
private theorem dymLuksChainLaw_map_prefix_succ (n : ℕ) (hn : 1 ≤ n) (r i : ℕ) :
    (dymLuksChainLaw n hn r).map (fun ω (k : Fin (i + 2)) ↦ ω k.1) =
      ∑ m ∈ Finset.range (r + 1),
        dymLuksStepPMF n hn r m •
          (((dymLuksChainLaw n hn m).map (fun ω (k : Fin (i + 1)) ↦ ω k.1)).map
            (Fin.cons r)) := by
  rw [Measure.ext_iff_singleton]
  intro w
  rw [dymLuksChainLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w)]
  by_cases hw0 : w 0 = r
  · let u : Fin (i + 1) → ℕ := Fin.tail w
    have hcons : Fin.cons r u = w := by
      simpa [u, hw0] using Fin.cons_self_tail w
    have hpre : Fin.cons r ⁻¹' ({w} : Set (Fin (i + 2) → ℕ)) = {u} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hv
        ext k
        simpa [u, Fin.tail] using congrFun hv k.succ
      · rintro rfl
        exact hcons
    have hdirac_r : (Measure.dirac r : Measure ℕ) {w 0} = 1 := by
      rw [hw0, Measure.dirac_apply' _ (measurableSet_singleton r), Set.indicator_of_mem rfl,
        Pi.one_apply]
    rw [hdirac_r, one_mul, Fin.prod_univ_succ]
    have h0_step :
        dymLuksKernel n hn (w (0 : Fin (i + 1)).castSucc) {w (0 : Fin (i + 1)).succ} =
          dymLuksStepPMF n hn r (u 0) := by
      have hw0' : w (0 : Fin (i + 1)).castSucc = r := hw0
      have hw1' : w (0 : Fin (i + 1)).succ = u 0 := rfl
      rw [hw0', hw1', dymLuksKernel_apply_singleton]
    have htail_prod :
        (∏ k : Fin i, dymLuksKernel n hn (w k.succ.castSucc) {w k.succ.succ}) =
          ∏ k : Fin i, dymLuksKernel n hn (u k.castSucc) {u k.succ} := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rfl
    rw [h0_step, htail_prod]
    simp_rw [hpre, dymLuksChainLaw_def,
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
    by_cases hu0 : u 0 ≤ r
    · rw [Finset.sum_eq_single (u 0)]
      · have hdirac_u : (Measure.dirac (u 0) : Measure ℕ) {u 0} = 1 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl,
            Pi.one_apply]
        rw [hdirac_u, one_mul]
      · intro m _ hne
        have hdirac_zero : (Measure.dirac m : Measure ℕ) {u 0} = 0 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _),
            Set.indicator_of_notMem (by simp [hne])]
        rw [hdirac_zero, zero_mul, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hu0)))
    · rw [dymLuksStepPMF_apply_of_lt n hn (by omega : r < u 0), zero_mul]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hne : m ≠ u 0 := by omega
      have hdirac_zero : (Measure.dirac m : Measure ℕ) {u 0} = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (by simp [hne])]
      rw [hdirac_zero, zero_mul, mul_zero]
  · have hdirac_zero : (Measure.dirac r : Measure ℕ) {w 0} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [Ne.symm hw0])]
    have hpre_empty : Fin.cons r ⁻¹' ({w} : Set (Fin (i + 2) → ℕ)) = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hw0 (congrFun hv 0).symm
    rw [hdirac_zero, zero_mul, hpre_empty]
    symm
    simp

/-- Under `dymLuksChainLaw n hn r`, the `ℝ≥0∞` measure of first hitting `0` at round `i` equals
`ENNReal.ofReal (durationRoundProbReal n r i)`. -/
theorem dymLuksChainLaw_hitting_eq (n : ℕ) (hn : 1 ≤ n) (r i : ℕ) :
    dymLuksChainLaw n hn r {ω | ω i = 0 ∧ ∀ j < i, ω j ≠ 0} =
      ENNReal.ofReal (durationRoundProbReal n r i) := by
  induction i generalizing r with
  | zero =>
    have hset :
        ({ω : ℕ → ℕ | ω 0 = 0 ∧ ∀ j < 0, ω j ≠ 0} : Set (ℕ → ℕ)) =
          (fun ω : ℕ → ℕ ↦ ω 0) ⁻¹' ({0} : Set ℕ) := by
      ext ω
      simp
    have hmeas0 : Measurable (fun ω : ℕ → ℕ ↦ ω 0) := by fun_prop
    rw [hset, ← Measure.map_apply hmeas0 (measurableSet_singleton 0),
      dymLuksChainLaw_map_eval_zero, durationRoundProbReal_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hne : r ≠ 0 := by omega
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (by simp [hne]), ite_eq_right_iff.mpr (by omega),
        ENNReal.ofReal_zero]
  | succ i ih =>
    let A : Set (Fin (i + 1) → ℕ) :=
      {u | u (Fin.last i) = 0 ∧ ∀ j : Fin i, u j.castSucc ≠ 0}
    let B : Set (Fin (i + 2) → ℕ) :=
      {w | w (Fin.last (i + 1)) = 0 ∧ ∀ j : Fin (i + 1), w j.castSucc ≠ 0}
    have hproj1 : Measurable (fun ω : ℕ → ℕ ↦ fun k : Fin (i + 1) ↦ ω k.1) := by fun_prop
    have hproj2 : Measurable (fun ω : ℕ → ℕ ↦ fun k : Fin (i + 2) ↦ ω k.1) := by fun_prop
    have hA_meas : MeasurableSet A := (Set.to_countable A).measurableSet
    have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
    have hpreB :
        ({ω : ℕ → ℕ | ω (i + 1) = 0 ∧ ∀ j < i + 1, ω j ≠ 0} : Set (ℕ → ℕ)) =
          (fun ω (k : Fin (i + 2)) ↦ ω k.1) ⁻¹' B := by
      ext ω
      simp only [B, Set.mem_ofPred_eq, Set.mem_preimage, Fin.val_last, Fin.val_castSucc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
    have hpreA :
        ∀ m : ℕ,
          ((dymLuksChainLaw n hn m).map (fun ω (k : Fin (i + 1)) ↦ ω k.1)) A =
            dymLuksChainLaw n hn m {ω | ω i = 0 ∧ ∀ j < i, ω j ≠ 0} := by
      intro m
      rw [Measure.map_apply hproj1 hA_meas]
      congr 1
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, Fin.val_castSucc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.2⟩⟩
    rw [hpreB, ← Measure.map_apply hproj2 hB_meas, dymLuksChainLaw_map_prefix_succ,
      measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hB_meas]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hemp : Fin.cons 0 ⁻¹' B = ∅ := by
        ext u
        simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hall
        exact hall 0 rfl
      simp [hemp]
    · have hconsB : Fin.cons r ⁻¹' B = A := by
        ext u
        simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq]
        have hlast : (Fin.cons r u : Fin (i + 2) → ℕ) (Fin.last (i + 1)) = u (Fin.last i) := by
          rw [← Fin.succ_last, Fin.cons_succ]
        rw [hlast, Fin.forall_fin_succ]
        have hr0 : r ≠ 0 := by omega
        simp [hr0]
      simp_rw [hconsB, hpreA, ih]
      rw [durationRoundProbReal_pos_succ hr]
      have hrefl :
          (∑ m ∈ Finset.range (r + 1),
              dymLuksStepPMF n hn r m * ENNReal.ofReal (durationRoundProbReal n m i)) =
            ∑ t ∈ Finset.range (r + 1),
              ENNReal.ofReal (dymLuksProbReal n r t * durationRoundProbReal n (r - t) i) := by
        refine Finset.sum_bij (fun m _ ↦ r - m) ?_ ?_ ?_ ?_
        · intro m _
          rw [Finset.mem_range]
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [Finset.mem_range] at hm₁ hm₂
          omega
        · intro t ht
          rw [Finset.mem_range] at ht
          exact ⟨r - t, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          rw [Finset.mem_range] at hm
          have hsub : r - (r - m) = m := by omega
          conv_lhs => rw [← hsub, dymLuksStepPMF_apply_sub n hn (Nat.sub_le r m), hsub]
          rw [← ENNReal.ofReal_mul (dymLuksProbReal_nonneg n r (r - m)), hsub]
      rw [hrefl, ← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
        mul_nonneg (dymLuksProbReal_nonneg n r t) (durationRoundProbReal_nonneg n (r - t) i)]

/-- Exact real probability under `dymLuksChainLaw n hn r` that the game terminates in round `i`. -/
theorem dymLuksChainLaw_hitting_toReal (n : ℕ) (hn : 1 ≤ n) (r i : ℕ) :
    (dymLuksChainLaw n hn r {ω | ω i = 0 ∧ ∀ j < i, ω j ≠ 0}).toReal =
      durationRoundProbReal n r i := by
  rw [dymLuksChainLaw_hitting_eq n hn r i,
    ENNReal.toReal_ofReal (durationRoundProbReal_nonneg n r i)]

/-- Under `dymLuksChainLaw n hn r`, the `ℝ≥0∞` measure of being in the absorbing state `0` at
round `i` equals the cumulative sum of `durationRoundProbReal n r k` for `0 ≤ k ≤ i`. -/
theorem dymLuksChainLaw_eval_zero_eq (n : ℕ) (hn : 1 ≤ n) (r i : ℕ) :
    dymLuksChainLaw n hn r {ω | ω i = 0} =
      ENNReal.ofReal (∑ k ∈ Finset.range (i + 1), durationRoundProbReal n r k) := by
  induction i generalizing r with
  | zero =>
    have hset : ({ω : ℕ → ℕ | ω 0 = 0} : Set (ℕ → ℕ)) = {ω | ω 0 = 0 ∧ ∀ j < 0, ω j ≠ 0} := by
      ext ω
      simp
    rw [hset, dymLuksChainLaw_hitting_eq n hn r 0, Finset.sum_range_one]
  | succ i ih =>
    let A : Set (Fin (i + 1) → ℕ) := {u | u (Fin.last i) = 0}
    let B : Set (Fin (i + 2) → ℕ) := {w | w (Fin.last (i + 1)) = 0}
    have hproj1 : Measurable (fun ω : ℕ → ℕ ↦ fun k : Fin (i + 1) ↦ ω k.1) := by fun_prop
    have hproj2 : Measurable (fun ω : ℕ → ℕ ↦ fun k : Fin (i + 2) ↦ ω k.1) := by fun_prop
    have hA_meas : MeasurableSet A := (Set.to_countable A).measurableSet
    have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
    have hpreB :
        ({ω : ℕ → ℕ | ω (i + 1) = 0} : Set (ℕ → ℕ)) =
          (fun ω (k : Fin (i + 2)) ↦ ω k.1) ⁻¹' B := by
      ext ω
      simp [B]
    have hconsB : Fin.cons r ⁻¹' B = A := by
      ext u
      simp only [A, B, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [← Fin.succ_last, Fin.cons_succ]
    have hpreA :
        ∀ m : ℕ,
          ((dymLuksChainLaw n hn m).map (fun ω (k : Fin (i + 1)) ↦ ω k.1)) A =
            dymLuksChainLaw n hn m {ω | ω i = 0} := by
      intro m
      rw [Measure.map_apply hproj1 hA_meas]
      rfl
    rw [hpreB, ← Measure.map_apply hproj2 hB_meas, dymLuksChainLaw_map_prefix_succ,
      measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) hB_meas, hconsB, hpreA, ih]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [Finset.sum_range_one, dymLuksStepPMF_zero, PMF.pure_apply_self, one_mul]
      conv_rhs => rw [Finset.sum_range_succ, durationRoundProbReal_zero_succ, add_zero]
    · have hrefl :
          (∑ m ∈ Finset.range (r + 1),
              dymLuksStepPMF n hn r m *
                ENNReal.ofReal (∑ k ∈ Finset.range (i + 1), durationRoundProbReal n m k)) =
            ∑ t ∈ Finset.range (r + 1),
              ENNReal.ofReal
                (dymLuksProbReal n r t *
                  ∑ k ∈ Finset.range (i + 1), durationRoundProbReal n (r - t) k) := by
        refine Finset.sum_bij (fun m _ ↦ r - m) ?_ ?_ ?_ ?_
        · intro m _
          rw [Finset.mem_range]
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          rw [Finset.mem_range] at hm₁ hm₂
          omega
        · intro t ht
          rw [Finset.mem_range] at ht
          exact ⟨r - t, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          rw [Finset.mem_range] at hm
          have hsub : r - (r - m) = m := by omega
          conv_lhs => rw [← hsub, dymLuksStepPMF_apply_sub n hn (Nat.sub_le r m), hsub]
          rw [← ENNReal.ofReal_mul (dymLuksProbReal_nonneg n r (r - m)), hsub]
      rw [hrefl, ← ENNReal.ofReal_sum_of_nonneg fun t _ ↦
        mul_nonneg (dymLuksProbReal_nonneg n r t)
          (Finset.sum_nonneg fun k _ ↦ durationRoundProbReal_nonneg n (r - t) k)]
      congr 1
      conv_rhs => rw [Finset.sum_range_succ', durationRoundProbReal_pos_zero hr, add_zero]
      symm
      simp_rw [durationRoundProbReal_pos_succ hr, Finset.mul_sum]
      exact Finset.sum_comm

/-- Real probability under `dymLuksChainLaw n hn r` that `ω i = 0`, expressed as the cumulative
sum of round-termination probabilities. -/
theorem dymLuksChainLaw_eval_zero_toReal (n : ℕ) (hn : 1 ≤ n) (r i : ℕ) :
    (dymLuksChainLaw n hn r {ω | ω i = 0}).toReal =
      ∑ k ∈ Finset.range (i + 1), durationRoundProbReal n r k := by
  rw [dymLuksChainLaw_eval_zero_eq n hn r i,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ durationRoundProbReal_nonneg n r k)]

/-- For `n ≥ 1`, the cumulative termination probability up to round `i` is at most `1`. -/
theorem sum_durationRoundProbReal_le_one {n : ℕ} (hn : 1 ≤ n) (r i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), durationRoundProbReal n r k ≤ 1 := by
  rw [← dymLuksChainLaw_eval_zero_toReal n hn r i]
  have hle : dymLuksChainLaw n hn r {ω | ω i = 0} ≤ 1 := by
    calc
      dymLuksChainLaw n hn r {ω | ω i = 0} ≤ dymLuksChainLaw n hn r Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- For `n ≥ 1`, each round-termination probability `durationRoundProbReal n r i` is at most
`1`. -/
theorem durationRoundProbReal_le_one {n : ℕ} (hn : 1 ≤ n) (r i : ℕ) :
    durationRoundProbReal n r i ≤ 1 := by
  calc
    durationRoundProbReal n r i ≤ ∑ k ∈ Finset.range (i + 1), durationRoundProbReal n r k :=
      Finset.single_le_sum (fun k _ ↦ durationRoundProbReal_nonneg n r k)
        (Finset.mem_range.mpr (Nat.lt_succ_self i))
    _ ≤ 1 := sum_durationRoundProbReal_le_one hn r i

/-! ### Section 2: Formal power series PGF and rational recurrence -/

/-- Formal power series probability generating function `∑_{i ≥ 0} durationRoundProbReal n r i X^i`
of the Dym–Luks game duration. -/
noncomputable def dymLuksPGFSeries (n r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun i ↦ durationRoundProbReal n r i

theorem dymLuksPGFSeries_def (n r : ℕ) :
    dymLuksPGFSeries n r = PowerSeries.mk fun i ↦ durationRoundProbReal n r i := by
  rfl

theorem coeff_dymLuksPGFSeries (n r i : ℕ) :
    PowerSeries.coeff i (dymLuksPGFSeries n r) = durationRoundProbReal n r i := by
  rw [dymLuksPGFSeries_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_dymLuksPGFSeries (n r : ℕ) :
    PowerSeries.constantCoeff (dymLuksPGFSeries n r) = if r = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dymLuksPGFSeries,
    durationRoundProbReal_zero]

/-- At `r = 0` balls, the formal power series generating function is identically `1`. -/
@[simp]
theorem dymLuksPGFSeries_zero (n : ℕ) : dymLuksPGFSeries n 0 = 1 := by
  ext i
  rw [coeff_dymLuksPGFSeries, PowerSeries.coeff_one]
  cases i with
  | zero => simp
  | succ i => simp

/-- Formal power series recurrence `F_{r, n}(X) = X ∑_{t = 0}^r P_{r, r - t}(n) F_{r - t, n}(X)`
for `r ≥ 1`. -/
theorem dymLuksPGFSeries_eq_X_mul_sum_range (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    dymLuksPGFSeries n r =
      PowerSeries.X * ∑ t ∈ Finset.range (r + 1),
        PowerSeries.C (dymLuksProbReal n r t) * dymLuksPGFSeries n (r - t) := by
  ext i
  cases i with
  | zero =>
    rw [coeff_dymLuksPGFSeries, durationRoundProbReal_pos_zero hr,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
      zero_mul]
  | succ i =>
    rw [coeff_dymLuksPGFSeries, durationRoundProbReal_pos_succ hr, PowerSeries.coeff_succ_X_mul,
      map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, coeff_dymLuksPGFSeries]

/-- Rearranged formal power series recurrence isolating `t = 0`: for `r ≥ 1`,
`(1 - P_{r, r}(n) X) F_{r, n}(X) = X ∑_{t = 1}^r P_{r, r - t}(n) F_{r - t, n}(X)`. -/
theorem dymLuksPGFSeries_mul_one_sub (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (1 - PowerSeries.C (dymLuksProbReal n r 0) * PowerSeries.X) * dymLuksPGFSeries n r =
      PowerSeries.X * ∑ t ∈ Finset.Icc 1 r,
        PowerSeries.C (dymLuksProbReal n r t) * dymLuksPGFSeries n (r - t) := by
  have hrec := dymLuksPGFSeries_eq_X_mul_sum_range n hr
  rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero] at hrec
  calc
    (1 - PowerSeries.C (dymLuksProbReal n r 0) * PowerSeries.X) * dymLuksPGFSeries n r
        = dymLuksPGFSeries n r -
            PowerSeries.X * (PowerSeries.C (dymLuksProbReal n r 0) * dymLuksPGFSeries n r) := by
          ring
    _ = PowerSeries.X * (PowerSeries.C (dymLuksProbReal n r 0) * dymLuksPGFSeries n r +
          ∑ t ∈ Finset.Icc 1 r,
            PowerSeries.C (dymLuksProbReal n r t) * dymLuksPGFSeries n (r - t)) -
          PowerSeries.X * (PowerSeries.C (dymLuksProbReal n r 0) * dymLuksPGFSeries n r) := by
          rw [← hrec]
    _ = PowerSeries.X * ∑ t ∈ Finset.Icc 1 r,
          PowerSeries.C (dymLuksProbReal n r t) * dymLuksPGFSeries n (r - t) := by
          ring

/-- Rational-function probability generating function `F_{r, n}(x)` of the Dym–Luks game duration,
defined recursively on the ball count `r`. -/
noncomputable def dymLuksPGF (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | r + 1, x =>
    (x / (1 - dymLuksProbReal n (r + 1) 0 * x)) *
      ∑ t ∈ (Finset.Icc 1 (r + 1)).attach,
        dymLuksProbReal n (r + 1) t.1 * dymLuksPGF n (r + 1 - t.1) x
termination_by r _ => r
decreasing_by
  have ht := (Finset.mem_Icc.mp t.2).1
  omega

/-- At `r = 0` balls, `dymLuksPGF n 0 x = 1`. -/
@[simp]
theorem dymLuksPGF_zero (n : ℕ) (x : ℝ) : dymLuksPGF n 0 x = 1 := by
  rw [dymLuksPGF]

/-- Defining recurrence for `dymLuksPGF n (r + 1) x`. -/
theorem dymLuksPGF_succ (n r : ℕ) (x : ℝ) :
    dymLuksPGF n (r + 1) x =
      (x / (1 - dymLuksProbReal n (r + 1) 0 * x)) *
        ∑ t ∈ Finset.Icc 1 (r + 1),
          dymLuksProbReal n (r + 1) t * dymLuksPGF n (r + 1 - t) x := by
  conv_lhs => rw [dymLuksPGF]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (r + 1)) fun t ↦
    dymLuksProbReal n (r + 1) t * dymLuksPGF n (r + 1 - t) x

/-- Defining recurrence for `dymLuksPGF n r x` when `r ≥ 1`. -/
theorem dymLuksPGF_pos (n : ℕ) {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    dymLuksPGF n r x =
      (x / (1 - dymLuksProbReal n r 0 * x)) *
        ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact dymLuksPGF_succ n k x

/-- Cleared-denominator recurrence `(1 - P_{r, r}(n) x) F_{r, n}(x) = x ∑_{t = 1}^r P_{r, r - t}
F_{r - t, n}(x)` when `1 - P_{r, r}(n) x ≠ 0`. -/
theorem dymLuksPGF_mul_one_sub (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 1 - dymLuksProbReal n r 0 * x ≠ 0) :
    (1 - dymLuksProbReal n r 0 * x) * dymLuksPGF n r x =
      x * ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
  rw [dymLuksPGF_pos n hr x, ← mul_assoc, mul_div_cancel₀ _ hx]

/-- Full range recurrence `F_{r, n}(x) = x ∑_{t = 0}^r P_{r, r - t}(n) F_{r - t, n}(x)`
whenever `r ≥ 1` and `1 - P_{r, r}(n) x ≠ 0`. -/
theorem dymLuksPGF_eq_sum_range (n : ℕ) {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 1 - dymLuksProbReal n r 0 * x ≠ 0) :
    dymLuksPGF n r x =
      x * ∑ t ∈ Finset.range (r + 1), dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
  have hmul := dymLuksPGF_mul_one_sub n hr hx
  rw [sum_range_succ_eq_zero_add_Icc, Nat.sub_zero]
  linarith

/-- For `n ≥ 2` cells, `F_{r, n}(1) = 1` for every initial ball count `r`. -/
theorem dymLuksPGF_at_one {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : dymLuksPGF n r 1 = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact dymLuksPGF_zero n 1
    · rw [dymLuksPGF_pos n hr 1]
      have hih_sum :
          ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) 1 =
            1 - dymLuksProbReal n r 0 := by
        have hcongr :
            ∀ t ∈ Finset.Icc 1 r,
              dymLuksProbReal n r t * dymLuksPGF n (r - t) 1 = dymLuksProbReal n r t := by
          intro t ht
          have ht1 := (Finset.mem_Icc.mp ht).1
          rw [ih (r - t) (by omega), mul_one]
        rw [Finset.sum_congr rfl hcongr]
        have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) r
        rw [sum_range_succ_eq_zero_add_Icc] at htot
        linarith
      rw [hih_sum, mul_one]
      have hlt : dymLuksProbReal n r 0 < 1 := dymLuksProbReal_zero_lt_one hn hr
      exact div_mul_cancel₀ 1 (by linarith)

/-- On the open unit interval `|x| < 1`, the Maclaurin series `∑_{i ≥ 0} durationRoundProbReal n r i
* x ^ i` converges to the rational function `dymLuksPGF n r x`. -/
theorem hasSum_durationRoundProbReal_mul_pow {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun i ↦ durationRoundProbReal n r i * x ^ i) (dymLuksPGF n r x) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : dymLuksPGF n 0 x = durationRoundProbReal n 0 0 * x ^ 0 := by simp
      rw [h0]
      refine hasSum_single 0 fun i hi ↦ ?_
      cases i with
      | zero => exact False.elim (hi rfl)
      | succ i => simp
    · have hsumm_self : Summable (fun i ↦ durationRoundProbReal n r i * x ^ i) := by
        refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) fun i ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (durationRoundProbReal_nonneg n r i)]
        calc
          durationRoundProbReal n r i * |x| ^ i ≤ 1 * |x| ^ i := by
            gcongr
            exact durationRoundProbReal_le_one hn r i
          _ = |x| ^ i := one_mul _
      have hhas_self : HasSum (fun i ↦ durationRoundProbReal n r i * x ^ i)
          (∑' i, durationRoundProbReal n r i * x ^ i) := hsumm_self.hasSum
      have hshift_sum :
          HasSum (fun i ↦ durationRoundProbReal n r (i + 1) * x ^ (i + 1))
            (x * (dymLuksProbReal n r 0 * (∑' i, durationRoundProbReal n r i * x ^ i) +
              ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x)) := by
        have hterm_has :
            ∀ t ∈ Finset.range (r + 1),
              HasSum (fun i ↦ x * (dymLuksProbReal n r t *
                  (durationRoundProbReal n (r - t) i * x ^ i)))
                (x * (dymLuksProbReal n r t *
                  if t = 0 then ∑' i, durationRoundProbReal n r i * x ^ i
                  else dymLuksPGF n (r - t) x)) := by
          intro t _
          by_cases ht0 : t = 0
          · subst ht0
            simpa only [Nat.sub_zero, ↓reduceIte] using
              (hhas_self.mul_left (dymLuksProbReal n r 0)).mul_left x
          · have ht_lt : r - t < r := by omega
            simpa only [ht0, ↓reduceIte] using
              ((ih (r - t) ht_lt).mul_left (dymLuksProbReal n r t)).mul_left x
        have hsum_range := hasSum_sum hterm_has
        have hfun_eq :
            (fun i ↦ ∑ t ∈ Finset.range (r + 1),
                x * (dymLuksProbReal n r t * (durationRoundProbReal n (r - t) i * x ^ i))) =
              fun i ↦ durationRoundProbReal n r (i + 1) * x ^ (i + 1) := by
          ext i
          rw [durationRoundProbReal_pos_succ hr, pow_succ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          ring
        have hrhs_eq :
            (∑ t ∈ Finset.range (r + 1),
                x * (dymLuksProbReal n r t *
                  if t = 0 then ∑' i, durationRoundProbReal n r i * x ^ i
                  else dymLuksPGF n (r - t) x)) =
              x * (dymLuksProbReal n r 0 * (∑' i, durationRoundProbReal n r i * x ^ i) +
                ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x) := by
          rw [← Finset.mul_sum, sum_range_succ_eq_zero_add_Icc]
          simp only [↓reduceIte]
          congr 2
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht0 : t ≠ 0 := by
            have := (Finset.mem_Icc.mp ht).1
            omega
          simp [ht0]
        rwa [hfun_eq, hrhs_eq] at hsum_range
      have htsum_eq :
          (∑' i, durationRoundProbReal n r i * x ^ i) = dymLuksPGF n r x := by
        have hshift0 := (hasSum_nat_add_iff' 1).mpr hhas_self
        rw [Finset.sum_range_one, durationRoundProbReal_pos_zero hr, zero_mul, sub_zero] at hshift0
        have heq_rec := hshift0.unique hshift_sum
        have hp0_lt : dymLuksProbReal n r 0 * x < 1 := by
          have hp0_abs : |dymLuksProbReal n r 0 * x| < 1 := by
            rw [abs_mul, abs_of_nonneg (dymLuksProbReal_nonneg n r 0)]
            calc
              dymLuksProbReal n r 0 * |x| ≤ 1 * |x| := by
                gcongr
                exact dymLuksProbReal_le_one n r 0
              _ = |x| := one_mul _
              _ < 1 := hx
          exact (abs_lt.mp hp0_abs).2
        have hden_ne : 1 - dymLuksProbReal n r 0 * x ≠ 0 := by linarith
        have hlin :
            (1 - dymLuksProbReal n r 0 * x) * (∑' i, durationRoundProbReal n r i * x ^ i) =
              x * ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x := by
          linarith
        rw [dymLuksPGF_pos n hr x]
        calc
          (∑' i, durationRoundProbReal n r i * x ^ i)
              = ((1 - dymLuksProbReal n r 0 * x) *
                  (∑' i, durationRoundProbReal n r i * x ^ i)) /
                  (1 - dymLuksProbReal n r 0 * x) := by
                rw [mul_div_cancel_left₀ _ hden_ne]
          _ = (x * ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x) /
                (1 - dymLuksProbReal n r 0 * x) := by
                rw [hlin]
          _ = (x / (1 - dymLuksProbReal n r 0 * x)) *
                ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksPGF n (r - t) x :=
                div_mul_eq_mul_div _ _ _ |>.symm
      rwa [← htsum_eq]

/-! ### Section 3: Exact transition probabilities for `r = 3, 4, 5` -/

/-- Rewrites `dymLuksProb n r t` over the fixed ball-indexed interval `Finset.Icc t r` as a
rational polynomial in `(n : ℚ)` valid uniformly for all `n, r, t : ℕ`. -/
theorem dymLuksProb_eq_sum_Icc_balls (n r t : ℕ) :
    dymLuksProb n r t =
      (∑ j ∈ Finset.Icc t r,
        ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (r.choose j : ℚ) *
          (∏ k ∈ Finset.range j, ((n : ℚ) - (k : ℚ))) *
          (((n : ℚ) - (j : ℚ)) ^ (r - j))) / ((n : ℚ) ^ r) := by
  rw [dymLuksProb_def, ← Finset.sum_div]
  congr 1
  let f : ℕ → ℚ := fun j ↦
    ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (n.choose j : ℚ) *
      (r.choose j : ℚ) * (j.factorial : ℚ) * (((n - j : ℕ) : ℚ) ^ (r - j))
  let g : ℕ → ℚ := fun j ↦
    ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (r.choose j : ℚ) *
      (∏ k ∈ Finset.range j, ((n : ℚ) - (k : ℚ))) * (((n : ℚ) - (j : ℚ)) ^ (r - j))
  have hfg : ∀ j ∈ Finset.Icc t (min n r), f j = g j := by
    intro j hj
    rw [Finset.mem_Icc, Nat.le_min] at hj
    rcases hj with ⟨_, hjn, _⟩
    have hdesc : (n.choose j : ℚ) * (j.factorial : ℚ) =
        ∏ k ∈ Finset.range j, ((n : ℚ) - (k : ℚ)) := by
      have hnat : n.choose j * j.factorial = ∏ k ∈ Finset.range j, (n - k) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      have hcast := congrArg (Nat.cast (R := ℚ)) hnat
      push_cast at hcast
      rw [hcast]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact Nat.cast_sub (by omega : k ≤ n)
    have hsub : ((n - j : ℕ) : ℚ) = (n : ℚ) - (j : ℚ) := Nat.cast_sub hjn
    dsimp [f, g]
    rw [hsub]
    calc
      ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (n.choose j : ℚ) *
          (r.choose j : ℚ) * (j.factorial : ℚ) * (((n : ℚ) - (j : ℚ)) ^ (r - j))
          = ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (r.choose j : ℚ) *
              ((n.choose j : ℚ) * (j.factorial : ℚ)) * (((n : ℚ) - (j : ℚ)) ^ (r - j)) := by
            ring
      _ = ((-1 : ℚ) ^ (j - t)) * (j.choose t : ℚ) * (r.choose j : ℚ) *
            (∏ k ∈ Finset.range j, ((n : ℚ) - (k : ℚ))) * (((n : ℚ) - (j : ℚ)) ^ (r - j)) := by
            rw [hdesc]
  have hf_sub : ∑ j ∈ Finset.Icc t n, f j = ∑ j ∈ Finset.Icc t (min n r), f j := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_left n r)) fun j hj hnot ↦ ?_
    rw [Finset.mem_Icc] at hj hnot
    have hrj : r < j := by omega
    dsimp [f]
    simp [Nat.choose_eq_zero_of_lt hrj]
  have hg_sub : ∑ j ∈ Finset.Icc t r, g j = ∑ j ∈ Finset.Icc t (min n r), g j := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.min_le_right n r))
      fun j hj hnot ↦ ?_
    rw [Finset.mem_Icc] at hj hnot
    have hnj : n < j := by omega
    have hprod_zero : (∏ k ∈ Finset.range j, ((n : ℚ) - (k : ℚ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hnj) (sub_self (n : ℚ))
    dsimp [g]
    rw [hprod_zero]
    ring
  rw [hf_sub, hg_sub, Finset.sum_congr rfl hfg]

private lemma sum_Icc_one_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 2, f t = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma sum_Icc_one_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 3, f t = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]

private lemma sum_Icc_one_four {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 4, f t = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma sum_Icc_one_five {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 5, f t = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

private lemma sum_Icc_zero_three (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 0 3, f j = f 0 + f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 0 3 = insert 0 (Finset.Icc 1 3) by decide,
    Finset.sum_insert (by decide), sum_Icc_one_three]
  ring

private lemma sum_Icc_zero_four (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 0 4, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 0 4 = insert 0 (Finset.Icc 1 4) by decide,
    Finset.sum_insert (by decide), sum_Icc_one_four]
  ring

private lemma sum_Icc_two_four (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 2 4, f j = f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 2 4 = {2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]

private lemma sum_Icc_zero_five (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 0 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 0 5 = insert 0 (Finset.Icc 1 5) by decide,
    Finset.sum_insert (by decide), sum_Icc_one_five]
  ring

private lemma sum_Icc_two_five (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 2 5, f j = f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_Icc_three_five (f : ℕ → ℚ) :
    ∑ j ∈ Finset.Icc 3 5, f j = f 3 + f 4 + f 5 := by
  rw [show Finset.Icc 3 5 = {3, 4, 5} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc]

private lemma prod_range_eval (a : ℚ) :
    (∏ k ∈ Finset.range 0, (a - (k : ℚ)) = 1) ∧
    (∏ k ∈ Finset.range 1, (a - (k : ℚ)) = a) ∧
    (∏ k ∈ Finset.range 2, (a - (k : ℚ)) = a * (a - 1)) ∧
    (∏ k ∈ Finset.range 3, (a - (k : ℚ)) = a * (a - 1) * (a - 2)) ∧
    (∏ k ∈ Finset.range 4, (a - (k : ℚ)) = a * (a - 1) * (a - 2) * (a - 3)) ∧
    (∏ k ∈ Finset.range 5, (a - (k : ℚ)) = a * (a - 1) * (a - 2) * (a - 3) * (a - 4)) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩ <;> simp [Finset.prod_range_succ]

/-- Closed-form transition probability `P_{3, 3}(n) = 1 / n^2` for `n ≥ 1`. -/
theorem dymLuksProb_three_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 3 0 = 1 / (n : ℚ) ^ 2 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨p0, p1, p2, p3, _, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_zero_three, p0, p1, p2, p3]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{3, 2}(n) = (3n - 3) / n^2` for `n ≥ 1`. -/
theorem dymLuksProb_three_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 3 1 = (3 * (n : ℚ) - 3) / (n : ℚ) ^ 2 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, p1, p2, p3, _, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_one_three, p1, p2, p3]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Transition probability `P_{3, 1}(n) = 0` for all `n`. -/
theorem dymLuksProb_three_two (n : ℕ) : dymLuksProb n 3 2 = 0 :=
  dymLuksProb_sub_one_eq_zero (by decide) n

/-- Closed-form transition probability `P_{3, 0}(n) = (n^2 - 3n + 2) / n^2` for `n ≥ 1`. -/
theorem dymLuksProb_three_three {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 3 3 = ((n : ℚ) ^ 2 - 3 * (n : ℚ) + 2) / (n : ℚ) ^ 2 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, _, p3, _, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, Finset.Icc_self, Finset.sum_singleton, p3]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{4, 4}(n) = (3n - 2) / n^3` for `n ≥ 1`. -/
theorem dymLuksProb_four_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 4 0 = (3 * (n : ℚ) - 2) / (n : ℚ) ^ 3 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨p0, p1, p2, p3, p4, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_zero_four, p0, p1, p2, p3, p4]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{4, 3}(n) = (4n - 4) / n^3` for `n ≥ 1`. -/
theorem dymLuksProb_four_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 4 1 = (4 * (n : ℚ) - 4) / (n : ℚ) ^ 3 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, p1, p2, p3, p4, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_one_four, p1, p2, p3, p4]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{4, 2}(n) = (6n^2 - 18n + 12) / n^3` for `n ≥ 1`. -/
theorem dymLuksProb_four_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 4 2 = (6 * (n : ℚ) ^ 2 - 18 * (n : ℚ) + 12) / (n : ℚ) ^ 3 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, p2, p3, p4, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_two_four, p2, p3, p4]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Transition probability `P_{4, 1}(n) = 0` for all `n`. -/
theorem dymLuksProb_four_three (n : ℕ) : dymLuksProb n 4 3 = 0 :=
  dymLuksProb_sub_one_eq_zero (by decide) n

/-- Closed-form transition probability `P_{4, 0}(n) = (n^3 - 6n^2 + 11n - 6) / n^3` for `n ≥ 1`. -/
theorem dymLuksProb_four_four {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 4 4 =
      ((n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 6) / (n : ℚ) ^ 3 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, _, _, p4, _⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, Finset.Icc_self, Finset.sum_singleton, p4]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{5, 5}(n) = (10n - 9) / n^4` for `n ≥ 1`. -/
theorem dymLuksProb_five_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 5 0 = (10 * (n : ℚ) - 9) / (n : ℚ) ^ 4 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_zero_five, p0, p1, p2, p3, p4, p5]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{5, 4}(n) = (15n^2 - 40n + 25) / n^4` for `n ≥ 1`. -/
theorem dymLuksProb_five_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 5 1 = (15 * (n : ℚ) ^ 2 - 40 * (n : ℚ) + 25) / (n : ℚ) ^ 4 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, p1, p2, p3, p4, p5⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_one_five, p1, p2, p3, p4, p5]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{5, 3}(n) = (10n^2 - 30n + 20) / n^4` for `n ≥ 1`. -/
theorem dymLuksProb_five_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 5 2 = (10 * (n : ℚ) ^ 2 - 30 * (n : ℚ) + 20) / (n : ℚ) ^ 4 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, p2, p3, p4, p5⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_two_five, p2, p3, p4, p5]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Closed-form transition probability `P_{5, 2}(n) = (10n^3 - 60n^2 + 110n - 60) / n^4` for
`n ≥ 1`. -/
theorem dymLuksProb_five_three {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 5 3 =
      (10 * (n : ℚ) ^ 3 - 60 * (n : ℚ) ^ 2 + 110 * (n : ℚ) - 60) / (n : ℚ) ^ 4 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, _, p3, p4, p5⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, sum_Icc_three_five, p3, p4, p5]
  norm_num [Nat.choose]; field_simp [hne]; ring

/-- Transition probability `P_{5, 1}(n) = 0` for all `n`. -/
theorem dymLuksProb_five_four (n : ℕ) : dymLuksProb n 5 4 = 0 :=
  dymLuksProb_sub_one_eq_zero (by decide) n

/-- Closed-form transition probability `P_{5, 0}(n) = (n^4 - 10n^3 + 35n^2 - 50n + 24) / n^4`
for `n ≥ 1`. -/
theorem dymLuksProb_five_five {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProb n 5 5 =
      ((n : ℚ) ^ 4 - 10 * (n : ℚ) ^ 3 + 35 * (n : ℚ) ^ 2 - 50 * (n : ℚ) + 24) /
        (n : ℚ) ^ 4 := by
  have hne : (n : ℚ) ≠ 0 := by positivity
  obtain ⟨_, _, _, _, _, p5⟩ := prod_range_eval (n : ℚ)
  rw [dymLuksProb_eq_sum_Icc_balls, Finset.Icc_self, Finset.sum_singleton, p5]
  norm_num [Nat.choose]; field_simp [hne]; ring

theorem dymLuksProbReal_three_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 3 0 = 1 / (n : ℝ) ^ 2 := by
  rw [dymLuksProbReal_apply, dymLuksProb_three_zero hn]; push_cast; rfl

theorem dymLuksProbReal_three_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 3 1 = (3 * (n : ℝ) - 3) / (n : ℝ) ^ 2 := by
  rw [dymLuksProbReal_apply, dymLuksProb_three_one hn]; push_cast; rfl

theorem dymLuksProbReal_three_two (n : ℕ) : dymLuksProbReal n 3 2 = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_three_two n, Rat.cast_zero]

theorem dymLuksProbReal_three_three {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 3 3 = ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 2 := by
  rw [dymLuksProbReal_apply, dymLuksProb_three_three hn]; push_cast; rfl

theorem dymLuksProbReal_four_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 4 0 = (3 * (n : ℝ) - 2) / (n : ℝ) ^ 3 := by
  rw [dymLuksProbReal_apply, dymLuksProb_four_zero hn]; push_cast; rfl

theorem dymLuksProbReal_four_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 4 1 = (4 * (n : ℝ) - 4) / (n : ℝ) ^ 3 := by
  rw [dymLuksProbReal_apply, dymLuksProb_four_one hn]; push_cast; rfl

theorem dymLuksProbReal_four_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 4 2 = (6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 12) / (n : ℝ) ^ 3 := by
  rw [dymLuksProbReal_apply, dymLuksProb_four_two hn]; push_cast; rfl

theorem dymLuksProbReal_four_three (n : ℕ) : dymLuksProbReal n 4 3 = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_four_three n, Rat.cast_zero]

theorem dymLuksProbReal_four_four {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 4 4 =
      ((n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 + 11 * (n : ℝ) - 6) / (n : ℝ) ^ 3 := by
  rw [dymLuksProbReal_apply, dymLuksProb_four_four hn]; push_cast; rfl

theorem dymLuksProbReal_five_zero {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 5 0 = (10 * (n : ℝ) - 9) / (n : ℝ) ^ 4 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_zero hn]; push_cast; rfl

theorem dymLuksProbReal_five_one {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 5 1 = (15 * (n : ℝ) ^ 2 - 40 * (n : ℝ) + 25) / (n : ℝ) ^ 4 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_one hn]; push_cast; rfl

theorem dymLuksProbReal_five_two {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 5 2 = (10 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 20) / (n : ℝ) ^ 4 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_two hn]; push_cast; rfl

theorem dymLuksProbReal_five_three {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 5 3 =
      (10 * (n : ℝ) ^ 3 - 60 * (n : ℝ) ^ 2 + 110 * (n : ℝ) - 60) / (n : ℝ) ^ 4 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_three hn]; push_cast; rfl

theorem dymLuksProbReal_five_four (n : ℕ) : dymLuksProbReal n 5 4 = 0 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_four n, Rat.cast_zero]

theorem dymLuksProbReal_five_five {n : ℕ} (hn : 1 ≤ n) :
    dymLuksProbReal n 5 5 =
      ((n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 35 * (n : ℝ) ^ 2 - 50 * (n : ℝ) + 24) /
        (n : ℝ) ^ 4 := by
  rw [dymLuksProbReal_apply, dymLuksProb_five_five hn]; push_cast; rfl

/-! ### Section 4: Closed-form expressions for `F_{r, n}(x)` and `F_{r, r}(x)` (`1 ≤ r ≤ 5`) -/

private lemma clear_two_divs {a b c d e : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (a * c * e) * ((b / a) * (d / c)) = b * d * e := by
  field_simp [ha, hc]

/-- Closed-form probability generating function `F_{1, n}(x) = x`. -/
theorem dymLuksPGF_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    dymLuksPGF n 1 x = x := by
  rw [dymLuksPGF_pos n (le_refl 1) x, Finset.Icc_self, Finset.sum_singleton,
    dymLuksProbReal_one_zero, dymLuksProbReal_one_one hn, dymLuksPGF_zero]
  ring

/-- Closed-form probability generating function `F_{2, n}(x) = x (n - 1) / (n - x)`. -/
theorem dymLuksPGF_two {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) - x ≠ 0) :
    dymLuksPGF n 2 x = x * ((n : ℝ) - 1) / ((n : ℝ) - x) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hp0 : 1 - dymLuksProbReal n 2 0 * x = ((n : ℝ) - x) / (n : ℝ) := by
    rw [dymLuksProbReal_two_zero hn]; field_simp [hn0]
  have hrec := dymLuksPGF_mul_one_sub n (by decide : 1 ≤ 2)
    (hp0 ▸ div_ne_zero hx hn0)
  rw [hp0, sum_Icc_one_two, dymLuksProbReal_two_one, dymLuksProbReal_two_two hn,
    dymLuksPGF_zero] at hrec
  rw [eq_div_iff hx]
  have hscaled := congrArg ((n : ℝ) * ·) hrec
  have h1 : (n : ℝ) * (((n : ℝ) - x) / (n : ℝ) * dymLuksPGF n 2 x) =
      dymLuksPGF n 2 x * ((n : ℝ) - x) := by field_simp [hn0]
  have h2 : (n : ℝ) * (x * (0 * dymLuksPGF n 1 x + ((n : ℝ) - 1) / (n : ℝ) * 1)) =
      x * ((n : ℝ) - 1) := by field_simp [hn0]; ring
  linarith

/-- Closed-form probability generating function `F_{3, n}(x)`. -/
theorem dymLuksPGF_three {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : ((n : ℝ) - x) * ((n : ℝ) ^ 2 - x) ≠ 0) :
    dymLuksPGF n 3 x =
      x * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * x - 3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) * x +
        2 * (n : ℝ) + x) / (((n : ℝ) - x) * ((n : ℝ) ^ 2 - x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨hd2, hd3⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  have hp0 : 1 - dymLuksProbReal n 3 0 * x = ((n : ℝ) ^ 2 - x) / (n : ℝ) ^ 2 := by
    rw [dymLuksProbReal_three_zero hn]; field_simp [hn2]
  have hrec := dymLuksPGF_mul_one_sub n (by decide : 1 ≤ 3)
    (hp0 ▸ div_ne_zero hd3 hn2)
  rw [hp0, sum_Icc_one_three, dymLuksProbReal_three_one hn, dymLuksProbReal_three_two,
    dymLuksProbReal_three_three hn, dymLuksPGF_two hn hd2, dymLuksPGF_one hn,
    dymLuksPGF_zero] at hrec
  rw [eq_div_iff hx]
  have hscaled := congrArg (((n : ℝ) ^ 2 * ((n : ℝ) - x)) * ·) hrec
  have hlhs :
      ((n : ℝ) ^ 2 * ((n : ℝ) - x)) * (((n : ℝ) ^ 2 - x) / (n : ℝ) ^ 2 * dymLuksPGF n 3 x) =
        dymLuksPGF n 3 x * (((n : ℝ) - x) * ((n : ℝ) ^ 2 - x)) := by field_simp [hn0]
  have hrhs :
      ((n : ℝ) ^ 2 * ((n : ℝ) - x)) *
          (x * ((3 * (n : ℝ) - 3) / (n : ℝ) ^ 2 * (x * ((n : ℝ) - 1) / ((n : ℝ) - x)) +
            0 * x + ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 2) / (n : ℝ) ^ 2 * 1)) =
        x * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * x - 3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) * x +
          2 * (n : ℝ) + x) := by field_simp [hn0, hd2]; ring
  linarith

/-- Closed-form probability generating function `F_{4, n}(x)`. -/
theorem dymLuksPGF_four {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : ((n : ℝ) - x) * ((n : ℝ) ^ 2 - x) *
      ((n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x) ≠ 0) :
    dymLuksPGF n 4 x =
      x * ((n : ℝ) ^ 6 + 5 * (n : ℝ) ^ 5 * x - 6 * (n : ℝ) ^ 5 - 15 * (n : ℝ) ^ 4 * x +
        3 * (n : ℝ) ^ 3 * x ^ 2 + 11 * (n : ℝ) ^ 4 + 9 * (n : ℝ) ^ 3 * x -
        2 * (n : ℝ) ^ 2 * x ^ 2 - 6 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 * x -
        3 * (n : ℝ) * x ^ 2 - 2 * (n : ℝ) * x + 2 * x ^ 2) /
      (((n : ℝ) - x) * ((n : ℝ) ^ 2 - x) * ((n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨hd23, hd4⟩
  rcases mul_ne_zero_iff.mp hd23 with ⟨hd2, _⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn3 : (n : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hn0
  have hp0 : 1 - dymLuksProbReal n 4 0 * x =
      ((n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x) / (n : ℝ) ^ 3 := by
    rw [dymLuksProbReal_four_zero hn]; field_simp [hn3]; ring
  have hrec := dymLuksPGF_mul_one_sub n (by decide : 1 ≤ 4)
    (hp0 ▸ div_ne_zero hd4 hn3)
  rw [hp0, sum_Icc_one_four, dymLuksProbReal_four_one hn, dymLuksProbReal_four_two hn,
    dymLuksProbReal_four_three, dymLuksProbReal_four_four hn, dymLuksPGF_three hn hd23,
    dymLuksPGF_two hn hd2, dymLuksPGF_one hn, dymLuksPGF_zero] at hrec
  rw [eq_div_iff hx]
  let d₂ : ℝ := (n : ℝ) - x
  let d₃ : ℝ := (n : ℝ) ^ 2 - x
  let d₄ : ℝ := (n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x
  let N₂ : ℝ := x * ((n : ℝ) - 1)
  let N₃ : ℝ := x * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * x - 3 * (n : ℝ) ^ 2 -
    3 * (n : ℝ) * x + 2 * (n : ℝ) + x)
  let Q₁ : ℝ := 4 * (n : ℝ) - 4
  let Q₂ : ℝ := 6 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 12
  let Q₄ : ℝ := (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2 + 11 * (n : ℝ) - 6
  change (d₄ / (n : ℝ) ^ 3) * dymLuksPGF n 4 x =
    x * (Q₁ / (n : ℝ) ^ 3 * (N₃ / (d₂ * d₃)) + Q₂ / (n : ℝ) ^ 3 * (N₂ / d₂) +
      0 * x + Q₄ / (n : ℝ) ^ 3 * 1) at hrec
  have hscaled := congrArg (((n : ℝ) ^ 3 * d₂ * d₃) * ·) hrec
  have hlhs : ((n : ℝ) ^ 3 * d₂ * d₃) * ((d₄ / (n : ℝ) ^ 3) * dymLuksPGF n 4 x) =
      dymLuksPGF n 4 x * (d₂ * d₃ * d₄) := by
    rw [show ((n : ℝ) ^ 3 * d₂ * d₃) * ((d₄ / (n : ℝ) ^ 3) * dymLuksPGF n 4 x) =
      dymLuksPGF n 4 x * (d₂ * d₃ * ((n : ℝ) ^ 3 * (d₄ / (n : ℝ) ^ 3))) by ring,
      mul_div_cancel₀ _ hn3]
  have hrhs1 : ((n : ℝ) ^ 3 * d₂ * d₃) *
      (x * (Q₁ / (n : ℝ) ^ 3 * (N₃ / (d₂ * d₃)) + Q₂ / (n : ℝ) ^ 3 * (N₂ / d₂) +
        0 * x + Q₄ / (n : ℝ) ^ 3 * 1)) =
      x * (Q₁ * N₃ + Q₂ * N₂ * d₃ + Q₄ * d₂ * d₃) := by
    have t1 := clear_two_divs (b := Q₁) (d := N₃) (e := 1) hn3 hd23
    have t2 := clear_two_divs (b := Q₂) (d := N₂) (e := d₃) hn3 hd2
    have t4 := clear_two_divs (b := Q₄) (d := 1) (e := d₂ * d₃) hn3 one_ne_zero
    linear_combination x * (t1 + t2 + t4)
  rw [hlhs, hrhs1] at hscaled
  change dymLuksPGF n 4 x * (d₂ * d₃ * d₄) = _
  rw [hscaled]
  dsimp [d₂, d₃, N₂, N₃, Q₁, Q₂, Q₄]
  ring

/-- Closed-form probability generating function `F_{5, n}(x)`. -/
theorem dymLuksPGF_five {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : ((n : ℝ) - x) * ((n : ℝ) ^ 2 - x) *
      ((n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x) *
      ((n : ℝ) ^ 4 - 10 * (n : ℝ) * x + 9 * x) ≠ 0) :
    dymLuksPGF n 5 x =
      x * ((n : ℝ) ^ 10 + 9 * (n : ℝ) ^ 9 * x - 10 * (n : ℝ) ^ 9 -
        39 * (n : ℝ) ^ 8 * x + 59 * (n : ℝ) ^ 7 * x ^ 2 + 35 * (n : ℝ) ^ 8 -
        13 * (n : ℝ) ^ 7 * x - 284 * (n : ℝ) ^ 6 * x ^ 2 + 12 * (n : ℝ) ^ 5 * x ^ 3 -
        50 * (n : ℝ) ^ 7 + 280 * (n : ℝ) ^ 6 * x + 508 * (n : ℝ) ^ 5 * x ^ 2 -
        38 * (n : ℝ) ^ 4 * x ^ 3 + 24 * (n : ℝ) ^ 6 - 494 * (n : ℝ) ^ 5 * x -
        415 * (n : ℝ) ^ 4 * x ^ 2 + 35 * (n : ℝ) ^ 3 * x ^ 3 + 359 * (n : ℝ) ^ 4 * x +
        111 * (n : ℝ) ^ 3 * x ^ 2 + 20 * (n : ℝ) ^ 2 * x ^ 3 - 102 * (n : ℝ) ^ 3 * x +
        39 * (n : ℝ) ^ 2 * x ^ 2 - 47 * (n : ℝ) * x ^ 3 - 18 * (n : ℝ) * x ^ 2 +
        18 * x ^ 3) /
      (((n : ℝ) - x) * ((n : ℝ) ^ 2 - x) *
        ((n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x) *
        ((n : ℝ) ^ 4 - 10 * (n : ℝ) * x + 9 * x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨hd234, hd5⟩
  rcases mul_ne_zero_iff.mp hd234 with ⟨hd23, _⟩
  rcases mul_ne_zero_iff.mp hd23 with ⟨hd2, _⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn4 : (n : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hn0
  have hp0 : 1 - dymLuksProbReal n 5 0 * x =
      ((n : ℝ) ^ 4 - 10 * (n : ℝ) * x + 9 * x) / (n : ℝ) ^ 4 := by
    rw [dymLuksProbReal_five_zero hn]; field_simp [hn4]; ring
  have hrec := dymLuksPGF_mul_one_sub n (by decide : 1 ≤ 5)
    (hp0 ▸ div_ne_zero hd5 hn4)
  rw [hp0, sum_Icc_one_five, dymLuksProbReal_five_one hn, dymLuksProbReal_five_two hn,
    dymLuksProbReal_five_three hn, dymLuksProbReal_five_four, dymLuksProbReal_five_five hn,
    dymLuksPGF_four hn hd234, dymLuksPGF_three hn hd23, dymLuksPGF_two hn hd2,
    dymLuksPGF_one hn, dymLuksPGF_zero] at hrec
  rw [eq_div_iff hx]
  let d₂ : ℝ := (n : ℝ) - x
  let d₃ : ℝ := (n : ℝ) ^ 2 - x
  let d₄ : ℝ := (n : ℝ) ^ 3 - 3 * (n : ℝ) * x + 2 * x
  let d₅ : ℝ := (n : ℝ) ^ 4 - 10 * (n : ℝ) * x + 9 * x
  let N₂ : ℝ := x * ((n : ℝ) - 1)
  let N₃ : ℝ := x * ((n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 * x - 3 * (n : ℝ) ^ 2 -
    3 * (n : ℝ) * x + 2 * (n : ℝ) + x)
  let N₄ : ℝ := x * ((n : ℝ) ^ 6 + 5 * (n : ℝ) ^ 5 * x - 6 * (n : ℝ) ^ 5 -
    15 * (n : ℝ) ^ 4 * x + 3 * (n : ℝ) ^ 3 * x ^ 2 + 11 * (n : ℝ) ^ 4 +
    9 * (n : ℝ) ^ 3 * x - 2 * (n : ℝ) ^ 2 * x ^ 2 - 6 * (n : ℝ) ^ 3 +
    3 * (n : ℝ) ^ 2 * x - 3 * (n : ℝ) * x ^ 2 - 2 * (n : ℝ) * x + 2 * x ^ 2)
  let Q₁ : ℝ := 15 * (n : ℝ) ^ 2 - 40 * (n : ℝ) + 25
  let Q₂ : ℝ := 10 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 20
  let Q₃ : ℝ := 10 * (n : ℝ) ^ 3 - 60 * (n : ℝ) ^ 2 + 110 * (n : ℝ) - 60
  let Q₅ : ℝ := (n : ℝ) ^ 4 - 10 * (n : ℝ) ^ 3 + 35 * (n : ℝ) ^ 2 - 50 * (n : ℝ) + 24
  change (d₅ / (n : ℝ) ^ 4) * dymLuksPGF n 5 x =
    x * (Q₁ / (n : ℝ) ^ 4 * (N₄ / (d₂ * d₃ * d₄)) + Q₂ / (n : ℝ) ^ 4 * (N₃ / (d₂ * d₃)) +
      Q₃ / (n : ℝ) ^ 4 * (N₂ / d₂) + 0 * x + Q₅ / (n : ℝ) ^ 4 * 1) at hrec
  have hscaled := congrArg (((n : ℝ) ^ 4 * d₂ * d₃ * d₄) * ·) hrec
  have hlhs : ((n : ℝ) ^ 4 * d₂ * d₃ * d₄) * ((d₅ / (n : ℝ) ^ 4) * dymLuksPGF n 5 x) =
      dymLuksPGF n 5 x * (d₂ * d₃ * d₄ * d₅) := by
    rw [show ((n : ℝ) ^ 4 * d₂ * d₃ * d₄) * ((d₅ / (n : ℝ) ^ 4) * dymLuksPGF n 5 x) =
      dymLuksPGF n 5 x * (d₂ * d₃ * d₄ * ((n : ℝ) ^ 4 * (d₅ / (n : ℝ) ^ 4))) by ring,
      mul_div_cancel₀ _ hn4]
  have hrhs1 : ((n : ℝ) ^ 4 * d₂ * d₃ * d₄) *
      (x * (Q₁ / (n : ℝ) ^ 4 * (N₄ / (d₂ * d₃ * d₄)) + Q₂ / (n : ℝ) ^ 4 * (N₃ / (d₂ * d₃)) +
        Q₃ / (n : ℝ) ^ 4 * (N₂ / d₂) + 0 * x + Q₅ / (n : ℝ) ^ 4 * 1)) =
      x * (Q₁ * N₄ + Q₂ * N₃ * d₄ + Q₃ * N₂ * d₃ * d₄ + Q₅ * d₂ * d₃ * d₄) := by
    have t1 := clear_two_divs (b := Q₁) (d := N₄) (e := 1) hn4 hd234
    have t2 := clear_two_divs (b := Q₂) (d := N₃) (e := d₄) hn4 hd23
    have t3 := clear_two_divs (b := Q₃) (d := N₂) (e := d₃ * d₄) hn4 hd2
    have t5 := clear_two_divs (b := Q₅) (d := 1) (e := d₂ * d₃ * d₄) hn4 one_ne_zero
    linear_combination x * (t1 + t2 + t3 + t5)
  rw [hlhs, hrhs1] at hscaled
  change dymLuksPGF n 5 x * (d₂ * d₃ * d₄ * d₅) = _
  rw [hscaled]
  dsimp [d₂, d₃, d₄, N₂, N₃, N₄, Q₁, Q₂, Q₃, Q₅]
  ring

/-- Diagonal probability generating function `F_{1, 1}(x) = x`. -/
theorem dymLuksPGF_diag_one (x : ℝ) : dymLuksPGF 1 1 x = x :=
  dymLuksPGF_one (le_refl 1) x

/-- Diagonal probability generating function `F_{2, 2}(x) = -x / (-2 + x)`. -/
theorem dymLuksPGF_diag_two {x : ℝ} (hx : -2 + x ≠ 0) :
    dymLuksPGF 2 2 x = -x / (-2 + x) := by
  have hd : ((2 : ℕ) : ℝ) - x ≠ 0 := fun h ↦ hx (by norm_num at h; linarith)
  have hd' : (2 : ℝ) - x ≠ 0 := fun h ↦ hx (by linarith)
  rw [dymLuksPGF_two (by decide : 1 ≤ 2) hd]
  push_cast
  rw [div_eq_div_iff hd' hx]
  ring

/-- Diagonal probability generating function `F_{3, 3}(x)`. -/
theorem dymLuksPGF_diag_three {x : ℝ} (hx : (-3 + x) * (-9 + x) ≠ 0) :
    dymLuksPGF 3 3 x = 2 * x * (5 * x + 3) / ((-3 + x) * (-9 + x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨h1, h2⟩
  have hd' : ((3 : ℝ) - x) * ((3 : ℝ) ^ 2 - x) ≠ 0 :=
    mul_ne_zero (fun h ↦ h1 (by linarith)) (fun h ↦ h2 (by linarith))
  have hd : (((3 : ℕ) : ℝ) - x) * (((3 : ℕ) : ℝ) ^ 2 - x) ≠ 0 := by
    push_cast; exact hd'
  rw [dymLuksPGF_three (by decide : 1 ≤ 3) hd]
  push_cast
  rw [div_eq_div_iff hd' hx]
  ring

/-- Diagonal probability generating function `F_{4, 4}(x)`. -/
theorem dymLuksPGF_diag_four {x : ℝ}
    (hx : (-4 + x) * (-16 + x) * (-32 + 5 * x) ≠ 0) :
    dymLuksPGF 4 4 x =
      -3 * x * (25 * x ^ 2 + 316 * x + 64) /
        ((-4 + x) * (-16 + x) * (-32 + 5 * x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨h12, h3⟩
  rcases mul_ne_zero_iff.mp h12 with ⟨h1, h2⟩
  have hd' : ((4 : ℝ) - x) * ((4 : ℝ) ^ 2 - x) *
      ((4 : ℝ) ^ 3 - 3 * (4 : ℝ) * x + 2 * x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h ↦ h1 (by linarith)) (fun h ↦ h2 (by linarith)))
      (fun h ↦ h3 (by linarith))
  have hd : (((4 : ℕ) : ℝ) - x) * (((4 : ℕ) : ℝ) ^ 2 - x) *
      (((4 : ℕ) : ℝ) ^ 3 - 3 * ((4 : ℕ) : ℝ) * x + 2 * x) ≠ 0 := by
    push_cast; exact hd'
  rw [dymLuksPGF_four (by decide : 1 ≤ 4) hd]
  push_cast
  rw [div_eq_div_iff hd' hx]
  ring

/-- Diagonal probability generating function `F_{5, 5}(x)`. -/
theorem dymLuksPGF_diag_five {x : ℝ}
    (hx : (-5 + x) * (-25 + x) * (-125 + 13 * x) * (-625 + 41 * x) ≠ 0) :
    dymLuksPGF 5 5 x =
      24 * x * (767 * x ^ 3 + 63115 * x ^ 2 + 182125 * x + 15625) /
        ((-5 + x) * (-25 + x) * (-125 + 13 * x) * (-625 + 41 * x)) := by
  rcases mul_ne_zero_iff.mp hx with ⟨h123, h4⟩
  rcases mul_ne_zero_iff.mp h123 with ⟨h12, h3⟩
  rcases mul_ne_zero_iff.mp h12 with ⟨h1, h2⟩
  have hd' : ((5 : ℝ) - x) * ((5 : ℝ) ^ 2 - x) *
      ((5 : ℝ) ^ 3 - 3 * (5 : ℝ) * x + 2 * x) *
      ((5 : ℝ) ^ 4 - 10 * (5 : ℝ) * x + 9 * x) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (fun h ↦ h1 (by linarith)) (fun h ↦ h2 (by linarith)))
        (fun h ↦ h3 (by linarith)))
      (fun h ↦ h4 (by linarith))
  have hd : (((5 : ℕ) : ℝ) - x) * (((5 : ℕ) : ℝ) ^ 2 - x) *
      (((5 : ℕ) : ℝ) ^ 3 - 3 * ((5 : ℕ) : ℝ) * x + 2 * x) *
      (((5 : ℕ) : ℝ) ^ 4 - 10 * ((5 : ℕ) : ℝ) * x + 9 * x) ≠ 0 := by
    push_cast; exact hd'
  rw [dymLuksPGF_five (by decide : 1 ≤ 5) hd]
  push_cast
  rw [div_eq_div_iff hd' hx]
  ring

end Papers.arxiv_2301_05633
