module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2311_08796.Segment.Model
public import Papers.arxiv_2311_08796.Segment.RandomPaths

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Random-Selection Two-Walker LERRW on $P_3 = \{-1, 0, 1\}$

Stochastic specification (`IsRandomSegmentERRW`), multi-step path tracking (`followsStepsFrom`,
`disjoint_followsStepsFrom_of_ne`, `walkPosFrom_of_followsStepsFrom`,
`segmentNatWeight_of_followsStepsFrom`), and one-step / cylinder conditional expectation formulas
(`condProb_applyStep`, `condExp_next_step`, `condProb_followsStepsFrom`) for two linearly
edge-reinforced random walkers with uniform random walker selection on $P_3 = \{-1, 0, 1\}$,
formalized from Gantert--Michel--Reis (`arXiv:2311.08796v1`, §3.2).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2311_08796

private theorem fin2_ne_iff_eq_sub_rm {j i : Fin 2} : j ≠ i ↔ j = 1 - i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem measurableSet_eq_int {Ω : Type*} (m : MeasurableSpace Ω) {f g : Ω → ℤ}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : MeasurableSet[m] {ω | f ω = g ω} :=
  (hf.prodMk hg) (MeasurableSet.of_discrete : MeasurableSet {p : ℤ × ℤ | p.1 = p.2})

/-- Two-walker linearly edge-reinforced random walk with uniform random walker selection on
`{-1, 0, 1}`. -/
structure IsRandomSegmentERRW {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (P : Measure Ω) [IsProbabilityMeasure P] : Prop where
  /-- Each walker coordinate is measurable. -/
  measurable_X : ∀ i n, Measurable (X i n)
  /-- Both walkers start at the center `0` almost surely. -/
  init_pos : ∀ᵐ ω ∂P, ∀ i : Fin 2, X i 0 ω = 0
  /-- At each step `n`, almost surely one walker jumps by `±1` within `{-1, 0, 1}` while the
  other walker stays fixed. -/
  step_support : ∀ n, ∀ᵐ ω ∂P, ∃ i : Fin 2,
    X i (n + 1) ω ∈ ({-1, 0, 1} : Set ℤ) ∧
    (X i (n + 1) ω = X i n ω + 1 ∨ X i (n + 1) ω = X i n ω - 1) ∧
    X (1 - i) (n + 1) ω = X (1 - i) n ω
  /-- Conditional probability that walker `i` jumps right at step `n` given `ℋ_n`. -/
  condProb_right : ∀ n (i : Fin 2),
    P[{ω | X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}.indicator
      (1 : Ω → ℝ) | segmentHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ (1 / 2 : ℝ) *
      segmentDirProb (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) true
  /-- Conditional probability that walker `i` jumps left at step `n` given `ℋ_n`. -/
  condProb_left : ∀ n (i : Fin 2),
    P[{ω | X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω}.indicator
      (1 : Ω → ℝ) | segmentHistory X measurable_X n] =ᵐ[P]
    fun ω ↦ (1 / 2 : ℝ) *
      segmentDirProb (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) false

/-- Bridge from `stepProb` (`RandomPaths.lean`) to `(1 / 2) * segmentDirProb` whenever the moving
walker starts inside `{-1, 0, 1}`. -/
theorem stepProb_eq_half_segmentDirProb {pos : Fin 2 → ℤ} (wL wR : ℕ) (s : SegmentStep)
    (hpos : pos s.walker ∈ ({-1, 0, 1} : Set ℤ)) :
    stepProb pos wL wR s =
      (1 / 2 : ℝ) * segmentDirProb (pos s.walker) (wL : ℝ) (wR : ℝ) (s.stepDelta == 1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpos
  cases s <;> simp only [SegmentStep.walker_w1Left, SegmentStep.walker_w1Right,
    SegmentStep.walker_w2Left, SegmentStep.walker_w2Right] at hpos <;>
    (rcases hpos with h | h | h <;>
      simp [stepProb_def, segmentDirProb_def, stepValid_def, applyStep_def, h])

/-- Injectivity of `applyStep pos` in the elementary move `s : SegmentStep`. -/
theorem applyStep_injective (pos : Fin 2 → ℤ) : Function.Injective (applyStep pos) := by
  intro s₁ s₂ h; by_cases hs : s₁ = s₂
  · exact hs
  · have h0 := congrFun h 0; have h1 := congrFun h 1
    cases s₁ <;> cases s₂ <;> simp [applyStep_def] at hs h0 h1

/-- Predicate stating that starting from time `m`, the trajectory `X` executes the finite step
list `ρ : List SegmentStep`. -/
def followsStepsFrom {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ) :
    List SegmentStep → Ω → Prop
  | [], _ => True
  | s :: ρ, ω =>
    (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s ∧
    followsStepsFrom X (m + 1) ρ ω

/-- Empty step list is trivially followed. -/
@[simp] theorem followsStepsFrom_nil {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ) (ω : Ω) :
    followsStepsFrom X m [] ω ↔ True := by rfl

/-- Cons characterization of `followsStepsFrom`. -/
@[simp] theorem followsStepsFrom_cons {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ)
    (s : SegmentStep) (ρ : List SegmentStep) (ω : Ω) :
    followsStepsFrom X m (s :: ρ) ω ↔
      (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s ∧
      followsStepsFrom X (m + 1) ρ ω := by rfl

/-- Concatenation characterization of `followsStepsFrom`. -/
theorem followsStepsFrom_append {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ)
    (ρ σ : List SegmentStep) (ω : Ω) :
    followsStepsFrom X m (ρ ++ σ) ω ↔
      followsStepsFrom X m ρ ω ∧ followsStepsFrom X (m + ρ.length) σ ω := by
  induction ρ generalizing m with
  | nil => simp
  | cons s ρ ih =>
    simp only [List.cons_append, followsStepsFrom_cons, List.length_cons,
      show m + (ρ.length + 1) = m + 1 + ρ.length by omega, ih (m + 1), and_assoc]

/-- Two equal-length step lists followed from the same time `m` along `ω` are equal. -/
theorem eq_of_followsStepsFrom {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {m : ℕ}
    {ρ₁ ρ₂ : List SegmentStep} {ω : Ω} (hlen : ρ₁.length = ρ₂.length)
    (h₁ : followsStepsFrom X m ρ₁ ω) (h₂ : followsStepsFrom X m ρ₂ ω) : ρ₁ = ρ₂ := by
  induction ρ₁ generalizing m ρ₂ with
  | nil => cases ρ₂ <;> simp at hlen ⊢
  | cons s₁ ρ₁ ih =>
    cases ρ₂ with
    | nil => simp at hlen
    | cons s₂ ρ₂ =>
      rcases h₁ with ⟨hs₁, hρ₁⟩; rcases h₂ with ⟨hs₂, hρ₂⟩
      have hs : s₁ = s₂ := applyStep_injective _ (hs₁.symm.trans hs₂)
      exact congrArg₂ List.cons hs (ih (Nat.succ.inj hlen) hρ₁ hρ₂)

/-- Distinct step lists of equal length define disjoint cylinder events at time `m`. -/
theorem disjoint_followsStepsFrom_of_ne {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (m : ℕ)
    {ρ₁ ρ₂ : List SegmentStep} (hne : ρ₁ ≠ ρ₂) (hlen : ρ₁.length = ρ₂.length) :
    Disjoint {ω | followsStepsFrom X m ρ₁ ω} {ω | followsStepsFrom X m ρ₂ ω} :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_followsStepsFrom hlen h₁ h₂)

/-- Following `ρ` from time `m` moves the walkers to `walkPosFrom (X · m ω) ρ` at time
`m + ρ.length`. -/
theorem walkPosFrom_of_followsStepsFrom {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {m : ℕ}
    {ρ : List SegmentStep} {ω : Ω} (hf : followsStepsFrom X m ρ ω) :
    (fun j ↦ X j (m + ρ.length) ω) = walkPosFrom (fun j ↦ X j m ω) ρ := by
  induction ρ generalizing m with
  | nil => simp [walkPosFrom_nil]
  | cons s ρ ih =>
    rcases hf with ⟨hs, hρ⟩
    rw [List.length_cons, show m + (ρ.length + 1) = (m + 1) + ρ.length by omega,
      walkPosFrom_cons, ← hs]
    exact ih hρ

/-- If both walkers are at `0` at time `m`, any two excursion paths followed from time `m` along
`ω` must have the same half-length and be equal. -/
theorem eq_of_followsStepsFrom_excursionPaths {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {m l₁ l₂ : ℕ}
    {ρ₁ ρ₂ : List SegmentStep} {ω : Ω} (h0 : (fun j ↦ X j m ω) = fun _ ↦ 0)
    (hρ₁ : ρ₁ ∈ excursionPaths l₁) (hρ₂ : ρ₂ ∈ excursionPaths l₂)
    (hf₁ : followsStepsFrom X m ρ₁ ω) (hf₂ : followsStepsFrom X m ρ₂ ω) :
    l₁ = l₂ ∧ ρ₁ = ρ₂ := by
  rcases (isExcursionPath_eq_true_iff l₁ ρ₁).mp (mem_excursionPaths.mp hρ₁) with
    ⟨hl₁, hlen₁, _, hend₁, hmid₁⟩
  rcases (isExcursionPath_eq_true_iff l₂ ρ₂).mp (mem_excursionPaths.mp hρ₂) with
    ⟨hl₂, hlen₂, _, hend₂, hmid₂⟩
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake : followsStepsFrom X m (ρ₂.take (2 * l₁)) ω := by
        have hf₂' := hf₂
        rw [← List.take_append_drop (2 * l₁) ρ₂, followsStepsFrom_append] at hf₂'
        exact hf₂'.1
      have hw₁ := walkPosFrom_of_followsStepsFrom hf₁
      have hw₂ := walkPosFrom_of_followsStepsFrom htake
      rw [h0, hlen₁, ← walkPos_def, hend₁] at hw₁
      rw [h0, List.length_take_of_le (by omega), ← walkPos_def] at hw₂
      exact hmid₂ (2 * l₁) (by omega) (by omega) (hw₂.symm.trans hw₁)
    · have htake : followsStepsFrom X m (ρ₁.take (2 * l₂)) ω := by
        have hf₁' := hf₁
        rw [← List.take_append_drop (2 * l₂) ρ₁, followsStepsFrom_append] at hf₁'
        exact hf₁'.1
      have hw₂ := walkPosFrom_of_followsStepsFrom hf₂
      have hw₁ := walkPosFrom_of_followsStepsFrom htake
      rw [h0, hlen₂, ← walkPos_def, hend₂] at hw₂
      rw [h0, List.length_take_of_le (by omega), ← walkPos_def] at hw₁
      exact hmid₁ (2 * l₂) (by omega) (by omega) (hw₁.symm.trans hw₂)
  exact ⟨hl_eq, eq_of_followsStepsFrom (by omega) hf₁ hf₂⟩

/-- Following a valid `P_3` step sequence `ρ` updates `(segmentNatWeight -1, segmentNatWeight 0)`
by `(leftCrossingsFrom, ρ.length - leftCrossingsFrom)`. -/
theorem segmentNatWeight_of_followsStepsFrom {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {m : ℕ}
    {ρ : List SegmentStep} {ω : Ω}
    (hpos : ∀ j : Fin 2, X j m ω ∈ ({-1, 0, 1} : Set ℤ))
    (hvalid : allStepsValidFrom (fun j ↦ X j m ω) ρ = true)
    (hf : followsStepsFrom X m ρ ω) :
    segmentNatWeight X (m + ρ.length) (-1) ω =
      segmentNatWeight X m (-1) ω + leftCrossingsFrom (fun j ↦ X j m ω) ρ ∧
    segmentNatWeight X (m + ρ.length) 0 ω =
      segmentNatWeight X m 0 ω + (ρ.length - leftCrossingsFrom (fun j ↦ X j m ω) ρ) := by
  induction ρ generalizing m with
  | nil => simp
  | cons s ρ ih =>
    rcases hf with ⟨hs, hρ⟩
    simp only [allStepsValidFrom_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hsv, hρv⟩
    have hpos' : ∀ j : Fin 2, X j (m + 1) ω ∈ ({-1, 0, 1} : Set ℤ) := fun j ↦ by
      rw [congrFun hs j]
      by_cases hj : j = s.walker
      · subst hj
        rcases (stepValid_eq_true_iff (fun k ↦ X k m ω) s).mp hsv with h1 | h1 | h1 <;> simp [h1]
      · rw [applyStep_of_ne _ _ hj]; exact hpos j
    have hstep_w :
        segmentNatWeight X (m + 1) (-1) ω = segmentNatWeight X m (-1) ω +
          (if isLeftEdgeStep (fun j ↦ X j m ω) s then 1 else 0) ∧
        segmentNatWeight X (m + 1) 0 ω = segmentNatWeight X m 0 ω +
          (if isLeftEdgeStep (fun j ↦ X j m ω) s then 0 else 1) := by
      simp only [segmentNatWeight_def, multiCrossingCount_succ, Fin.sum_univ_two]
      have h0 := congrFun hs 0; have h1 := congrFun hs 1
      have hm0 := hpos 0; have hm1 := hpos 1; have hp0 := hpos' 0; have hp1 := hpos' 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm0 hm1 hp0 hp1
      cases s <;> simp only [applyStep_def, isLeftEdgeStep_def, SegmentStep.walker_w1Left,
        SegmentStep.walker_w1Right, SegmentStep.walker_w2Left, SegmentStep.walker_w2Right,
        SegmentStep.stepDelta_w1Left, SegmentStep.stepDelta_w1Right, SegmentStep.stepDelta_w2Left,
        SegmentStep.stepDelta_w2Right, ↓reduceIte, Fin.isValue, Fin.zero_eq_one_iff,
        Fin.one_eq_zero_iff] at h0 h1 ⊢
      · rw [h0] at hp0 ⊢; rw [h1]
        rcases hm0 with hx | hx | hx <;> simp [hx, edgeTraversed_iff, Nat.add_assoc] at hp0 ⊢
      · rw [h0] at hp0 ⊢; rw [h1]
        rcases hm0 with hx | hx | hx <;> simp [hx, edgeTraversed_iff, Nat.add_assoc] at hp0 ⊢
      · rw [h1] at hp1 ⊢; rw [h0]
        rcases hm1 with hx | hx | hx <;> simp [hx, edgeTraversed_iff, Nat.add_assoc] at hp1 ⊢
      · rw [h1] at hp1 ⊢; rw [h0]
        rcases hm1 with hx | hx | hx <;> simp [hx, edgeTraversed_iff, Nat.add_assoc] at hp1 ⊢
    have hρv' : allStepsValidFrom (fun j ↦ X j (m + 1) ω) ρ = true := by rwa [hs]
    rcases ih hpos' hρv' hρ with ⟨ihL, ihR⟩
    have hle' : leftCrossingsFrom (fun j ↦ X j (m + 1) ω) ρ ≤ ρ.length :=
      leftCrossingsFrom_le_length _ ρ
    rw [List.length_cons, show m + (ρ.length + 1) = (m + 1) + ρ.length by omega,
      leftCrossingsFrom_cons, ← hs, ihL, ihR, hstep_w.1, hstep_w.2]
    cases hleft : isLeftEdgeStep (fun j ↦ X j m ω) s <;> simp <;> omega

namespace IsRandomSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Almost surely, both walkers remain inside `{-1, 0, 1}` at all times. -/
theorem mem_segment_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n (i : Fin 2), X i n ω ∈ ({-1, 0, 1} : Set ℤ) := by
  filter_upwards [h.init_pos, ae_all_iff.mpr h.step_support] with ω h0 hstep n
  induction n with
  | zero => intro i; rw [h0 i]; simp
  | succ n ih =>
    intro j; rcases hstep n with ⟨i, hmem, _, hstay⟩
    by_cases hj : j = i
    · rwa [hj]
    · rw [fin2_ne_iff_eq_sub_rm.mp hj, hstay]; exact ih _

/-- Almost surely, every step is a valid `P_3` transition. -/
theorem validSegmentStep_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n, IsValidSegmentStep (fun j ↦ X j n ω) (fun j ↦ X j (n + 1) ω) := by
  filter_upwards [h.mem_segment_ae, ae_all_iff.mpr h.step_support] with ω hmem hstep n
  rcases hstep n with ⟨i, _, hmove, hstay⟩
  rw [isValidSegmentStep_iff]
  exact ⟨fun j ↦ hmem n j, fun j ↦ hmem (n + 1) j, i, hmove, hstay⟩

/-- Almost surely, `w(n, -1) + w(n, 0) = n + 2` for all `n`. -/
theorem segmentWeight_sum_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, segmentWeight X n (-1) ω + segmentWeight X n 0 ω = (n : ℝ) + 2 := by
  filter_upwards [h.validSegmentStep_ae] with ω hv n; exact segmentWeight_sum_eq fun m _ ↦ hv m

/-- Almost surely, `|N_{n+1} - N_n| ≤ 1 / (n + 2)` for all `n`. -/
theorem abs_leftProportion_succ_sub_le_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      |leftProportion X (n + 1) ω - leftProportion X n ω| ≤ 1 / ((n : ℝ) + 2) := by
  filter_upwards [h.validSegmentStep_ae] with ω hv n
  exact abs_leftProportion_succ_sub_le fun m _ ↦ hv m

/-- Spatial reflection `(X 0, X 1) ↦ (-X 0, -X 1)` preserves `IsRandomSegmentERRW`. -/
theorem neg (h : IsRandomSegmentERRW X P) :
    IsRandomSegmentERRW (fun i n ω ↦ -X i n ω) P where
  measurable_X i n := (h.measurable_X i n).neg
  init_pos := by filter_upwards [h.init_pos] with ω hω i; simp [hω i]
  step_support n := by
    filter_upwards [h.step_support n] with ω ⟨i, hmem, hmove, hstay⟩
    refine ⟨i, by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢; omega, ?_,
      by simp [hstay]⟩
    rcases hmove with hm | hm <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
  condProb_right n i := by
    rw [segmentHistory_neg X h.measurable_X,
      show {ω | -X i (n + 1) ω = -X i n ω + 1 ∧ -X (1 - i) (n + 1) ω = -X (1 - i) n ω} =
        {ω | X i (n + 1) ω = X i n ω - 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω} from by
        ext ω; simp only [Set.mem_ofPred_eq]; omega]
    filter_upwards [h.condProb_left n i] with ω hω
    rw [hω, segmentWeight_neg, segmentWeight_neg]; norm_num
    rw [← segmentDirProb_neg (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) false]
    rfl
  condProb_left n i := by
    rw [segmentHistory_neg X h.measurable_X,
      show {ω | -X i (n + 1) ω = -X i n ω - 1 ∧ -X (1 - i) (n + 1) ω = -X (1 - i) n ω} =
        {ω | X i (n + 1) ω = X i n ω + 1 ∧ X (1 - i) (n + 1) ω = X (1 - i) n ω} from by
        ext ω; simp only [Set.mem_ofPred_eq]; omega]
    filter_upwards [h.condProb_right n i] with ω hω
    rw [hω, segmentWeight_neg, segmentWeight_neg]; norm_num
    rw [← segmentDirProb_neg (X i n ω) (segmentWeight X n (-1) ω) (segmentWeight X n 0 ω) true]
    rfl

private theorem measurableSet_applyStep_history (h : IsRandomSegmentERRW X P) (n : ℕ)
    (s : SegmentStep) :
    MeasurableSet[segmentHistory X h.measurable_X (n + 1)]
      {ω | (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s} := by
  rw [segmentHistory_def, show {ω | (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s} =
      {ω | X 0 (n + 1) ω = applyStep (fun j ↦ X j n ω) s 0} ∩
      {ω | X 1 (n + 1) ω = applyStep (fun j ↦ X j n ω) s 1} from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun hw ↦ ⟨congrFun hw 0, congrFun hw 1⟩, fun ⟨h0, h1⟩ ↦ fin2_fun_ext h0 h1⟩]
  have hm0 := measurable_coord_multiHistory h.measurable_X 0 (Nat.le_succ n)
  have hm1 := measurable_coord_multiHistory h.measurable_X 1 (Nat.le_succ n)
  have hn0 := measurable_coord_multiHistory h.measurable_X 0 (m := n + 1) (n := n + 1) le_rfl
  have hn1 := measurable_coord_multiHistory h.measurable_X 1 (m := n + 1) (n := n + 1) le_rfl
  cases s <;> simp only [applyStep_def, SegmentStep.walker_w1Left, SegmentStep.walker_w1Right,
    SegmentStep.walker_w2Left, SegmentStep.walker_w2Right, SegmentStep.stepDelta_w1Left,
    SegmentStep.stepDelta_w1Right, SegmentStep.stepDelta_w2Left, SegmentStep.stepDelta_w2Right,
    ↓reduceIte, Fin.isValue, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
  · exact (measurableSet_eq_int _ hn0 (hm0.add_const (-1))).inter (measurableSet_eq_int _ hn1 hm1)
  · exact (measurableSet_eq_int _ hn0 (hm0.add_const 1)).inter (measurableSet_eq_int _ hn1 hm1)
  · exact (measurableSet_eq_int _ hn0 hm0).inter (measurableSet_eq_int _ hn1 (hm1.add_const (-1)))
  · exact (measurableSet_eq_int _ hn0 hm0).inter (measurableSet_eq_int _ hn1 (hm1.add_const 1))

/-- Conditional probability that step `n` executes `s : SegmentStep` given `ℋ_n` equals
`stepProb`. -/
theorem condProb_applyStep (h : IsRandomSegmentERRW X P) (n : ℕ) (s : SegmentStep) :
    P[{ω | (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s}.indicator (1 : Ω → ℝ) |
        segmentHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ stepProb (fun j ↦ X j n ω)
        (segmentNatWeight X n (-1) ω) (segmentNatWeight X n 0 ω) s := by
  have hev : ∀ s : SegmentStep,
      {ω | (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s} =
      {ω | X s.walker (n + 1) ω = X s.walker n ω + s.stepDelta ∧
        X (1 - s.walker) (n + 1) ω = X (1 - s.walker) n ω} := fun s ↦ by
    ext ω; simp only [Set.mem_ofPred_eq]
    cases s <;> refine ⟨fun hw ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ fin2_fun_ext ?_ ?_⟩ <;>
      try { simpa [applyStep_def] using congrFun hw 0 } <;>
      try { simpa [applyStep_def] using congrFun hw 1 } <;>
      first | simpa [applyStep_def] using h1 | simpa [applyStep_def] using h2
  rw [hev s]; cases s
  · filter_upwards [h.condProb_left n 0, h.mem_segment_ae] with ω hω hmem
    rw [stepProb_eq_half_segmentDirProb _ _ .w1Left (hmem n 0), cast_segmentNatWeight,
      cast_segmentNatWeight]
    simpa [sub_eq_add_neg] using hω
  · filter_upwards [h.condProb_right n 0, h.mem_segment_ae] with ω hω hmem
    rw [stepProb_eq_half_segmentDirProb _ _ .w1Right (hmem n 0), cast_segmentNatWeight,
      cast_segmentNatWeight]
    simpa using hω
  · filter_upwards [h.condProb_left n 1, h.mem_segment_ae] with ω hω hmem
    rw [stepProb_eq_half_segmentDirProb _ _ .w2Left (hmem n 1), cast_segmentNatWeight,
      cast_segmentNatWeight]
    simpa [sub_eq_add_neg] using hω
  · filter_upwards [h.condProb_right n 1, h.mem_segment_ae] with ω hω hmem
    rw [stepProb_eq_half_segmentDirProb _ _ .w2Right (hmem n 1), cast_segmentNatWeight,
      cast_segmentNatWeight]
    simpa using hω

/-- Almost surely, over any `k` steps starting at any time `m`, the trajectory executes a valid
`SegmentStep` sequence of length `k`. -/
theorem exists_followsStepsFrom_ae (h : IsRandomSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ m k : ℕ, ∃ ρ : List SegmentStep,
      ρ.length = k ∧ allStepsValidFrom (fun j ↦ X j m ω) ρ = true ∧ followsStepsFrom X m ρ ω := by
  filter_upwards [ae_all_iff.mpr h.step_support] with ω hstep
  have h1 : ∀ m : ℕ, ∃ s : SegmentStep, stepValid (fun j ↦ X j m ω) s = true ∧
      (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s := fun m ↦ by
    rcases hstep m with ⟨i, hmem, hmove, hstay⟩
    let s₀ := SegmentStep.ofWalker i (decide (X i (m + 1) ω = X i m ω - 1))
    have hseq : (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s₀ := by
      funext j; by_cases hj : j = i
      · subst hj
        have hw : s₀.walker = j := SegmentStep.walker_ofWalker j _
        rw [← hw, applyStep_self, hw]; simp only [s₀, SegmentStep.stepDelta_ofWalker]
        rcases hmove with hm | hm
        · rw [ite_eq_right (by simp; omega), hm]
        · rw [ite_eq_left (by simp [hm]), hm]; omega
      · rw [applyStep_of_ne _ s₀ (by simpa [s₀] using hj), fin2_ne_iff_eq_sub_rm.mp hj, hstay]
    have hsv : stepValid (fun j ↦ X j m ω) s₀ = true := by
      rw [stepValid_eq_true_iff, ← congrFun hseq s₀.walker, SegmentStep.walker_ofWalker]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; omega
    exact ⟨s₀, hsv, hseq⟩
  intro m k; induction k generalizing m with
  | zero => exact ⟨[], rfl, rfl, trivial⟩
  | succ k ih =>
    rcases h1 m with ⟨s, hsv, hseq⟩; rcases ih (m + 1) with ⟨ρ, hlen, hval, hf⟩
    exact ⟨s :: ρ, by simp [hlen], by simp [allStepsValidFrom_cons, hsv, ← hseq, hval], hseq, hf⟩

/-- One-step conditional expectation formula for `IsRandomSegmentERRW` summing over the four
elementary moves `s : SegmentStep` weighted by `stepProb`. -/
theorem condExp_next_step (h : IsRandomSegmentERRW X P) (n : ℕ)
    {Z : Ω → ℝ} {g : SegmentStep → Ω → ℝ}
    (hg_sm : ∀ s, StronglyMeasurable[segmentHistory X h.measurable_X n] (g s))
    (hg_int : ∀ s, Integrable (g s) P)
    (hZ : ∀ᵐ ω ∂P, ∀ s : SegmentStep,
      stepValid (fun j ↦ X j n ω) s = true →
      (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s → Z ω = g s ω) :
    P[Z | segmentHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ ∑ s : SegmentStep, g s ω * stepProb (fun j ↦ X j n ω)
        (segmentNatWeight X n (-1) ω) (segmentNatWeight X n 0 ω) s := by
  let E : SegmentStep → Set Ω := fun s ↦
    {ω | (fun j ↦ X j (n + 1) ω) = applyStep (fun j ↦ X j n ω) s}
  have hE_meas : ∀ s, MeasurableSet (E s) := fun s ↦
    ((segmentHistory X h.measurable_X).le (n + 1)) _ (h.measurableSet_applyStep_history n s)
  have hdecomp : Z =ᵐ[P] ∑ s ∈ Finset.univ, g s * (E s).indicator (1 : Ω → ℝ) := by
    filter_upwards [h.exists_followsStepsFrom_ae, hZ] with ω hex hZω
    rcases hex n 1 with ⟨ρ, hlen, hval, hf⟩
    rcases List.length_eq_one_iff.mp hlen with ⟨s₀, rfl⟩
    simp only [allStepsValidFrom_cons, allStepsValidFrom_nil, Bool.and_true] at hval
    rcases hf with ⟨hs₀_eq, _⟩
    simp only [Finset.sum_apply, Pi.mul_apply]; rw [Finset.sum_eq_single s₀]
    · have hmemE : ω ∈ E s₀ := hs₀_eq
      simp [hmemE, hZω s₀ hval hs₀_eq]
    · intro s _ hs_ne
      have hnmem : ω ∉ E s := fun hs_eq ↦ hs_ne (applyStep_injective _ (hs_eq.symm.trans hs₀_eq))
      simp [hnmem]
    · intro habs; exact (habs (Finset.mem_univ s₀)).elim
  have hterm_int : ∀ s, Integrable (g s * (E s).indicator (1 : Ω → ℝ)) P := fun s ↦ by
    rw [show g s * (E s).indicator (1 : Ω → ℝ) = (E s).indicator (g s) from by
      ext ω; by_cases hω : ω ∈ E s <;> simp [hω]]
    exact (hg_int s).indicator (hE_meas s)
  refine (condExp_congr_ae hdecomp).trans
    ((condExp_finsetSum (fun s _ ↦ hterm_int s) (segmentHistory X h.measurable_X n)).trans ?_)
  have hpull : ∀ s, P[g s * (E s).indicator (1 : Ω → ℝ) |
      segmentHistory X h.measurable_X n] =ᵐ[P]
      fun ω ↦ g s ω * stepProb (fun j ↦ X j n ω)
        (segmentNatWeight X n (-1) ω) (segmentNatWeight X n 0 ω) s := fun s ↦ by
    have hm := condExp_mul_of_stronglyMeasurable_left (hg_sm s) (hterm_int s)
      ((integrable_const (1 : ℝ)).indicator (hE_meas s))
    filter_upwards [hm, h.condProb_applyStep n s] with ω h1 h2
    simp only [Pi.mul_apply] at h1; rw [h1, h2]
  filter_upwards [ae_all_iff.mpr hpull] with ω hω
  simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun s _ ↦ hω s

/-- Measurability of `{ω | followsStepsFrom X m ρ ω}` with respect to `ℋ_{m + ρ.length}`. -/
theorem measurableSet_followsStepsFrom (h : IsRandomSegmentERRW X P) (m : ℕ)
    (ρ : List SegmentStep) :
    MeasurableSet[segmentHistory X h.measurable_X (m + ρ.length)]
      {ω | followsStepsFrom X m ρ ω} := by
  induction ρ generalizing m with
  | nil => simp
  | cons s ρ ih =>
    have heq : {ω | followsStepsFrom X m (s :: ρ) ω} =
        {ω | (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s} ∩
        {ω | followsStepsFrom X (m + 1) ρ ω} := by ext ω; simp
    rw [heq, List.length_cons, show m + (ρ.length + 1) = (m + 1) + ρ.length by omega]
    exact (((segmentHistory X h.measurable_X).mono (Nat.le_add_right (m + 1) ρ.length)) _
      (h.measurableSet_applyStep_history m s)).inter (ih (m + 1))

private theorem stepProb_mem_Icc (pos : Fin 2 → ℤ) (wL wR : ℕ) (s : SegmentStep) :
    0 ≤ stepProb pos wL wR s ∧ stepProb pos wL wR s ≤ 1 := by
  rw [stepProb_def]; split_ifs with h1 h2 h3 h4
  · norm_num
  · refine ⟨by positivity, ?_⟩
    have hle : (wL : ℝ) / ((wL : ℝ) + wR) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wR]) (by positivity)
    linarith
  · refine ⟨by positivity, ?_⟩
    have hle : (wR : ℝ) / ((wL : ℝ) + wR) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) wL]) (by positivity)
    linarith
  · norm_num
  · norm_num

private theorem pathProbFrom_mem_Icc (pos : Fin 2 → ℤ) (wL wR : ℕ) (ρ : List SegmentStep) :
    0 ≤ pathProbFrom pos wL wR ρ ∧ pathProbFrom pos wL wR ρ ≤ 1 := by
  induction ρ generalizing pos wL wR with
  | nil => simp [pathProbFrom_nil]
  | cons s ρ ih =>
    rw [pathProbFrom_cons]
    rcases stepProb_mem_Icc pos wL wR s with ⟨hs0, hs1⟩
    rcases ih (applyStep pos s) (if isLeftEdgeStep pos s then wL + 1 else wL)
      (if stepValid pos s && !isLeftEdgeStep pos s then wR + 1 else wR) with ⟨hρ0, hρ1⟩
    exact ⟨mul_nonneg hs0 hρ0, by nlinarith⟩

private theorem stronglyMeasurable_pathProbFrom_history (h : IsRandomSegmentERRW X P) (m : ℕ)
    (fpos : (Fin 2 → ℤ) → Fin 2 → ℤ) (fwL fwR : (Fin 2 → ℤ) → ℕ → ℕ)
    (ρ : List SegmentStep) :
    StronglyMeasurable[segmentHistory X h.measurable_X m]
      (fun ω ↦ pathProbFrom (fpos (fun j ↦ X j m ω))
        (fwL (fun j ↦ X j m ω) (segmentNatWeight X m (-1) ω))
        (fwR (fun j ↦ X j m ω) (segmentNatWeight X m 0 ω)) ρ) := by
  rw [segmentHistory_def]
  have hpair : Measurable[multiHistory X h.measurable_X m] (fun ω ↦ (X 0 m ω, X 1 m ω)) :=
    (measurable_coord_multiHistory h.measurable_X 0 le_rfl).prodMk
      (measurable_coord_multiHistory h.measurable_X 1 le_rfl)
  have hnwL : Measurable[multiHistory X h.measurable_X m] (segmentNatWeight X m (-1)) := by
    rw [← segmentHistory_def]; exact measurable_segmentNatWeight_history h.measurable_X m (-1)
  have hnwR : Measurable[multiHistory X h.measurable_X m] (segmentNatWeight X m 0) := by
    rw [← segmentHistory_def]; exact measurable_segmentNatWeight_history h.measurable_X m 0
  let mkPos (p : ℤ × ℤ) : Fin 2 → ℤ := fun j ↦ if j = 0 then p.1 else p.2
  have hmk (ω : Ω) : mkPos (X 0 m ω, X 1 m ω) = fun j ↦ X j m ω := fin2_fun_ext rfl rfl
  simp_rw [← hmk]
  exact ((measurable_of_countable (f := fun q : (ℤ × ℤ) × ℕ × ℕ ↦
    pathProbFrom (fpos (mkPos q.1)) (fwL (mkPos q.1) q.2.1) (fwR (mkPos q.1) q.2.2) ρ)).comp
      (hpair.prodMk (hnwL.prodMk hnwR))).stronglyMeasurable

private theorem integrable_pathProbFrom (h : IsRandomSegmentERRW X P) (m : ℕ)
    (fpos : (Fin 2 → ℤ) → Fin 2 → ℤ) (fwL fwR : (Fin 2 → ℤ) → ℕ → ℕ)
    (ρ : List SegmentStep) :
    Integrable (fun ω ↦ pathProbFrom (fpos (fun j ↦ X j m ω))
      (fwL (fun j ↦ X j m ω) (segmentNatWeight X m (-1) ω))
      (fwR (fun j ↦ X j m ω) (segmentNatWeight X m 0 ω)) ρ) P := by
  refine Integrable.of_bound
    ((h.stronglyMeasurable_pathProbFrom_history m fpos fwL fwR ρ).mono
      ((segmentHistory X h.measurable_X).le m)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rcases pathProbFrom_mem_Icc (fpos (fun j ↦ X j m ω))
    (fwL (fun j ↦ X j m ω) (segmentNatWeight X m (-1) ω))
    (fwR (fun j ↦ X j m ω) (segmentNatWeight X m 0 ω)) ρ with ⟨h0, h1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1

/-- Multi-step cylinder conditional probability for `IsRandomSegmentERRW`: conditioned on `ℋ_m`,
the probability of executing `ρ : List SegmentStep` from time `m` equals `pathProbFrom`. -/
theorem condProb_followsStepsFrom (h : IsRandomSegmentERRW X P) (m : ℕ)
    (ρ : List SegmentStep) :
    P[{ω | followsStepsFrom X m ρ ω}.indicator (1 : Ω → ℝ) |
        segmentHistory X h.measurable_X m] =ᵐ[P]
      fun ω ↦ pathProbFrom (fun j ↦ X j m ω)
        (segmentNatWeight X m (-1) ω) (segmentNatWeight X m 0 ω) ρ := by
  induction ρ generalizing m with
  | nil =>
    rw [show ({ω | followsStepsFrom X m [] ω} : Set Ω).indicator (1 : Ω → ℝ) =
      fun _ : Ω ↦ (1 : ℝ) from by ext ω; simp]
    have hc := condExp_const (μ := P) ((segmentHistory X h.measurable_X).le m) (1 : ℝ)
    filter_upwards with ω; simp [hc, pathProbFrom_nil]
  | cons s σ ih =>
    let A : Set Ω := {ω | (fun j ↦ X j (m + 1) ω) = applyStep (fun j ↦ X j m ω) s}
    let B : Set Ω := {ω | followsStepsFrom X (m + 1) σ ω}
    have hA_m1 : MeasurableSet[segmentHistory X h.measurable_X (m + 1)] A :=
      h.measurableSet_applyStep_history m s
    have hA_meas : MeasurableSet A := ((segmentHistory X h.measurable_X).le (m + 1)) _ hA_m1
    have hB_meas : MeasurableSet B :=
      ((segmentHistory X h.measurable_X).le (m + 1 + σ.length)) _
        (h.measurableSet_followsStepsFrom (m + 1) σ)
    have hind_prod : ({ω | followsStepsFrom X m (s :: σ) ω} : Set Ω).indicator (1 : Ω → ℝ) =
        A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ) := by
      rw [show {ω | followsStepsFrom X m (s :: σ) ω} = A ∩ B from rfl]
      ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]
    have hAB_int : Integrable (A.indicator (1 : Ω → ℝ) * B.indicator (1 : Ω → ℝ)) P := by
      rw [← hind_prod]; exact (integrable_const (1 : ℝ)).indicator (hA_meas.inter hB_meas)
    have hA_sm : StronglyMeasurable[segmentHistory X h.measurable_X (m + 1)]
        (A.indicator (1 : Ω → ℝ)) := by
      rw [show A.indicator (1 : Ω → ℝ) = fun ω ↦ if ω ∈ A then (1 : ℝ) else 0 from by
        ext ω; simp [Set.indicator_apply]]
      exact StronglyMeasurable.ite hA_m1 stronglyMeasurable_const stronglyMeasurable_const
    have hpull1 := condExp_mul_of_stronglyMeasurable_left hA_sm hAB_int
      ((integrable_const (1 : ℝ)).indicator hB_meas)
    let W : Ω → ℝ := fun ω ↦ A.indicator (1 : Ω → ℝ) ω *
      pathProbFrom (fun j ↦ X j (m + 1) ω)
        (segmentNatWeight X (m + 1) (-1) ω) (segmentNatWeight X (m + 1) 0 ω) σ
    have hstep_m1 : P[({ω | followsStepsFrom X m (s :: σ) ω} : Set Ω).indicator (1 : Ω → ℝ) |
        segmentHistory X h.measurable_X (m + 1)] =ᵐ[P] W := by
      rw [hind_prod]; filter_upwards [hpull1, ih (m + 1)] with ω h1 h2
      simp only [Pi.mul_apply] at h1; rw [h1, h2]
    let g : SegmentStep → Ω → ℝ := fun s' ω ↦
      if s' = s then
        pathProbFrom (applyStep (fun j ↦ X j m ω) s)
          (if isLeftEdgeStep (fun j ↦ X j m ω) s then segmentNatWeight X m (-1) ω + 1
            else segmentNatWeight X m (-1) ω)
          (if stepValid (fun j ↦ X j m ω) s && !isLeftEdgeStep (fun j ↦ X j m ω) s then
            segmentNatWeight X m 0 ω + 1 else segmentNatWeight X m 0 ω) σ
      else 0
    have hg_sm : ∀ s', StronglyMeasurable[segmentHistory X h.measurable_X m] (g s') := fun s' ↦ by
      by_cases hs' : s' = s
      · subst hs'
        simpa [g] using h.stronglyMeasurable_pathProbFrom_history m (fun x ↦ applyStep x s')
          (fun x wL ↦ if isLeftEdgeStep x s' then wL + 1 else wL)
          (fun x wR ↦ if stepValid x s' && !isLeftEdgeStep x s' then wR + 1 else wR) σ
      · simp [g, hs', stronglyMeasurable_const]
    have hg_int : ∀ s', Integrable (g s') P := fun s' ↦ by
      by_cases hs' : s' = s
      · subst hs'
        simpa [g] using h.integrable_pathProbFrom m (fun x ↦ applyStep x s')
          (fun x wL ↦ if isLeftEdgeStep x s' then wL + 1 else wL)
          (fun x wR ↦ if stepValid x s' && !isLeftEdgeStep x s' then wR + 1 else wR) σ
      · simp [g, hs']
    have hnext := h.condExp_next_step m hg_sm hg_int (Z := W) ?_
    · have htower := ((segmentHistory X h.measurable_X).condExp_condExp
        (({ω | followsStepsFrom X m (s :: σ) ω} : Set Ω).indicator (1 : Ω → ℝ))
        (Nat.le_succ m)).symm.trans (condExp_congr_ae hstep_m1)
      filter_upwards [htower.trans hnext] with ω hω
      rw [hω, Finset.sum_eq_single s]
      · simp [g, pathProbFrom_cons, mul_comm]
      · intro s' _ hs'; simp [g, hs']
      · intro habs; exact (habs (Finset.mem_univ s)).elim
    · filter_upwards [h.mem_segment_ae] with ω hmem s' hs'val hs'eq
      by_cases hs' : s' = s
      · subst hs'
        have hmemA : ω ∈ A := hs'eq
        have hw := segmentNatWeight_of_followsStepsFrom (X := X) (m := m) (ρ := [s']) (ω := ω)
          (hmem m) (by simp [allStepsValidFrom_cons, hs'val]) ⟨hs'eq, trivial⟩
        simp only [List.length_singleton, leftCrossingsFrom_cons, leftCrossingsFrom_nil,
          add_zero] at hw
        have hwL : segmentNatWeight X (m + 1) (-1) ω =
            if isLeftEdgeStep (fun j ↦ X j m ω) s' then segmentNatWeight X m (-1) ω + 1
            else segmentNatWeight X m (-1) ω := by
          cases hleft : isLeftEdgeStep (fun j ↦ X j m ω) s' <;> simp [hw.1, hleft]
        have hwR : segmentNatWeight X (m + 1) 0 ω =
            if isLeftEdgeStep (fun j ↦ X j m ω) s' then segmentNatWeight X m 0 ω
            else segmentNatWeight X m 0 ω + 1 := by
          cases hleft : isLeftEdgeStep (fun j ↦ X j m ω) s' <;> simp [hw.2, hleft]
        simp only [W, g, hmemA, Set.indicator_of_mem, Pi.one_apply, one_mul, ↓reduceIte,
          hs'eq, hs'val, Bool.true_and, Bool.not_eq_true']
        rw [hwL, hwR]
        cases isLeftEdgeStep (fun j ↦ X j m ω) s' <;> simp
      · have hnmemA : ω ∉ A := fun hA ↦ hs' (applyStep_injective _ (hs'eq.symm.trans hA))
        simp [W, g, hs', hnmemA]

end IsRandomSegmentERRW

end Papers.arxiv_2311_08796

end
