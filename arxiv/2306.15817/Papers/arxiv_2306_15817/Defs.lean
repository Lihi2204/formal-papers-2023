module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ParvareshVardyExpander
public import PaperLib.Computability.Circuit.LayeredBranchingProgram
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Definitions and Computation Models for `arXiv:2306.15817`

This module defines all computational problems and basic structural properties studied in
Huacheng Yu and Wei Zhan, *"Randomized vs. Deterministic Separation in Time-Space Tradeoffs
of Multi-Output Functions"* (`arXiv:2306.15817`), built on the layered branching program and
bipartite vertex expander carriers from `PaperLib`:

* `npNonOccurringElements` and `nonOccurringElements`: the `(n, p)`-Non-Occurring Elements
  (`(n, p)`-NOE) and Non-Occurring Elements problems (`main.tex:114-120`, `main.tex:128`).
* `ResolvesDecisionTimeSpaceOpenProblem`: Open Problem `⋆` (`\label{openproblem}`,
  `main.tex:135-137`) asking for decision problems requiring `n^(1 + Ω(1))` deterministic
  branching-program time in `polylog(n)` space.
* `twoStepPointerChasing` and `exists_det_adaptive_twoStepPointerChasing`: the 2-Step
  Pointer Chasing (`2-PC`) problem (`main.tex:142-144`, `main.tex:264-266`) and its
  deterministic non-oblivious `O(log n)`-space, `O(n)`-time algorithm (`main.tex:268`).
* `IsBipartiteExpander` and `expanderMatching`: bipartite `(k, a)`-expanders
  (`main.tex:276-278`) and the `(α, n, k)`-ExpanderMatching single-output function
  (`main.tex:286-288`) defined on the Guruswami–Umans–Vadhan expanders.
* `elementDistinctness` and `setCollision`: Element Distinctness (`ED`, `main.tex:330-332`)
  and Set Collision (`main.tex:338-340`).
* `listDistinctness`, `IsKListCollisionOutput`, and `IsNCollisionOutput`: List Distinctness
  (`LD`, `main.tex:406-408`), `k`-ListCollision (`main.tex:422`), and the relational
  `n`-Collision problem (`\label{def:nc}`, `main.tex:412-414`).
* `exists_multiOutput_of_coord_decision`: conversion of coordinate decision algorithms into
  a multi-output branching program (`main.tex:259`).
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-! ### `(n, p)`-Non-Occurring Elements (Definition 1, `main.tex:114-120`) -/

/-- Number of indices `i : Fin n` at which `c : Fin n` occurs in `X : Fin n → Fin n`. -/
def occurrenceCount {n : ℕ} (X : Fin n → Fin n) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ X i = c).card

/-- Characterization of `occurrenceCount X c` as the cardinality of the fiber over `c`. -/
theorem card_filter_eq_occurrenceCount {n : ℕ} (X : Fin n → Fin n) (c : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ X i = c).card = occurrenceCount X c := by
  rfl

/-- Sum of `occurrenceCount X c` over all `c : Fin n` equals `n`. -/
theorem sum_occurrenceCount {n : ℕ} (X : Fin n → Fin n) :
    ∑ c : Fin n, occurrenceCount X c = n := by
  dsimp only [occurrenceCount]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.univ.biUnion fun c : Fin n ↦ Finset.univ.filter fun i ↦ X i = c) =
        Finset.univ := by
      ext i
      simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun i h1 h2 ↦ ?_
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (e1.symm.trans e2)

/-- The set of elements of `[n]` (modeled as `Fin n`) that occur at least once in `X`. -/
def occurringElements {n : ℕ} (X : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.image X

@[simp]
theorem mem_occurringElements_iff {n : ℕ} {X : Fin n → Fin n} {c : Fin n} :
    c ∈ occurringElements X ↔ ∃ i : Fin n, X i = c := by
  simp [occurringElements]

/-- An element belongs to `occurringElements X` iff its occurrence count is positive. -/
theorem mem_occurringElements_iff_pos {n : ℕ} {X : Fin n → Fin n} {c : Fin n} :
    c ∈ occurringElements X ↔ 0 < occurrenceCount X c := by
  rw [mem_occurringElements_iff, occurrenceCount, Finset.card_pos]
  simp [Finset.Nonempty]

/-- The **Non-Occurring Elements** function (`main.tex:128`, `main.tex:211`): given
`X : Fin n → Fin n`, returns the subset of elements in `Fin n` that do not occur in `X`. -/
def nonOccurringElements {n : ℕ} (X : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c : Fin n ↦ occurrenceCount X c = 0

/-- Membership in `nonOccurringElements X` holds iff `c` occurs zero times in `X`. -/
theorem mem_nonOccurringElements_iff {n : ℕ} {X : Fin n → Fin n} {c : Fin n} :
    c ∈ nonOccurringElements X ↔ ∀ i : Fin n, X i ≠ c := by
  simp [nonOccurringElements, occurrenceCount, Finset.filter_eq_empty_iff]

/-- `nonOccurringElements X` is the complement of `occurringElements X` in `Fin n`. -/
theorem mem_nonOccurringElements_iff_notMem_occurring {n : ℕ} {X : Fin n → Fin n}
    {c : Fin n} :
    c ∈ nonOccurringElements X ↔ c ∉ occurringElements X := by
  rw [mem_nonOccurringElements_iff, mem_occurringElements_iff]
  push Not
  rfl

/-- Cardinalities of occurring and non-occurring elements sum to `n`. -/
theorem card_occurring_add_card_nonOccurring {n : ℕ} (X : Fin n → Fin n) :
    (occurringElements X).card + (nonOccurringElements X).card = n := by
  have hcomp : nonOccurringElements X = Finset.univ \ occurringElements X := by
    ext c
    simp [mem_nonOccurringElements_iff_notMem_occurring]
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]
  have hle : (occurringElements X).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  omega

/-- The frequency-divisibility promise of `(n, p)`-NOE: every `c ∈ [n]` occurs in `X` a
multiple of `p` times (`0` included). -/
def AllCountsMultipleOf {n : ℕ} (p : ℕ) (X : Fin n → Fin n) : Prop :=
  ∀ c : Fin n, p ∣ occurrenceCount X c

/-- Characterization of `AllCountsMultipleOf`. -/
theorem allCountsMultipleOf_iff {n p : ℕ} {X : Fin n → Fin n} :
    AllCountsMultipleOf p X ↔ ∀ c : Fin n, p ∣ occurrenceCount X c :=
  Iff.rfl

/-- The weaker frequency threshold hypothesis of Lemma 3.2 (`\label{lemma:noe}`,
`main.tex:211`): every `c ∈ [n]` occurs in `X` either `0` times or at least `p` times. -/
def AllCountsZeroOrGe {n : ℕ} (p : ℕ) (X : Fin n → Fin n) : Prop :=
  ∀ c : Fin n, occurrenceCount X c = 0 ∨ p ≤ occurrenceCount X c

/-- Characterization of `AllCountsZeroOrGe`. -/
theorem allCountsZeroOrGe_iff {n p : ℕ} {X : Fin n → Fin n} :
    AllCountsZeroOrGe p X ↔ ∀ c : Fin n, occurrenceCount X c = 0 ∨ p ≤ occurrenceCount X c :=
  Iff.rfl

/-- Every input satisfying `AllCountsMultipleOf p X` also satisfies `AllCountsZeroOrGe p X`. -/
theorem AllCountsMultipleOf.allCountsZeroOrGe {n p : ℕ} {X : Fin n → Fin n}
    (h : AllCountsMultipleOf p X) : AllCountsZeroOrGe p X := by
  intro c
  by_cases h0 : occurrenceCount X c = 0
  · exact Or.inl h0
  · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (h c))

/-- Under `AllCountsZeroOrGe p X` with `0 < p`, at most `n / p` distinct elements occur in
`X`, and at least `n - n / p` elements do not occur in `X`. -/
theorem card_occurringElements_le_div {n p : ℕ} {X : Fin n → Fin n} (hp : 0 < p)
    (hX : AllCountsZeroOrGe p X) :
    (occurringElements X).card ≤ n / p := by
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  calc (occurringElements X).card * p
      = ∑ _c ∈ occurringElements X, p := by simp
    _ ≤ ∑ c ∈ occurringElements X, occurrenceCount X c := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hpos : 0 < occurrenceCount X c := mem_occurringElements_iff_pos.mp hc
        rcases hX c with h0 | hge
        · omega
        · exact hge
    _ ≤ ∑ c : Fin n, occurrenceCount X c :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = n := sum_occurrenceCount X

/-- Under `AllCountsZeroOrGe p X` with `0 < p`, at least `n - n / p` elements do not occur. -/
theorem sub_div_le_card_nonOccurringElements {n p : ℕ} {X : Fin n → Fin n} (hp : 0 < p)
    (hX : AllCountsZeroOrGe p X) :
    n - n / p ≤ (nonOccurringElements X).card := by
  have h1 := card_occurringElements_le_div hp hX
  have h2 := card_occurring_add_card_nonOccurring X
  omega

/-- **Definition 1 (`(n, p)`-Non-Occurring Elements / `(n, p)`-NOE, `main.tex:114-120`).**
Given an input tuple `X : Fin n → Fin n`, outputs the set of non-occurring elements in
`Fin n` if every `c : Fin n` occurs in `X` a multiple of `p` times (`0` included), and
outputs `∅` otherwise. -/
def npNonOccurringElements {n : ℕ} (p : ℕ) (X : Fin n → Fin n) : Finset (Fin n) :=
  let _ : Decidable (AllCountsMultipleOf p X) := by
    dsimp [AllCountsMultipleOf]; infer_instance
  if AllCountsMultipleOf p X then nonOccurringElements X else ∅

/-- On inputs satisfying the multiple-of-`p` condition, `npNonOccurringElements` coincides
with `nonOccurringElements`. -/
theorem npNonOccurringElements_of_allCountsMultipleOf {n p : ℕ} {X : Fin n → Fin n}
    (h : AllCountsMultipleOf p X) :
    npNonOccurringElements p X = nonOccurringElements X :=
  ite_eq_left h

/-- On inputs violating the multiple-of-`p` condition, `npNonOccurringElements` returns `∅`. -/
theorem npNonOccurringElements_of_not_allCountsMultipleOf {n p : ℕ} {X : Fin n → Fin n}
    (h : ¬AllCountsMultipleOf p X) :
    npNonOccurringElements p X = ∅ :=
  ite_eq_right h

/-! ### Open Problem `⋆` (`\label{openproblem}`, `main.tex:135-137`) -/

/-- **Open Problem `⋆` (`\label{openproblem}`, `main.tex:135-137`).**
Predicate stating that a Boolean decision problem family `F : (n : ℕ) → (Fin n → Bool) → Bool`
requires time `T = n ^ (1 + Ω(1))` for every deterministic branching program running in
space `S ≤ polylog(n)`. -/
def ResolvesDecisionTimeSpaceOpenProblem (F : (n : ℕ) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (ε : ℝ), 0 < ε ∧
    ∀ (C_S : ℝ) (d_S : ℕ), 0 < C_S →
      ∃ (c_T : ℝ) (n₀ : ℕ), 0 < c_T ∧
        ∀ n ≥ n₀, ∀ (S T : ℕ) (P : DecisionBranchingProgram (Fin n) Bool),
          P.HasTimeSpace S T →
          P.Computes (F n) →
          (S : ℝ) ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S →
          c_T * (n : ℝ) ^ (1 + ε) ≤ (T : ℝ)

/-- Characterization of `ResolvesDecisionTimeSpaceOpenProblem`. -/
theorem resolvesDecisionTimeSpaceOpenProblem_iff
    {F : (n : ℕ) → (Fin n → Bool) → Bool} :
    ResolvesDecisionTimeSpaceOpenProblem F ↔
      ∃ (ε : ℝ), 0 < ε ∧
        ∀ (C_S : ℝ) (d_S : ℕ), 0 < C_S →
          ∃ (c_T : ℝ) (n₀ : ℕ), 0 < c_T ∧
            ∀ n ≥ n₀, ∀ (S T : ℕ) (P : DecisionBranchingProgram (Fin n) Bool),
              P.HasTimeSpace S T →
              P.Computes (F n) →
              (S : ℝ) ≤ C_S * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S →
              c_T * (n : ℝ) ^ (1 + ε) ≤ (T : ℝ) :=
  Iff.rfl

/-- **Coordinate-decision to multi-output conversion (`main.tex:259`).**
If for every output coordinate `j : Fin m`, the Boolean function `x ↦ F x j` is computed by
a deterministic decision branching program of space `S` and time `T` (with `1 ≤ T`), then
the multi-output function `F : (Fin n → Bool) → (Fin m → Bool)` is computed by a
deterministic layered branching program of space `S` and time `m * T` (oblivious whenever
each coordinate program is oblivious). -/
theorem exists_multiOutput_of_coord_decision {n m S T : ℕ} (hn : 0 < n) (hT : 1 ≤ T)
    (F : (Fin n → Bool) → (Fin m → Bool))
    (hcoord : ∀ j : Fin m, ∃ P : DecisionBranchingProgram (Fin n) Bool,
      P.HasTimeSpace S T ∧ P.Computes (fun x ↦ F x j)) :
    ∃ Q : LayeredBranchingProgram (Fin n) Bool (Fin m × Bool),
      Q.HasTimeSpace S (m * T) ∧ Q.ComputesVec F := by
  choose P hPTS hPcomp using hcoord
  let W : ℕ := 2 ^ S
  have hWpos : 0 < W := Nat.two_pow_pos S
  let i₀ : Fin n := ⟨0, hn⟩
  have hPW : ∀ j t, (P j).width t ≤ W :=
    fun j t ↦ ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS j)).2 t
  let startState : Fin W :=
    if hm : 0 < m then ((P ⟨0, hm⟩).start).castLE (hPW ⟨0, hm⟩ 0) else ⟨0, hWpos⟩
  let nextStart : (j : Fin m) → Fin W := fun j ↦
    if hj : j.val + 1 < m then
      ((P ⟨j.val + 1, hj⟩).start).castLE (hPW ⟨j.val + 1, hj⟩ 0)
    else
      ⟨0, hWpos⟩
  let blk : Fin (m * T) → Fin m := fun step ↦
    ⟨step.val / T, Nat.div_lt_of_lt_mul (by linarith [step.isLt, mul_comm m T])⟩
  let qFun : Fin (m * T) → Fin W → Fin n := fun step s ↦
    if hr : step.val % T < (P (blk step)).time then
      (P (blk step)).queryUniform W i₀ ⟨step.val % T, hr⟩ s
    else i₀
  let stepOnce : Fin (m * T) → Fin W → Bool → Fin W := fun step s b ↦
    if hr : step.val % T < (P (blk step)).time then
      (P (blk step)).stepUniform W (hPW (blk step)) ⟨step.val % T, hr⟩ s b
    else s
  let δFun : Fin (m * T) → Fin W → Bool → Fin W := fun step s b ↦
    if step.val % T + 1 = T then nextStart (blk step) else stepOnce step s b
  let outFun : Fin (m * T) → Fin W → Bool → List (Fin m × Bool) := fun step s b ↦
    if step.val % T + 1 = T then
      [(blk step, (P (blk step)).outputUniform W false (stepOnce step s b))]
    else []
  let Q := LayeredBranchingProgram.ofUniformState (m * T) startState qFun δFun outFun
  refine ⟨Q, LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _
    (by simp [W]) le_rfl, ?_⟩
  rw [LayeredBranchingProgram.computesVec_iff]
  intro x
  let st := LayeredBranchingProgram.uniformStateAt (m * T) startState qFun δFun x
  have hTpos : 0 < T := hT
  have hblock_start : ∀ (j : ℕ) (hj : j < m),
      st ⟨j * T, by nlinarith⟩ = ((P ⟨j, hj⟩).start).castLE (hPW ⟨j, hj⟩ 0) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0 * T, by nlinarith⟩ : Fin (m * T + 1)) = 0 := by ext; simp
      rw [h0]
      dsimp only [st]
      rw [LayeredBranchingProgram.uniformStateAt_zero]
      simp [startState, hj]
    | succ j ih =>
      intro hj
      have hlast_lt : j * T + (T - 1) < m * T := by
        have h1 : (j + 1) * T ≤ m * T := Nat.mul_le_mul_right T hj.le
        have h2 : (j + 1) * T = j * T + T := by ring
        omega
      let tLast : Fin (m * T) := ⟨j * T + (T - 1), hlast_lt⟩
      have hsucc : tLast.succ = ⟨(j + 1) * T, by
          have h1 : (j + 1) * T ≤ m * T := Nat.mul_le_mul_right T hj.le; omega⟩ := by
        ext
        change j * T + (T - 1) + 1 = (j + 1) * T
        have h2 : (j + 1) * T = j * T + T := by ring
        omega
      rw [← hsucc]
      dsimp only [st]
      rw [LayeredBranchingProgram.uniformStateAt_succ]
      have hblk : blk tLast = ⟨j, Nat.lt_of_succ_lt hj⟩ := by
        ext; dsimp [blk, tLast]
        rw [mul_comm j T, Nat.mul_add_div hTpos, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : tLast.val % T = T - 1 := by
        dsimp [tLast]
        rw [mul_comm j T, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hr1 : tLast.val % T + 1 = T := by omega
      change δFun tLast (st tLast.castSucc) (x (qFun tLast (st tLast.castSucc))) = _
      dsimp only [δFun]
      rw [ite_eq_left hr1, hblk]
      dsimp only [nextStart]
      rw [dite_eq_left hj]
  have hstepOnce_eq : ∀ (step : Fin (m * T)) (j : Fin m) (r : ℕ),
      blk step = j → step.val % T = r → ∀ s : Fin W,
      stepOnce step s (x (qFun step s)) =
        if hr : r < (P j).time then
          (P j).stepUniform W (hPW j) ⟨r, hr⟩ s (x ((P j).queryUniform W i₀ ⟨r, hr⟩ s))
        else s := by
    intro step j r hbj hmr s
    dsimp only [stepOnce, qFun]
    subst hbj; subst hmr
    by_cases hr : (step.val % T) < (P (blk step)).time
    · rw [dite_eq_left hr, dite_eq_left hr, dite_eq_left hr]
    · rw [dite_eq_right hr, dite_eq_right hr]
  have hcastLE_congr : ∀ (j : Fin m) {t₁ t₂ : Fin ((P j).time + 1)}, t₁ = t₂ →
      ((P j).stateAt x t₁).castLE (hPW j t₁) = ((P j).stateAt x t₂).castLE (hPW j t₂) := by
    rintro _ _ _ rfl; rfl
  have hwithin : ∀ (j : Fin m) (r : ℕ) (hr : r < T),
      st ⟨j.val * T + r, by
          have : (j.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T j.isLt; nlinarith⟩ =
        ((P j).stateAt x ⟨min r (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩).castLE
          (hPW j _) := by
    intro j r
    induction r with
    | zero =>
      intro _
      have hb := hblock_start j.val j.isLt
      have hidx : (⟨j.val * T + 0, by
          have : (j.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T j.isLt; nlinarith⟩ :
          Fin (m * T + 1)) = ⟨j.val * T, by nlinarith [j.isLt]⟩ := by ext; simp
      have h0 : (⟨min 0 (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin ((P j).time + 1)) = 0 := by ext; simp
      rw [hidx, hb, hcastLE_congr j h0, TerminalBranchingProgram.stateAt_zero]
    | succ r ih =>
      intro hr
      have hr0 : r < T := Nat.lt_of_succ_lt hr
      have hprev := ih hr0
      have ht_lt : j.val * T + r < m * T := by
        have : (j.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T j.isLt; nlinarith
      let tStep : Fin (m * T) := ⟨j.val * T + r, ht_lt⟩
      have hsucc_eq : tStep.succ = ⟨j.val * T + (r + 1), by omega⟩ := by
        ext; dsimp [tStep]; omega
      rw [← hsucc_eq]
      change (LayeredBranchingProgram.uniformStateAt (m * T) startState qFun δFun x) tStep.succ = _
      rw [LayeredBranchingProgram.uniformStateAt_succ]
      change δFun tStep (st tStep.castSucc) (x (qFun tStep (st tStep.castSucc))) = _
      have hdiv : blk tStep = j := by
        ext; dsimp [blk, tStep]
        rw [mul_comm j.val T, Nat.mul_add_div hTpos, Nat.div_eq_of_lt hr0, add_zero]
      have hmod : tStep.val % T = r := by
        dsimp [tStep]
        rw [mul_comm j.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
      have hneT : tStep.val % T + 1 ≠ T := by omega
      have hcast : st tStep.castSucc =
          ((P j).stateAt x ⟨min r (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩).castLE
            (hPW j _) := hprev
      dsimp only [δFun]
      rw [ite_eq_right hneT, hstepOnce_eq tStep j r hdiv hmod, hcast]
      by_cases hrt : r < (P j).time
      · have hmin1 : min r (P j).time = r := min_eq_left hrt.le
        have hmin2 : min (r + 1) (P j).time = r + 1 := min_eq_left (Nat.succ_le_of_lt hrt)
        have hfeq1 : (⟨min r (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
            Fin ((P j).time + 1)) = (⟨r, hrt⟩ : Fin (P j).time).castSucc := by
          ext; simpa using hmin1
        have hfeq2 : (⟨min (r + 1) (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
            Fin ((P j).time + 1)) = (⟨r, hrt⟩ : Fin (P j).time).succ := by
          ext; simpa using hmin2
        rw [dite_eq_left hrt, hcastLE_congr j hfeq1, hcastLE_congr j hfeq2,
          TerminalBranchingProgram.queryUniform_castLE,
          TerminalBranchingProgram.stepUniform_castLE, TerminalBranchingProgram.stateAt_succ]
      · have hge : (P j).time ≤ r := not_lt.mp hrt
        rw [dite_eq_right hrt]
        have hfeq : (⟨min r (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
            Fin ((P j).time + 1)) =
            ⟨min (r + 1) (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
          ext; simp [min_eq_right hge, min_eq_right (hge.trans (Nat.le_succ r))]
        exact hcastLE_congr j hfeq
  have hlast_bound : ∀ j : Fin m, j.val * T + (T - 1) < m * T := by
    intro j
    have h1 : (j.val + 1) * T ≤ m * T := Nat.mul_le_mul_right T j.isLt
    have h2 : (j.val + 1) * T = j.val * T + T := by ring
    omega
  have heval_step : ∀ (j : Fin m),
      let tLast : Fin (m * T) := ⟨j.val * T + (T - 1), hlast_bound j⟩
      outFun tLast (st tLast.castSucc) (x (qFun tLast (st tLast.castSucc))) = [(j, F x j)] := by
    intro j
    have hr0 : T - 1 < T := by omega
    let tLast : Fin (m * T) := ⟨j.val * T + (T - 1), hlast_bound j⟩
    have hdiv : blk tLast = j := by
      ext; dsimp [blk, tLast]
      rw [mul_comm j.val T, Nat.mul_add_div hTpos, Nat.div_eq_of_lt hr0, add_zero]
    have hmod : tLast.val % T = T - 1 := by
      dsimp [tLast]
      rw [mul_comm j.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt hr0]
    have hr1 : tLast.val % T + 1 = T := by omega
    have hcast : st tLast.castSucc =
        ((P j).stateAt x ⟨min (T - 1) (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩).castLE
          (hPW j _) := hwithin j (T - 1) hr0
    change (if tLast.val % T + 1 = T then
        [(blk tLast, (P (blk tLast)).outputUniform W false
          (stepOnce tLast (st tLast.castSucc) (x (qFun tLast (st tLast.castSucc)))))]
      else []) = [(j, F x j)]
    rw [ite_eq_left hr1, hstepOnce_eq tLast j (T - 1) hdiv hmod, hdiv]
    congr 2
    have hPT : (P j).time ≤ T := ((TerminalBranchingProgram.hasTimeSpace_iff _).mp (hPTS j)).1
    rw [← ((TerminalBranchingProgram.computes_iff _).mp (hPcomp j)) x]
    by_cases hrt : T - 1 < (P j).time
    · have hmin1 : min (T - 1) (P j).time = T - 1 := min_eq_left hrt.le
      rw [dite_eq_left hrt]
      have hfeq : (⟨min (T - 1) (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin ((P j).time + 1)) = (⟨T - 1, hrt⟩ : Fin (P j).time).castSucc := by
        ext; simpa using hmin1
      have hcast1 : ((P j).stateAt x ⟨min (T - 1) (P j).time, _⟩).castLE (hPW j _) =
          ((P j).stateAt x (⟨T - 1, hrt⟩ : Fin (P j).time).castSucc).castLE (hPW j _) :=
        hcastLE_congr j hfeq
      have hlast_eq : (⟨T - 1, hrt⟩ : Fin (P j).time).succ = Fin.last (P j).time := by
        ext; dsimp; omega
      rw [hcast, hcast1, TerminalBranchingProgram.queryUniform_castLE,
        TerminalBranchingProgram.stepUniform_castLE]
      have hfinal : ((P j).step ⟨T - 1, hrt⟩ ((P j).stateAt x (⟨T - 1, hrt⟩ : Fin _).castSucc)
          (x ((P j).query ⟨T - 1, hrt⟩ ((P j).stateAt x _)))).castLE (hPW j _) =
          ((P j).stateAt x (Fin.last (P j).time)).castLE (hPW j _) := by
        rw [← TerminalBranchingProgram.stateAt_succ]
        exact hcastLE_congr j hlast_eq
      rw [hfinal]
      exact (P j).outputUniform_stateAt W (hPW j) false x
    · have hge : (P j).time ≤ T - 1 := not_lt.mp hrt
      rw [dite_eq_right hrt, hcast]
      have hfeq : (⟨min (T - 1) (P j).time, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
          Fin ((P j).time + 1)) = Fin.last (P j).time := by
        ext; simpa using min_eq_right hge
      rw [hcastLE_congr j hfeq]
      exact (P j).outputUniform_stateAt W (hPW j) false x
  intro j b
  rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState]
  constructor
  · rintro ⟨t, ht⟩
    by_cases hr1 : t.val % T + 1 = T
    · let jt : Fin m := ⟨t.val / T, Nat.div_lt_of_lt_mul (by linarith [t.isLt, mul_comm m T])⟩
      have hteq : t = ⟨jt.val * T + (T - 1), hlast_bound jt⟩ := by
        ext; dsimp [jt]
        have hdm := Nat.div_add_mod t.val T
        have hmc : T * (t.val / T) = t.val / T * T := mul_comm _ _
        omega
      rw [hteq] at ht
      have hev := heval_step jt
      dsimp only at ht hev
      rw [hev, List.mem_singleton, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      rfl
    · dsimp only [outFun] at ht
      rw [ite_eq_right hr1] at ht
      cases ht
  · rintro rfl
    refine ⟨⟨j.val * T + (T - 1), hlast_bound j⟩, ?_⟩
    have hev := heval_step j
    dsimp only at hev ⊢
    rw [hev]
    exact List.mem_singleton_self _

/-! ### 2-Step Pointer Chasing (Definitions 2 & 3, `main.tex:142-144, 264-266`) -/

/-- **Definitions 2 & 3 (`2-StepPointerChasing` / `2-PC`, `main.tex:142-144, 264-266`).**
Given a function `f : Fin n → Fin n`, computes the vector `x ↦ f (f x)` for all `x : Fin n`
(outputted as pairs `(x, f (f x))` for all `x : Fin n`). -/
def twoStepPointerChasing {n : ℕ} (f : Fin n → Fin n) : Fin n → Fin n :=
  fun x ↦ f (f x)

@[simp]
theorem twoStepPointerChasing_apply {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    twoStepPointerChasing f x = f (f x) := by
  rfl

/-- Set-of-pairs representation `{(x, f (f x)) | x ∈ [n]}` of `2-StepPointerChasing`. -/
def twoStepPointerChasingSet {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)

/-- **Deterministic non-oblivious algorithm for `2-PC` (`main.tex:145, 268`).**
For every `n ≥ 1`, `2-StepPointerChasing` is computed by a deterministic (non-oblivious)
layered branching program using space `Nat.log 2 n + 1 = O(log n)` and time `2 * n = O(n)`,
by querying `f x` at step `2 * x` and adaptively querying `f (f x)` at step `2 * x + 1`. -/
theorem exists_det_adaptive_twoStepPointerChasing (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n),
      P.HasTimeSpace (Nat.log 2 n + 1) (2 * n) ∧
      P.ComputesVec (twoStepPointerChasing (n := n)) := by
  let x₀ : Fin n := ⟨0, hn⟩
  let qFun : Fin (2 * n) → Fin n → Fin n := fun t s ↦
    if t.val % 2 = 0 then ⟨t.val / 2, by omega⟩ else s
  let δFun : Fin (2 * n) → Fin n → Fin n → Fin n := fun t _ d ↦
    if t.val % 2 = 0 then d else x₀
  let outFun : Fin (2 * n) → Fin n → Fin n → List (Fin n × Fin n) := fun t _ d ↦
    if t.val % 2 = 0 then [] else [(⟨t.val / 2, by omega⟩, d)]
  let P := LayeredBranchingProgram.ofUniformState (2 * n) x₀ qFun δFun outFun
  have hS : Fintype.card (Fin n) ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [Fintype.card_fin]
    exact (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  refine ⟨P, LayeredBranchingProgram.hasTimeSpace_ofUniformState _ _ _ _ _ hS le_rfl, ?_⟩
  rw [LayeredBranchingProgram.computesVec_iff]
  intro f x y
  rw [LayeredBranchingProgram.mem_pathOutputs_ofUniformState]
  let st := LayeredBranchingProgram.uniformStateAt (2 * n) x₀ qFun δFun f
  have hodd : ∀ i : Fin n, st ⟨2 * i.val + 1, by omega⟩ = f i := by
    intro i
    let tEven : Fin (2 * n) := ⟨2 * i.val, by omega⟩
    have hsucc : tEven.succ = ⟨2 * i.val + 1, by omega⟩ := rfl
    rw [← hsucc]
    change (LayeredBranchingProgram.uniformStateAt (2 * n) x₀ qFun δFun f) tEven.succ = f i
    rw [LayeredBranchingProgram.uniformStateAt_succ]
    have hmod : tEven.val % 2 = 0 := by dsimp [tEven]; omega
    have hdiv : (⟨tEven.val / 2, by omega⟩ : Fin n) = i := by ext; dsimp [tEven]; omega
    simp [δFun, qFun, hmod, hdiv]
  constructor
  · rintro ⟨t, ht⟩
    dsimp only [outFun] at ht
    by_cases hmod : t.val % 2 = 0
    · rw [ite_eq_left hmod] at ht; cases ht
    · rw [ite_eq_right hmod, List.mem_singleton, Prod.mk.injEq] at ht
      rcases ht with ⟨hx, rfl⟩
      let i : Fin n := ⟨t.val / 2, by omega⟩
      have hi : i = x := hx.symm
      have htcast : t.castSucc = ⟨2 * i.val + 1, by omega⟩ := by
        ext; dsimp [i]; omega
      dsimp only [qFun, twoStepPointerChasing]
      rw [ite_eq_right hmod]
      change f (st t.castSucc) = f (f x)
      rw [htcast, hodd i, hi]
  · rintro rfl
    let tOdd : Fin (2 * n) := ⟨2 * x.val + 1, by omega⟩
    refine ⟨tOdd, ?_⟩
    have hmod : tOdd.val % 2 ≠ 0 := by dsimp [tOdd]; omega
    have hdiv : (⟨tOdd.val / 2, by omega⟩ : Fin n) = x := by ext; dsimp [tOdd]; omega
    dsimp only [outFun, qFun, twoStepPointerChasing]
    rw [ite_eq_right hmod, ite_eq_right hmod, List.mem_singleton, Prod.mk.injEq]
    refine ⟨hdiv.symm, ?_⟩
    change f (f x) = f (st tOdd.castSucc)
    have htcast : tOdd.castSucc = ⟨2 * x.val + 1, by omega⟩ := by ext; rfl
    rw [htcast, hodd x]

/-! ### Bipartite `(k, a)`-Expanders and Expander Matching (Definitions 4 & 5) -/

/-- **Definition 4 (`(k, a)`-Expander, `main.tex:276-278`).**
A bipartite graph `Γ ⊆ Fin n × Fin m` is a `(k, a)`-expander if every left subset
`L ⊆ Fin n` with `|L| ≤ k` has at least `a · |L|` right neighbors in `Γ`. -/
abbrev IsBipartiteExpander {n m : ℕ} (Γ : Finset (Fin n × Fin m)) (k : ℕ) (a : ℝ) : Prop :=
  PaperLib.IsBipartiteVertexExpander Γ k a

/-- **Definition 5 (`(α, n, k)`-ExpanderMatching, `main.tex:286-288`).**
Given `L : Fin k → Fin n` (viewed as a subset `S_L ⊆ Fin n` of size `≤ k`) and
`y : Fin (guvRightSize α n k)`, considers the lexicographically smallest matching
`M : S_L → Fin (guvRightSize α n k)` in the Guruswami–Umans–Vadhan `(k, 1)`-expander
`guvExpander α n k`, and outputs `some u` (`M⁻¹(y)`) if `M u = y`, or `none` (`⊥`)
otherwise. -/
noncomputable def expanderMatching (α : ℝ) (n k : ℕ)
    (L : Fin k → Fin n) (y : Fin (guvRightSize α n k)) : Option (Fin n) :=
  PaperLib.lexMinMatchingInv (PaperLib.guvExpander α n k) (Finset.univ.image L) y

/-- Encode an input `(L, y) ∈ [n]^k × [m]` of `(α, n, k)`-ExpanderMatching on coordinates
`Fin k ⊕ Unit` with domain `Fin n ⊕ Fin m`. -/
@[expose]
def expanderMatchingInput {n k m : ℕ} (L : Fin k → Fin n) (y : Fin m) :
    Fin k ⊕ Unit → Fin n ⊕ Fin m
  | Sum.inl j => Sum.inl (L j)
  | Sum.inr () => Sum.inr y

/-- Characterization of `expanderMatching` as `lexMinMatchingInv` on `guvExpander`. -/
theorem expanderMatching_eq (α : ℝ) (n k : ℕ)
    (L : Fin k → Fin n) (y : Fin (guvRightSize α n k)) :
    expanderMatching α n k L y =
      PaperLib.lexMinMatchingInv (PaperLib.guvExpander α n k) (Finset.univ.image L) y := by
  rfl

/-- Predicate stating that a terminal branching program `P` computes
`(α, n, k)`-ExpanderMatching on all valid inputs `(L, y) ∈ [n]^k × [m]`. -/
@[expose]
def ComputesExpanderMatching (α : ℝ) (n k : ℕ)
    (P : TerminalBranchingProgram (Fin k ⊕ Unit)
      (Fin n ⊕ Fin (guvRightSize α n k)) (Option (Fin n))) : Prop :=
  ∀ (L : Fin k → Fin n) (y : Fin (guvRightSize α n k)),
    P.eval (expanderMatchingInput L y) = expanderMatching α n k L y

/-! ### Element Distinctness and Set Collision (Definitions 6 & 7, `main.tex:330-340`) -/

/-- **Definition 6 (`ElementDistinctness` / `ED`, `main.tex:330-332`).**
Given a list `x : Fin n → D` of `n` elements from a domain `D`, outputs `true` (`1`) if all
`n` elements are pairwise distinct, and `false` (`0`) otherwise. -/
def elementDistinctness {n : ℕ} {D : Type*} [DecidableEq D] (x : Fin n → D) : Bool :=
  decide (Function.Injective x)

@[simp]
theorem elementDistinctness_eq_true_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {x : Fin n → D} :
    elementDistinctness x = true ↔ Function.Injective x :=
  decide_eq_true_iff

@[simp]
theorem elementDistinctness_eq_false_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {x : Fin n → D} :
    elementDistinctness x = false ↔ ¬Function.Injective x :=
  decide_eq_false_iff_not

/-- **Definition 7 (`SetCollision`, `main.tex:338-340`).**
Given two lists `A, B : Fin n → D`, returns all collision triples `(i, j, x)` such that
`A i = B j = x`. (In `SetCollision`, the input satisfies `Injective A` and `Injective B`.) -/
def setCollision {n : ℕ} {D : Type*} [DecidableEq D]
    (A B : Fin n → D) : Finset (Fin n × Fin n × D) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ A p.1 = B p.2).image
    fun p ↦ (p.1, p.2, A p.1)

/-- Membership in `setCollision A B` holds iff `A i = x` and `B j = x`. -/
@[simp]
theorem mem_setCollision_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {A B : Fin n → D} {t : Fin n × Fin n × D} :
    t ∈ setCollision A B ↔ A t.1 = t.2.2 ∧ B t.2.1 = t.2.2 := by
  rcases t with ⟨i, j, x⟩
  simp only [setCollision, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', j', hij, rfl, rfl, rfl⟩
    exact ⟨rfl, hij.symm⟩
  · rintro ⟨rfl, hbj⟩
    exact ⟨i, j, hbj.symm, rfl, rfl, rfl⟩

/-- When `B` contains no duplicates, there are at most `n` collisions between `A` and `B`. -/
theorem card_setCollision_le {n : ℕ} {D : Type*} [DecidableEq D]
    {A B : Fin n → D} (hB : Function.Injective B) :
    (setCollision A B).card ≤ n := by
  have hinj : Set.InjOn Prod.fst (setCollision A B : Set (Fin n × Fin n × D)) := by
    rintro ⟨i₁, j₁, x₁⟩ h₁ ⟨i₂, j₂, x₂⟩ h₂ (rfl : i₁ = i₂)
    rw [Finset.mem_coe, mem_setCollision_iff] at h₁ h₂
    have hx : x₁ = x₂ := h₁.1.symm.trans h₂.1
    subst hx
    have hj : j₁ = j₂ := hB (h₁.2.trans h₂.2.symm)
    subst hj
    rfl
  calc (setCollision A B).card
      = ((setCollision A B).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

/-- Predicate stating that `P` solves `SetCollision` on all duplicate-free input lists
`A, B : Fin n → D` (combined as `Sum.elim A B : Fin n ⊕ Fin n → D`). -/
@[expose]
def ComputesSetCollision {n : ℕ} {D : Type*} [DecidableEq D]
    (P : LayeredBranchingProgram (Fin n ⊕ Fin n) D (Fin n × Fin n × D)) : Prop :=
  ∀ (A B : Fin n → D), Function.Injective A → Function.Injective B →
    P.pathOutputs (Sum.elim A B) = setCollision A B

/-! ### List Distinctness and `n`-Collision (Definitions 8 & 9, `main.tex:406-414`) -/

/-- **Definition 8 (`ListDistinctness` / `LD`, `main.tex:406-408`).**
Given two unordered lists `A, B : Fin n → D` (combined as `x : Fin n ⊕ Fin n → D`), outputs
`true` (`1`) if there exist `i, j : Fin n` with `A i = B j`, and `false` (`0`) otherwise. -/
def listDistinctness {n : ℕ} {D : Type*} [DecidableEq D] (x : Fin n ⊕ Fin n → D) : Bool :=
  decide (∃ i j : Fin n, x (Sum.inl i) = x (Sum.inr j))

@[simp]
theorem listDistinctness_eq_true_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {x : Fin n ⊕ Fin n → D} :
    listDistinctness x = true ↔ ∃ i j : Fin n, x (Sum.inl i) = x (Sum.inr j) :=
  decide_eq_true_iff

@[simp]
theorem listDistinctness_eq_false_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {x : Fin n ⊕ Fin n → D} :
    listDistinctness x = false ↔ ∀ i j : Fin n, x (Sum.inl i) ≠ x (Sum.inr j) := by
  rw [listDistinctness, decide_eq_false_iff_not]
  push Not
  rfl

/-- Output relation for `k`-ListCollision (`main.tex:422`): given two arbitrary lists
`A, B : Fin n → D`, `Y` consists of `k` distinct cross-list collisions `(i, j, x)` with
`A i = B j = x`, or all cross-list collisions if fewer than `k` exist. -/
@[expose]
def IsKListCollisionOutput {n : ℕ} {D : Type*} [DecidableEq D]
    (k : ℕ) (A B : Fin n → D) (Y : Finset (Fin n × Fin n × D)) : Prop :=
  Y ⊆ setCollision A B ∧ Y.card = min k (setCollision A B).card

/-- The set of all self-collision triples `(i, j, x)` of a list `a : Fin n → D`, satisfying
`i ≠ j` and `a i = a j = x` (`\label{def:nc}`, `main.tex:412-414`). -/
def allSelfCollisions {n : ℕ} {D : Type*} [DecidableEq D]
    (a : Fin n → D) : Finset (Fin n × Fin n × D) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ a p.1 = a p.2).image
    fun p ↦ (p.1, p.2, a p.1)

@[simp]
theorem mem_allSelfCollisions_iff {n : ℕ} {D : Type*} [DecidableEq D]
    {a : Fin n → D} {t : Fin n × Fin n × D} :
    t ∈ allSelfCollisions a ↔ t.1 ≠ t.2.1 ∧ a t.1 = t.2.2 ∧ a t.2.1 = t.2.2 := by
  rcases t with ⟨i, j, x⟩
  simp only [allSelfCollisions, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', j', ⟨hne, heq⟩, rfl, rfl, rfl⟩
    exact ⟨hne, rfl, heq.symm⟩
  · rintro ⟨hne, rfl, haj⟩
    exact ⟨i, j, ⟨hne, haj.symm⟩, rfl, rfl, rfl⟩

/-- **Definition 9 (`n`-Collision, `main.tex:412-414`).**
Relational specification for `n`-Collision: on input `a : Fin n → D`, a valid output
`Y : Finset (Fin n × Fin n × D)` consists of `n` distinct collision triples `(i, j, x)` with
`i ≠ j` and `a i = a j = x`, or all collisions of `a` if there are fewer than `n` of them. -/
@[expose]
def IsNCollisionOutput {n : ℕ} {D : Type*} [DecidableEq D]
    (a : Fin n → D) (Y : Finset (Fin n × Fin n × D)) : Prop :=
  Y ⊆ allSelfCollisions a ∧ Y.card = min n (allSelfCollisions a).card

/-- When fewer than `n` collisions exist, `IsNCollisionOutput a Y` forces
`Y = allSelfCollisions a`. -/
theorem IsNCollisionOutput.eq_all_of_lt {n : ℕ} {D : Type*} [DecidableEq D]
    {a : Fin n → D} {Y : Finset (Fin n × Fin n × D)}
    (hY : IsNCollisionOutput a Y) (hlt : (allSelfCollisions a).card < n) :
    Y = allSelfCollisions a :=
  Finset.eq_of_subset_of_card_le hY.1 (by rw [hY.2, min_eq_right hlt.le])

/-- Predicate stating that `P` solves the relational `n`-Collision problem on all inputs
`a : Fin n → D`. -/
@[expose]
def SolvesNCollision {n : ℕ} {D : Type*} [DecidableEq D]
    (P : LayeredBranchingProgram (Fin n) D (Fin n × Fin n × D)) : Prop :=
  P.ComputesSetRel IsNCollisionOutput

end Papers.arxiv_2306_15817
