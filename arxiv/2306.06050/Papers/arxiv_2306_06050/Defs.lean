module

/-
Source paper attribution (adapted work):
Authors: Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Title: "Branching via Cutting Plane Selection: Improving Hybrid Branching",
arXiv:2306.06050 (v2), https://arxiv.org/abs/2306.06050v2.
Copyright © 2023 Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch.
Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in
Section 5). This Lean 4 file is an AI-generated formalization adapted from the source
preprint; the source authors do not endorse this adaptation (no endorsement).
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import PaperLib.Optimization.GomoryCut.Inequality
public import PaperLib.Optimization.GomoryCut.SimplexTableau

/-!
# Shared Definitions for Cut-Selection Branching and Hybrid History (`arXiv:2306.06050v2`)

Paper-specific structures, definitions, and `@[simp]` / `_def` interface lemmas for
`arXiv:2306.06050v2`, all placed strictly inside `namespace Papers.arxiv_2306_06050`.
-/

public section
namespace Papers.arxiv_2306_06050

/-- Per-variable GMI efficacy history state maintained across separation rounds. -/
@[ext]
structure GMIHistoryState (n : Type*) where
  /-- Round-normalised efficacy of the most recent qualifying GMI cut recorded for each variable. -/
  lastNormEff : n → ℝ
  /-- Set of variables for which at least one qualifying GMI cut has been recorded. -/
  initialized : Set n

/-- Separation-round observation recording active basic fractional variables, raw GMI efficacies,
and the round's maximum GMI cut efficacy. -/
@[ext]
structure SeparationRoundObs (n : Type*) where
  /-- Variables that were basic and fractional and generated a GMI cut in the separation round. -/
  activeBasicFrac : Set n
  /-- Raw (non-normalised) Euclidean efficacy of each variable's generated GMI cut. -/
  rawEff : n → ℝ
  /-- Maximum GMI cut efficacy across all GMI cuts generated in the separation round. -/
  roundMaxEff : ℝ

end Papers.arxiv_2306_06050
end

public section
open Set Optimization
open scoped Matrix
namespace Papers.arxiv_2306_06050

section BranchingDefs
variable {m n : Type*} {A : Matrix m n ℝ}

/-- Basic integer variables `j ∈ B.carrier ∩ J` with fractional LP value. -/
noncomputable def branchingCandidates (B : SimplexBasis A) (J : Set n) (b : m → ℝ) : Finset n := by
  classical exact B.carrier.filter fun j ↦ j ∈ J ∧ 0 < Int.fract (B.basicSol b j)

theorem branchingCandidates_def (B : SimplexBasis A) (J : Set n) [DecidablePred (· ∈ J)]
    (b : m → ℝ) : branchingCandidates B J b =
      B.carrier.filter fun j ↦ j ∈ J ∧ 0 < Int.fract (B.basicSol b j) := by
  ext j; unfold branchingCandidates; simp

@[simp, grind =]
theorem mem_branchingCandidates_iff {B : SimplexBasis A} {J : Set n} {b : m → ℝ} {j : n} :
    j ∈ branchingCandidates B J b ↔
      j ∈ B.carrier ∧ j ∈ J ∧ 0 < Int.fract (B.basicSol b j) := by
  classical rw [branchingCandidates_def, Finset.mem_filter]

/-- Strengthened GMI branching score: Euclidean efficacy of tableau row `j` GMI cut. -/
noncomputable def gmiBranchScore [Fintype n] (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (j : n) : ℝ :=
  cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b)

theorem gmiBranchScore_def [Fintype n] (B : SimplexBasis A) (J : Set n) (b : m → ℝ) (j : n) :
    gmiBranchScore B J b j =
      cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) := by
  unfold gmiBranchScore; rfl

/-- Unstrengthened weak-GMI branching score: efficacy of elementary-split tableau cut. -/
noncomputable def weakGmiBranchScore [Fintype n] (B : SimplexBasis A) (b : m → ℝ) (j : n) : ℝ :=
  cutEfficacy (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b)

theorem weakGmiBranchScore_def [Fintype n] (B : SimplexBasis A) (b : m → ℝ) (j : n) :
    weakGmiBranchScore B b j = cutEfficacy
      (-gmiCutVec ({j} : Set n) (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) := by
  unfold weakGmiBranchScore; rfl

@[simp]
theorem gmiBranchScore_singleton [Fintype n] (B : SimplexBasis A) (b : m → ℝ) (j : n) :
    gmiBranchScore B ({j} : Set n) b j = weakGmiBranchScore B b j := by
  rw [gmiBranchScore_def, weakGmiBranchScore_def]

/-- Greedy variable selection maximizing `gmiBranchScore B J b` over `branchingCandidates B J b`. -/
def IsGMIBranchChoice [Fintype n] (B : SimplexBasis A) (J : Set n) (b : m → ℝ) (j : n) : Prop :=
  j ∈ branchingCandidates B J b ∧
    ∀ k ∈ branchingCandidates B J b, gmiBranchScore B J b k ≤ gmiBranchScore B J b j

@[simp, grind =]
theorem isGMIBranchChoice_iff [Fintype n] {B : SimplexBasis A} {J : Set n} {b : m → ℝ} {j : n} :
    IsGMIBranchChoice B J b j ↔ j ∈ branchingCandidates B J b ∧
      ∀ k ∈ branchingCandidates B J b, gmiBranchScore B J b k ≤ gmiBranchScore B J b j := by
  unfold IsGMIBranchChoice; rfl

/-- Greedy variable selection maximizing `weakGmiBranchScore B b` over candidates. -/
def IsWeakGMIBranchChoice [Fintype n] (B : SimplexBasis A) (J : Set n) (b : m → ℝ) (j : n) :
    Prop :=
  j ∈ branchingCandidates B J b ∧
    ∀ k ∈ branchingCandidates B J b, weakGmiBranchScore B b k ≤ weakGmiBranchScore B b j

@[simp, grind =]
theorem isWeakGMIBranchChoice_iff [Fintype n] {B : SimplexBasis A} {J : Set n} {b : m → ℝ}
    {j : n} : IsWeakGMIBranchChoice B J b j ↔ j ∈ branchingCandidates B J b ∧
      ∀ k ∈ branchingCandidates B J b, weakGmiBranchScore B b k ≤ weakGmiBranchScore B b j := by
  unfold IsWeakGMIBranchChoice; rfl

end BranchingDefs

section HistoryAndHybridDefs

/-- Efficacy `eff` divided by the separation-round maximum efficacy `maxEff`. -/
noncomputable def normalizedCutEfficacy (eff maxEff : ℝ) : ℝ := eff / maxEff

theorem normalizedCutEfficacy_def (eff maxEff : ℝ) :
    normalizedCutEfficacy eff maxEff = eff / maxEff := by unfold normalizedCutEfficacy; rfl

@[simp, grind =]
theorem normalizedCutEfficacy_zero_left (maxEff : ℝ) : normalizedCutEfficacy 0 maxEff = 0 := by
  rw [normalizedCutEfficacy_def, zero_div]

@[simp, grind =]
theorem normalizedCutEfficacy_zero_right (eff : ℝ) : normalizedCutEfficacy eff 0 = 0 := by
  rw [normalizedCutEfficacy_def, div_zero]

/-- Uninitialised GMI history state with zero scores and empty initialised set. -/
def GMIHistoryState.empty (n : Type*) : GMIHistoryState n := ⟨fun _ : n ↦ 0, ∅⟩

theorem GMIHistoryState.empty_def (n : Type*) : GMIHistoryState.empty n = ⟨0, ∅⟩ := by
  unfold GMIHistoryState.empty; rfl

@[simp, grind =]
theorem GMIHistoryState.empty_lastNormEff {n : Type*} (i : n) :
    (GMIHistoryState.empty n).lastNormEff i = 0 := by rw [GMIHistoryState.empty_def]; rfl
@[simp, grind =]
theorem GMIHistoryState.empty_initialized {n : Type*} :
    (GMIHistoryState.empty n).initialized = ∅ := by rw [GMIHistoryState.empty_def]
/-- Normalization invariant: every stored score lies in `[0, 1]` and uninitialised are `0`. -/
def GMIHistoryState.IsNormalized {n : Type*} (st : GMIHistoryState n) : Prop :=
  (∀ i, st.lastNormEff i ∈ Icc 0 1) ∧ ∀ i, i ∉ st.initialized → st.lastNormEff i = 0
@[simp, grind =]
theorem GMIHistoryState.isNormalized_iff {n : Type*} {st : GMIHistoryState n} :
    st.IsNormalized ↔
      (∀ i, st.lastNormEff i ∈ Icc 0 1) ∧ ∀ i, i ∉ st.initialized → st.lastNormEff i = 0 := by
  unfold GMIHistoryState.IsNormalized; rfl
/-- Soundness invariant coupling `SeparationRoundObs` fields: `0 ≤ rawEff i ≤ roundMaxEff`. -/
def SeparationRoundObs.IsSound {n : Type*} (obs : SeparationRoundObs n) : Prop :=
  (∀ i ∈ obs.activeBasicFrac, 0 ≤ obs.rawEff i ∧ obs.rawEff i ≤ obs.roundMaxEff) ∧
    0 ≤ obs.roundMaxEff
@[simp, grind =]
theorem SeparationRoundObs.isSound_iff {n : Type*} {obs : SeparationRoundObs n} :
    obs.IsSound ↔ (∀ i ∈ obs.activeBasicFrac, 0 ≤ obs.rawEff i ∧ obs.rawEff i ≤ obs.roundMaxEff)
      ∧ 0 ≤ obs.roundMaxEff := by
  unfold SeparationRoundObs.IsSound; rfl
/-- Separation-round observation built from GMI cuts `(α i, β i)` on `activeRows` at `xLP`. -/
noncomputable def SeparationRoundObs.ofTableauCuts {n m : Type*} [Fintype m]
    (activeRows : Finset n) (hRows : activeRows.Nonempty) (α : n → m → ℝ) (β : n → ℝ)
    (xLP : m → ℝ) : SeparationRoundObs n where
  activeBasicFrac := (activeRows : Set n)
  rawEff := fun i ↦ cutEfficacy (α i) (β i) xLP
  roundMaxEff := activeRows.sup' hRows fun i ↦ cutEfficacy (α i) (β i) xLP
theorem SeparationRoundObs.ofTableauCuts_def {n m : Type*} [Fintype m]
    (activeRows : Finset n) (hRows : activeRows.Nonempty) (α : n → m → ℝ) (β : n → ℝ)
    (xLP : m → ℝ) : SeparationRoundObs.ofTableauCuts activeRows hRows α β xLP =
      ⟨(activeRows : Set n), fun i ↦ cutEfficacy (α i) (β i) xLP,
        activeRows.sup' hRows fun i ↦ cutEfficacy (α i) (β i) xLP⟩ := by
  unfold SeparationRoundObs.ofTableauCuts; rfl
/-- Canonical separation-round observation from simplex basis `B`, integer set `J`, and `b`. -/
noncomputable def SeparationRoundObs.ofSimplexBasis {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (hCand : (branchingCandidates B J b).Nonempty) : SeparationRoundObs n :=
  SeparationRoundObs.ofTableauCuts (branchingCandidates B J b) hCand
    (fun j ↦ -gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (fun _ ↦ -1) (B.basicSol b)
theorem SeparationRoundObs.ofSimplexBasis_eq_ofTableauCuts {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (hCand : (branchingCandidates B J b).Nonempty) :
    SeparationRoundObs.ofSimplexBasis B J b hCand =
      SeparationRoundObs.ofTableauCuts (branchingCandidates B J b) hCand
        (fun j ↦ -gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (fun _ ↦ -1)
        (B.basicSol b) := by
  unfold SeparationRoundObs.ofSimplexBasis; rfl
/-- Variables in `obs.activeBasicFrac` with `ε < obs.rawEff i` and `0 < obs.roundMaxEff`. -/
def SeparationRoundObs.qualifiesSet {n : Type*} (ε : ℝ) (obs : SeparationRoundObs n) : Set n :=
  {i | i ∈ obs.activeBasicFrac ∧ ε < obs.rawEff i ∧ 0 < obs.roundMaxEff}
@[simp, grind =]
theorem SeparationRoundObs.mem_qualifiesSet_iff {n : Type*} {ε : ℝ} {obs : SeparationRoundObs n}
    {i : n} : i ∈ obs.qualifiesSet ε ↔
      i ∈ obs.activeBasicFrac ∧ ε < obs.rawEff i ∧ 0 < obs.roundMaxEff := by
  unfold SeparationRoundObs.qualifiesSet; rfl
/-- Single-round GMI history update storing `normalizedCutEfficacy` on `obs.qualifiesSet ε`. -/
noncomputable def updateGMIHistoryRound {n : Type*} (ε : ℝ) (st : GMIHistoryState n)
    (obs : SeparationRoundObs n) : GMIHistoryState n where
  lastNormEff := by
    classical exact fun i ↦ if i ∈ obs.qualifiesSet ε then
      normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff else st.lastNormEff i
  initialized := st.initialized ∪ obs.qualifiesSet ε
theorem updateGMIHistoryRound_def {n : Type*} (ε : ℝ) (st : GMIHistoryState n)
    (obs : SeparationRoundObs n) [DecidablePred (· ∈ obs.qualifiesSet ε)] :
    updateGMIHistoryRound ε st obs = ⟨fun i ↦ if i ∈ obs.qualifiesSet ε then
      normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff else st.lastNormEff i,
      st.initialized ∪ obs.qualifiesSet ε⟩ := by
  unfold updateGMIHistoryRound; ext i
  · dsimp [GMIHistoryState.lastNormEff, SeparationRoundObs.rawEff]; split_ifs <;> rfl
  · rfl
@[simp, grind =]
theorem initialized_updateGMIHistoryRound {n : Type*} (ε : ℝ) (st : GMIHistoryState n)
    (obs : SeparationRoundObs n) :
    (updateGMIHistoryRound ε st obs).initialized = st.initialized ∪ obs.qualifiesSet ε := by
  unfold updateGMIHistoryRound
  exact (rfl : st.initialized ∪ obs.qualifiesSet ε = st.initialized ∪ obs.qualifiesSet ε)
/-- Cumulative GMI history state folded from `GMIHistoryState.empty n` across `rounds`. -/
noncomputable def foldGMIHistory {n : Type*} (ε : ℝ) (rounds : List (SeparationRoundObs n)) :
    GMIHistoryState n :=
  rounds.foldl (updateGMIHistoryRound ε) (GMIHistoryState.empty n)
theorem foldGMIHistory_def {n : Type*} (ε : ℝ) (rounds : List (SeparationRoundObs n)) :
    foldGMIHistory ε rounds = rounds.foldl (updateGMIHistoryRound ε) (GMIHistoryState.empty n) := by
  unfold foldGMIHistory; rfl
@[simp, grind =]
theorem foldGMIHistory_nil {n : Type*} (ε : ℝ) :
    foldGMIHistory ε ([] : List (SeparationRoundObs n)) = GMIHistoryState.empty n := by
  rw [foldGMIHistory_def, List.foldl_nil]
end HistoryAndHybridDefs
end Papers.arxiv_2306_06050
