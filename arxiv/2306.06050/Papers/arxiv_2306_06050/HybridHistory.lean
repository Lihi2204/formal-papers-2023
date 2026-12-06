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

public import Papers.arxiv_2306_06050.Defs

/-!
# Round-Normalised GMI Cut Efficacy and History State (`arXiv:2306.06050v2`)

Formalization of round-normalised cut efficacy, the $\varepsilon$-filtered most-recent Gomory
mixed-integer (GMI) history state, simplex-tableau soundness bridges, and root-node initialisation
proportions from Section 5
of Mark Turner, Timo Berthold, Mathieu Besançon, and Thorsten Koch, *"Branching via Cutting Plane
Selection: Improving Hybrid Branching"* (`arXiv:2306.06050v2`):

1. **Round-normalised cut efficacy (`NormalizedEfficacy`)**: `[0, 1]` bounds, attainment of `1`,
   strict monotonicity of `normalizedCutEfficacy`, nonnegativity `cutEfficacy_nonneg_of_le`, and
   round-maximum properties of `maxRoundCutEfficacy`.
2. **$\varepsilon$-filtered GMI history state and initialisation proportion (`GMIHistory`)**:
   simplex-basis soundness bridges (`SeparationRoundObs.isSound_ofTableauCuts`,
   `SeparationRoundObs.isSound_ofSimplexBasis`,
   `SeparationRoundObs.roundMaxEff_ofSimplexBasis_pos`), single-round and folded history-state
   invariants (`updateGMIHistoryRound`, `foldGMIHistory`), contrast with
   `historicalAvgNormEfficacy` on `Fin 2`, and `[0, 1]` bounds and monotonicity of `initProportion`.

All declarations are proved under standard Lean axioms inside `namespace Papers.arxiv_2306_06050`.
-/

public section

open Set Optimization
open scoped Matrix

namespace Papers.arxiv_2306_06050

/-! ### 1. Round-normalised cut efficacy -/

section NormalizedEfficacy

/-- A positive round maximum efficacy normalises to `1`. -/
theorem normalizedCutEfficacy_self {maxEff : ℝ} (hmax : 0 < maxEff) :
    normalizedCutEfficacy maxEff maxEff = 1 := by
  rw [normalizedCutEfficacy_def, div_self hmax.ne']

/-- Nonnegativity of `normalizedCutEfficacy` for nonnegative `eff` and positive `maxEff`. -/
theorem normalizedCutEfficacy_nonneg {eff maxEff : ℝ} (heff : 0 ≤ eff) (hmax : 0 < maxEff) :
    0 ≤ normalizedCutEfficacy eff maxEff := by
  rw [normalizedCutEfficacy_def]; exact div_nonneg heff hmax.le

/-- Upper bound `normalizedCutEfficacy eff maxEff ≤ 1` whenever `eff ≤ maxEff` and `0 < maxEff`. -/
theorem normalizedCutEfficacy_le_one {eff maxEff : ℝ} (hle : eff ≤ maxEff) (hmax : 0 < maxEff) :
    normalizedCutEfficacy eff maxEff ≤ 1 := by
  rw [normalizedCutEfficacy_def]; exact (div_le_one hmax).mpr hle

/-- Unit-interval membership `normalizedCutEfficacy eff maxEff ∈ [0, 1]` for `0 ≤ eff ≤ maxEff`
and positive `maxEff`. -/
theorem normalizedCutEfficacy_mem_Icc {eff maxEff : ℝ} (heff : 0 ≤ eff) (hle : eff ≤ maxEff)
    (hmax : 0 < maxEff) : normalizedCutEfficacy eff maxEff ∈ Icc 0 1 :=
  ⟨normalizedCutEfficacy_nonneg heff hmax, normalizedCutEfficacy_le_one hle hmax⟩

/-- Strict monotonicity of `normalizedCutEfficacy` in `eff` for fixed `0 < maxEff`. -/
theorem normalizedCutEfficacy_lt_normalizedCutEfficacy {eff₁ eff₂ maxEff : ℝ}
    (hmax : 0 < maxEff) (hlt : eff₁ < eff₂) :
    normalizedCutEfficacy eff₁ maxEff < normalizedCutEfficacy eff₂ maxEff := by
  rw [normalizedCutEfficacy_def, normalizedCutEfficacy_def]; exact div_lt_div_of_pos_right hlt hmax

/-- Nonnegativity of `cutEfficacy α β x` whenever `β ≤ α ⬝ᵥ x`. -/
theorem cutEfficacy_nonneg_of_le {n : Type*} [Fintype n] {α : n → ℝ} {β : ℝ} {x : n → ℝ}
    (hsep : β ≤ α ⬝ᵥ x) : 0 ≤ cutEfficacy α β x := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [cutEfficacy_eq_infDist_hyperplane hα hsep]; exact Metric.infDist_nonneg

variable {R n : Type*} [Fintype R] [Nonempty R] [Fintype n]

/-- Maximum Euclidean cut efficacy across a finite nonempty separation round `R` at `xLP`. -/
noncomputable def maxRoundCutEfficacy (α : R → n → ℝ) (β : R → ℝ) (xLP : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ cutEfficacy (α k) (β k) xLP

/-- Unfolding identity for `maxRoundCutEfficacy`. -/
theorem maxRoundCutEfficacy_def (α : R → n → ℝ) (β : R → ℝ) (xLP : n → ℝ) :
    maxRoundCutEfficacy α β xLP =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ cutEfficacy (α k) (β k) xLP := by
  unfold maxRoundCutEfficacy; rfl

/-- Every cut in the separation round has efficacy at most `maxRoundCutEfficacy α β xLP`. -/
theorem cutEfficacy_le_maxRoundCutEfficacy (α : R → n → ℝ) (β : R → ℝ) (xLP : n → ℝ) (k : R) :
    cutEfficacy (α k) (β k) xLP ≤ maxRoundCutEfficacy α β xLP := by
  rw [maxRoundCutEfficacy_def]
  exact Finset.le_sup' (fun r ↦ cutEfficacy (α r) (β r) xLP) (Finset.mem_univ k)

/-- At least one cut in the separation round attains `maxRoundCutEfficacy α β xLP`. -/
theorem exists_cutEfficacy_eq_maxRoundCutEfficacy (α : R → n → ℝ) (β : R → ℝ) (xLP : n → ℝ) :
    ∃ k : R, cutEfficacy (α k) (β k) xLP = maxRoundCutEfficacy α β xLP := by
  rw [maxRoundCutEfficacy_def]
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun r : R ↦ cutEfficacy (α r) (β r) xLP
  exact ⟨k, hk.symm⟩

/-- For `0 < maxRoundCutEfficacy α β xLP`, every cut in the round has normalised efficacy `≤ 1`. -/
theorem normalizedCutEfficacy_round_le_one {α : R → n → ℝ} {β : R → ℝ} {xLP : n → ℝ}
    (hmax : 0 < maxRoundCutEfficacy α β xLP) (k : R) :
    normalizedCutEfficacy (cutEfficacy (α k) (β k) xLP) (maxRoundCutEfficacy α β xLP) ≤ 1 :=
  normalizedCutEfficacy_le_one (cutEfficacy_le_maxRoundCutEfficacy α β xLP k) hmax

/-- Any cut with `β k ≤ α k ⬝ᵥ xLP` has round-normalised efficacy in `[0, 1]` when max `> 0`. -/
theorem normalizedCutEfficacy_round_mem_Icc {α : R → n → ℝ} {β : R → ℝ} {xLP : n → ℝ} {k : R}
    (hsep : β k ≤ α k ⬝ᵥ xLP) (hmax : 0 < maxRoundCutEfficacy α β xLP) :
    normalizedCutEfficacy (cutEfficacy (α k) (β k) xLP) (maxRoundCutEfficacy α β xLP) ∈ Icc 0 1 :=
  normalizedCutEfficacy_mem_Icc (cutEfficacy_nonneg_of_le hsep)
    (cutEfficacy_le_maxRoundCutEfficacy α β xLP k) hmax

/-- For `0 < maxRoundCutEfficacy α β xLP`, some cut in the round attains normalised efficacy `1`. -/
theorem exists_normalizedCutEfficacy_round_eq_one {α : R → n → ℝ} {β : R → ℝ} {xLP : n → ℝ}
    (hmax : 0 < maxRoundCutEfficacy α β xLP) :
    ∃ k : R,
      normalizedCutEfficacy (cutEfficacy (α k) (β k) xLP) (maxRoundCutEfficacy α β xLP) = 1 := by
  obtain ⟨k, hk⟩ := exists_cutEfficacy_eq_maxRoundCutEfficacy α β xLP
  exact ⟨k, by rw [hk]; exact normalizedCutEfficacy_self hmax⟩

end NormalizedEfficacy

/-! ### 2. ε-filtered most-recent GMI history state and root initialisation proportion -/

section GMIHistory

/-- Propositional unfolding equality for `GMIHistoryState.IsNormalized`. -/
theorem GMIHistoryState.isNormalized_def {n : Type*} (st : GMIHistoryState n) :
    st.IsNormalized =
      ((∀ i, st.lastNormEff i ∈ Icc 0 1) ∧ ∀ i, i ∉ st.initialized → st.lastNormEff i = 0) :=
  propext (GMIHistoryState.isNormalized_iff (st := st))

/-- The empty GMI history state satisfies `GMIHistoryState.IsNormalized`. -/
theorem GMIHistoryState.isNormalized_empty (n : Type*) :
    (GMIHistoryState.empty n).IsNormalized := by
  rw [GMIHistoryState.isNormalized_iff]; exact ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Propositional unfolding equality for `SeparationRoundObs.IsSound`. -/
theorem SeparationRoundObs.isSound_def {n : Type*} (obs : SeparationRoundObs n) :
    obs.IsSound =
      ((∀ i ∈ obs.activeBasicFrac, 0 ≤ obs.rawEff i ∧ obs.rawEff i ≤ obs.roundMaxEff) ∧
        0 ≤ obs.roundMaxEff) :=
  propext (SeparationRoundObs.isSound_iff (obs := obs))

/-- Every active variable in `ofTableauCuts` has raw efficacy bounded by `roundMaxEff`. -/
theorem SeparationRoundObs.rawEff_le_roundMaxEff_ofTableauCuts {n m : Type*} [Fintype m]
    (activeRows : Finset n) (hRows : activeRows.Nonempty) (α : n → m → ℝ) (β : n → ℝ)
    (xLP : m → ℝ) {i : n}
    (hi : i ∈ (SeparationRoundObs.ofTableauCuts activeRows hRows α β xLP).activeBasicFrac) :
    (SeparationRoundObs.ofTableauCuts activeRows hRows α β xLP).rawEff i ≤
      (SeparationRoundObs.ofTableauCuts activeRows hRows α β xLP).roundMaxEff := by
  rw [SeparationRoundObs.ofTableauCuts_def] at hi ⊢
  exact Finset.le_sup' (fun j ↦ cutEfficacy (α j) (β j) xLP) (Finset.mem_coe.mp hi)

/-- Any tableau-cut observation whose active rows satisfy `β i ≤ α i ⬝ᵥ xLP` is sound. -/
theorem SeparationRoundObs.isSound_ofTableauCuts {n m : Type*} [Fintype m]
    (activeRows : Finset n) (hRows : activeRows.Nonempty) (α : n → m → ℝ) (β : n → ℝ)
    (xLP : m → ℝ) (hsep : ∀ i ∈ activeRows, β i ≤ α i ⬝ᵥ xLP) :
    (SeparationRoundObs.ofTableauCuts activeRows hRows α β xLP).IsSound := by
  rw [SeparationRoundObs.isSound_iff, SeparationRoundObs.ofTableauCuts_def]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hi' : i ∈ activeRows := Finset.mem_coe.mp hi
    exact ⟨cutEfficacy_nonneg_of_le (hsep i hi'),
      Finset.le_sup' (fun j ↦ cutEfficacy (α j) (β j) xLP) hi'⟩
  · obtain ⟨i₀, hi₀⟩ := hRows
    exact (cutEfficacy_nonneg_of_le (hsep i₀ hi₀)).trans
      (Finset.le_sup' (fun j ↦ cutEfficacy (α j) (β j) xLP) hi₀)

/-- The raw efficacy recorded by `ofSimplexBasis` coincides with `gmiBranchScore`. -/
@[simp, grind =]
theorem SeparationRoundObs.rawEff_ofSimplexBasis {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (hCand : (branchingCandidates B J b).Nonempty) (j : n) :
    (SeparationRoundObs.ofSimplexBasis B J b hCand).rawEff j = gmiBranchScore B J b j := by
  rw [SeparationRoundObs.ofSimplexBasis_eq_ofTableauCuts,
    SeparationRoundObs.ofTableauCuts_def, gmiBranchScore_def]

/-- Every canonical simplex-basis GMI separation round is unconditionally sound. -/
theorem SeparationRoundObs.isSound_ofSimplexBasis {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (hCand : (branchingCandidates B J b).Nonempty) :
    (SeparationRoundObs.ofSimplexBasis B J b hCand).IsSound := by
  rw [SeparationRoundObs.ofSimplexBasis_eq_ofTableauCuts]
  refine SeparationRoundObs.isSound_ofTableauCuts _ hCand _ _ _ fun j hj ↦ ?_
  obtain ⟨hjB, hjJ, _⟩ := mem_branchingCandidates_iff.mp hj
  have hzero := B.gmiCutLhs_tableauRowVec_basicSol b hjB hjJ
  rw [gmiCutLhs_def] at hzero
  rw [neg_dotProduct, hzero, neg_zero]
  norm_num

/-- For nonempty MILP feasible set, a canonical simplex-basis separation round has positive max. -/
theorem SeparationRoundObs.roundMaxEff_ofSimplexBasis_pos {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} (B : SimplexBasis A) (J : Set n) (b : m → ℝ)
    (hCand : (branchingCandidates B J b).Nonempty)
    (hne : (milpStdFeasibleSet A b J).Nonempty) :
    0 < (SeparationRoundObs.ofSimplexBasis B J b hCand).roundMaxEff := by
  rw [SeparationRoundObs.ofSimplexBasis_eq_ofTableauCuts, SeparationRoundObs.ofTableauCuts_def]
  obtain ⟨j, hj⟩ := hCand
  obtain ⟨hjB, hjJ, hfrac⟩ := mem_branchingCandidates_iff.mp hj
  have hpos :
      0 < cutEfficacy (-gmiCutVec J (B.tableauRowVec j) (B.basicSol b j)) (-1) (B.basicSol b) :=
    (B.cutEfficacy_weakGmi_pos_basicSol hne hjB hjJ hfrac).trans_le
      (B.cutEfficacy_weakGmi_le_gmi_basicSol hne hjB hjJ hfrac)
  exact hpos.trans_le
    (Finset.le_sup' (fun k ↦ cutEfficacy (-gmiCutVec J (B.tableauRowVec k) (B.basicSol b k)) (-1)
      (B.basicSol b)) hj)

/-- Set-extensional unfolding equality for `SeparationRoundObs.qualifiesSet`. -/
theorem SeparationRoundObs.qualifiesSet_def {n : Type*} (ε : ℝ) (obs : SeparationRoundObs n) :
    obs.qualifiesSet ε =
      {i | i ∈ obs.activeBasicFrac ∧ ε < obs.rawEff i ∧ 0 < obs.roundMaxEff} := by
  ext i; exact SeparationRoundObs.mem_qualifiesSet_iff (obs := obs)

/-- Under `0 ≤ ε` and `obs.IsSound`, `i ∈ obs.qualifiesSet ε` drops the `0 < roundMaxEff` guard. -/
theorem SeparationRoundObs.mem_qualifiesSet_iff_of_isSound {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    {obs : SeparationRoundObs n} (hsound : obs.IsSound) {i : n} :
    i ∈ obs.qualifiesSet ε ↔ i ∈ obs.activeBasicFrac ∧ ε < obs.rawEff i := by
  rw [SeparationRoundObs.mem_qualifiesSet_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hi, hgt⟩ ↦ ⟨hi, hgt, ?_⟩⟩
  exact (hε.trans_lt hgt).trans_le ((SeparationRoundObs.isSound_iff.mp hsound).1 i hi).2

/-- On qualifying variables, `updateGMIHistoryRound` stores the round-normalised efficacy. -/
theorem lastNormEff_updateGMIHistoryRound_of_mem {n : Type*} {ε : ℝ} (st : GMIHistoryState n)
    {obs : SeparationRoundObs n} {i : n} (hi : i ∈ obs.qualifiesSet ε) :
    (updateGMIHistoryRound ε st obs).lastNormEff i =
      normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff := by
  classical rw [updateGMIHistoryRound_def ε st]; simp [hi]

/-- When `i ∉ obs.qualifiesSet ε`, `updateGMIHistoryRound` preserves `st.lastNormEff i`. -/
theorem lastNormEff_updateGMIHistoryRound_of_notMem {n : Type*} {ε : ℝ} (st : GMIHistoryState n)
    {obs : SeparationRoundObs n} {i : n} (hi : i ∉ obs.qualifiesSet ε) :
    (updateGMIHistoryRound ε st obs).lastNormEff i = st.lastNormEff i := by
  classical rw [updateGMIHistoryRound_def ε st]; simp [hi]

/-- Zero-overhead congruence: `updateGMIHistoryRound` depends solely on `obs.qualifiesSet ε` and
the round-normalised efficacies on qualifying variables. -/
theorem updateGMIHistoryRound_congr {n : Type*} {ε : ℝ} (st : GMIHistoryState n)
    {obs₁ obs₂ : SeparationRoundObs n} (hq : obs₁.qualifiesSet ε = obs₂.qualifiesSet ε)
    (heff : ∀ i ∈ obs₁.qualifiesSet ε,
      normalizedCutEfficacy (obs₁.rawEff i) obs₁.roundMaxEff =
        normalizedCutEfficacy (obs₂.rawEff i) obs₂.roundMaxEff) :
    updateGMIHistoryRound ε st obs₁ = updateGMIHistoryRound ε st obs₂ := by
  ext i
  · by_cases hi : i ∈ obs₁.qualifiesSet ε
    · rw [lastNormEff_updateGMIHistoryRound_of_mem st hi,
        lastNormEff_updateGMIHistoryRound_of_mem st (hq ▸ hi), heff i hi]
    · rw [lastNormEff_updateGMIHistoryRound_of_notMem st hi,
        lastNormEff_updateGMIHistoryRound_of_notMem st (hq ▸ hi)]
  · simp [hq]

/-- If no active variable has raw efficacy exceeding `ε`, `updateGMIHistoryRound` is a no-op. -/
theorem updateGMIHistoryRound_eq_self_of_disjoint {n : Type*} {ε : ℝ} (st : GMIHistoryState n)
    {obs : SeparationRoundObs n}
    (hdisj : Disjoint obs.activeBasicFrac {i | ε < obs.rawEff i}) :
    updateGMIHistoryRound ε st obs = st := by
  have hq : obs.qualifiesSet ε = ∅ := by
    ext i
    simp only [SeparationRoundObs.mem_qualifiesSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hi, hgt, _⟩
    exact disjoint_left.mp hdisj hi hgt
  ext i
  · rw [lastNormEff_updateGMIHistoryRound_of_notMem st (by simp [hq])]
  · simp [hq]

/-- Monotonicity of the initialised variable set across a separation round. -/
theorem initialized_subset_updateGMIHistoryRound {n : Type*} (ε : ℝ) (st : GMIHistoryState n)
    (obs : SeparationRoundObs n) :
    st.initialized ⊆ (updateGMIHistoryRound ε st obs).initialized := by
  rw [initialized_updateGMIHistoryRound ε st obs]; exact subset_union_left

/-- `updateGMIHistoryRound` preserves `GMIHistoryState.IsNormalized` whenever `0 ≤ ε` and every
qualifying variable satisfies `obs.rawEff i ≤ obs.roundMaxEff`. -/
theorem GMIHistoryState.IsNormalized.updateGMIHistoryRound {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    {st : GMIHistoryState n} (hst : st.IsNormalized) {obs : SeparationRoundObs n}
    (hbound : ∀ i ∈ obs.activeBasicFrac, ε < obs.rawEff i → obs.rawEff i ≤ obs.roundMaxEff) :
    (Papers.arxiv_2306_06050.updateGMIHistoryRound ε st obs).IsNormalized := by
  rw [GMIHistoryState.isNormalized_iff] at hst ⊢
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hq : i ∈ obs.qualifiesSet ε
    · rw [lastNormEff_updateGMIHistoryRound_of_mem st hq]
      obtain ⟨hact, hgt, hmax⟩ := SeparationRoundObs.mem_qualifiesSet_iff.mp hq
      exact normalizedCutEfficacy_mem_Icc (hε.trans hgt.le) (hbound i hact hgt) hmax
    · rw [lastNormEff_updateGMIHistoryRound_of_notMem st hq]
      exact hst.1 i
  · rw [initialized_updateGMIHistoryRound, mem_union] at hi
    have hi_not_q : i ∉ obs.qualifiesSet ε := fun hq ↦ hi (Or.inr hq)
    have hi_not_st : i ∉ st.initialized := fun hs ↦ hi (Or.inl hs)
    rw [lastNormEff_updateGMIHistoryRound_of_notMem st hi_not_q]
    exact hst.2 i hi_not_st

/-- `updateGMIHistoryRound` preserves `GMIHistoryState.IsNormalized` whenever `0 ≤ ε` and
`obs.IsSound`. -/
theorem GMIHistoryState.IsNormalized.updateGMIHistoryRound_of_isSound {n : Type*} {ε : ℝ}
    (hε : 0 ≤ ε) {st : GMIHistoryState n} (hst : st.IsNormalized) {obs : SeparationRoundObs n}
    (hsound : obs.IsSound) :
    (Papers.arxiv_2306_06050.updateGMIHistoryRound ε st obs).IsNormalized :=
  hst.updateGMIHistoryRound hε fun i hi _ ↦
    ((SeparationRoundObs.isSound_iff.mp hsound).1 i hi).2

private lemma isNormalized_foldl_updateGMIHistoryRound {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (rounds : List (SeparationRoundObs n))
    (hrounds : ∀ obs ∈ rounds,
      ∀ i ∈ obs.activeBasicFrac, ε < obs.rawEff i → obs.rawEff i ≤ obs.roundMaxEff)
    {st : GMIHistoryState n} (hst : st.IsNormalized) :
    (rounds.foldl (updateGMIHistoryRound ε) st).IsNormalized := by
  induction rounds generalizing st with
  | nil => exact hst
  | cons obs tail ih =>
    exact ih (fun r hr ↦ hrounds r (List.mem_cons_of_mem obs hr))
      (hst.updateGMIHistoryRound hε (hrounds obs List.mem_cons_self))

/-- Normalization invariant of `foldGMIHistory`: if `0 ≤ ε` and every separation round bounds its
qualifying efficacies by `roundMaxEff`, then `(foldGMIHistory ε rounds).IsNormalized`. -/
theorem isNormalized_foldGMIHistory {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (rounds : List (SeparationRoundObs n))
    (hrounds : ∀ obs ∈ rounds,
      ∀ i ∈ obs.activeBasicFrac, ε < obs.rawEff i → obs.rawEff i ≤ obs.roundMaxEff) :
    (foldGMIHistory ε rounds).IsNormalized := by
  rw [foldGMIHistory_def]
  exact isNormalized_foldl_updateGMIHistoryRound hε rounds hrounds
    (GMIHistoryState.isNormalized_empty n)

/-- Normalization invariant of `foldGMIHistory` when `0 ≤ ε` and every separation round is sound. -/
theorem isNormalized_foldGMIHistory_of_isSound {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (rounds : List (SeparationRoundObs n)) (hrounds : ∀ obs ∈ rounds, obs.IsSound) :
    (foldGMIHistory ε rounds).IsNormalized :=
  isNormalized_foldGMIHistory hε rounds fun obs hobs i hi _ ↦
    ((SeparationRoundObs.isSound_iff.mp (hrounds obs hobs)).1 i hi).2

private lemma mem_initialized_foldl_iff {n : Type*} (ε : ℝ)
    (rounds : List (SeparationRoundObs n)) (st : GMIHistoryState n) (i : n) :
    i ∈ (rounds.foldl (updateGMIHistoryRound ε) st).initialized ↔
      i ∈ st.initialized ∨ ∃ obs ∈ rounds, i ∈ obs.qualifiesSet ε := by
  induction rounds generalizing st with
  | nil => simp
  | cons obs tail ih =>
    rw [List.foldl_cons, ih, initialized_updateGMIHistoryRound, mem_union]
    simp [or_assoc]

/-- A variable `i` is initialised in `foldGMIHistory ε rounds` if and only if some round in
`rounds` generated a qualifying GMI cut for `i` (`ε < obs.rawEff i` and `0 < obs.roundMaxEff`). -/
theorem mem_initialized_foldGMIHistory_iff {n : Type*} {ε : ℝ}
    {rounds : List (SeparationRoundObs n)} {i : n} :
    i ∈ (foldGMIHistory ε rounds).initialized ↔
      ∃ obs ∈ rounds, i ∈ obs.activeBasicFrac ∧ ε < obs.rawEff i ∧ 0 < obs.roundMaxEff := by
  simpa [foldGMIHistory_def] using mem_initialized_foldl_iff ε rounds (GMIHistoryState.empty n) i

private lemma lastNormEff_foldl_eq_of_forall_notMem {n : Type*} (ε : ℝ)
    (rounds : List (SeparationRoundObs n)) (st : GMIHistoryState n) {i : n}
    (hno : ∀ obs ∈ rounds, i ∉ obs.qualifiesSet ε) :
    (rounds.foldl (updateGMIHistoryRound ε) st).lastNormEff i = st.lastNormEff i := by
  induction rounds generalizing st with
  | nil => rfl
  | cons obs tail ih =>
    rw [List.foldl_cons, ih _ (fun r hr ↦ hno r (List.mem_cons_of_mem obs hr)),
      lastNormEff_updateGMIHistoryRound_of_notMem st (hno obs List.mem_cons_self)]

/-- Most-recent qualifying retrieval: if `obsStar` is the last separation round in
`prefixRounds ++ obsStar :: suffixRounds` for which variable `i` qualifies, then
`(foldGMIHistory ε _).lastNormEff i` equals `normalizedCutEfficacy (obsStar.rawEff i)
obsStar.roundMaxEff`. -/
theorem lastNormEff_foldGMIHistory_append_cons {n : Type*} {ε : ℝ}
    (prefixRounds suffixRounds : List (SeparationRoundObs n)) (obsStar : SeparationRoundObs n)
    {i : n} (hq : i ∈ obsStar.qualifiesSet ε)
    (hlast : ∀ obs ∈ suffixRounds, i ∉ obs.qualifiesSet ε) :
    (foldGMIHistory ε (prefixRounds ++ obsStar :: suffixRounds)).lastNormEff i =
      normalizedCutEfficacy (obsStar.rawEff i) obsStar.roundMaxEff := by
  rw [foldGMIHistory_def, List.foldl_append, List.foldl_cons,
    lastNormEff_foldl_eq_of_forall_notMem ε suffixRounds _ hlast,
    lastNormEff_updateGMIHistoryRound_of_mem _ (obs := obsStar) hq]

/-- Historical arithmetic mean of normalised efficacies across all qualifying separation rounds for
variable `i` (`0` when no round qualifies). -/
noncomputable def historicalAvgNormEfficacy {n : Type*} (ε : ℝ)
    (rounds : List (SeparationRoundObs n)) (i : n) : ℝ := by
  classical
  let qs := rounds.filter fun obs ↦ decide (i ∈ obs.qualifiesSet ε)
  exact if qs.isEmpty then 0 else
    (qs.map fun obs ↦ normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff).sum /
      (qs.length : ℝ)

/-- Unfolding identity for `historicalAvgNormEfficacy`. -/
theorem historicalAvgNormEfficacy_def {n : Type*} (ε : ℝ)
    (rounds : List (SeparationRoundObs n)) (i : n) :
    historicalAvgNormEfficacy ε rounds i = by
      classical
      let qs := rounds.filter fun obs ↦ decide (i ∈ obs.qualifiesSet ε)
      exact if qs.isEmpty then 0 else
        (qs.map fun obs ↦ normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff).sum /
          (qs.length : ℝ) := by
  unfold historicalAvgNormEfficacy; rfl

/-- Unit-interval bound on `historicalAvgNormEfficacy` whenever `0 ≤ ε` and every separation round
bounds qualifying efficacies for `i` by `roundMaxEff`. -/
theorem historicalAvgNormEfficacy_mem_Icc {n : Type*} {ε : ℝ} (hε : 0 ≤ ε)
    (rounds : List (SeparationRoundObs n)) (i : n)
    (hrounds : ∀ obs ∈ rounds,
      i ∈ obs.activeBasicFrac → ε < obs.rawEff i → obs.rawEff i ≤ obs.roundMaxEff) :
    historicalAvgNormEfficacy ε rounds i ∈ Icc 0 1 := by
  classical
  rw [historicalAvgNormEfficacy_def]
  set qs := rounds.filter fun obs ↦ decide (i ∈ obs.qualifiesSet ε)
  dsimp only
  split_ifs with hempty
  · exact ⟨le_rfl, zero_le_one⟩
  · have hmem : ∀ obs ∈ qs, normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff ∈ Icc 0 1 := by
      intro obs hobs
      have hfilt := List.mem_filter.mp hobs
      obtain ⟨hact, hgt, hmax⟩ := SeparationRoundObs.mem_qualifiesSet_iff.mp
        (of_decide_eq_true hfilt.2)
      exact normalizedCutEfficacy_mem_Icc (hε.trans hgt.le) (hrounds obs hfilt.1 hact hgt) hmax
    have hsum_nonneg :
        0 ≤ (qs.map fun obs ↦ normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff).sum :=
      List.sum_nonneg fun x hx ↦ by
        obtain ⟨obs, hobs, rfl⟩ := List.mem_map.mp hx
        exact (hmem obs hobs).1
    have hlen_pos : (0 : ℝ) < (qs.length : ℝ) := by
      rcases qs with _ | ⟨_, _⟩
      · simp at hempty
      · exact Nat.cast_pos.mpr (Nat.succ_pos _)
    have hle := List.sum_le_length_nsmul
      (qs.map fun obs ↦ normalizedCutEfficacy (obs.rawEff i) obs.roundMaxEff) (1 : ℝ)
      fun x hx ↦ by
        obtain ⟨obs, hobs, rfl⟩ := List.mem_map.mp hx
        exact (hmem obs hobs).2
    exact ⟨div_nonneg hsum_nonneg hlen_pos.le,
      (div_le_one hlen_pos).mpr (by simpa [nsmul_eq_mul] using hle)⟩

/-- Three-round witness on `Fin 2` demonstrating both design choices of GMI history scoring:
for three sound separation rounds `r₁, r₂, r₃`, `foldGMIHistory` ignores a marginal final cut with
`rawEff 0 ≤ ε` and retrieves the most recent qualifying normalised efficacy (`1`), strictly
differing from the historical normalised average (`3 / 4`). -/
theorem exists_foldGMIHistory_ne_historicalAvg_and_ignores_marginal_fin_two :
    ∃ (ε : ℝ) (r₁ r₂ r₃ : SeparationRoundObs (Fin 2)),
      0 < ε ∧ r₁.IsSound ∧ r₂.IsSound ∧ r₃.IsSound ∧
      r₃.rawEff 0 ≤ ε ∧ 0 < r₃.rawEff 0 ∧
      (foldGMIHistory ε [r₁, r₂, r₃]).IsNormalized ∧
      (foldGMIHistory ε [r₁, r₂, r₃]).lastNormEff 0 = 1 ∧
      historicalAvgNormEfficacy ε [r₁, r₂, r₃] 0 = 3 / 4 ∧
      (foldGMIHistory ε [r₁, r₂, r₃]).lastNormEff 0 ≠
        historicalAvgNormEfficacy ε [r₁, r₂, r₃] 0 := by
  let ε : ℝ := 1 / 10
  let r₁ : SeparationRoundObs (Fin 2) := ⟨univ, ![1 / 2, 1], 1⟩
  let r₂ : SeparationRoundObs (Fin 2) := ⟨univ, ![1, 1 / 2], 1⟩
  let r₃ : SeparationRoundObs (Fin 2) := ⟨univ, ![1 / 20, 1], 1⟩
  have hs₁ : r₁.IsSound := SeparationRoundObs.isSound_iff.mpr
    ⟨fun i _ ↦ by fin_cases i <;> norm_num [r₁], by norm_num [r₁]⟩
  have hs₂ : r₂.IsSound := SeparationRoundObs.isSound_iff.mpr
    ⟨fun i _ ↦ by fin_cases i <;> norm_num [r₂], by norm_num [r₂]⟩
  have hs₃ : r₃.IsSound := SeparationRoundObs.isSound_iff.mpr
    ⟨fun i _ ↦ by fin_cases i <;> norm_num [r₃], by norm_num [r₃]⟩
  have hq₁ : (0 : Fin 2) ∈ r₁.qualifiesSet ε := by simp [r₁, ε]; norm_num
  have hq₂ : (0 : Fin 2) ∈ r₂.qualifiesSet ε := by simp [r₂, ε]; norm_num
  have hnq₃ : (0 : Fin 2) ∉ r₃.qualifiesSet ε := by simp [r₃, ε]; norm_num
  have hnorm : (foldGMIHistory ε [r₁, r₂, r₃]).IsNormalized := by
    refine isNormalized_foldGMIHistory_of_isSound (by norm_num [ε]) [r₁, r₂, r₃] fun obs hobs ↦ ?_
    rcases List.mem_cons.mp hobs with rfl | hobs
    · exact hs₁
    · rcases List.mem_cons.mp hobs with rfl | hobs
      · exact hs₂
      · rcases List.mem_singleton.mp hobs with rfl
        exact hs₃
  have hlast : (foldGMIHistory ε [r₁, r₂, r₃]).lastNormEff 0 = 1 := by
    have heq : [r₁, r₂, r₃] = [r₁] ++ r₂ :: [r₃] := rfl
    rw [heq, lastNormEff_foldGMIHistory_append_cons [r₁] [r₃] r₂ hq₂
      (fun obs hobs ↦ (List.mem_singleton.mp hobs) ▸ hnq₃)]
    norm_num [r₂, normalizedCutEfficacy_def]
  have havg : historicalAvgNormEfficacy ε [r₁, r₂, r₃] 0 = 3 / 4 := by
    classical
    simp only [historicalAvgNormEfficacy_def, List.filter_cons, List.filter_nil, hq₁, hq₂, hnq₃,
      decide_true, decide_false, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    norm_num [r₁, r₂, normalizedCutEfficacy_def]
  exact ⟨ε, r₁, r₂, r₃, by norm_num [ε], hs₁, hs₂, hs₃, by norm_num [r₃, ε], by norm_num [r₃],
    hnorm, hlast, havg, by rw [hlast, havg]; norm_num⟩

/-- Proportion of branching candidates `cands : Finset n` marked as initialised in `initSet`. -/
noncomputable def initProportion {n : Type*} (cands : Finset n) (initSet : Set n) : ℝ :=
  ((@Finset.filter n (· ∈ initSet) (fun i ↦ Classical.propDecidable (i ∈ initSet)) cands).card :
    ℝ) / (cands.card : ℝ)

/-- Unfolding identity for `initProportion`. -/
theorem initProportion_def {n : Type*} (cands : Finset n) (initSet : Set n) :
    initProportion cands initSet =
      ((@Finset.filter n (· ∈ initSet) (fun i ↦ Classical.propDecidable (i ∈ initSet))
        cands).card : ℝ) / (cands.card : ℝ) := by
  unfold initProportion; rfl

/-- Evaluation of `initProportion` using any `DecidablePred (· ∈ initSet)` instance. -/
@[simp]
theorem initProportion_eq_div {n : Type*} (cands : Finset n) (initSet : Set n)
    [DecidablePred (· ∈ initSet)] :
    initProportion cands initSet =
      ((cands.filter (· ∈ initSet)).card : ℝ) / (cands.card : ℝ) := by
  rw [initProportion_def, Finset.filter_congr_decidable]

/-- For nonempty `cands`, the candidate initialisation proportion lies in `[0, 1]`. -/
theorem initProportion_mem_Icc {n : Type*} {cands : Finset n} (hne : cands.Nonempty)
    (initSet : Set n) : initProportion cands initSet ∈ Icc 0 1 := by
  classical
  rw [initProportion_eq_div]
  have hpos : (0 : ℝ) < (cands.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le cands _))⟩

/-- When `cands` is nonempty and no candidate is initialised, `initProportion cands initSet = 0`. -/
theorem initProportion_eq_zero_of_disjoint {n : Type*} {cands : Finset n} (hne : cands.Nonempty)
    {initSet : Set n} (hdisj : Disjoint (cands : Set n) initSet) :
    initProportion cands initSet = 0 := by
  classical
  rw [initProportion_eq_div]
  have hempty : cands.filter (· ∈ initSet) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun x hx ↦ disjoint_left.mp hdisj (Finset.mem_coe.mpr hx)
  have hpos : (0 : ℝ) < (cands.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact (div_eq_iff hpos.ne').mpr (by rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul])

/-- When `cands` is nonempty and every candidate is initialised, `initProportion = 1`. -/
theorem initProportion_eq_one_of_subset {n : Type*} {cands : Finset n} (hne : cands.Nonempty)
    {initSet : Set n} (hsub : (cands : Set n) ⊆ initSet) :
    initProportion cands initSet = 1 := by
  classical
  rw [initProportion_eq_div]
  have hall : cands.filter (· ∈ initSet) = cands :=
    Finset.filter_eq_self.mpr fun x hx ↦ hsub (Finset.mem_coe.mpr hx)
  have hne_zero : (cands.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [hall, div_self hne_zero]

/-- Monotonicity of `initProportion` for nonempty `cands` with respect to `initSet`. -/
theorem initProportion_mono {n : Type*} {cands : Finset n} (hne : cands.Nonempty)
    {initSet₁ initSet₂ : Set n} (hsub : initSet₁ ⊆ initSet₂) :
    initProportion cands initSet₁ ≤ initProportion cands initSet₂ := by
  classical
  rw [initProportion_eq_div, initProportion_eq_div]
  have hpos : (0 : ℝ) < (cands.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  refine (div_le_div_iff_of_pos_right hpos).mpr (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hsub hx.2⟩

/-- For nonempty `cands`, every separation round monotonically increases (or preserves)
`initProportion`. -/
theorem initProportion_le_updateGMIHistoryRound {n : Type*} {cands : Finset n}
    (hne : cands.Nonempty) (ε : ℝ) (st : GMIHistoryState n) (obs : SeparationRoundObs n) :
    initProportion cands st.initialized ≤
      initProportion cands (updateGMIHistoryRound ε st obs).initialized :=
  initProportion_mono hne (initialized_subset_updateGMIHistoryRound ε st obs)

end GMIHistory

end Papers.arxiv_2306_06050
