module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Caleb, Gianmario Merisio, Pierluigi
   Di Lizia, Francesco Topputo, "Stable sets mapping with Taylor differential algebra with
   application to ballistic capture orbits around Mars", arXiv:2307.15129,
   https://arxiv.org/abs/2307.15129v1, DOI: https://doi.org/10.1007/s10569-022-10090-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2307_15129.Defs

/-!
# Trajectory Stability Classification, Differential-Algebra Hierarchy, and Simplified Mappings

Physical 3D trajectory stability events and recursive point-wise hierarchy construction, structural
partition and capture-ratio theory for `PointwiseHierarchy`, differential-algebra classification
loop and bounded-period stabilization for `DAHierarchy`, exact consistent-domain decompositions, and
simplified multi-revolution mapping partitions.

## Main declarations

* **Physical trajectory events and point-wise construction**: `impactsTarget`, `impactsMoon`,
  `escapesTarget`, `not_impactsTarget_of_escapesTarget`, `mkPointwiseHierarchy`,
  `trajectoryStepOutcome`, `trajectoryPointwiseHierarchy`, `marsCrownTraj`, `marsCrownWindow`,
  `marsTrajectoryPointwiseHierarchy`.
* **Point-wise hierarchy theory and capture ratio**: `PointwiseHierarchy.W_subset_prevStep`,
  `PointwiseHierarchy.branch_subset_prevStep`, `PointwiseHierarchy.W_nextStep_subset`,
  `PointwiseHierarchy.W_subset_omega`, `PointwiseHierarchy.branch_subset_omega`,
  `PointwiseHierarchy.W_antitone_nat`, `PointwiseHierarchy.W_antitone_neg_nat`,
  `PointwiseHierarchy.disjoint_branch_stepIndex`, `PointwiseHierarchy.disjoint_branch_W_of_le`,
  `PointwiseHierarchy.global_partition_union`, `PointwiseHierarchy.global_partition_disjoint`,
  `PointwiseHierarchy.captureSet_antitone`, `captureRatio`, `captureRatio_nonneg`,
  `captureRatio_le_one`, `captureRatio_antitone`.
* **Differential-algebra classification loop and domain consistency**: `algoStepTag`,
  `runClassificationAlgo`, `truncateDAHierarchy`, `marsAlgoDAHierarchy`,
  `DAHierarchy.disjoint_I_stepIndex`, `DAHierarchy.global_partition_union`,
  `DAHierarchy.consistentDomain_eq_union`, `DAHierarchy.consistentDomain_nextStep`,
  `DAHierarchy.captureSet_subset_consistentDomain`.
* **Simplified mapping partitions**: `simplifiedUnion`,
  `PointwiseHierarchy.simplifiedUnion_union_eq`,
  `PointwiseHierarchy.simplifiedUnion_pairwiseDisjoint`,
  `DAHierarchy.simplifiedUnion_union_eq`, `DAHierarchy.simplifiedUnion_pairwiseDisjoint`,
  `DAHierarchy.simplifiedUnion_consistentDomain_eq`.

## Source correspondence

Formalizes the stability classification, set-tree decomposition, classification algorithm,
consistent-domain characterization, and simplified mapping partitions of T. Caleb, G. Merisio,
P. Di Lizia, and F. Topputo, *Stable sets mapping with Taylor differential algebra with application
to ballistic capture orbits around Mars*, `arXiv:2307.15129v1`: ,
, , ,
, , ,
, ,
, .

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics.BallisticCapture

/-! ### Signed Step Indexing and Generic Hierarchy Combinators -/

section StepArithmetic

private lemma nextStep_ne_zero {i : ℤ} (hi : i ≠ 0) : nextStep i ≠ 0 := by
  rcases hi.lt_or_gt with h | h <;> [rw [nextStep_of_neg h]; rw [nextStep_of_pos h]] <;> omega
private lemma stepIndex_ne_zero {i : ℤ} {j : ℕ} (hi : i ≠ 0) (hj : 0 < j) : stepIndex i j ≠ 0 := by
  rcases hi.lt_or_gt with h | h <;>
    [rw [stepIndex_def, intSign_of_neg h]; rw [stepIndex_def, intSign_of_pos h]] <;> omega
private lemma natAbs_stepIndex {i : ℤ} (hi : i ≠ 0) (j : ℕ) : (stepIndex i j).natAbs = j := by
  rcases hi.lt_or_gt with h | h <;>
    [rw [stepIndex_def, intSign_of_neg h]; rw [stepIndex_def, intSign_of_pos h]] <;> omega
private lemma prevStep_stepIndex {i : ℤ} {j : ℕ} (hi : i ≠ 0) (hj : 0 < j) :
    prevStep (stepIndex i j) = stepIndex i (j - 1) := by
  rcases hi.lt_or_gt with h | h <;>
    [rw [stepIndex_def, intSign_of_neg h, prevStep_of_neg (by omega), stepIndex_def,
      intSign_of_neg h];
     rw [stepIndex_def, intSign_of_pos h, prevStep_of_pos (by omega), stepIndex_def,
      intSign_of_pos h]] <;> omega
private lemma stepIndex_nextStep {i : ℤ} (hi : i ≠ 0) (j : ℕ) :
    stepIndex (nextStep i) j = stepIndex i j := by
  rcases hi.lt_or_gt with h | h
  · rw [stepIndex_def, stepIndex_def, intSign_of_neg h,
      intSign_of_neg (by rw [nextStep_of_neg h]; omega)]
  · rw [stepIndex_def, stepIndex_def, intSign_of_pos h,
      intSign_of_pos (by rw [nextStep_of_pos h]; omega)]
private lemma stepIndex_prevStep {i : ℤ} (hi1 : 1 < i.natAbs) (j : ℕ) :
    stepIndex (prevStep i) j = stepIndex i j := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · rw [stepIndex_def, stepIndex_def, intSign_of_neg h,
      intSign_of_neg (by rw [prevStep_of_neg h]; omega)]
  · simp at hi1
  · rw [stepIndex_def, stepIndex_def, intSign_of_pos h,
      intSign_of_pos (by rw [prevStep_of_pos h]; omega)]
private lemma prevStep_eq_stepIndex {i : ℤ} (hi : i ≠ 0) :
    prevStep i = stepIndex i (i.natAbs - 1) := by
  rw [← stepIndex_natAbs_of_ne_zero hi, prevStep_stepIndex hi (Int.natAbs_pos.mpr hi),
    stepIndex_natAbs_of_ne_zero hi]
private lemma stepIndex_of_pos_left {n : ℕ} (hn : 0 < n) (j : ℕ) :
    stepIndex (n : ℤ) j = (j : ℤ) := by rw [stepIndex_def, intSign_of_pos (by omega), one_mul]
private lemma stepIndex_of_neg_left {n : ℕ} (hn : 0 < n) (j : ℕ) :
    stepIndex (-(n : ℤ)) j = -(j : ℤ) := by
  rw [stepIndex_def, intSign_of_neg (by omega), neg_one_mul]
private lemma hierarchy_W_subset_omega {α : Type*} {omega : Set α} (W : ℤ → Set α)
    (h0 : W 0 = omega) (hsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i)) (i : ℤ) :
    W i ⊆ omega := by
  have aux : ∀ n : ℕ, ∀ k : ℤ, k.natAbs = n → W k ⊆ omega := fun n ↦ by
    induction n with
    | zero => intro k hk; rw [Int.natAbs_eq_zero.mp hk, h0]
    | succ n ih =>
      intro k hk; have hne : k ≠ 0 := by omega
      exact (hsub hne).trans (ih (prevStep k) (by rw [natAbs_prevStep_of_ne_zero hne, hk]; omega))
  exact aux i.natAbs i rfl
private lemma hierarchy_W_stepIndex_antitone {α : Type*} (W : ℤ → Set α)
    (hsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i)) {i : ℤ} (hi : i ≠ 0)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : W (stepIndex i j₂) ⊆ W (stepIndex i j₁) := by
  have step_diff : ∀ d : ℕ, W (stepIndex i (j₁ + d)) ⊆ W (stepIndex i j₁) := fun d ↦ by
    induction d with
    | zero => exact Set.Subset.rfl
    | succ d ih =>
      have hne := stepIndex_ne_zero hi (by omega : 0 < j₁ + (d + 1))
      exact ((hsub hne).trans (by rw [prevStep_stepIndex hi (by omega)]; rfl)).trans ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact step_diff d
private lemma hierarchy_W_subset_W_stepIndex {α : Type*} (W : ℤ → Set α)
    (hsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i)) {i : ℤ} {j : ℕ}
    (hj : j ≤ i.natAbs) : W i ⊆ W (stepIndex i j) := by
  by_cases hi : i = 0
  · subst hi; obtain rfl : j = 0 := by simpa using hj
    simp
  · calc W i = W (stepIndex i i.natAbs) := by rw [stepIndex_natAbs_of_ne_zero hi]
      _ ⊆ W (stepIndex i j) := hierarchy_W_stepIndex_antitone W hsub hi hj
private lemma hierarchy_W_antitone_dir {α : Type*} (W : ℤ → Set α)
    (hsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i)) (neg : Bool) {m n : ℕ} (h : m ≤ n) :
    W (if neg then -(n : ℤ) else (n : ℤ)) ⊆ W (if neg then -(m : ℤ) else (m : ℤ)) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Set.Subset.rfl
  · cases neg <;> [simpa [stepIndex_of_pos_left (by omega : 0 < n)] using
        hierarchy_W_stepIndex_antitone W hsub (i := (n : ℤ)) (by omega) h;
      simpa [stepIndex_of_neg_left (by omega : 0 < n)] using
        hierarchy_W_stepIndex_antitone W hsub (i := -(n : ℤ)) (by omega) h]
private lemma hierarchy_global_partition_union {α : Type*} {omega : Set α} (W E : ℤ → Set α)
    (h0 : W 0 = omega) (hstep : ∀ {i : ℤ}, i ≠ 0 → W i ∪ E i = W (prevStep i)) (i : ℤ) :
    W i ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs, E (stepIndex i j) = omega := by
  by_cases hi : i = 0
  · subst hi; simp [h0]
  · have aux : ∀ k : ℕ,
        W (stepIndex i k) ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) k, E (stepIndex i j) = omega := fun k ↦ by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hne := stepIndex_ne_zero hi (by omega : 0 < k + 1)
        have hbi : (⋃ j ∈ Finset.Icc (1 : ℕ) (k + 1), E (stepIndex i j)) =
            E (stepIndex i (k + 1)) ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) k, E (stepIndex i j) := by
          ext x; simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_union]
          exact ⟨fun ⟨j, ⟨hj1, hj2⟩, hjx⟩ ↦ (eq_or_lt_of_le hj2).elim
            (fun heq ↦ Or.inl (heq ▸ hjx)) (fun hlt ↦ Or.inr ⟨j, ⟨hj1, by omega⟩, hjx⟩),
            fun h ↦ h.elim (fun hx ↦ ⟨k + 1, ⟨by omega, le_rfl⟩, hx⟩)
              (fun ⟨j, ⟨hj1, hj2⟩, hjx⟩ ↦ ⟨j, ⟨hj1, by omega⟩, hjx⟩)⟩
        rw [hbi, ← Set.union_assoc, hstep hne, prevStep_stepIndex hi (by omega),
          Nat.add_sub_cancel, ih]
    simpa [stepIndex_natAbs_of_ne_zero hi] using aux i.natAbs
private lemma hierarchy_disjoint_branch_stepIndex {α τ : Type*} (W : ℤ → Set α)
    (B : τ → ℤ → Set α) (st : τ) (hBst : ∀ i, B st i = W i)
    (hsub : ∀ {i : ℤ}, i ≠ 0 → ∀ t, B t i ⊆ W (prevStep i))
    (hWsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i))
    (hdisj : ∀ {i : ℤ} {a b : τ}, i ≠ 0 → a ≠ b → Disjoint (B a i) (B b i))
    {i : ℤ} (hi : i ≠ 0) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂)
    {t₁ t₂ : τ} (ht₁ : t₁ ≠ st) : Disjoint (B t₁ (stepIndex i j₁)) (B t₂ (stepIndex i j₂)) := by
  have hne₁ := stepIndex_ne_zero hi (by omega : 0 < j₁)
  have hne₂ := stepIndex_ne_zero hi (by omega : 0 < j₂)
  have hd : Disjoint (B t₁ (stepIndex i j₁)) (W (stepIndex i j₁)) := by
    rw [← hBst (stepIndex i j₁)]; exact hdisj hne₁ ht₁
  refine hd.mono_right ((hsub hne₂ t₂).trans ?_)
  rw [prevStep_stepIndex hi (by omega)]; exact hierarchy_W_stepIndex_antitone W hWsub hi (by omega)
private lemma hierarchy_disjoint_branch_W_of_le {α τ : Type*} (W : ℤ → Set α)
    (B : τ → ℤ → Set α) (st : τ) (hBst : ∀ i, B st i = W i)
    (hWsub : ∀ {i : ℤ}, i ≠ 0 → W i ⊆ W (prevStep i))
    (hdisj : ∀ {i : ℤ} {a b : τ}, i ≠ 0 → a ≠ b → Disjoint (B a i) (B b i))
    {i : ℤ} {j : ℕ} {t : τ} (hi : i ≠ 0) (hj₁ : 1 ≤ j) (hj₂ : j ≤ i.natAbs) (ht : t ≠ st) :
    Disjoint (B t (stepIndex i j)) (W i) := by
  have hne := stepIndex_ne_zero hi (by omega : 0 < j)
  have hd : Disjoint (B t (stepIndex i j)) (W (stepIndex i j)) := by
    rw [← hBst (stepIndex i j)]; exact hdisj hne ht
  exact hd.mono_right (hierarchy_W_subset_W_stepIndex W hWsub hj₂)

end StepArithmetic

/-! ### Physical 3D Trajectory Events and Concrete Pointwise Hierarchy Construction -/

section PhysicalEvents

/-- Target impact condition $\lVert r \rVert \le R_t$ in target-centered coordinates. -/
def impactsTarget {ι : Type*} (env : CelestialTargetEnv ι) (r : Space3D) : Prop :=
  ‖r‖ ≤ env.rTarget
theorem impactsTarget_def {ι : Type*} (env : CelestialTargetEnv ι) (r : Space3D) :
    impactsTarget env r = (‖r‖ ≤ env.rTarget) := rfl
@[simp, grind =] theorem impactsTarget_iff {ι : Type*} {env : CelestialTargetEnv ι}
    {r : Space3D} : impactsTarget env r ↔ ‖r‖ ≤ env.rTarget := Iff.rfl
/-- Moon impact condition $\exists m \in \mathrm{moons},\ \lVert r - r_m(t) \rVert \le R_m$. -/
def impactsMoon {ι : Type*} (env : CelestialTargetEnv ι) (t : ℝ) (r : Space3D) : Prop :=
  ∃ m ∈ env.moons, ‖r - env.moonPos m t‖ ≤ env.moonRadius m
theorem impactsMoon_def {ι : Type*} (env : CelestialTargetEnv ι) (t : ℝ) (r : Space3D) :
    impactsMoon env t r = (∃ m ∈ env.moons, ‖r - env.moonPos m t‖ ≤ env.moonRadius m) := rfl
@[simp, grind =] theorem impactsMoon_iff {ι : Type*} {env : CelestialTargetEnv ι} {t : ℝ}
    {r : Space3D} :
    impactsMoon env t r ↔ ∃ m ∈ env.moons, ‖r - env.moonPos m t‖ ≤ env.moonRadius m := Iff.rfl
/-- Target escape condition: outside the sphere of influence with positive two-body energy. -/
noncomputable def escapesTarget {ι : Type*} (env : CelestialTargetEnv ι) (r v : Space3D) :
    Prop := env.rSOI < ‖r‖ ∧ 0 < ‖v‖ ^ 2 / 2 - env.muTarget / ‖r‖
theorem escapesTarget_def {ι : Type*} (env : CelestialTargetEnv ι) (r v : Space3D) :
    escapesTarget env r v = (env.rSOI < ‖r‖ ∧ 0 < ‖v‖ ^ 2 / 2 - env.muTarget / ‖r‖) := rfl
@[simp, grind =] theorem escapesTarget_iff {ι : Type*} {env : CelestialTargetEnv ι}
    {r v : Space3D} :
    escapesTarget env r v ↔ env.rSOI < ‖r‖ ∧ 0 < ‖v‖ ^ 2 / 2 - env.muTarget / ‖r‖ := Iff.rfl
/-- A trajectory state escaping the target's sphere of influence cannot impact the target body. -/
theorem not_impactsTarget_of_escapesTarget {ι : Type*} {env : CelestialTargetEnv ι}
    {r v : Space3D} (h : escapesTarget env r v) : ¬ impactsTarget env r := by
  rw [escapesTarget_iff] at h; rw [impactsTarget_iff]; linarith [h.1, env.rTarget_lt_rSOI]

end PhysicalEvents

section PointwiseConstruction

/-- Recursive weakly stable set $\mathcal{W}_i$ defined by induction on `i.natAbs`. -/
def mkPointwiseW {α : Type*} (omega : Set α)
    (stepOutcome : ℤ → α → TrajectoryStepTag) (i : ℤ) : Set α :=
  if _hi : i = 0 then omega
  else {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .stable}
termination_by i.natAbs
decreasing_by
  rw [natAbs_prevStep_of_ne_zero _hi]; exact Nat.sub_lt (Int.natAbs_pos.mpr _hi) Nat.one_pos
private lemma mkPointwiseW_of_ne_zero {α : Type*} (omega : Set α)
    (stepOutcome : ℤ → α → TrajectoryStepTag) {i : ℤ} (hi : i ≠ 0) :
    mkPointwiseW omega stepOutcome i =
      {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .stable} := by
  rw [mkPointwiseW]; simp [hi]
private lemma select_pw_eq {α : Type*} (f : TrajectoryStepTag → Set α) (t : TrajectoryStepTag) :
    TrajectoryStepTag.select (f .stable) (f .escaped) (f .targetCrash)
      (f .moonCrash) (f .acrobatic) t = f t := by cases t <;> rfl

/-- Recursively constructs a `PointwiseHierarchy` over `omega` from `stepOutcome`. -/
noncomputable def mkPointwiseHierarchy {α : Type*} (omega : Set α)
    (stepOutcome : ℤ → α → TrajectoryStepTag) : PointwiseHierarchy omega where
  W := mkPointwiseW omega stepOutcome
  X i := if i = 0 then ∅
    else {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .escaped}
  K i := if i = 0 then ∅
    else {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .targetCrash}
  M i := if i = 0 then ∅
    else {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .moonCrash}
  D i := if i = 0 then ∅
    else {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = .acrobatic}
  W_zero := by rw [mkPointwiseW]; simp
  step_union {i} hi := by
    ext x; simp only [Set.mem_union, hi, ↓reduceIte, Set.mem_ofPred_eq]
    have hW : x ∈ mkPointwiseW omega stepOutcome i ↔
        x ∈ mkPointwiseW omega stepOutcome (prevStep i) ∧ stepOutcome i x = .stable := by
      rw [mkPointwiseW]; simp [hi]
    rw [hW]; refine ⟨fun h ↦ by rcases h with ((((h | h) | h) | h) | h) <;> exact h.1, fun hx ↦ ?_⟩
    cases stepOutcome i x <;> simp [hx]
  step_disjoint {i} hi a b hab := by
    let B : TrajectoryStepTag → Set α := fun t ↦
      {x ∈ mkPointwiseW omega stepOutcome (prevStep i) | stepOutcome i x = t}
    have hW : mkPointwiseW omega stepOutcome i = B .stable := by rw [mkPointwiseW]; simp [hi]; rfl
    have hE : ∀ t, t ≠ .stable → (if i = 0 then ∅ else B t) = B t := fun _ _ ↦ by simp [hi]
    dsimp only; rw [hW, hE .escaped (by decide), hE .targetCrash (by decide),
      hE .moonCrash (by decide), hE .acrobatic (by decide), select_pw_eq B a, select_pw_eq B b,
      Set.disjoint_left]
    intro x hxa hxb; exact absurd (hxa.2.symm.trans hxb.2) hab
@[simp, grind =] theorem mkPointwiseHierarchy_W_zero {α : Type*} (omega : Set α)
    (stepOutcome : ℤ → α → TrajectoryStepTag) :
    (mkPointwiseHierarchy omega stepOutcome).W 0 = omega :=
  (mkPointwiseHierarchy omega stepOutcome).W_zero
/-- At every nonzero step `i`, each branch of `mkPointwiseHierarchy` selects elements of
`W (prevStep i)` with `stepOutcome i x = tag`. -/
theorem mkPointwiseHierarchy_branch_of_ne_zero {α : Type*} (omega : Set α)
    (stepOutcome : ℤ → α → TrajectoryStepTag) {i : ℤ} (hi : i ≠ 0) (tag : TrajectoryStepTag) :
    (mkPointwiseHierarchy omega stepOutcome).branch tag i =
      {x ∈ (mkPointwiseHierarchy omega stepOutcome).W (prevStep i) | stepOutcome i x = tag} := by
  cases tag
  · rw [PointwiseHierarchy.branch_stable]; exact mkPointwiseW_of_ne_zero omega stepOutcome hi
  all_goals exact show (if i = 0 then ∅ else _) = _ by simp [hi]; rfl
/-- Membership characterization for `(mkPointwiseHierarchy omega stepOutcome).W i`. -/
theorem mkPointwiseHierarchy_mem_W_iff {α : Type*} {omega : Set α}
    {stepOutcome : ℤ → α → TrajectoryStepTag} {i : ℤ} {x : α} :
    x ∈ (mkPointwiseHierarchy omega stepOutcome).W i ↔
      x ∈ omega ∧ ∀ j : ℕ, 1 ≤ j → j ≤ i.natAbs → stepOutcome (stepIndex i j) x = .stable := by
  have aux : ∀ n : ℕ, ∀ k : ℤ, k.natAbs = n →
      (x ∈ (mkPointwiseHierarchy omega stepOutcome).W k ↔
        x ∈ omega ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → stepOutcome (stepIndex k j) x = .stable) := fun n ↦ by
    induction n with
    | zero =>
      intro k hk; have hk0 := Int.natAbs_eq_zero.mp hk; subst hk0
      exact ⟨fun hx ↦ ⟨by simpa using hx, fun j hj1 hj2 ↦ by omega⟩,
        fun ⟨hx, _⟩ ↦ by simpa using hx⟩
    | succ n ih =>
      intro k hk; have hne : k ≠ 0 := by omega
      have hb := mkPointwiseHierarchy_branch_of_ne_zero omega stepOutcome hne .stable
      rw [PointwiseHierarchy.branch_stable] at hb
      rw [hb, Set.mem_ofPred_eq,
        ih (prevStep k) (by rw [natAbs_prevStep_of_ne_zero hne, hk]; omega)]
      refine ⟨fun ⟨⟨hx, hall⟩, hlast⟩ ↦ ⟨hx, fun j hj1 hj2 ↦ ?_⟩,
        fun ⟨hx, hall⟩ ↦ ⟨⟨hx, fun j hj1 hj2 ↦ ?_⟩, ?_⟩⟩
      · rcases eq_or_lt_of_le hj2 with rfl | hlt
        · rwa [← hk, stepIndex_natAbs_of_ne_zero hne]
        · rw [← stepIndex_prevStep (by omega : 1 < k.natAbs) j]; exact hall j hj1 (by omega)
      · rw [stepIndex_prevStep (by omega : 1 < k.natAbs) j]; exact hall j hj1 (by omega)
      · have h1 := hall (n + 1) (by omega) le_rfl
        rwa [← hk, stepIndex_natAbs_of_ne_zero hne] at h1
  exact aux i.natAbs i rfl

/-- Assigns a point-wise trajectory classification tag at step `i` on time window `window i x`. -/
noncomputable def trajectoryStepOutcome {ι α : Type*} (env : CelestialTargetEnv ι)
    (traj : α → ℝ → Space3D × Space3D) (window : ℤ → α → Set ℝ)
    (completedRev : ℤ → α → Prop) (i : ℤ) (x : α) : TrajectoryStepTag :=
  @ite _ (∃ t ∈ window i x, impactsTarget env (traj x t).1) (Classical.propDecidable _)
    .targetCrash
    (@ite _ (∃ t ∈ window i x, impactsMoon env t (traj x t).1) (Classical.propDecidable _)
      .moonCrash
      (@ite _ (∃ t ∈ window i x, escapesTarget env (traj x t).1 (traj x t).2)
        (Classical.propDecidable _) .escaped
        (@ite _ (completedRev i x) (Classical.propDecidable _) .stable .acrobatic)))
theorem trajectoryStepOutcome_def {ι α : Type*} (env : CelestialTargetEnv ι)
    (traj : α → ℝ → Space3D × Space3D) (window : ℤ → α → Set ℝ)
    (completedRev : ℤ → α → Prop) (i : ℤ) (x : α) :
    trajectoryStepOutcome env traj window completedRev i x =
      @ite _ (∃ t ∈ window i x, impactsTarget env (traj x t).1) (Classical.propDecidable _)
        .targetCrash
        (@ite _ (∃ t ∈ window i x, impactsMoon env t (traj x t).1) (Classical.propDecidable _)
          .moonCrash
          (@ite _ (∃ t ∈ window i x, escapesTarget env (traj x t).1 (traj x t).2)
            (Classical.propDecidable _) .escaped
            (@ite _ (completedRev i x) (Classical.propDecidable _) .stable .acrobatic))) := rfl
private lemma trajectoryStepOutcome_eq_stable_iff {ι α : Type*} {env : CelestialTargetEnv ι}
    {traj : α → ℝ → Space3D × Space3D} {window : ℤ → α → Set ℝ}
    {completedRev : ℤ → α → Prop} {i : ℤ} {x : α} :
    trajectoryStepOutcome env traj window completedRev i x = .stable ↔
      (∀ t ∈ window i x, ¬ impactsTarget env (traj x t).1 ∧
        ¬ impactsMoon env t (traj x t).1 ∧ ¬ escapesTarget env (traj x t).1 (traj x t).2) ∧
        completedRev i x := by
  rw [trajectoryStepOutcome_def]
  by_cases hK : ∃ t ∈ window i x, impactsTarget env (traj x t).1
  · simp only [hK, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    exact fun h _ ↦ let ⟨t, ht, h1⟩ := hK; (h t ht).1 h1
  · simp only [hK, ↓reduceIte]
    by_cases hM : ∃ t ∈ window i x, impactsMoon env t (traj x t).1
    · simp only [hM, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      exact fun h _ ↦ let ⟨t, ht, h2⟩ := hM; (h t ht).2.1 h2
    · simp only [hM, ↓reduceIte]
      by_cases hX : ∃ t ∈ window i x, escapesTarget env (traj x t).1 (traj x t).2
      · simp only [hX, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        exact fun h _ ↦ let ⟨t, ht, h3⟩ := hX; (h t ht).2.2 h3
      · simp only [hX, ↓reduceIte]
        by_cases hR : completedRev i x
        · have hite : (@ite _ (completedRev i x) (Classical.propDecidable _)
              TrajectoryStepTag.stable .acrobatic) = .stable := by simp [hR]
          rw [hite]
          exact ⟨fun _ ↦ ⟨fun t ht ↦ ⟨fun h1 ↦ hK ⟨t, ht, h1⟩, fun h2 ↦ hM ⟨t, ht, h2⟩,
            fun h3 ↦ hX ⟨t, ht, h3⟩⟩, hR⟩, fun _ ↦ rfl⟩
        · have hite : (@ite _ (completedRev i x) (Classical.propDecidable _)
              TrajectoryStepTag.stable .acrobatic) = .acrobatic := by simp [hR]
          rw [hite]; exact ⟨fun h ↦ False.elim (by cases h), fun ⟨_, hr⟩ ↦ False.elim (hR hr)⟩

/-- Point-wise hierarchy induced by physical 3D trajectories, step windows, and revolution
completion predicates. -/
noncomputable def trajectoryPointwiseHierarchy {ι α : Type*} (env : CelestialTargetEnv ι)
    (omega : Set α) (traj : α → ℝ → Space3D × Space3D) (window : ℤ → α → Set ℝ)
    (completedRev : ℤ → α → Prop) : PointwiseHierarchy omega :=
  mkPointwiseHierarchy omega (trajectoryStepOutcome env traj window completedRev)
theorem trajectoryPointwiseHierarchy_def {ι α : Type*} (env : CelestialTargetEnv ι)
    (omega : Set α) (traj : α → ℝ → Space3D × Space3D) (window : ℤ → α → Set ℝ)
    (completedRev : ℤ → α → Prop) :
    trajectoryPointwiseHierarchy env omega traj window completedRev =
      mkPointwiseHierarchy omega (trajectoryStepOutcome env traj window completedRev) := rfl
/-- Every state in `(trajectoryPointwiseHierarchy ...).W i` completes revolutions without target
impact, moon impact, or SOI escape across steps `1, ..., |i|`. -/
theorem trajectoryPointwiseHierarchy_mem_W_no_exit {ι α : Type*}
    {env : CelestialTargetEnv ι} {omega : Set α} {traj : α → ℝ → Space3D × Space3D}
    {window : ℤ → α → Set ℝ} {completedRev : ℤ → α → Prop} {i : ℤ} {x : α}
    (hx : x ∈ (trajectoryPointwiseHierarchy env omega traj window completedRev).W i)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ i.natAbs) :
    (∀ t ∈ window (stepIndex i j) x,
        ¬ impactsTarget env (traj x t).1 ∧ ¬ impactsMoon env t (traj x t).1 ∧
        ¬ escapesTarget env (traj x t).1 (traj x t).2) ∧ completedRev (stepIndex i j) x := by
  rw [trajectoryPointwiseHierarchy_def, mkPointwiseHierarchy_mem_W_iff] at hx
  exact trajectoryStepOutcome_eq_stable_iff.mp (hx.2 j hj1 hj2)

/-- Concrete 3D trajectory family over `marsPeriapsisCrown` in `marsTargetEnv`. -/
noncomputable def marsCrownTraj (p : ℝ × ℝ) (t : ℝ) : Space3D × Space3D :=
  @ite _ (t < 0) (Classical.propDecidable _)
    (@ite _ (12000 < p.1) (Classical.propDecidable _)
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0],
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0])
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, 0, 0], 0))
    (@ite _ (p.1 ≤ 3550) (Classical.propDecidable _)
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3300, 0, 0], 0)
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, 0, 0], 0))
theorem marsCrownTraj_def (p : ℝ × ℝ) (t : ℝ) :
    marsCrownTraj p t =
      @ite _ (t < 0) (Classical.propDecidable _)
        (@ite _ (12000 < p.1) (Classical.propDecidable _)
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0],
            (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0])
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, 0, 0], 0))
        (@ite _ (p.1 ≤ 3550) (Classical.propDecidable _)
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3300, 0, 0], 0)
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1, 0, 0], 0)) := rfl
/-- Step time intervals `[i - 1, i)` for forward steps and `[i, i + 1)` for backward steps. -/
noncomputable def marsCrownWindow (i : ℤ) (_ : ℝ × ℝ) : Set ℝ :=
  if 0 < i then Set.Ico ((i - 1 : ℤ) : ℝ) (i : ℝ) else Set.Ico (i : ℝ) ((i + 1 : ℤ) : ℝ)
theorem marsCrownWindow_def (i : ℤ) (p : ℝ × ℝ) : marsCrownWindow i p =
    if 0 < i then Set.Ico ((i - 1 : ℤ) : ℝ) (i : ℝ) else Set.Ico (i : ℝ) ((i + 1 : ℤ) : ℝ) := rfl
/-- Concrete `PointwiseHierarchy` instantiated on `marsTargetEnv` and `marsPeriapsisCrown`. -/
noncomputable def marsTrajectoryPointwiseHierarchy : PointwiseHierarchy marsPeriapsisCrown :=
  trajectoryPointwiseHierarchy marsTargetEnv marsPeriapsisCrown marsCrownTraj marsCrownWindow
    (fun _ _ ↦ True)
theorem marsTrajectoryPointwiseHierarchy_def : marsTrajectoryPointwiseHierarchy =
    trajectoryPointwiseHierarchy marsTargetEnv marsPeriapsisCrown marsCrownTraj marsCrownWindow
      (fun _ _ ↦ True) := rfl

private lemma norm_vec_x {a : ℝ} (ha : 0 ≤ a) :
    ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, 0, 0]‖ = a := by
  have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, 0, 0]‖ ^ 2 = a ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) ha).mp hsq
private lemma norm_planar_vec {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ, 0]‖ = r := by
  have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![r * Real.cos θ, r * Real.sin θ, 0]‖ ^ 2 =
      r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]; dsimp
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 + 0 ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp hsq
private lemma mem_marsPeriapsisCrown_of_bounds {r : ℝ} (hr1 : 3496 ≤ r) (hr2 : r ≤ 16980) :
    (r, (0 : ℝ)) ∈ marsPeriapsisCrown := by
  rw [marsPeriapsisCrown_def, mem_periapsisSearchSpace_iff, marsRadiusKm_def]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [Real.pi_pos], le_of_lt Real.pi_pos⟩⟩
private lemma not_impactsMoon_of_norm {r : Space3D} {t : ℝ}
    (hfar : ‖r‖ = 15000 ∨ ‖r‖ = 600000) : ¬ impactsMoon marsTargetEnv t r := by
  rw [impactsMoon_iff]; rintro ⟨m, _, hm⟩
  have htri := abs_norm_sub_norm_le r (marsTargetEnv.moonPos m t)
  cases m
  · have hmoon : ‖marsTargetEnv.moonPos false t‖ = 9376 := norm_planar_vec (by norm_num) _
    have hrad : marsTargetEnv.moonRadius false = 11267 / 1000 := rfl
    rcases hfar with hr | hr <;> linarith [abs_le.mp (htri.trans hm)]
  · have hmoon : ‖marsTargetEnv.moonPos true t‖ = 23463 := norm_planar_vec (by norm_num) _
    have hrad : marsTargetEnv.moonRadius true = 62 / 10 := rfl
    rcases hfar with hr | hr <;> linarith [abs_le.mp (htri.trans hm)]
private lemma mem_mkPointwise_unit {α : Type*} {omega : Set α}
    {f : ℤ → α → TrajectoryStepTag} {i : ℤ} (hi : i = 1 ∨ i = -1) (tag : TrajectoryStepTag)
    {x : α} (hx : x ∈ omega) (htag : f i x = tag) :
    x ∈ (mkPointwiseHierarchy omega f).branch tag i := by
  have hne : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hp0 : prevStep i = 0 := by
    rcases hi with rfl | rfl <;> [rw [prevStep_of_pos one_pos, sub_self];
      rw [prevStep_of_neg (by decide), neg_add_cancel]]
  rw [mkPointwiseHierarchy_branch_of_ne_zero omega f hne tag, hp0, mkPointwiseHierarchy_W_zero]
  exact ⟨hx, htag⟩

/-- Nonemptiness of the 6-revolution capture set, step-1 Phobos impact set, and step-1 target
impact set in `marsTrajectoryPointwiseHierarchy`. -/
theorem marsTrajectoryPointwiseHierarchy_nonempty_witnesses :
    (marsTrajectoryPointwiseHierarchy.captureSet 6).Nonempty ∧
      (marsTrajectoryPointwiseHierarchy.M 1).Nonempty ∧
      (marsTrajectoryPointwiseHierarchy.K 1).Nonempty := by
  have hc15 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 15000) (by norm_num)
  have hc9376 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 9376) (by norm_num)
  have hc3500 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 3500) (by norm_num)
  refine ⟨⟨(15000, 0), ?_⟩, ⟨(9376, 0), ?_⟩, ⟨(3500, 0), ?_⟩⟩
  · rw [PointwiseHierarchy.mem_captureSet_iff, marsTrajectoryPointwiseHierarchy_def,
      trajectoryPointwiseHierarchy_def]
    refine ⟨mkPointwiseHierarchy_mem_W_iff.mpr ⟨hc15, fun j hj1 _ ↦ ?_⟩, ?_⟩
    · rw [stepIndex_of_pos_left (by omega) j, trajectoryStepOutcome_eq_stable_iff]
      refine ⟨fun t ht ↦ ?_, trivial⟩
      rw [marsCrownWindow_def] at ht; simp only [show (0 : ℤ) < j by omega, ↓reduceIte] at ht
      have h0 : (0 : ℝ) ≤ ((j : ℤ) - 1 : ℤ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ (j : ℤ) - 1)
      have hnorm : ‖(marsCrownTraj (15000, 0) t).1‖ = 15000 := by
        rw [marsCrownTraj_def]; simp only [not_lt.mpr (h0.trans ht.1), ↓reduceIte,
          show ¬ (15000 : ℝ) ≤ 3550 by norm_num]; exact norm_vec_x (by norm_num)
      exact ⟨by rw [impactsTarget_iff, hnorm, marsTargetEnv_rTarget, marsRadiusKm_def]; norm_num,
        not_impactsMoon_of_norm (Or.inl hnorm),
        by rw [escapesTarget_iff, hnorm, marsTargetEnv_rSOI]; norm_num⟩
    · refine mem_mkPointwise_unit (Or.inr rfl) .escaped hc15 ?_
      have hstate : ∀ t ∈ marsCrownWindow (-1) (15000, 0), marsCrownTraj (15000, 0) t =
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0],
            (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]) := fun t ht ↦ by
        rw [marsCrownWindow_def] at ht; simp only [show ¬ (0 : ℤ) < -1 by omega, ↓reduceIte] at ht
        have h0 : ((-1 + 1 : ℤ) : ℝ) = 0 := by norm_num
        rw [h0] at ht; rw [marsCrownTraj_def]; simp [ht.2, show (12000 : ℝ) < 15000 by norm_num]
      have hn600 : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![600000, 0, 0]‖ = 600000 :=
        norm_vec_x (by norm_num)
      have hn01 : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]‖ = 1 := by
        have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hnK : ¬ ∃ t ∈ marsCrownWindow (-1) (15000, 0),
          impactsTarget marsTargetEnv (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, hK⟩ ↦ by
        rw [impactsTarget_iff, hstate t ht, hn600, marsTargetEnv_rTarget, marsRadiusKm_def] at hK
        norm_num at hK
      have hnM : ¬ ∃ t ∈ marsCrownWindow (-1) (15000, 0),
          impactsMoon marsTargetEnv t (marsCrownTraj (15000, 0) t).1 := fun ⟨t, ht, hM⟩ ↦ by
        rw [hstate t ht] at hM; exact not_impactsMoon_of_norm (Or.inr hn600) hM
      have hX : ∃ t ∈ marsCrownWindow (-1) (15000, 0), escapesTarget marsTargetEnv
          (marsCrownTraj (15000, 0) t).1 (marsCrownTraj (15000, 0) t).2 := by
        have hm1 : (-1 : ℝ) ∈ marsCrownWindow (-1) (15000, 0) := by rw [marsCrownWindow_def]; simp
        refine ⟨-1, hm1, ?_⟩; rw [hstate (-1) hm1, escapesTarget_iff, hn600, hn01,
          marsTargetEnv_rSOI, marsTargetEnv_muTarget, marsGravParamKm3S2_def]
        constructor <;> norm_num
      rw [trajectoryStepOutcome_def]; simp only [hnK, hnM, hX, ↓reduceIte]
  · rw [marsTrajectoryPointwiseHierarchy_def, trajectoryPointwiseHierarchy_def]
    refine mem_mkPointwise_unit (Or.inl rfl) .moonCrash hc9376 ?_
    have hnK : ¬ ∃ t ∈ marsCrownWindow 1 (9376, 0),
        impactsTarget marsTargetEnv (marsCrownTraj (9376, 0) t).1 := fun ⟨t, ht, hK⟩ ↦ by
      rw [marsCrownWindow_def] at ht; simp only [show (0 : ℤ) < 1 by omega, ↓reduceIte] at ht
      rw [marsCrownTraj_def] at hK; simp only [not_lt.mpr (by simpa using ht.1), ↓reduceIte,
        show ¬ (9376 : ℝ) ≤ 3550 by norm_num] at hK
      rw [impactsTarget_iff, norm_vec_x (by norm_num), marsTargetEnv_rTarget,
        marsRadiusKm_def] at hK; norm_num at hK
    have hM : ∃ t ∈ marsCrownWindow 1 (9376, 0),
        impactsMoon marsTargetEnv t (marsCrownTraj (9376, 0) t).1 := by
      refine ⟨0, by rw [marsCrownWindow_def]; simp, ?_⟩
      rw [marsCrownTraj_def]
      simp only [lt_irrefl, ↓reduceIte, show ¬ (9376 : ℝ) ≤ 3550 by norm_num, impactsMoon_iff]
      refine ⟨false, by rw [marsTargetEnv_moons]; simp, ?_⟩
      have hpos : marsTargetEnv.moonPos false 0 =
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![9376, 0, 0] := by
        change (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![9376 * Real.cos (2138 / 10000000 * 0), 9376 * Real.sin (2138 / 10000000 * 0), 0] = _
        simp
      have hrad : marsTargetEnv.moonRadius false = 11267 / 1000 := rfl
      rw [← hpos, sub_self, norm_zero, hrad]; norm_num
    rw [trajectoryStepOutcome_def]; simp only [hnK, hM, ↓reduceIte]
  · rw [marsTrajectoryPointwiseHierarchy_def, trajectoryPointwiseHierarchy_def]
    refine mem_mkPointwise_unit (Or.inl rfl) .targetCrash hc3500 ?_
    have hK : ∃ t ∈ marsCrownWindow 1 (3500, 0),
        impactsTarget marsTargetEnv (marsCrownTraj (3500, 0) t).1 := by
      refine ⟨0, by rw [marsCrownWindow_def]; simp, ?_⟩
      rw [marsCrownTraj_def]; simp only [lt_irrefl, ↓reduceIte, show (3500 : ℝ) ≤ 3550 by norm_num,
        impactsTarget_iff, norm_vec_x (by norm_num : (0 : ℝ) ≤ 3300), marsTargetEnv_rTarget,
        marsRadiusKm_def]; norm_num
    rw [trajectoryStepOutcome_def]; simp only [hK, ↓reduceIte]

end PointwiseConstruction

/-! ### Structural Theory of `PointwiseHierarchy` and Capture Ratio -/

section PointwiseTheory

variable {α : Type*} {omega : Set α}

/-- Every branch of `H` at a nonzero step `i` is a subset of `H.W (prevStep i)`. -/
theorem PointwiseHierarchy.branch_subset_prevStep (H : PointwiseHierarchy omega) {i : ℤ}
    (hi : i ≠ 0) (tag : TrajectoryStepTag) : H.branch tag i ⊆ H.W (prevStep i) := by
  rw [← H.step_union hi]; cases tag <;> intro x hx <;> simp at hx <;> simp [hx]
/-- At any nonzero step `i`, `H.W i` is a subset of `H.W (prevStep i)`. -/
theorem PointwiseHierarchy.W_subset_prevStep (H : PointwiseHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    H.W i ⊆ H.W (prevStep i) := H.branch_stable i ▸ H.branch_subset_prevStep hi .stable
/-- Advancing one step from any nonzero `i` shrinks `H.W`: `H.W (nextStep i) ⊆ H.W i`. -/
theorem PointwiseHierarchy.W_nextStep_subset (H : PointwiseHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    H.W (nextStep i) ⊆ H.W i := by
  have hsub := H.W_subset_prevStep (nextStep_ne_zero hi)
  rwa [prevStep_nextStep_of_ne_zero hi] at hsub
/-- Every weakly stable set `H.W i` is contained in `omega`. -/
theorem PointwiseHierarchy.W_subset_omega (H : PointwiseHierarchy omega) (i : ℤ) :
    H.W i ⊆ omega := hierarchy_W_subset_omega H.W H.W_zero (fun hi ↦ H.W_subset_prevStep hi) i
/-- Every branch `H.branch tag i` at a nonzero step `i` is contained in `omega`. -/
theorem PointwiseHierarchy.branch_subset_omega (H : PointwiseHierarchy omega) {i : ℤ}
    (hi : i ≠ 0) (tag : TrajectoryStepTag) : H.branch tag i ⊆ omega :=
  (H.branch_subset_prevStep hi tag).trans (H.W_subset_omega (prevStep i))
/-- Forward-time antitonicity of `H.W`: `m ≤ n → H.W (n : ℤ) ⊆ H.W (m : ℤ)`. -/
theorem PointwiseHierarchy.W_antitone_nat (H : PointwiseHierarchy omega) {m n : ℕ}
    (h : m ≤ n) : H.W (n : ℤ) ⊆ H.W (m : ℤ) :=
  hierarchy_W_antitone_dir H.W (fun hk ↦ H.W_subset_prevStep hk) false h
/-- Backward-time antitonicity of `H.W`: `m ≤ n → H.W (-(n : ℤ)) ⊆ H.W (-(m : ℤ))`. -/
theorem PointwiseHierarchy.W_antitone_neg_nat (H : PointwiseHierarchy omega) {m n : ℕ}
    (h : m ≤ n) : H.W (-(n : ℤ)) ⊆ H.W (-(m : ℤ)) :=
  hierarchy_W_antitone_dir H.W (fun hk ↦ H.W_subset_prevStep hk) true h
/-- Cross-step disjointness between any non-stable exit branch at step `j₁` and any branch at a
strictly later step `j₂ > j₁`. -/
theorem PointwiseHierarchy.disjoint_branch_stepIndex (H : PointwiseHierarchy omega) {i : ℤ}
    (hi : i ≠ 0) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂)
    {t₁ t₂ : TrajectoryStepTag} (ht₁ : t₁ ≠ .stable) :
    Disjoint (H.branch t₁ (stepIndex i j₁)) (H.branch t₂ (stepIndex i j₂)) :=
  hierarchy_disjoint_branch_stepIndex H.W H.branch .stable H.branch_stable
    (fun hk ↦ H.branch_subset_prevStep hk) (fun hk ↦ H.W_subset_prevStep hk)
    (fun hk hne ↦ H.step_disjoint hk hne) hi hj₁ hj₁₂ ht₁
/-- Any non-stable branch at step `1 ≤ j ≤ i.natAbs` is disjoint from `H.W i`. -/
theorem PointwiseHierarchy.disjoint_branch_W_of_le (H : PointwiseHierarchy omega) {i : ℤ}
    (hi : i ≠ 0) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ i.natAbs) {t : TrajectoryStepTag}
    (ht : t ≠ .stable) : Disjoint (H.branch t (stepIndex i j)) (H.W i) :=
  hierarchy_disjoint_branch_W_of_le H.W H.branch .stable H.branch_stable
    (fun hk ↦ H.W_subset_prevStep hk) (fun hk hne ↦ H.step_disjoint hk hne) hi hj₁ hj₂ ht
/-- Global tree partition union: `H.W i` together with all exit sets over steps `1, ..., |i|`
recovers `omega`. -/
theorem PointwiseHierarchy.global_partition_union (H : PointwiseHierarchy omega) (i : ℤ) :
    H.W i ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      (H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j) ∪ H.D (stepIndex i j)) =
      omega := by
  refine hierarchy_global_partition_union H.W
    (fun k ↦ H.X k ∪ H.K k ∪ H.M k ∪ H.D k) H.W_zero (fun hk ↦ ?_) i
  rw [← H.step_union hk]; ext x; simp only [Set.mem_union]; tauto
/-- Global tree partition disjointness: `H.W i` is disjoint from all exit sets up to `|i|`. -/
theorem PointwiseHierarchy.global_partition_disjoint (H : PointwiseHierarchy omega) (i : ℤ) :
    Disjoint (H.W i) (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      (H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j) ∪ H.D (stepIndex i j))) := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [Set.disjoint_iUnion₂_right]; intro j hj; rw [Finset.mem_Icc] at hj
    refine (((Disjoint.union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .escaped) (by decide)).symm
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .targetCrash) (by decide)).symm).union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .moonCrash) (by decide)).symm).union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .acrobatic) (by decide)).symm)
/-- Inclusion of `H.captureSet n` in `H.W (n : ℤ)`. -/
theorem PointwiseHierarchy.captureSet_subset_W (H : PointwiseHierarchy omega) (n : ℕ) :
    H.captureSet n ⊆ H.W (n : ℤ) := by rw [H.captureSet_def]; exact Set.inter_subset_left
/-- Inclusion of `H.captureSet n` in `H.X (-1)`. -/
theorem PointwiseHierarchy.captureSet_subset_X_neg_one (H : PointwiseHierarchy omega) (n : ℕ) :
    H.captureSet n ⊆ H.X (-1) := by rw [H.captureSet_def]; exact Set.inter_subset_right
/-- Inclusion of `H.captureSet n` in `omega`. -/
theorem PointwiseHierarchy.captureSet_subset_omega (H : PointwiseHierarchy omega) (n : ℕ) :
    H.captureSet n ⊆ omega := (H.captureSet_subset_W n).trans (H.W_subset_omega (n : ℤ))
/-- Antitonicity of `H.captureSet n` with respect to revolution count `n`. -/
theorem PointwiseHierarchy.captureSet_antitone (H : PointwiseHierarchy omega) {m n : ℕ}
    (h : m ≤ n) : H.captureSet n ⊆ H.captureSet m := by
  rw [H.captureSet_def, H.captureSet_def]
  exact Set.inter_subset_inter_left (H.X (-1)) (H.W_antitone_nat h)
/-- Disjointness of `H.captureSet n` from `H.W (-1)`, `H.K (-1)`, `H.M (-1)`, and `H.D (-1)`. -/
theorem PointwiseHierarchy.disjoint_captureSet_neg_one_branches (H : PointwiseHierarchy omega)
    (n : ℕ) :
    Disjoint (H.captureSet n) (H.W (-1)) ∧ Disjoint (H.captureSet n) (H.K (-1)) ∧
      Disjoint (H.captureSet n) (H.M (-1)) ∧ Disjoint (H.captureSet n) (H.D (-1)) := by
  have hd : ∀ t : TrajectoryStepTag, t ≠ .escaped →
      Disjoint (H.captureSet n) (H.branch t (-1)) := fun t ht ↦ by
    have h0 : Disjoint (H.X (-1)) (H.branch t (-1)) := by
      rw [← H.branch_escaped (-1)]; exact H.step_disjoint (by decide) ht.symm
    exact h0.mono_left (H.captureSet_subset_X_neg_one n)
  exact ⟨hd .stable (by decide), hd .targetCrash (by decide), hd .moonCrash (by decide),
    hd .acrobatic (by decide)⟩
/-- Disjointness of `H.captureSet n` from `H.X (j : ℤ)`, `H.K (j : ℤ)`, `H.M (j : ℤ)`, and
`H.D (j : ℤ)` for all `1 ≤ j ≤ n`. -/
theorem PointwiseHierarchy.disjoint_captureSet_pos_branches (H : PointwiseHierarchy omega)
    {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    Disjoint (H.captureSet n) (H.X (j : ℤ)) ∧ Disjoint (H.captureSet n) (H.K (j : ℤ)) ∧
      Disjoint (H.captureSet n) (H.M (j : ℤ)) ∧ Disjoint (H.captureSet n) (H.D (j : ℤ)) := by
  have hd : ∀ t : TrajectoryStepTag, t ≠ .stable →
      Disjoint (H.captureSet n) (H.branch t (j : ℤ)) := fun t ht ↦ by
    have hdisj := H.disjoint_branch_W_of_le (i := (n : ℤ)) (by omega) hj1 (by simpa using hjn) ht
    rw [stepIndex_of_pos_left (by omega) j] at hdisj
    exact hdisj.symm.mono_left (H.captureSet_subset_W n)
  exact ⟨hd .escaped (by decide), hd .targetCrash (by decide), hd .moonCrash (by decide),
    hd .acrobatic (by decide)⟩

/-- Measure-theoretic capture ratio $\mathcal{R}_{\mathcal{C}}(n) = \mu(\mathcal{C}_{-1}^n) /
\mu(\Omega)$. -/
noncomputable def captureRatio {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {omega : Set α} (H : PointwiseHierarchy omega) (n : ℕ) : ℝ :=
  (μ (H.captureSet n)).toReal / (μ omega).toReal
theorem captureRatio_def {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {omega : Set α} (H : PointwiseHierarchy omega) (n : ℕ) :
    captureRatio μ H n = (μ (H.captureSet n)).toReal / (μ omega).toReal := rfl
/-- Nonnegativity of `captureRatio μ H n`. -/
theorem captureRatio_nonneg {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {omega : Set α} (H : PointwiseHierarchy omega) (n : ℕ) : 0 ≤ captureRatio μ H n :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Upper bound `captureRatio μ H n ≤ 1` assuming finite ambient measure `μ omega ≠ ⊤`. -/
theorem captureRatio_le_one {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {omega : Set α} (H : PointwiseHierarchy omega) (n : ℕ) (hfin : μ omega ≠ ⊤) :
    captureRatio μ H n ≤ 1 :=
  div_le_one_of_le₀
    (ENNReal.toReal_mono hfin (MeasureTheory.measure_mono (H.captureSet_subset_omega n)))
    ENNReal.toReal_nonneg
/-- Antitonicity of `captureRatio μ H` in the revolution count `n` under `μ omega ≠ ⊤`. -/
theorem captureRatio_antitone {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    {omega : Set α} (H : PointwiseHierarchy omega) (hfin : μ omega ≠ ⊤) {m n : ℕ}
    (h : m ≤ n) : captureRatio μ H n ≤ captureRatio μ H m := by
  have hfinm : μ (H.captureSet m) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono (H.captureSet_subset_omega m))
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono hfinm (MeasureTheory.measure_mono (H.captureSet_antitone h)))
    ENNReal.toReal_nonneg

end PointwiseTheory

/-! ### Differential-Algebra Classification Algorithm and `DAHierarchy` Structural Theory -/

section ClassificationAlgorithm

/-- Sequential priority tag assigned by `clf` at step `i`: inconsistent, target crash, moon crash,
escape, or stable. -/
noncomputable def algoStepTag {α : Type*} (clf : AlgoStepClassifier α) (i : ℤ) (x : α) :
    DAStepTag :=
  @ite _ (clf.isInconsistent i x) (Classical.propDecidable _) .inconsistent
    (@ite _ (clf.isTargetCrash i x) (Classical.propDecidable _) .targetCrash
      (@ite _ (clf.isMoonCrash i x) (Classical.propDecidable _) .moonCrash
        (@ite _ (clf.isEscaped i x) (Classical.propDecidable _) .escaped .stable)))
theorem algoStepTag_def {α : Type*} (clf : AlgoStepClassifier α) (i : ℤ) (x : α) :
    algoStepTag clf i x =
      @ite _ (clf.isInconsistent i x) (Classical.propDecidable _) .inconsistent
        (@ite _ (clf.isTargetCrash i x) (Classical.propDecidable _) .targetCrash
          (@ite _ (clf.isMoonCrash i x) (Classical.propDecidable _) .moonCrash
            (@ite _ (clf.isEscaped i x) (Classical.propDecidable _) .escaped .stable))) := rfl
private lemma algoStepTag_cases {α : Type*} (clf : AlgoStepClassifier α) (i : ℤ) (x : α) :
    (algoStepTag clf i x = .inconsistent ↔ clf.isInconsistent i x) ∧
      (algoStepTag clf i x = .targetCrash ↔ ¬ clf.isInconsistent i x ∧ clf.isTargetCrash i x) ∧
      (algoStepTag clf i x = .moonCrash ↔
        ¬ clf.isInconsistent i x ∧ ¬ clf.isTargetCrash i x ∧ clf.isMoonCrash i x) ∧
      (algoStepTag clf i x = .escaped ↔
        ¬ clf.isInconsistent i x ∧ ¬ clf.isTargetCrash i x ∧
          ¬ clf.isMoonCrash i x ∧ clf.isEscaped i x) := by
  classical
  rw [algoStepTag_def]
  by_cases hI : clf.isInconsistent i x <;> by_cases hK : clf.isTargetCrash i x <;>
    by_cases hM : clf.isMoonCrash i x <;> by_cases hX : clf.isEscaped i x <;>
    simp [hI, hK, hM, hX]

/-- Recursive weakly stable set $\hat{\mathcal{W}}_i$ retained by `clf`. -/
noncomputable def runAlgoW {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α) (i : ℤ) :
    Set α :=
  if _hi : i = 0 then omega
  else {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = .stable}
termination_by i.natAbs
decreasing_by
  rw [natAbs_prevStep_of_ne_zero _hi]; exact Nat.sub_lt (Int.natAbs_pos.mpr _hi) Nat.one_pos
private lemma select_da_eq {α : Type*} (f : DAStepTag → Set α) (t : DAStepTag) :
    DAStepTag.select (f .inconsistent) (f .stable) (f .escaped)
      (f .targetCrash) (f .moonCrash) t = f t := by cases t <;> rfl

/-- Runs the sequential differential-algebra classification loop over `omega` driven by `clf`. -/
noncomputable def runClassificationAlgo {α : Type*} (omega : Set α)
    (clf : AlgoStepClassifier α) : DAHierarchy omega where
  I i := if i = 0 then ∅
    else {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = .inconsistent}
  W := runAlgoW omega clf
  X i := if i = 0 then ∅
    else {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = .escaped}
  K i := if i = 0 then ∅
    else {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = .targetCrash}
  M i := if i = 0 then ∅
    else {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = .moonCrash}
  W_zero := by rw [runAlgoW]; simp
  step_union {i} hi := by
    ext x; simp only [Set.mem_union, hi, ↓reduceIte, Set.mem_ofPred_eq]
    have hW : x ∈ runAlgoW omega clf i ↔
        x ∈ runAlgoW omega clf (prevStep i) ∧ algoStepTag clf i x = .stable := by
      rw [runAlgoW]; simp [hi]
    rw [hW]; refine ⟨fun h ↦ by rcases h with ((((h | h) | h) | h) | h) <;> exact h.1, fun hx ↦ ?_⟩
    cases algoStepTag clf i x <;> simp [hx]
  step_disjoint {i} hi a b hab := by
    let B : DAStepTag → Set α := fun t ↦
      {x ∈ runAlgoW omega clf (prevStep i) | algoStepTag clf i x = t}
    have hW : runAlgoW omega clf i = B .stable := by rw [runAlgoW]; simp [hi]; rfl
    have hE : ∀ t, t ≠ .stable → (if i = 0 then ∅ else B t) = B t := fun _ _ ↦ by simp [hi]
    dsimp only; rw [hE .inconsistent (by decide), hW, hE .escaped (by decide),
      hE .targetCrash (by decide), hE .moonCrash (by decide),
      select_da_eq B a, select_da_eq B b, Set.disjoint_left]
    intro x hxa hxb; exact absurd (hxa.2.symm.trans hxb.2) hab
@[simp, grind =] theorem runClassificationAlgo_W_zero {α : Type*} (omega : Set α)
    (clf : AlgoStepClassifier α) : (runClassificationAlgo omega clf).W 0 = omega :=
  (runClassificationAlgo omega clf).W_zero
private lemma mem_algo_branch {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) {tag : DAStepTag} (ht : tag ≠ .stable) (x : α) :
    x ∈ (runClassificationAlgo omega clf).branch tag i ↔
      x ∈ runAlgoW omega clf (prevStep i) ∧ algoStepTag clf i x = tag := by
  cases tag <;> try exact absurd rfl ht
  all_goals exact show (x ∈ if i = 0 then ∅ else _) ↔ _ by simp [hi]
/-- Sequential inconsistent-domain extraction equation for `runClassificationAlgo`. -/
theorem runClassificationAlgo_I_eq {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) :
    (runClassificationAlgo omega clf).I i =
      {x ∈ (runClassificationAlgo omega clf).W (prevStep i) | clf.isInconsistent i x} := by
  ext x; rw [← DAHierarchy.branch_inconsistent, mem_algo_branch omega clf hi (by decide),
    (algoStepTag_cases clf i x).1]; rfl
/-- Sequential target-crash extraction equation for `runClassificationAlgo`. -/
theorem runClassificationAlgo_K_eq {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) :
    (runClassificationAlgo omega clf).K i =
      {x ∈ (runClassificationAlgo omega clf).W (prevStep i) \
        (runClassificationAlgo omega clf).I i | clf.isTargetCrash i x} := by
  ext x; rw [← DAHierarchy.branch_targetCrash, mem_algo_branch omega clf hi (by decide),
    (algoStepTag_cases clf i x).2.1]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, runClassificationAlgo_I_eq omega clf hi]
  exact ⟨fun ⟨hx, hnI, hK⟩ ↦ ⟨⟨hx, fun ⟨_, hI⟩ ↦ hnI hI⟩, hK⟩,
    fun ⟨⟨hx, hnI⟩, hK⟩ ↦ ⟨hx, fun hI ↦ hnI ⟨hx, hI⟩, hK⟩⟩
/-- Sequential moon-crash extraction equation for `runClassificationAlgo`. -/
theorem runClassificationAlgo_M_eq {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) :
    (runClassificationAlgo omega clf).M i =
      {x ∈ (runClassificationAlgo omega clf).W (prevStep i) \
        ((runClassificationAlgo omega clf).I i ∪ (runClassificationAlgo omega clf).K i) |
        clf.isMoonCrash i x} := by
  ext x; rw [← DAHierarchy.branch_moonCrash, mem_algo_branch omega clf hi (by decide),
    (algoStepTag_cases clf i x).2.2.1]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,
    runClassificationAlgo_I_eq omega clf hi, runClassificationAlgo_K_eq omega clf hi]
  refine ⟨fun ⟨hx, hnI, hnK, hM⟩ ↦ ⟨⟨hx, fun h ↦ h.elim (fun ⟨_, hI⟩ ↦ hnI hI)
    (fun ⟨_, hK⟩ ↦ hnK hK)⟩, hM⟩, fun ⟨⟨hx, hnot⟩, hM⟩ ↦ ⟨hx, fun hI ↦ hnot (Or.inl ⟨hx, hI⟩),
    fun hK ↦ hnot (Or.inr ⟨⟨hx, fun ⟨_, hI⟩ ↦ hnot (Or.inl ⟨hx, hI⟩)⟩, hK⟩), hM⟩⟩
/-- Sequential escape extraction equation for `runClassificationAlgo`. -/
theorem runClassificationAlgo_X_eq {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) :
    (runClassificationAlgo omega clf).X i =
      {x ∈ (runClassificationAlgo omega clf).W (prevStep i) \
        ((runClassificationAlgo omega clf).I i ∪ (runClassificationAlgo omega clf).K i ∪
          (runClassificationAlgo omega clf).M i) | clf.isEscaped i x} := by
  ext x; rw [← DAHierarchy.branch_escaped, mem_algo_branch omega clf hi (by decide),
    (algoStepTag_cases clf i x).2.2.2]
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,
    runClassificationAlgo_I_eq omega clf hi, runClassificationAlgo_K_eq omega clf hi,
    runClassificationAlgo_M_eq omega clf hi]
  refine ⟨fun ⟨hx, hnI, hnK, hnM, hX⟩ ↦ ⟨⟨hx, fun h ↦ by
    rcases h with ((⟨_, hI⟩ | ⟨_, hK⟩) | ⟨_, hM⟩) <;> [exact hnI hI; exact hnK hK; exact hnM hM]⟩,
    hX⟩, fun ⟨⟨hx, hnot⟩, hX⟩ ↦ ?_⟩
  have hnI : ¬ clf.isInconsistent i x := fun hI ↦ hnot (Or.inl (Or.inl ⟨hx, hI⟩))
  have hnK : ¬ clf.isTargetCrash i x := fun hK ↦
    hnot (Or.inl (Or.inr ⟨⟨hx, fun ⟨_, hI⟩ ↦ hnI hI⟩, hK⟩))
  have hnM : ¬ clf.isMoonCrash i x := fun hM ↦
    hnot (Or.inr ⟨⟨hx, fun h ↦ h.elim (fun ⟨_, hI⟩ ↦ hnI hI) (fun ⟨_, hK⟩ ↦ hnK hK)⟩, hM⟩)
  exact ⟨hx, hnI, hnK, hnM, hX⟩
/-- Sequential remaining weakly stable set equation for `runClassificationAlgo`. -/
theorem runClassificationAlgo_W_eq {α : Type*} (omega : Set α) (clf : AlgoStepClassifier α)
    {i : ℤ} (hi : i ≠ 0) :
    (runClassificationAlgo omega clf).W i =
      (runClassificationAlgo omega clf).W (prevStep i) \
        ((runClassificationAlgo omega clf).I i ∪ (runClassificationAlgo omega clf).K i ∪
          (runClassificationAlgo omega clf).M i ∪ (runClassificationAlgo omega clf).X i) := by
  ext x
  have hu := Set.ext_iff.mp ((runClassificationAlgo omega clf).step_union hi) x
  have hd := (runClassificationAlgo omega clf).step_disjoint hi
  simp only [Set.mem_union, Set.mem_sdiff] at hu ⊢
  refine ⟨fun hx ↦ ⟨hu.mp (Or.inl (Or.inl (Or.inl (Or.inr hx)))), fun h ↦ ?_⟩,
    fun ⟨hprev, hnot⟩ ↦ ?_⟩
  · rcases h with (((hI | hK) | hM) | hX)
    · exact Set.disjoint_left.mp (hd (by decide : DAStepTag.stable ≠ .inconsistent)) hx hI
    · exact Set.disjoint_left.mp (hd (by decide : DAStepTag.stable ≠ .targetCrash)) hx hK
    · exact Set.disjoint_left.mp (hd (by decide : DAStepTag.stable ≠ .moonCrash)) hx hM
    · exact Set.disjoint_left.mp (hd (by decide : DAStepTag.stable ≠ .escaped)) hx hX
  · rcases hu.mpr hprev with (((hI | hW) | hX) | hK) | hM <;> tauto

/-- Truncates a `DAHierarchy` at maximum period horizon `nMax`. -/
def truncateDAHierarchy {α : Type*} {omega : Set α} (H : DAHierarchy omega) (nMax : ℕ) :
    DAHierarchy omega where
  I i := if i.natAbs ≤ nMax then H.I i else ∅
  W i := if i.natAbs ≤ nMax then H.W i else H.W (stepIndex i nMax)
  X i := if i.natAbs ≤ nMax then H.X i else ∅
  K i := if i.natAbs ≤ nMax then H.K i else ∅
  M i := if i.natAbs ≤ nMax then H.M i else ∅
  W_zero := by simp [H.W_zero]
  step_union {i} hi := by
    by_cases hle : i.natAbs ≤ nMax
    · have hprev : (prevStep i).natAbs ≤ nMax := by rw [natAbs_prevStep_of_ne_zero hi]; omega
      simp only [hle, ↓reduceIte, hprev]; exact H.step_union hi
    · simp only [hle, ↓reduceIte, Set.empty_union, Set.union_empty]
      by_cases heq : i.natAbs = nMax + 1
      · have hprev : (prevStep i).natAbs ≤ nMax := by rw [natAbs_prevStep_of_ne_zero hi]; omega
        simp only [hprev, ↓reduceIte]; rw [prevStep_eq_stepIndex hi, heq, Nat.add_sub_cancel]
      · have hprev_gt : ¬ (prevStep i).natAbs ≤ nMax := by
          rw [natAbs_prevStep_of_ne_zero hi]; omega
        simp only [hprev_gt, ↓reduceIte]; rw [stepIndex_prevStep (by omega)]
  step_disjoint {i} hi a b hab := by
    by_cases hle : i.natAbs ≤ nMax
    · have hds := H.step_disjoint hi hab
      cases a <;> cases b <;> simpa [hle] using hds
    · cases a <;> cases b <;> try exact absurd rfl hab
      all_goals simp only [hle, ↓reduceIte]
      all_goals first | exact disjoint_bot_left | exact disjoint_bot_right
@[simp, grind =] theorem truncateDAHierarchy_W_zero {α : Type*} {omega : Set α}
    (H : DAHierarchy omega) (nMax : ℕ) : (truncateDAHierarchy H nMax).W 0 = omega :=
  (truncateDAHierarchy H nMax).W_zero
/-- Inside the horizon `i.natAbs ≤ nMax`, `truncateDAHierarchy H nMax` agrees with `H`. -/
theorem truncateDAHierarchy_branch_of_le {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    {nMax : ℕ} {i : ℤ} (hle : i.natAbs ≤ nMax) (tag : DAStepTag) :
    (truncateDAHierarchy H nMax).branch tag i = H.branch tag i := by
  cases tag <;> exact show (if i.natAbs ≤ nMax then _ else _) = _ by simp [hle]
/-- Beyond `nMax ≤ i.natAbs`, `truncateDAHierarchy` stabilizes `W` at `H.W (stepIndex i nMax)`. -/
theorem truncateDAHierarchy_W_stabilize {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    {nMax : ℕ} {i : ℤ} (hge : nMax ≤ i.natAbs) :
    (truncateDAHierarchy H nMax).W i = H.W (stepIndex i nMax) := by
  by_cases hle : i.natAbs ≤ nMax
  · have heq : i.natAbs = nMax := le_antisymm hle hge
    by_cases hi : i = 0
    · subst hi; obtain rfl : nMax = 0 := Nat.eq_zero_of_le_zero hge; simp [truncateDAHierarchy]
    · have h0 : (truncateDAHierarchy H nMax).W i = H.W i := by
        change (if i.natAbs ≤ nMax then H.W i else _) = H.W i; simp [hle]
      rw [h0, ← heq, stepIndex_natAbs_of_ne_zero hi]
  · exact show (if i.natAbs ≤ nMax then H.W i else _) = _ by simp [hle]
/-- Beyond `nMax < i.natAbs`, every non-stable branch of `truncateDAHierarchy H nMax` is empty. -/
theorem truncateDAHierarchy_branch_of_lt {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    {nMax : ℕ} {i : ℤ} (hlt : nMax < i.natAbs) {tag : DAStepTag} (ht : tag ≠ .stable) :
    (truncateDAHierarchy H nMax).branch tag i = ∅ := by
  have hnot : ¬ i.natAbs ≤ nMax := by omega
  cases tag <;> try exact absurd rfl ht
  all_goals exact show (if i.natAbs ≤ nMax then _ else ∅) = ∅ by simp [hnot]
/-- Beyond `nMax ≤ i.natAbs`, the consistent domain of `truncateDAHierarchy H nMax` stabilizes at
`H.consistentDomain (stepIndex i nMax)`. -/
theorem truncateDAHierarchy_consistentDomain_stabilize {α : Type*} {omega : Set α}
    (H : DAHierarchy omega) {nMax : ℕ} {i : ℤ} (hge : nMax ≤ i.natAbs) :
    (truncateDAHierarchy H nMax).consistentDomain i = H.consistentDomain (stepIndex i nMax) := by
  ext x; rw [DAHierarchy.mem_consistentDomain_iff, DAHierarchy.mem_consistentDomain_iff]
  by_cases hi : i = 0
  · subst hi; obtain rfl : nMax = 0 := Nat.eq_zero_of_le_zero hge
    simp only [stepIndex_zero_right, Int.natAbs_zero]
    exact ⟨fun ⟨hx, _⟩ ↦ ⟨hx, fun _ h1 h2 ↦ by omega⟩, fun ⟨hx, _⟩ ↦ ⟨hx, fun _ h1 h2 ↦ by omega⟩⟩
  · by_cases hn0 : nMax = 0
    · subst hn0; simp only [stepIndex_zero_right, Int.natAbs_zero]
      refine ⟨fun hx ↦ ⟨hx.1, fun j hj1 hj2 ↦ by omega⟩, fun hx ↦ ⟨hx.1, fun j hj1 _ hmem ↦ ?_⟩⟩
      have he := truncateDAHierarchy_branch_of_lt H (nMax := 0)
        (by rw [natAbs_stepIndex hi j]; omega) (tag := .inconsistent) (by decide)
      rw [DAHierarchy.branch_inconsistent] at he; rw [he] at hmem; exact hmem
    · have hpos : 0 < nMax := Nat.pos_of_ne_zero hn0
      have hsub_abs : (stepIndex i nMax).natAbs = nMax := natAbs_stepIndex hi nMax
      have hsign : ∀ j : ℕ, stepIndex (stepIndex i nMax) j = stepIndex i j := fun j ↦ by
        rw [stepIndex_def, intSign_stepIndex_of_pos hpos, ← stepIndex_def]
      refine ⟨fun ⟨hx, hall⟩ ↦ ⟨hx, fun j hj1 hj2 hmem ↦ ?_⟩,
        fun ⟨hx, hall⟩ ↦ ⟨hx, fun j hj1 _ hmem ↦ ?_⟩⟩
      · rw [hsub_abs] at hj2; rw [hsign j] at hmem
        have hb := truncateDAHierarchy_branch_of_le H (nMax := nMax) (i := stepIndex i j)
          (by rw [natAbs_stepIndex hi j]; exact hj2) .inconsistent
        rw [DAHierarchy.branch_inconsistent, DAHierarchy.branch_inconsistent] at hb
        exact hall j hj1 (hj2.trans hge) (hb ▸ hmem)
      · by_cases hjle : j ≤ nMax
        · have hb := truncateDAHierarchy_branch_of_le H (nMax := nMax) (i := stepIndex i j)
            (by rw [natAbs_stepIndex hi j]; exact hjle) .inconsistent
          rw [DAHierarchy.branch_inconsistent, DAHierarchy.branch_inconsistent] at hb
          rw [hb, ← hsign j] at hmem; exact hall j hj1 (by rw [hsub_abs]; exact hjle) hmem
        · have he := truncateDAHierarchy_branch_of_lt H (nMax := nMax)
            (by rw [natAbs_stepIndex hi j]; omega) (tag := .inconsistent) (by decide)
          rw [DAHierarchy.branch_inconsistent] at he; rw [he] at hmem; exact hmem
/-- Inside a horizon `1 ≤ nMax` and `n ≤ nMax`, truncation preserves the capture set. -/
theorem truncateDAHierarchy_captureSet_of_le {α : Type*} {omega : Set α}
    (H : DAHierarchy omega) {nMax n : ℕ} (hnMax : 1 ≤ nMax) (hn : n ≤ nMax) :
    (truncateDAHierarchy H nMax).captureSet n = H.captureSet n := by
  ext x; rw [DAHierarchy.mem_captureSet_iff, DAHierarchy.mem_captureSet_iff]
  have hW := truncateDAHierarchy_branch_of_le H (i := (n : ℤ)) (by simpa using hn) .stable
  have hX := truncateDAHierarchy_branch_of_le H (i := (-1 : ℤ)) (by simpa using hnMax) .escaped
  rw [DAHierarchy.branch_stable, DAHierarchy.branch_stable] at hW
  rw [DAHierarchy.branch_escaped, DAHierarchy.branch_escaped] at hX; rw [hW, hX]

/-- Concrete Mars differential-algebra hierarchy generated by running `runClassificationAlgo` on
`marsPeriapsisCrown` with `marsCrownStepClassifier`. -/
noncomputable def marsAlgoDAHierarchy : DAHierarchy marsPeriapsisCrown :=
  runClassificationAlgo marsPeriapsisCrown marsCrownStepClassifier
theorem marsAlgoDAHierarchy_def :
    marsAlgoDAHierarchy = runClassificationAlgo marsPeriapsisCrown marsCrownStepClassifier := rfl
private lemma marsCrown_isInconsistent (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isInconsistent i p = (p.1 < marsRadiusKm + 200 ∧ i.natAbs = 1) := rfl
private lemma marsCrown_isTargetCrash (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isTargetCrash i p = (p.1 ≤ marsRadiusKm) := rfl
private lemma marsCrown_isMoonCrash (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isMoonCrash i p = (|p.1 - 9376| ≤ 12 ∧ i.natAbs = 1) := rfl
private lemma marsCrown_isEscaped (i : ℤ) (p : ℝ × ℝ) :
    marsCrownStepClassifier.isEscaped i p = (i = -1 ∧ 12000 < p.1) := rfl
/-- Nonemptiness of `I 1`, `M 1`, and `captureSet 6` in `marsAlgoDAHierarchy`. -/
theorem marsAlgoDAHierarchy_nonempty_witnesses :
    (marsAlgoDAHierarchy.I 1).Nonempty ∧ (marsAlgoDAHierarchy.M 1).Nonempty ∧
      (marsAlgoDAHierarchy.captureSet 6).Nonempty := by
  have hc3500 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 3500) (by norm_num)
  have hc9376 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 9376) (by norm_num)
  have hc15000 := mem_marsPeriapsisCrown_of_bounds (by norm_num : (3496 : ℝ) ≤ 15000) (by norm_num)
  refine ⟨⟨(3500, 0), ?_⟩, ⟨(9376, 0), ?_⟩, ⟨(15000, 0), ?_⟩⟩
  · rw [marsAlgoDAHierarchy_def, runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
      prevStep_of_pos one_pos, sub_self, runClassificationAlgo_W_zero, Set.mem_ofPred_eq,
      marsCrown_isInconsistent, marsRadiusKm_def]
    exact ⟨hc3500, by norm_num⟩
  · rw [marsAlgoDAHierarchy_def, runClassificationAlgo_M_eq _ _ (by decide : (1 : ℤ) ≠ 0),
      runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
      runClassificationAlgo_K_eq _ _ (by decide : (1 : ℤ) ≠ 0),
      runClassificationAlgo_I_eq _ _ (by decide : (1 : ℤ) ≠ 0),
      prevStep_of_pos one_pos, sub_self, runClassificationAlgo_W_zero]
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,
      marsCrown_isInconsistent, marsCrown_isTargetCrash, marsCrown_isMoonCrash, marsRadiusKm_def]
    refine ⟨⟨hc9376, fun h ↦ ?_⟩, by norm_num⟩
    rcases h with ⟨_, hI⟩ | ⟨_, hK⟩ <;> [norm_num at hI; norm_num at hK]
  · rw [marsAlgoDAHierarchy_def, DAHierarchy.mem_captureSet_iff]
    have hW_nat : ∀ k : ℕ, (15000, 0) ∈ (runClassificationAlgo marsPeriapsisCrown
        marsCrownStepClassifier).W (k : ℤ) := fun k ↦ by
      induction k with
      | zero => simp [hc15000]
      | succ k ih =>
        rw [runClassificationAlgo_W_eq _ _ (by omega : ((k + 1 : ℕ) : ℤ) ≠ 0),
          prevStep_of_pos (by omega), show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
          runClassificationAlgo_I_eq _ _ (by omega), runClassificationAlgo_K_eq _ _ (by omega),
          runClassificationAlgo_M_eq _ _ (by omega), runClassificationAlgo_X_eq _ _ (by omega)]
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, marsCrown_isInconsistent,
          marsCrown_isTargetCrash, marsCrown_isMoonCrash, marsCrown_isEscaped, marsRadiusKm_def]
        refine ⟨ih, fun h ↦ ?_⟩
        rcases h with (((⟨_, hI⟩ | ⟨_, hK⟩) | ⟨_, hM⟩) | ⟨_, hX⟩) <;>
          [norm_num at hI; norm_num at hK; norm_num [abs_of_nonneg] at hM; omega]
    refine ⟨hW_nat 6, ?_⟩
    rw [runClassificationAlgo_X_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
      runClassificationAlgo_I_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
      runClassificationAlgo_K_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
      runClassificationAlgo_M_eq _ _ (by decide : (-1 : ℤ) ≠ 0),
      prevStep_of_neg (by decide), neg_add_cancel, runClassificationAlgo_W_zero]
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union, marsCrown_isInconsistent,
      marsCrown_isTargetCrash, marsCrown_isMoonCrash, marsCrown_isEscaped, marsRadiusKm_def]
    refine ⟨⟨hc15000, fun h ↦ ?_⟩, by norm_num⟩
    rcases h with (⟨_, hI⟩ | ⟨_, hK⟩) | ⟨_, hM⟩ <;>
      [norm_num at hI; norm_num at hK; norm_num [abs_of_nonneg] at hM]

end ClassificationAlgorithm

section DATheory

variable {α : Type*} {omega : Set α}

/-- Every DA branch of `H` at a nonzero step `i` is a subset of `H.W (prevStep i)`. -/
theorem DAHierarchy.branch_subset_prevStep (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0)
    (tag : DAStepTag) : H.branch tag i ⊆ H.W (prevStep i) := by
  rw [← H.step_union hi]; cases tag <;> intro x hx <;> simp at hx <;> simp [hx]
/-- At any nonzero step `i`, `H.W i` is a subset of `H.W (prevStep i)`. -/
theorem DAHierarchy.W_subset_prevStep (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    H.W i ⊆ H.W (prevStep i) := H.branch_stable i ▸ H.branch_subset_prevStep hi .stable
/-- Advancing one step from any nonzero `i` shrinks `H.W`: `H.W (nextStep i) ⊆ H.W i`. -/
theorem DAHierarchy.W_nextStep_subset (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    H.W (nextStep i) ⊆ H.W i := by
  have hsub := H.W_subset_prevStep (nextStep_ne_zero hi)
  rwa [prevStep_nextStep_of_ne_zero hi] at hsub
/-- Every consistent weakly stable set `H.W i` is contained in `omega`. -/
theorem DAHierarchy.W_subset_omega (H : DAHierarchy omega) (i : ℤ) : H.W i ⊆ omega :=
  hierarchy_W_subset_omega H.W H.W_zero (fun hi ↦ H.W_subset_prevStep hi) i
/-- Every DA branch `H.branch tag i` at a nonzero step `i` is contained in `omega`. -/
theorem DAHierarchy.branch_subset_omega (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0)
    (tag : DAStepTag) : H.branch tag i ⊆ omega :=
  (H.branch_subset_prevStep hi tag).trans (H.W_subset_omega (prevStep i))
/-- Forward-time antitonicity of `H.W`: `m ≤ n → H.W (n : ℤ) ⊆ H.W (m : ℤ)`. -/
theorem DAHierarchy.W_antitone_nat (H : DAHierarchy omega) {m n : ℕ} (h : m ≤ n) :
    H.W (n : ℤ) ⊆ H.W (m : ℤ) :=
  hierarchy_W_antitone_dir H.W (fun hk ↦ H.W_subset_prevStep hk) false h
/-- Backward-time antitonicity of `H.W`: `m ≤ n → H.W (-(n : ℤ)) ⊆ H.W (-(m : ℤ))`. -/
theorem DAHierarchy.W_antitone_neg_nat (H : DAHierarchy omega) {m n : ℕ} (h : m ≤ n) :
    H.W (-(n : ℤ)) ⊆ H.W (-(m : ℤ)) :=
  hierarchy_W_antitone_dir H.W (fun hk ↦ H.W_subset_prevStep hk) true h
/-- Cross-step disjointness between any non-stable DA branch at step `j₁` and any DA branch at a
strictly later step `j₂ > j₁`. -/
theorem DAHierarchy.disjoint_branch_stepIndex (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂) {t₁ t₂ : DAStepTag} (ht₁ : t₁ ≠ .stable) :
    Disjoint (H.branch t₁ (stepIndex i j₁)) (H.branch t₂ (stepIndex i j₂)) :=
  hierarchy_disjoint_branch_stepIndex H.W H.branch .stable H.branch_stable
    (fun hk ↦ H.branch_subset_prevStep hk) (fun hk ↦ H.W_subset_prevStep hk)
    (fun hk hne ↦ H.step_disjoint hk hne) hi hj₁ hj₁₂ ht₁
/-- Pairwise disjointness of `H.I (stepIndex i j)` across distinct steps `1 ≤ j₁ < j₂`. -/
theorem DAHierarchy.disjoint_I_stepIndex (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0)
    {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₁₂ : j₁ < j₂) :
    Disjoint (H.I (stepIndex i j₁)) (H.I (stepIndex i j₂)) := by
  simpa using H.disjoint_branch_stepIndex hi hj₁ hj₁₂ (t₁ := .inconsistent)
    (t₂ := .inconsistent) (by decide)
/-- Any non-stable DA branch at step `1 ≤ j ≤ i.natAbs` is disjoint from `H.W i`. -/
theorem DAHierarchy.disjoint_branch_W_of_le (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0)
    {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ i.natAbs) {t : DAStepTag} (ht : t ≠ .stable) :
    Disjoint (H.branch t (stepIndex i j)) (H.W i) :=
  hierarchy_disjoint_branch_W_of_le H.W H.branch .stable H.branch_stable
    (fun hk ↦ H.W_subset_prevStep hk) (fun hk hne ↦ H.step_disjoint hk hne) hi hj₁ hj₂ ht
/-- Global decomposition of `omega` into `H.W i` and all inconsistent and consistent exit branches
over steps `1, ..., |i|`. -/
theorem DAHierarchy.global_partition_union (H : DAHierarchy omega) (i : ℤ) :
    H.W i ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      (H.I (stepIndex i j) ∪ H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j)) =
      omega := by
  refine hierarchy_global_partition_union H.W
    (fun k ↦ H.I k ∪ H.X k ∪ H.K k ∪ H.M k) H.W_zero (fun hk ↦ ?_) i
  rw [← H.step_union hk]; ext x; simp only [Set.mem_union]; tauto
/-- Disjointness of `H.W i` from all inconsistent and consistent exit branches up to `|i|`. -/
theorem DAHierarchy.global_partition_disjoint (H : DAHierarchy omega) (i : ℤ) :
    Disjoint (H.W i) (⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      (H.I (stepIndex i j) ∪ H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j))) := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [Set.disjoint_iUnion₂_right]; intro j hj; rw [Finset.mem_Icc] at hj
    refine (((Disjoint.union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .inconsistent) (by decide)).symm
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .escaped) (by decide)).symm).union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .targetCrash) (by decide)).symm).union_right
      (H.disjoint_branch_W_of_le hi hj.1 hj.2 (t := .moonCrash) (by decide)).symm)
private lemma disjoint_I_consistent_branch {α : Type*} {omega : Set α} (H : DAHierarchy omega)
    {i : ℤ} (hi : i ≠ 0) {k j : ℕ} (hk1 : 1 ≤ k) (hj1 : 1 ≤ j)
    {t : DAStepTag} (htI : t ≠ .inconsistent) (htW : t ≠ .stable) :
    Disjoint (H.I (stepIndex i k)) (H.branch t (stepIndex i j)) := by
  rw [← H.branch_inconsistent (stepIndex i k)]
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · exact H.disjoint_branch_stepIndex hi hk1 hlt (by decide)
  · exact H.step_disjoint (stepIndex_ne_zero hi (by omega)) htI.symm
  · exact (H.disjoint_branch_stepIndex hi hj1 hgt htW).symm
/-- Exact consistent-domain decomposition: `H.consistentDomain i` equals `H.W i` united with all
consistent exit branches `X`, `K`, `M` over steps `1, ..., |i|`. -/
theorem DAHierarchy.consistentDomain_eq_union (H : DAHierarchy omega) (i : ℤ) :
    H.consistentDomain i = H.W i ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
      (H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j)) := by
  by_cases hi : i = 0
  · subst hi; simp [H.W_zero]
  · ext x; rw [H.mem_consistentDomain_iff]
    constructor
    · rintro ⟨hx, hnotI⟩
      have hx' : x ∈ H.W i ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) i.natAbs,
          (H.I (stepIndex i j) ∪ H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪
            H.M (stepIndex i j)) := by rwa [H.global_partition_union i]
      rcases hx' with hW | hU
      · exact Set.mem_union_left _ hW
      · rw [Set.mem_iUnion₂] at hU; rcases hU with ⟨j, hj, hmem⟩; rw [Finset.mem_Icc] at hj
        rcases hmem with ((hI | hX) | hK) | hM
        · exact absurd hI (hnotI j hj.1 hj.2)
        · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr hj,
            Or.inl (Or.inl hX)⟩)
        · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr hj,
            Or.inl (Or.inr hK)⟩)
        · exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr hj, Or.inr hM⟩)
    · rintro (hW | hU)
      · exact ⟨H.W_subset_omega i hW, fun k hk1 hk2 hI ↦ Set.disjoint_left.mp
          (H.disjoint_branch_W_of_le hi hk1 hk2 (t := .inconsistent) (by decide)) hI hW⟩
      · rw [Set.mem_iUnion₂] at hU; rcases hU with ⟨j, hj, hmem⟩; rw [Finset.mem_Icc] at hj
        have hne := stepIndex_ne_zero hi (by omega : 0 < j)
        have hsub : H.X (stepIndex i j) ∪ H.K (stepIndex i j) ∪ H.M (stepIndex i j) ⊆ omega :=
          Set.union_subset (Set.union_subset (H.branch_subset_omega hne .escaped)
            (H.branch_subset_omega hne .targetCrash)) (H.branch_subset_omega hne .moonCrash)
        refine ⟨hsub hmem, fun k hk1 _ hI ↦ ?_⟩
        rcases hmem with (hX | hK) | hM
        · exact Set.disjoint_left.mp (disjoint_I_consistent_branch H hi hk1 hj.1
            (t := .escaped) (by decide) (by decide)) hI hX
        · exact Set.disjoint_left.mp (disjoint_I_consistent_branch H hi hk1 hj.1
            (t := .targetCrash) (by decide) (by decide)) hI hK
        · exact Set.disjoint_left.mp (disjoint_I_consistent_branch H hi hk1 hj.1
            (t := .moonCrash) (by decide) (by decide)) hI hM
private lemma consistentDomain_unit (H : DAHierarchy omega) {i : ℤ} (habs : i.natAbs = 1)
    (hstep : stepIndex i 1 = i) : H.consistentDomain i = omega \ H.I i := by
  ext x; rw [H.mem_consistentDomain_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨hx, hnot⟩; have h0 := hnot 1 le_rfl (by omega); rw [hstep] at h0; exact ⟨hx, h0⟩
  · rintro ⟨hx, hn⟩; refine ⟨hx, fun j hj1 hj2 ↦ ?_⟩
    rw [habs] at hj2; have hj : j = 1 := by omega
    subst hj; rwa [hstep]
/-- One-step forward consistent domain identity `H.consistentDomain 1 = omega \ H.I 1`. -/
theorem DAHierarchy.consistentDomain_one (H : DAHierarchy omega) :
    H.consistentDomain 1 = omega \ H.I 1 :=
  consistentDomain_unit H rfl (stepIndex_natAbs_of_ne_zero (by decide))
/-- One-step backward consistent domain identity `H.consistentDomain (-1) = omega \ H.I (-1)`. -/
theorem DAHierarchy.consistentDomain_neg_one (H : DAHierarchy omega) :
    H.consistentDomain (-1) = omega \ H.I (-1) :=
  consistentDomain_unit H (by decide) (stepIndex_natAbs_of_ne_zero (by decide))
/-- Recursive step relation for `H.consistentDomain`: advancing from nonzero `i` to `nextStep i`
removes `H.I (nextStep i)`. -/
theorem DAHierarchy.consistentDomain_nextStep (H : DAHierarchy omega) {i : ℤ} (hi : i ≠ 0) :
    H.consistentDomain (nextStep i) = H.consistentDomain i \ H.I (nextStep i) := by
  have hne := nextStep_ne_zero hi
  ext x; rw [Set.mem_sdiff, H.mem_consistentDomain_iff, H.mem_consistentDomain_iff,
    natAbs_nextStep_of_ne_zero hi]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨⟨hx, fun j hj1 hj2 ↦ by rw [← stepIndex_nextStep hi j]; exact hall j hj1 (by omega)⟩,
      ?_⟩
    have hst := hall (i.natAbs + 1) (by omega) le_rfl
    rwa [← natAbs_nextStep_of_ne_zero hi, stepIndex_natAbs_of_ne_zero hne] at hst
  · rintro ⟨⟨hx, hall⟩, hn⟩
    refine ⟨hx, fun j hj1 hj2 ↦ ?_⟩
    rcases eq_or_lt_of_le hj2 with rfl | hlt
    · rwa [← natAbs_nextStep_of_ne_zero hi, stepIndex_natAbs_of_ne_zero hne]
    · rw [stepIndex_nextStep hi j]; exact hall j hj1 (by omega)
/-- Advancing `nextStep i` shrinks the consistent domain. -/
theorem DAHierarchy.consistentDomain_nextStep_subset (H : DAHierarchy omega) (i : ℤ) :
    H.consistentDomain (nextStep i) ⊆ H.consistentDomain i := by
  by_cases hi : i = 0
  · subst hi; simp
  · rw [H.consistentDomain_nextStep hi]; exact Set.sdiff_subset
/-- Every consistent domain is contained in `omega`. -/
theorem DAHierarchy.consistentDomain_subset_omega (H : DAHierarchy omega) (i : ℤ) :
    H.consistentDomain i ⊆ omega := by rw [H.consistentDomain_def]; exact Set.sdiff_subset
/-- Every consistent weakly stable set `H.W i` is contained in `H.consistentDomain i`. -/
theorem DAHierarchy.W_subset_consistentDomain (H : DAHierarchy omega) (i : ℤ) :
    H.W i ⊆ H.consistentDomain i := by
  rw [H.consistentDomain_eq_union i]; exact Set.subset_union_left
/-- Antitonicity of `H.captureSet n` in the period count `n`. -/
theorem DAHierarchy.captureSet_antitone (H : DAHierarchy omega) {m n : ℕ} (h : m ≤ n) :
    H.captureSet n ⊆ H.captureSet m := by
  rw [H.captureSet_def, H.captureSet_def]
  exact Set.inter_subset_inter_left (H.X (-1)) (H.W_antitone_nat h)
/-- Every differential-algebra capture set `H.captureSet n` lies inside
`H.consistentDomain (n : ℤ) ∩ H.consistentDomain (-1)`. -/
theorem DAHierarchy.captureSet_subset_consistentDomain (H : DAHierarchy omega) (n : ℕ) :
    H.captureSet n ⊆ H.consistentDomain (n : ℤ) ∩ H.consistentDomain (-1) := by
  rw [H.captureSet_def]
  refine Set.subset_inter (Set.inter_subset_left.trans (H.W_subset_consistentDomain (n : ℤ)))
    (Set.inter_subset_right.trans ?_)
  rw [H.consistentDomain_eq_union (-1)]
  intro x hx
  have hx' : x ∈ H.X (stepIndex (-1) 1) := by
    have h1 : stepIndex (-1) 1 = -1 := stepIndex_natAbs_of_ne_zero (by decide)
    rwa [h1]
  exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨1, by simp, Or.inl (Or.inl hx')⟩)

end DATheory

/-! ### Simplified Multi-Revolution Mapping Unions -/

section SimplifiedMappings

/-- Simplified cumulative union $\mathcal{A} = \bigcup_{j=1}^n \mathcal{A}_j$ across forward steps
$1 \le j \le n$. -/
def simplifiedUnion {α : Type*} (A : ℤ → Set α) (n : ℕ) : Set α :=
  ⋃ j ∈ Finset.Icc (1 : ℕ) n, A (j : ℤ)
theorem simplifiedUnion_def {α : Type*} (A : ℤ → Set α) (n : ℕ) :
    simplifiedUnion A n = ⋃ j ∈ Finset.Icc (1 : ℕ) n, A (j : ℤ) := rfl
@[simp, grind =] theorem mem_simplifiedUnion_iff {α : Type*} {A : ℤ → Set α} {n : ℕ} {x : α} :
    x ∈ simplifiedUnion A n ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ x ∈ A (j : ℤ) := by
  simp [simplifiedUnion_def, and_assoc]
@[simp, grind =] theorem simplifiedUnion_zero {α : Type*} (A : ℤ → Set α) :
    simplifiedUnion A 0 = ∅ := by ext x; simp

private lemma hierarchy_simplifiedUnion_pairwise {α τ : Type*} [DecidableEq τ] (W : ℤ → Set α)
    (B : τ → ℤ → Set α) (S : τ → Set α) (st : τ) (n : ℕ)
    (hS : ∀ t, S t = if t = st then W (n : ℤ) else simplifiedUnion (B t) n)
    (hWdisj : ∀ {i : ℤ} {j : ℕ} {t : τ}, i ≠ 0 → 1 ≤ j → j ≤ i.natAbs → t ≠ st →
      Disjoint (B t (stepIndex i j)) (W i))
    (hstep : ∀ {i : ℤ} {a b : τ}, i ≠ 0 → a ≠ b → Disjoint (B a i) (B b i))
    (hcross : ∀ {i : ℤ} {j₁ j₂ : ℕ} {t₁ t₂ : τ}, i ≠ 0 → 1 ≤ j₁ → j₁ < j₂ → t₁ ≠ st →
      Disjoint (B t₁ (stepIndex i j₁)) (B t₂ (stepIndex i j₂))) :
    Pairwise (fun a b ↦ Disjoint (S a) (S b)) := by
  intro a b hab; rw [hS a, hS b]
  have hW : ∀ {t : τ}, t ≠ st → Disjoint (W (n : ℤ)) (simplifiedUnion (B t) n) := fun ht ↦ by
    rw [Set.disjoint_right]; intro x hx hWn; rw [mem_simplifiedUnion_iff] at hx
    rcases hx with ⟨j, hj1, hj2, hmem⟩
    have hd := hWdisj (i := (n : ℤ)) (by omega) hj1 (by simpa using hj2) ht
    rw [stepIndex_of_pos_left (by omega) j] at hd; exact Set.disjoint_left.mp hd hmem hWn
  have hE : ∀ {t₁ t₂ : τ}, t₁ ≠ st → t₂ ≠ st → t₁ ≠ t₂ →
      Disjoint (simplifiedUnion (B t₁) n) (simplifiedUnion (B t₂) n) :=
      fun {t₁ t₂} ht₁ ht₂ hne ↦ by
    rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [mem_simplifiedUnion_iff] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, hj1₁, _, hmem₁⟩; rcases hx₂ with ⟨j₂, hj1₂, _, hmem₂⟩
    have h1 : ∀ k : ℕ, stepIndex 1 k = (k : ℤ) := fun k ↦ stepIndex_of_pos_left one_pos k
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have hd := hcross (i := 1) (t₂ := t₂) (by decide) hj1₁ hlt ht₁
      rw [h1 j₁, h1 j₂] at hd; exact Set.disjoint_left.mp hd hmem₁ hmem₂
    · exact Set.disjoint_left.mp (hstep (i := (j₁ : ℤ)) (by omega) hne) hmem₁ hmem₂
    · have hd := hcross (i := 1) (t₂ := t₁) (by decide) hj1₂ hgt ht₂
      rw [h1 j₂, h1 j₁] at hd; exact Set.disjoint_left.mp hd hmem₂ hmem₁
  by_cases ha : a = st <;> by_cases hb : b = st
  · exact absurd (ha.trans hb.symm) hab
  · simp only [ha, ↓reduceIte, hb]; exact hW hb
  · simp only [ha, ↓reduceIte, hb]; exact (hW ha).symm
  · simp only [ha, ↓reduceIte, hb]; exact hE ha hb hab
private lemma simplifiedUnion_four_eq {α : Type*} (W A B C D : ℤ → Set α) (n : ℕ) (hn : 0 < n) :
    W (n : ℤ) ∪ simplifiedUnion A n ∪ simplifiedUnion B n ∪ simplifiedUnion C n ∪
        simplifiedUnion D n =
      W (n : ℤ) ∪ ⋃ j ∈ Finset.Icc (1 : ℕ) n,
        (A (stepIndex (n : ℤ) j) ∪ B (stepIndex (n : ℤ) j) ∪ C (stepIndex (n : ℤ) j) ∪
          D (stepIndex (n : ℤ) j)) := by
  ext x; simp only [Set.mem_union, mem_simplifiedUnion_iff, Set.mem_iUnion, Finset.mem_Icc,
    exists_prop, stepIndex_of_pos_left hn]
  refine ⟨?_, ?_⟩
  · rintro ((((hW | ⟨j, h1, h2, hA⟩) | ⟨j, h1, h2, hB⟩) | ⟨j, h1, h2, hC⟩) | ⟨j, h1, h2, hD⟩)
    · exact Or.inl hW
    · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inl (Or.inl (Or.inl hA))⟩
    · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inl (Or.inl (Or.inr hB))⟩
    · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inl (Or.inr hC)⟩
    · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inr hD⟩
  · rintro (hW | ⟨j, ⟨h1, h2⟩, ((hA | hB) | hC) | hD⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hW)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, h1, h2, hA⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨j, h1, h2, hB⟩))
    · exact Or.inl (Or.inr ⟨j, h1, h2, hC⟩)
    · exact Or.inr ⟨j, h1, h2, hD⟩

variable {α : Type*} {omega : Set α}

/-- Five-way simplified mapping union for a point-wise hierarchy over `n` forward revolutions. -/
theorem PointwiseHierarchy.simplifiedUnion_union_eq (H : PointwiseHierarchy omega) (n : ℕ) :
    H.W (n : ℤ) ∪ simplifiedUnion H.X n ∪ simplifiedUnion H.K n ∪ simplifiedUnion H.M n ∪
      simplifiedUnion H.D n = omega := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [H.W_zero]
  · refine Eq.trans (simplifiedUnion_four_eq H.W H.X H.K H.M H.D n hn) ?_
    simpa [Int.natAbs_natCast] using H.global_partition_union (n : ℤ)
/-- Pairwise disjointness across all five simplified mapping sets in a `PointwiseHierarchy`. -/
theorem PointwiseHierarchy.simplifiedUnion_pairwiseDisjoint (H : PointwiseHierarchy omega)
    (n : ℕ) : Pairwise (fun a b ↦ Disjoint
      (TrajectoryStepTag.select (H.W (n : ℤ)) (simplifiedUnion H.X n) (simplifiedUnion H.K n)
        (simplifiedUnion H.M n) (simplifiedUnion H.D n) a)
      (TrajectoryStepTag.select (H.W (n : ℤ)) (simplifiedUnion H.X n) (simplifiedUnion H.K n)
        (simplifiedUnion H.M n) (simplifiedUnion H.D n) b)) :=
  hierarchy_simplifiedUnion_pairwise H.W H.branch _ .stable n (fun t ↦ by cases t <;> rfl)
    (fun hi hj1 hj2 ht ↦ H.disjoint_branch_W_of_le hi hj1 hj2 ht)
    (fun hi h ↦ H.step_disjoint hi h)
    (fun hi hj1 hj12 ht ↦ H.disjoint_branch_stepIndex hi hj1 hj12 ht)
/-- Concrete 6-revolution simplified mapping partition for any `PointwiseHierarchy omega`. -/
theorem PointwiseHierarchy.simplifiedUnion_six_partition (H : PointwiseHierarchy omega) :
    (H.W 6 ∪ simplifiedUnion H.X 6 ∪ simplifiedUnion H.K 6 ∪ simplifiedUnion H.M 6 ∪
        simplifiedUnion H.D 6 = omega) ∧
      Pairwise (fun a b ↦ Disjoint
        (TrajectoryStepTag.select (H.W 6) (simplifiedUnion H.X 6) (simplifiedUnion H.K 6)
          (simplifiedUnion H.M 6) (simplifiedUnion H.D 6) a)
        (TrajectoryStepTag.select (H.W 6) (simplifiedUnion H.X 6) (simplifiedUnion H.K 6)
          (simplifiedUnion H.M 6) (simplifiedUnion H.D 6) b)) :=
  ⟨H.simplifiedUnion_union_eq 6, H.simplifiedUnion_pairwiseDisjoint 6⟩
/-- Five-way simplified mapping union for a differential-algebra hierarchy over `n` forward
periods. -/
theorem DAHierarchy.simplifiedUnion_union_eq (H : DAHierarchy omega) (n : ℕ) :
    H.W (n : ℤ) ∪ simplifiedUnion H.X n ∪ simplifiedUnion H.K n ∪ simplifiedUnion H.M n ∪
      simplifiedUnion H.I n = omega := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [H.W_zero]
  · refine Eq.trans (simplifiedUnion_four_eq H.W H.X H.K H.M H.I n hn) ?_
    refine Eq.trans ?_ (H.global_partition_union (n : ℤ))
    congr 1; ext x; simp only [Set.mem_iUnion, Int.natAbs_natCast]
    refine exists_congr fun j ↦ exists_congr fun _ ↦ ?_
    simp only [Set.mem_union]; tauto
/-- Pairwise disjointness across all five simplified mapping sets in a `DAHierarchy`. -/
theorem DAHierarchy.simplifiedUnion_pairwiseDisjoint (H : DAHierarchy omega) (n : ℕ) :
    Pairwise (fun a b ↦ Disjoint
      (DAStepTag.select (simplifiedUnion H.I n) (H.W (n : ℤ)) (simplifiedUnion H.X n)
        (simplifiedUnion H.K n) (simplifiedUnion H.M n) a)
      (DAStepTag.select (simplifiedUnion H.I n) (H.W (n : ℤ)) (simplifiedUnion H.X n)
        (simplifiedUnion H.K n) (simplifiedUnion H.M n) b)) :=
  hierarchy_simplifiedUnion_pairwise H.W H.branch _ .stable n (fun t ↦ by cases t <;> rfl)
    (fun hi hj1 hj2 ht ↦ H.disjoint_branch_W_of_le hi hj1 hj2 ht)
    (fun hi h ↦ H.step_disjoint hi h)
    (fun hi hj1 hj12 ht ↦ H.disjoint_branch_stepIndex hi hj1 hj12 ht)
/-- Exact simplified decomposition of the consistent domain: `H.W (n : ℤ)` united with the
simplified escape, target-crash, and moon-crash sets equals `H.consistentDomain (n : ℤ)`. -/
theorem DAHierarchy.simplifiedUnion_consistentDomain_eq (H : DAHierarchy omega) (n : ℕ) :
    H.W (n : ℤ) ∪ simplifiedUnion H.X n ∪ simplifiedUnion H.K n ∪ simplifiedUnion H.M n =
      H.consistentDomain (n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [H.W_zero]
  · refine Eq.trans ?_ (H.consistentDomain_eq_union (n : ℤ)).symm
    ext x; simp only [Set.mem_union, mem_simplifiedUnion_iff, Set.mem_iUnion, Finset.mem_Icc,
      exists_prop, Int.natAbs_natCast, stepIndex_of_pos_left hn]
    refine ⟨?_, ?_⟩
    · rintro (((hW | ⟨j, h1, h2, hX⟩) | ⟨j, h1, h2, hK⟩) | ⟨j, h1, h2, hM⟩)
      · exact Or.inl hW
      · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inl (Or.inl hX)⟩
      · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inl (Or.inr hK)⟩
      · exact Or.inr ⟨j, ⟨h1, h2⟩, Or.inr hM⟩
    · rintro (hW | ⟨j, ⟨h1, h2⟩, (hX | hK) | hM⟩)
      · exact Or.inl (Or.inl (Or.inl hW))
      · exact Or.inl (Or.inl (Or.inr ⟨j, h1, h2, hX⟩))
      · exact Or.inl (Or.inr ⟨j, h1, h2, hK⟩)
      · exact Or.inr ⟨j, h1, h2, hM⟩
/-- Concrete 6-period simplified mapping partition and consistent-domain identity for any
`DAHierarchy omega`. -/
theorem DAHierarchy.simplifiedUnion_six_partition (H : DAHierarchy omega) :
    (H.W 6 ∪ simplifiedUnion H.X 6 ∪ simplifiedUnion H.K 6 ∪ simplifiedUnion H.M 6 ∪
        simplifiedUnion H.I 6 = omega) ∧
      Pairwise (fun a b ↦ Disjoint
        (DAStepTag.select (simplifiedUnion H.I 6) (H.W 6) (simplifiedUnion H.X 6)
          (simplifiedUnion H.K 6) (simplifiedUnion H.M 6) a)
        (DAStepTag.select (simplifiedUnion H.I 6) (H.W 6) (simplifiedUnion H.X 6)
          (simplifiedUnion H.K 6) (simplifiedUnion H.M 6) b)) ∧
      (H.W 6 ∪ simplifiedUnion H.X 6 ∪ simplifiedUnion H.K 6 ∪ simplifiedUnion H.M 6 =
        H.consistentDomain 6) :=
  ⟨H.simplifiedUnion_union_eq 6, H.simplifiedUnion_pairwiseDisjoint 6,
    H.simplifiedUnion_consistentDomain_eq 6⟩

end SimplifiedMappings

end Dynamics.BallisticCapture

