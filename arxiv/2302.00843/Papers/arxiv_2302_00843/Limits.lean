module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Timothy Bennett, "Computational Dualism and Objective Superintelligence",
arXiv:2302.00843 (v7), https://arxiv.org/abs/2302.00843 (DOI: 10.1007/978-3-031-65572-2_3).
Original paper copyright (c) 2023 Michael Timothy Bennett, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2302_00843.Utility

/-!
# Uninstantiated Tasks and Upper Bounds on Intelligence (`arXiv:2302.00843`)

Formalization of Definition 7 (*uninstantiated-tasks*), Proposition 1 (*upper bound*), and the
accompanying characterization from Section 3 (*Limits of Intelligence*) of Michael Timothy Bennett,
*Computational Dualism and Objective Superintelligence* (`arXiv:2302.00843v7`,
<https://arxiv.org/abs/2302.00843>).

For uninstantiated tasks (Definition 7), we prove `taskSet Set.univ = ⋃ v, taskSet v`, define
`IsUninstantiatedTaskOn D ρ lam`, `IsUninstantiatedTask ρ lam`, `IsWeakChild`, and canonical
vocabulary restriction `restrictTask v' ρ`, establish exact domain existence criteria
(`exists_isUninstantiatedTaskOn_iff`, `exists_child_of_two_le_ncard_inter_language`), and
exhibit why no total map returns a strict child `v'`-task for every `v'` and every `ρ ∈ Γ_P`
(`taskSet_empty_vocab`, `not_exists_isChild_of_ncard_inputs_le_one`, and
`exists_isTask_univ_not_exists_isChild` on `Bool`).

For Proposition 1 and the surrounding claims, we prove that enlarging `v₁ ⊆ v₂` preserves and
increases `utility` whenever `γ` remains realizable in `v₂` (`utility_mono_vocab`,
`utility_le_univ`), prove weakest-policy transfer at maximal utility
(`exists_maximal_weaknessProxy_univ_of_utility_eq`,
`utility_eq_univ_of_exists_maximal_weaknessProxy`), prove that `weaknessProxy v` minimises while
`dualWeaknessProxy v` maximises `genProb v` among `correctPolicies v γ`, formalize the `"beyond
a certain point"` phenomenon on `Bool` (`exists_utility_strict_lt_same_correctPolicies`), and
show on `Fin 3` that `utility` can strictly decrease at `Set.univ` under `restrictTask`
(`exists_utility_univ_lt_of_restrictTask`).

## Main declarations

* `Papers.arxiv_2302_00843.taskSet_univ_eq_iUnion`,
  `Papers.arxiv_2302_00843.IsUninstantiatedTaskOn`,
  `Papers.arxiv_2302_00843.IsUninstantiatedTask`, `Papers.arxiv_2302_00843.IsWeakChild`,
  `Papers.arxiv_2302_00843.restrictTask`, `Papers.arxiv_2302_00843.taskSet_empty_vocab`,
  `Papers.arxiv_2302_00843.not_exists_isChild_of_ncard_inputs_le_one`,
  `Papers.arxiv_2302_00843.exists_isTask_univ_not_exists_isChild`,
  `Papers.arxiv_2302_00843.exists_isUninstantiatedTaskOn_iff`,
  `Papers.arxiv_2302_00843.exists_child_of_two_le_ncard_inter_language`:
  uninstantiated tasks, canonical restriction, obstruction theorems, and existence criteria.
* `Papers.arxiv_2302_00843.utility_mono_vocab`, `Papers.arxiv_2302_00843.utility_le_univ`,
  `Papers.arxiv_2302_00843.exists_maximal_weaknessProxy_univ_of_utility_eq`,
  `Papers.arxiv_2302_00843.utility_eq_univ_of_exists_maximal_weaknessProxy`,
  `Papers.arxiv_2302_00843.genProb_le_of_ncard_stmtExt_le`,
  `Papers.arxiv_2302_00843.genProb_min_of_isMaximalUnder_weaknessProxy`,
  `Papers.arxiv_2302_00843.genProb_max_of_isMaximalUnder_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.exists_utility_strict_lt_same_correctPolicies`,
  `Papers.arxiv_2302_00843.exists_utility_univ_lt_of_restrictTask`:
  vocabulary monotonicity, weakest-policy transfer at maximal utility, layer-wise generalisation
  bounds, and finite boundary counterexamples.

## Source correspondence

* Section 3, Definition 7 (`\label{uninstantiated}`, `main.tex` lines 262–264):
  `Papers.arxiv_2302_00843.taskSet_univ_eq_iUnion`,
  `Papers.arxiv_2302_00843.IsUninstantiatedTaskOn`,
  `Papers.arxiv_2302_00843.IsUninstantiatedTask`, `Papers.arxiv_2302_00843.IsWeakChild`,
  `Papers.arxiv_2302_00843.restrictTask`, `Papers.arxiv_2302_00843.taskSet_empty_vocab`,
  `Papers.arxiv_2302_00843.not_exists_isChild_of_ncard_inputs_le_one`,
  `Papers.arxiv_2302_00843.exists_isTask_univ_not_exists_isChild`,
  `Papers.arxiv_2302_00843.exists_isUninstantiatedTaskOn_iff`,
  `Papers.arxiv_2302_00843.exists_child_of_two_le_ncard_inter_language`.
* Section 3, Proposition 1 (`\label{proof_bound}`, `main.tex` lines 260, 266–273):
  `Papers.arxiv_2302_00843.utility_mono_vocab`, `Papers.arxiv_2302_00843.utility_le_univ`,
  `Papers.arxiv_2302_00843.exists_maximal_weaknessProxy_univ_of_utility_eq`,
  `Papers.arxiv_2302_00843.utility_eq_univ_of_exists_maximal_weaknessProxy`,
  `Papers.arxiv_2302_00843.genProb_min_of_isMaximalUnder_weaknessProxy`,
  `Papers.arxiv_2302_00843.genProb_max_of_isMaximalUnder_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.exists_utility_strict_lt_same_correctPolicies`,
  `Papers.arxiv_2302_00843.exists_utility_univ_lt_of_restrictTask`.
-/

public section

namespace Papers.arxiv_2302_00843

universe u

section UninstantiatedTasks

variable {Φ : Type u}

/-- `taskSet Set.univ` (`Γ_P`) is the union of `taskSet v` across all vocabularies `v`. -/
theorem taskSet_univ_eq_iUnion :
    taskSet (Set.univ : Set (Set Φ)) = ⋃ v : Set (Set Φ), taskSet v := by
  ext α
  simp only [Set.mem_iUnion]
  exact ⟨fun h ↦ ⟨Set.univ, h⟩, fun ⟨v, hv⟩ ↦ taskSet_subset_univ v hv⟩

/-- A map `lam : Set (Set Φ) → Task Φ` is an *uninstantiated-task on domain `D`* relative to
`ρ : Task Φ` iff for every `v' ∈ D`, `lam v'` is a valid `v'`-task that is a child of `ρ`. -/
@[expose]
def IsUninstantiatedTaskOn (D : Set (Set (Set Φ))) (ρ : Task Φ)
    (lam : Set (Set Φ) → Task Φ) : Prop :=
  ∀ v' ∈ D, lam v' ∈ taskSet v' ∧ IsChild (lam v') ρ

/-- Definitional unfolding of `IsUninstantiatedTaskOn`. -/
theorem isUninstantiatedTaskOn_def (D : Set (Set (Set Φ))) (ρ : Task Φ)
    (lam : Set (Set Φ) → Task Φ) :
    IsUninstantiatedTaskOn D ρ lam =
      (∀ v' ∈ D, lam v' ∈ taskSet v' ∧ IsChild (lam v') ρ) := rfl

/-- Characterization of `IsUninstantiatedTaskOn D ρ lam`. -/
@[simp, grind =]
theorem isUninstantiatedTaskOn_iff {D : Set (Set (Set Φ))} {ρ : Task Φ}
    {lam : Set (Set Φ) → Task Φ} :
    IsUninstantiatedTaskOn D ρ lam ↔
      ∀ v' ∈ D, lam v' ∈ taskSet v' ∧ IsChild (lam v') ρ := Iff.rfl

/-- Total uninstantiated-task predicate `IsUninstantiatedTask ρ lam` over all vocabularies
`v' : Set (Set Φ)`. -/
@[expose]
def IsUninstantiatedTask (ρ : Task Φ) (lam : Set (Set Φ) → Task Φ) : Prop :=
  IsUninstantiatedTaskOn Set.univ ρ lam

/-- Definitional unfolding of `IsUninstantiatedTask`. -/
theorem isUninstantiatedTask_def (ρ : Task Φ) (lam : Set (Set Φ) → Task Φ) :
    IsUninstantiatedTask ρ lam = IsUninstantiatedTaskOn Set.univ ρ lam := rfl

/-- Characterization of `IsUninstantiatedTask ρ lam`. -/
@[simp, grind =]
theorem isUninstantiatedTask_iff {ρ : Task Φ} {lam : Set (Set Φ) → Task Φ} :
    IsUninstantiatedTask ρ lam ↔
      ∀ v', lam v' ∈ taskSet v' ∧ IsChild (lam v') ρ := by
  simp [IsUninstantiatedTask]

/-- Task `α` is a *weak child* of task `ω` iff `α.inputs ⊆ ω.inputs` and
`α.correctOutputs ⊆ ω.correctOutputs`. -/
@[expose]
def IsWeakChild (α ω : Task Φ) : Prop :=
  α.inputs ⊆ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs

/-- Definitional unfolding of `IsWeakChild`. -/
theorem isWeakChild_def (α ω : Task Φ) :
    IsWeakChild α ω = (α.inputs ⊆ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs) := rfl

/-- Characterization of `IsWeakChild α ω`. -/
@[simp, grind =]
theorem isWeakChild_iff {α ω : Task Φ} :
    IsWeakChild α ω ↔ α.inputs ⊆ ω.inputs ∧ α.correctOutputs ⊆ ω.correctOutputs := Iff.rfl

/-- Every child task is a weak child. -/
theorem IsChild.isWeakChild {α ω : Task Φ} (h : IsChild α ω) : IsWeakChild α ω :=
  ⟨h.1.subset, h.2⟩

/-- Canonical restriction of a task `ρ` to vocabulary `v'`. -/
@[expose]
def restrictTask (v' : Set (Set Φ)) (ρ : Task Φ) : Task Φ :=
  ⟨ρ.inputs ∩ language v', ρ.correctOutputs ∩ setExt v' (ρ.inputs ∩ language v')⟩

/-- Definitional unfolding of `restrictTask`. -/
theorem restrictTask_def (v' : Set (Set Φ)) (ρ : Task Φ) :
    restrictTask v' ρ =
      ⟨ρ.inputs ∩ language v', ρ.correctOutputs ∩ setExt v' (ρ.inputs ∩ language v')⟩ := rfl

/-- Inputs of `restrictTask v' ρ`. -/
@[simp]
theorem restrictTask_inputs (v' : Set (Set Φ)) (ρ : Task Φ) :
    (restrictTask v' ρ).inputs = ρ.inputs ∩ language v' := rfl

/-- Correct outputs of `restrictTask v' ρ`. -/
@[simp]
theorem restrictTask_correctOutputs (v' : Set (Set Φ)) (ρ : Task Φ) :
    (restrictTask v' ρ).correctOutputs =
      ρ.correctOutputs ∩ setExt v' (ρ.inputs ∩ language v') := rfl

/-- Canonical restriction always produces a weak child of `ρ`. -/
theorem restrictTask_isWeakChild (v' : Set (Set Φ)) (ρ : Task Φ) :
    IsWeakChild (restrictTask v' ρ) ρ :=
  ⟨Set.inter_subset_left, Set.inter_subset_left⟩

/-- Restricting a `v'`-task to its own vocabulary `v'` leaves it unchanged. -/
theorem restrictTask_eq_self_of_isTask {v' : Set (Set Φ)} {ρ : Task Φ} (hρ : IsTask v' ρ) :
    restrictTask v' ρ = ρ := by
  apply Task.ext
  · exact Set.inter_eq_left.mpr hρ.1.subset
  · rw [restrictTask_correctOutputs, Set.inter_eq_left.mpr hρ.1.subset]
    exact Set.inter_eq_left.mpr hρ.2.subset

/-- The set of valid tasks under the empty vocabulary `∅` is empty. -/
theorem taskSet_empty_vocab : taskSet (∅ : Set (Set Φ)) = ∅ := by
  ext α
  simp only [mem_taskSet_iff, isTask_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hIn hOut
  have hsub : language (∅ : Set (Set Φ)) ⊆ {∅} := fun l hl ↦ by
    rw [Set.mem_singleton_iff, ← Set.subset_empty_iff]
    exact (mem_language_iff.mp hl).1
  have hI_empty : α.inputs = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hx_eq : x = ∅ := Set.mem_singleton_iff.mp (hsub (hIn.subset hx))
    subst hx_eq
    have heq : α.inputs = language (∅ : Set (Set Φ)) := by
      refine Set.Subset.antisymm hIn.subset fun y hy ↦ ?_
      have hy_eq : y = ∅ := Set.mem_singleton_iff.mp (hsub hy)
      rwa [hy_eq]
    exact hIn.ne heq
  rw [hI_empty, setExt_empty] at hOut
  exact ssubset_irrefl (∅ : Set (Set (Set Φ))) (lt_of_le_of_lt (Set.empty_subset _) hOut)

/-- If `ρ.inputs` has at most one element (`ρ.inputs.Finite` and `ρ.inputs.ncard ≤ 1`), then no
task `ω` in any vocabulary `v'` can satisfy `IsTask v' ω ∧ IsChild ω ρ`. -/
theorem not_exists_isChild_of_ncard_inputs_le_one {v' : Set (Set Φ)} {ρ : Task Φ}
    (hfin : ρ.inputs.Finite) (hcard : ρ.inputs.ncard ≤ 1) :
    ¬ ∃ ω : Task Φ, IsTask v' ω ∧ IsChild ω ρ := by
  rintro ⟨ω, hω, hchild⟩
  have hlt : ω.inputs.ncard < ρ.inputs.ncard := Set.ncard_lt_ncard hchild.1 hfin
  have hzero : ω.inputs.ncard = 0 := by omega
  have hω_empty : ω.inputs = ∅ :=
    (Set.ncard_eq_zero (hfin.subset hchild.1.subset)).mp hzero
  have hOut := (isTask_iff.mp hω).2
  rw [hω_empty, setExt_empty] at hOut
  exact ssubset_irrefl (∅ : Set (Set (Set Φ))) (lt_of_le_of_lt (Set.empty_subset _) hOut)

/-- Concrete counterexample on `Φ = Bool`: there exists a valid `Set.univ`-task `ρ` that has no
strict child `ω` in `taskSet Set.univ` (and hence no `IsUninstantiatedTask ρ lam`). -/
theorem exists_isTask_univ_not_exists_isChild :
    ∃ ρ : Task Bool,
      IsTask (Set.univ : Set (Set Bool)) ρ ∧
      (¬ ∃ ω : Task Bool, IsTask (Set.univ : Set (Set Bool)) ω ∧ IsChild ω ρ) ∧
      (¬ ∃ lam : Set (Set Bool) → Task Bool, IsUninstantiatedTask ρ lam) := by
  let v : Set (Set Bool) := Set.univ
  let ρ : Task Bool := ⟨{∅}, ∅⟩
  have hρ_in : (∅ : Set (Set Bool)) ∈ language v := empty_mem_language v
  have hf_t : ({{true}} : Set (Set Bool)) ∈ language v :=
    mem_language_iff.mpr ⟨Set.subset_univ _, ⟨true, by simp⟩⟩
  have hρ : IsTask v ρ := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hρ_in)]
      exact ⟨{{true}}, hf_t, fun hmem ↦ Set.singleton_ne_empty _ (Set.mem_singleton_iff.mp hmem)⟩
    · rw [Set.ssubset_iff_of_subset (Set.empty_subset _)]
      exact ⟨∅, stmtExt_subset_setExt (Set.mem_singleton ∅) (self_mem_stmtExt hρ_in),
        Set.notMem_empty ∅⟩
  have hno_child : ¬ ∃ ω : Task Bool, IsTask v ω ∧ IsChild ω ρ :=
    not_exists_isChild_of_ncard_inputs_le_one (Set.finite_singleton ∅) (by simp [ρ])
  have hno_lam : ¬ ∃ lam : Set (Set Bool) → Task Bool, IsUninstantiatedTask ρ lam := by
    rintro ⟨lam, hlam⟩
    obtain ⟨hω, hchild⟩ := (isUninstantiatedTask_iff.mp hlam) v
    exact hno_child ⟨lam v, mem_taskSet_iff.mp hω, hchild⟩
  exact ⟨ρ, hρ, hno_child, hno_lam⟩

/-- An uninstantiated-task function on domain `D` for `ρ` exists iff every vocabulary `v' ∈ D`
admits at least one valid `v'`-task that is a child of `ρ`. -/
theorem exists_isUninstantiatedTaskOn_iff (D : Set (Set (Set Φ))) (ρ : Task Φ) :
    (∃ lam : Set (Set Φ) → Task Φ, IsUninstantiatedTaskOn D ρ lam) ↔
      ∀ v' ∈ D, ∃ ω ∈ taskSet v', IsChild ω ρ := by
  constructor
  · rintro ⟨lam, hlam⟩ v' hv'
    exact ⟨lam v', hlam v' hv'⟩
  · intro h
    classical
    refine ⟨fun v' ↦ if hv' : v' ∈ D then (h v' hv').choose else ρ, fun v' hv' ↦ ?_⟩
    simp only [hv', ↓reduceDIte]
    exact (h v' hv').choose_spec

/-- Sufficient condition for existence of a valid `v'`-task child `ω ⊑ ρ`: whenever
`ρ.inputs ∩ language v'` has cardinality at least `2`, choosing one input `x` yields `⟨{x}, ∅⟩`.
-/
theorem exists_child_of_two_le_ncard_inter_language {v' : Set (Set Φ)} {ρ : Task Φ}
    (hcard : 2 ≤ (ρ.inputs ∩ language v').ncard) :
    ∃ ω ∈ taskSet v', IsChild ω ρ := by
  obtain ⟨⟨x, hx, y, hy, hne⟩, _⟩ :=
    Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega : 1 < (ρ.inputs ∩ language v').ncard)
  refine ⟨⟨{x}, ∅⟩, ?_, ?_⟩
  · refine mem_taskSet_iff.mpr (isTask_iff.mpr ⟨?_, ?_⟩)
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hx.2)]
      exact ⟨y, hy.2, fun hyx ↦ hne (Set.mem_singleton_iff.mp hyx).symm⟩
    · rw [Set.ssubset_iff_of_subset (Set.empty_subset _)]
      exact ⟨x, stmtExt_subset_setExt (Set.mem_singleton x) (self_mem_stmtExt hx.2),
        Set.notMem_empty x⟩
  · refine isChild_iff.mpr ⟨?_, Set.empty_subset _⟩
    rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hx.1)]
    exact ⟨y, hy.1, fun hyx ↦ hne (Set.mem_singleton_iff.mp hyx).symm⟩

end UninstantiatedTasks

section LimitsAndBounds

variable {Φ : Type u}

/-- Vocabulary monotonicity of `utility`: enlarging a finite vocabulary from `v₁` to `v₂` does not
decrease `utility v₁ γ`, provided `γ` is a valid `v₁`-task and admits a correct policy in both
vocabularies. -/
theorem utility_mono_vocab {v₁ v₂ : Set (Set Φ)} (hv₂ : v₂.Finite) (hsub : v₁ ⊆ v₂)
    {γ : Task Φ} (hγ : IsTask v₁ γ) (hne₁ : (correctPolicies v₁ γ).Nonempty)
    (hne₂ : (correctPolicies v₂ γ).Nonempty) :
    utility v₁ γ ≤ utility v₂ γ := by
  obtain ⟨π, hπ₁, heq⟩ := exists_mem_correctPolicies_utility_eq (hv₂.subset hsub) hne₁
  have hπ₂ : π ∈ correctPolicies v₂ γ := correctPolicies_subset_of_vocab_subset hsub hγ hne₂ hπ₁
  have hcard : (stmtExt v₁ π).ncard ≤ (stmtExt v₂ π).ncard :=
    Set.ncard_le_ncard (stmtExt_mono_vocab hsub π) (stmtExt_finite hv₂ π)
  have hle₂ : (stmtExt v₂ π).ncard - γ.correctOutputs.ncard ≤ utility v₂ γ :=
    le_utility_of_mem_correctPolicies hv₂ hπ₂
  omega

/-- Over a finite state space `Φ`, `utility v γ` is maximised at the unabstracted vocabulary
`Set.univ` among all vocabularies where `γ` remains realizable in `Set.univ`. -/
theorem utility_le_univ [Finite Φ] {v : Set (Set Φ)} {γ : Task Φ} (hγ : IsTask v γ)
    (hne_v : (correctPolicies v γ).Nonempty) (hne_u : (correctPolicies Set.univ γ).Nonempty) :
    utility v γ ≤ utility Set.univ γ :=
  utility_mono_vocab Set.finite_univ (Set.subset_univ v) hγ hne_v hne_u

/-- Whenever a finite abstraction layer `v` attains the unabstracted utility
`utility v γ = utility Set.univ γ` (with both policy sets nonempty), there exists a policy
`π ∈ correctPolicies v γ` that maximises `weaknessProxy Set.univ` in `correctPolicies Set.univ γ`
and satisfies `stmtExt v π = stmtExt Set.univ π`. -/
theorem exists_maximal_weaknessProxy_univ_of_utility_eq [Finite Φ] {v : Set (Set Φ)}
    {γ : Task Φ} (hγ : IsTask v γ) (hne_v : (correctPolicies v γ).Nonempty)
    (hne_u : (correctPolicies Set.univ γ).Nonempty)
    (heq : utility v γ = utility Set.univ γ) :
    ∃ π ∈ correctPolicies v γ,
      IsMaximalUnder (weaknessProxy Set.univ) (correctPolicies Set.univ γ) π ∧
        stmtExt v π = stmtExt Set.univ π := by
  have hv : v.Finite := Set.toFinite v
  have hvu : (Set.univ : Set (Set Φ)).Finite := Set.finite_univ
  obtain ⟨π, hπ_v, hπ_util⟩ := exists_mem_correctPolicies_utility_eq hv hne_v
  have hπ_u : π ∈ correctPolicies Set.univ γ :=
    correctPolicies_subset_of_vocab_subset (Set.subset_univ v) hγ hne_u hπ_v
  have hsub_ext : stmtExt v π ⊆ stmtExt Set.univ π :=
    stmtExt_mono_vocab (Set.subset_univ v) π
  have hle_ext : (stmtExt v π).ncard ≤ (stmtExt Set.univ π).ncard :=
    Set.ncard_le_ncard hsub_ext (stmtExt_finite hvu π)
  have hmax_u : IsMaximalUnder (weaknessProxy Set.univ) (correctPolicies Set.univ γ) π := by
    refine isMaximalUnder_iff.mpr ⟨hπ_u, fun π' hπ' hlt ↦ ?_⟩
    have hcard_lt : (stmtExt Set.univ π).ncard < (stmtExt Set.univ π').ncard :=
      (weaknessProxy_iff_ncard hvu).mp hlt
    have hle_u : (stmtExt Set.univ π').ncard - γ.correctOutputs.ncard ≤ utility Set.univ γ :=
      le_utility_of_mem_correctPolicies hvu hπ'
    have hle_out : γ.correctOutputs.ncard ≤ (stmtExt Set.univ π).ncard :=
      Set.ncard_le_ncard (correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ_u)
        (stmtExt_finite hvu π)
    omega
  have hext_eq : stmtExt v π = stmtExt Set.univ π := by
    have hle_u_π : (stmtExt Set.univ π).ncard - γ.correctOutputs.ncard ≤ utility Set.univ γ :=
      le_utility_of_mem_correctPolicies hvu hπ_u
    have hle_rev : (stmtExt Set.univ π).ncard ≤ (stmtExt v π).ncard := by
      have hle_out : γ.correctOutputs.ncard ≤ (stmtExt v π).ncard :=
        Set.ncard_le_ncard (correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ_v)
          (stmtExt_finite hv π)
      omega
    exact Set.eq_of_subset_of_ncard_le hsub_ext hle_rev (stmtExt_finite hvu π)
  exact ⟨π, hπ_v, hmax_u, hext_eq⟩

/-- Converse criterion: if some `π ∈ correctPolicies v γ` maximises `weaknessProxy Set.univ`
over `correctPolicies Set.univ γ` and preserves its extension `stmtExt v π = stmtExt Set.univ π`,
then `utility v γ = utility Set.univ γ`. -/
theorem utility_eq_univ_of_exists_maximal_weaknessProxy [Finite Φ] {v : Set (Set Φ)}
    {γ : Task Φ} (hγ : IsTask v γ) (hne_u : (correctPolicies Set.univ γ).Nonempty)
    {π : Set (Set Φ)} (hπ_v : π ∈ correctPolicies v γ)
    (hmax : IsMaximalUnder (weaknessProxy Set.univ) (correctPolicies Set.univ γ) π)
    (hext : stmtExt v π = stmtExt Set.univ π) :
    utility v γ = utility Set.univ γ := by
  have hv : v.Finite := Set.toFinite v
  have hvu : (Set.univ : Set (Set Φ)).Finite := Set.finite_univ
  refine le_antisymm (utility_le_univ hγ ⟨π, hπ_v⟩ hne_u) ?_
  rw [utility_eq_sub_ncard_of_isMaximalUnder hvu hmax, ← hext]
  exact le_utility_of_mem_correctPolicies hv hπ_v

/-- Within a fixed finite layer `v`, generalisation probability `genProb v` is antitone in
`(stmtExt v _).ncard` on `language v`. -/
theorem genProb_le_of_ncard_stmtExt_le {v : Set (Set Φ)} (hv : v.Finite)
    {l₁ l₂ : Set (Set Φ)} (hl₁ : l₁ ∈ language v) (hl₂ : l₂ ∈ language v)
    (hle : (stmtExt v l₁).ncard ≤ (stmtExt v l₂).ncard) :
    genProb v l₂ ≤ genProb v l₁ := by
  have hncard_le : (generalisingTasks v l₂).ncard ≤ (generalisingTasks v l₁).ncard := by
    rw [← not_lt]
    intro hlt
    have hdual := (genProbOrder_iff_dualWeaknessProxy hv hl₁ hl₂).mp
      (genProbOrder_iff.mpr hlt)
    have hlt_ext := (dualWeaknessProxy_iff_ncard hv).mp hdual
    omega
  rw [genProb_def, genProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hncard_le) (Nat.cast_nonneg _)

/-- Any correct policy maximising `weaknessProxy v` in `correctPolicies v γ` achieves the
*minimum* generalisation probability `genProb v` among all correct policies of `γ`. -/
theorem genProb_min_of_isMaximalUnder_weaknessProxy {v : Set (Set Φ)} (hv : v.Finite)
    {γ : Task Φ} {π : Set (Set Φ)}
    (hmax : IsMaximalUnder (weaknessProxy v) (correctPolicies v γ) π) :
    ∀ π' ∈ correctPolicies v γ, genProb v π ≤ genProb v π' := by
  obtain ⟨hπ, hno⟩ := isMaximalUnder_iff.mp hmax
  intro π' hπ'
  have hle : (stmtExt v π').ncard ≤ (stmtExt v π).ncard := by
    by_contra hgt
    exact hno π' hπ' ((weaknessProxy_iff_ncard hv).mpr (not_le.mp hgt))
  exact genProb_le_of_ncard_stmtExt_le hv
    (correctPolicies_subset_language v γ hπ')
    (correctPolicies_subset_language v γ hπ) hle

/-- Any correct policy maximising `dualWeaknessProxy v` in `correctPolicies v γ` achieves the
*maximum* generalisation probability `genProb v` among all correct policies of `γ`. -/
theorem genProb_max_of_isMaximalUnder_dualWeaknessProxy {v : Set (Set Φ)} (hv : v.Finite)
    {γ : Task Φ} {π : Set (Set Φ)}
    (hmax : IsMaximalUnder (dualWeaknessProxy v) (correctPolicies v γ) π) :
    ∀ π' ∈ correctPolicies v γ, genProb v π' ≤ genProb v π := by
  obtain ⟨hπ, hno⟩ := isMaximalUnder_iff.mp hmax
  intro π' hπ'
  have hle : (stmtExt v π).ncard ≤ (stmtExt v π').ncard := by
    by_contra hgt
    exact hno π' hπ' ((dualWeaknessProxy_iff_ncard hv).mpr (not_le.mp hgt))
  exact genProb_le_of_ncard_stmtExt_le hv
    (correctPolicies_subset_language v γ hπ)
    (correctPolicies_subset_language v γ hπ') hle

/-- Witness on `Φ = Bool` showing that enlarging a finite vocabulary `v₁` to `v₂ = Set.univ`
can strictly increase `utility` (`utility v₁ γ < utility v₂ γ`) while leaving `correctPolicies`
completely unchanged (`correctPolicies v₁ γ = correctPolicies v₂ γ`). -/
theorem exists_utility_strict_lt_same_correctPolicies :
    ∃ (v₁ v₂ : Set (Set Bool)) (γ : Task Bool),
      v₁ ⊂ v₂ ∧
      IsTask v₁ γ ∧
      correctPolicies v₁ γ = correctPolicies v₂ γ ∧
      utility v₁ γ < utility v₂ γ := by
  let f_t : Set Bool := {true}
  let f_u : Set Bool := Set.univ
  let v₁ : Set (Set Bool) := {f_t, f_u}
  let v₂ : Set (Set Bool) := Set.univ
  let i₀ : Set (Set Bool) := {f_t}
  let e₀ : Set (Set Bool) := {f_t, f_u}
  let γ : Task Bool := ⟨{i₀}, {e₀}⟩
  let π₁ : Set (Set Bool) := {f_u}
  let π₂ : Set (Set Bool) := {f_t, f_u}
  have hf_t_ne_u : f_t ≠ f_u := by
    intro h
    have hmem : false ∈ f_u := Set.mem_univ false
    rw [← h] at hmem
    simp [f_t] at hmem
  have hsub : v₁ ⊂ v₂ := by
    rw [Set.ssubset_iff_of_subset (Set.subset_univ v₁)]
    refine ⟨{false}, Set.mem_univ _, fun hmem ↦ ?_⟩
    rcases hmem with h1 | h2
    · have ht : true ∈ ({false} : Set Bool) := h1 ▸ by simp [f_t]
      simp at ht
    · have ht : true ∈ ({false} : Set Bool) := h2 ▸ Set.mem_univ true
      simp at ht
  have hi₀_v₁ : i₀ ∈ language v₁ :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr (Set.mem_insert f_t {f_u}),
      ⟨true, by simp [i₀, f_t]⟩⟩
  have he₀_v₁ : e₀ ∈ language v₁ :=
    mem_language_iff.mpr ⟨Set.Subset.rfl, ⟨true, by simp [e₀, f_t, f_u]⟩⟩
  have hπ₁_v₁ : π₁ ∈ language v₁ :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem f_t rfl),
      ⟨true, by simp [π₁, f_u]⟩⟩
  have hγ : IsTask v₁ γ := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hi₀_v₁)]
      exact ⟨∅, empty_mem_language v₁, fun hmem ↦ Set.singleton_ne_empty f_t hmem.symm⟩
    · have he₀_set : e₀ ∈ setExt v₁ γ.inputs :=
        stmtExt_subset_setExt (Set.mem_singleton i₀)
          (mem_stmtExt_iff.mpr ⟨he₀_v₁, Set.singleton_subset_iff.mpr (by simp [e₀])⟩)
      rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr he₀_set)]
      refine ⟨i₀, stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_v₁),
        fun hmem ↦ ?_⟩
      have hfu : f_u ∈ i₀ := hmem ▸ by simp [e₀]
      exact hf_t_ne_u (Set.mem_singleton_iff.mp hfu).symm
  have hi₀_ne_e₀ : i₀ ≠ e₀ := by
    intro h
    have hfu : f_u ∈ i₀ := h.symm ▸ by simp [e₀]
    exact hf_t_ne_u (Set.mem_singleton_iff.mp hfu).symm
  have hcp_v₁ : correctPolicies v₁ γ = {π₁, π₂} := by
    ext π
    constructor
    · intro hπ
      obtain ⟨_, hπ_eq⟩ := mem_correctPolicies_iff.mp hπ
      have he₀_π : e₀ ∈ stmtExt v₁ π :=
        correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ (Set.mem_singleton e₀)
      have hsub_e₀ : π ⊆ e₀ := (mem_stmtExt_iff.mp he₀_π).2
      by_cases hfu_π : f_u ∈ π
      · by_cases hft_π : f_t ∈ π
        · have hπ_eq2 : π = π₂ :=
            Set.Subset.antisymm hsub_e₀ (fun f hf ↦ by rcases hf with rfl | rfl <;> assumption)
          rw [hπ_eq2]
          exact Set.mem_insert_of_mem π₁ (Set.mem_singleton π₂)
        · have hπ_eq1 : π = π₁ := by
            ext f
            constructor
            · intro hf
              rcases hsub_e₀ hf with rfl | rfl
              · exact False.elim (hft_π hf)
              · exact Set.mem_singleton f_u
            · intro hf
              rw [Set.mem_singleton_iff.mp hf]
              exact hfu_π
          rw [hπ_eq1]
          exact Set.mem_insert π₁ {π₂}
      · exfalso
        have hsub_i₀ : π ⊆ i₀ := by
          intro f hf
          rcases hsub_e₀ hf with rfl | rfl
          · exact Set.mem_singleton f_t
          · exact False.elim (hfu_π hf)
        have hi₀_mem : i₀ ∈ setExt v₁ γ.inputs ∩ stmtExt v₁ π :=
          ⟨stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_v₁),
            mem_stmtExt_iff.mpr ⟨hi₀_v₁, hsub_i₀⟩⟩
        rw [hπ_eq] at hi₀_mem
        exact hi₀_ne_e₀ (Set.mem_singleton_iff.mp hi₀_mem)
    · rintro (rfl | rfl)
      · refine mem_correctPolicies_iff.mpr ⟨hπ₁_v₁, Set.Subset.antisymm ?_ ?_⟩
        · rintro y ⟨hy_in, hy_π⟩
          obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy_π
          rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
          rw [Set.mem_singleton_iff.mp hx_in] at hy_x
          have hft_y : f_t ∈ y := (mem_stmtExt_iff.mp hy_x).2 (Set.mem_singleton f_t)
          have hfu_y : f_u ∈ y := hπ_sub (Set.mem_singleton f_u)
          have hy_eq : y = e₀ :=
            Set.Subset.antisymm (mem_language_iff.mp hy_lang).1
              (fun f hf ↦ by rcases hf with rfl | rfl <;> assumption)
          rw [hy_eq]
          exact Set.mem_singleton e₀
        · intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ⟨stmtExt_subset_setExt (Set.mem_singleton i₀)
            (mem_stmtExt_iff.mpr ⟨he₀_v₁, Set.singleton_subset_iff.mpr (by simp [e₀])⟩),
            mem_stmtExt_iff.mpr ⟨he₀_v₁, Set.singleton_subset_iff.mpr (by simp [e₀])⟩⟩
      · refine mem_correctPolicies_iff.mpr ⟨he₀_v₁, Set.Subset.antisymm ?_ ?_⟩
        · rintro y ⟨_, hy_π⟩
          obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy_π
          have hy_eq : y = e₀ :=
            Set.Subset.antisymm (mem_language_iff.mp hy_lang).1 hπ_sub
          rw [hy_eq]
          exact Set.mem_singleton e₀
        · intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          exact ⟨stmtExt_subset_setExt (Set.mem_singleton i₀)
            (mem_stmtExt_iff.mpr ⟨he₀_v₁, Set.singleton_subset_iff.mpr (by simp [e₀])⟩),
            self_mem_stmtExt he₀_v₁⟩
  have he₀_v₂ : e₀ ∈ language v₂ := language_mono hsub.subset he₀_v₁
  have hπ₁_v₂ : π₁ ∈ language v₂ := language_mono hsub.subset hπ₁_v₁
  have hcp_v₂ : correctPolicies v₂ γ = {π₁, π₂} := by
    have hsub12 : correctPolicies v₁ γ ⊆ correctPolicies v₂ γ :=
      correctPolicies_subset_of_vocab_subset hsub.subset hγ
        ⟨π₂, mem_correctPolicies_iff.mpr ⟨he₀_v₂, Set.Subset.antisymm
          (fun y ⟨_, hy_π⟩ ↦ by
            have hy_mem := mem_stmtExt_iff.mp hy_π
            obtain ⟨_, φ, hφ⟩ := mem_language_iff.mp hy_mem.1
            have hπ_sub := hy_mem.2
            have hφ_t : φ ∈ f_t := Set.mem_sInter.mp hφ f_t (hπ_sub (Set.mem_insert f_t {f_u}))
            have hy_eq : y = e₀ := by
              ext f
              constructor
              · intro hf
                have hφ_f : φ ∈ f := Set.mem_sInter.mp hφ f hf
                have hφ_eq : φ = true := Set.mem_singleton_iff.mp hφ_t
                subst hφ_eq
                have hsub_u : f = f_t ∨ f = f_u := by
                  by_cases hfalse : false ∈ f
                  · right
                    ext b
                    cases b
                    · exact iff_of_true hfalse (Set.mem_univ _)
                    · exact iff_of_true hφ_f (Set.mem_univ _)
                  · left
                    ext b
                    cases b
                    · exact iff_of_false hfalse (by simp [f_t])
                    · exact iff_of_true hφ_f (by simp [f_t])
                rcases hsub_u with rfl | rfl
                · exact Set.mem_insert f_t {f_u}
                · exact Set.mem_insert_of_mem f_t (Set.mem_singleton f_u)
              · intro hf
                exact hπ_sub hf
            rw [hy_eq]
            exact Set.mem_singleton e₀)
          (fun y hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
            exact ⟨stmtExt_subset_setExt (Set.mem_singleton i₀)
              (mem_stmtExt_iff.mpr ⟨he₀_v₂, Set.singleton_subset_iff.mpr (by simp [e₀])⟩),
              self_mem_stmtExt he₀_v₂⟩)⟩⟩
    refine Set.Subset.antisymm ?_ (hcp_v₁ ▸ hsub12)
    intro π hπ
    obtain ⟨_, hπ_eq⟩ := mem_correctPolicies_iff.mp hπ
    have he₀_π : e₀ ∈ stmtExt v₂ π :=
      correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ (Set.mem_singleton e₀)
    have hsub_e₀ : π ⊆ e₀ := (mem_stmtExt_iff.mp he₀_π).2
    have hfu_π : f_u ∈ π := by
      by_contra hfu_not
      have hsub_i₀ : π ⊆ i₀ := by
        intro f hf
        rcases hsub_e₀ hf with rfl | rfl
        · exact Set.mem_singleton f_t
        · exact False.elim (hfu_not hf)
      have hi₀_v₂ : i₀ ∈ language v₂ := language_mono hsub.subset hi₀_v₁
      have hi₀_mem : i₀ ∈ setExt v₂ γ.inputs ∩ stmtExt v₂ π :=
        ⟨stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_v₂),
          mem_stmtExt_iff.mpr ⟨hi₀_v₂, hsub_i₀⟩⟩
      rw [hπ_eq] at hi₀_mem
      exact hi₀_ne_e₀ (Set.mem_singleton_iff.mp hi₀_mem)
    by_cases hft_π : f_t ∈ π
    · have hπ_eq2 : π = π₂ :=
        Set.Subset.antisymm hsub_e₀ (fun f hf ↦ by rcases hf with rfl | rfl <;> assumption)
      rw [hπ_eq2]
      exact Set.mem_insert_of_mem π₁ (Set.mem_singleton π₂)
    · have hπ_eq1 : π = π₁ := by
        ext f
        constructor
        · intro hf
          rcases hsub_e₀ hf with rfl | rfl
          · exact False.elim (hft_π hf)
          · exact Set.mem_singleton f_u
        · intro hf
          rw [Set.mem_singleton_iff.mp hf]
          exact hfu_π
      rw [hπ_eq1]
      exact Set.mem_insert π₁ {π₂}
  have hext_π₁_v₁ : stmtExt v₁ π₁ = {π₁, π₂} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy
      have hfu_y : f_u ∈ y := hπ_sub (Set.mem_singleton f_u)
      by_cases hft_y : f_t ∈ y
      · have hy_eq : y = π₂ :=
          Set.Subset.antisymm (mem_language_iff.mp hy_lang).1
            (fun f hf ↦ by rcases hf with rfl | rfl <;> assumption)
        rw [hy_eq]
        exact Set.mem_insert_of_mem π₁ (Set.mem_singleton π₂)
      · have hy_eq : y = π₁ := by
          ext f
          constructor
          · intro hf
            rcases (mem_language_iff.mp hy_lang).1 hf with rfl | rfl
            · exact False.elim (hft_y hf)
            · exact Set.mem_singleton f_u
          · intro hf
            rw [Set.mem_singleton_iff.mp hf]
            exact hfu_y
        rw [hy_eq]
        exact Set.mem_insert π₁ {π₂}
    · rintro (rfl | rfl)
      · exact self_mem_stmtExt hπ₁_v₁
      · exact mem_stmtExt_iff.mpr ⟨he₀_v₁,
          Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem f_t (Set.mem_singleton f_u))⟩
  have hext_π₂_v₁ : stmtExt v₁ π₂ = {π₂} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy
      exact Set.mem_singleton_iff.mpr
        (Set.Subset.antisymm (mem_language_iff.mp hy_lang).1 hπ_sub)
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact self_mem_stmtExt he₀_v₁
  have hπ₁_ne_π₂ : π₁ ≠ π₂ := by
    intro h
    have hft : f_t ∈ π₁ := h.symm ▸ by simp [π₂]
    exact hf_t_ne_u (Set.mem_singleton_iff.mp hft)
  have hcard_π₁_v₁ : (stmtExt v₁ π₁).ncard = 2 := by
    rw [hext_π₁_v₁]
    exact Set.ncard_pair hπ₁_ne_π₂
  have hcard_π₂_v₁ : (stmtExt v₁ π₂).ncard = 1 := by
    rw [hext_π₂_v₁]
    exact Set.ncard_singleton π₂
  have hutil_v₁ : utility v₁ γ = 1 := by
    have hset : {n : ℕ | ∃ π ∈ correctPolicies v₁ γ,
        n = (stmtExt v₁ π).ncard - γ.correctOutputs.ncard} = {0, 1} := by
      ext n
      simp only [Set.mem_ofPred_eq, hcp_v₁, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨π, rfl | rfl, rfl⟩
        · right; simp [hcard_π₁_v₁, γ]
        · left; simp [hcard_π₂_v₁, γ]
      · rintro (rfl | rfl)
        · exact ⟨π₂, Or.inr rfl, by simp [hcard_π₂_v₁, γ]⟩
        · exact ⟨π₁, Or.inl rfl, by simp [hcard_π₁_v₁, γ]⟩
    rw [utility_def, hset]
    have hbdd : BddAbove ({0, 1} : Set ℕ) := Set.Finite.bddAbove ((Set.finite_singleton 1).insert 0)
    have hle : sSup ({0, 1} : Set ℕ) ≤ 1 := csSup_le ⟨0, Set.mem_insert 0 {1}⟩ (by
      rintro n (rfl | rfl) <;> omega)
    have hge : 1 ≤ sSup ({0, 1} : Set ℕ) :=
      le_csSup hbdd (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    omega
  let e_f : Set (Set Bool) := {{false}, f_u}
  have he_f_v₂ : e_f ∈ language v₂ :=
    mem_language_iff.mpr ⟨Set.subset_univ _, ⟨false, by simp [e_f, f_u]⟩⟩
  have he_f_ext : e_f ∈ stmtExt v₂ π₁ :=
    mem_stmtExt_iff.mpr ⟨he_f_v₂, Set.singleton_subset_iff.mpr (by simp [e_f])⟩
  have he_f_ne_π₁ : e_f ≠ π₁ := by
    intro h
    have hmem : ({false} : Set Bool) ∈ π₁ := h ▸ by simp [e_f]
    have ht : true ∈ ({false} : Set Bool) :=
      (Set.mem_singleton_iff.mp hmem).symm ▸ Set.mem_univ true
    simp at ht
  have he_f_ne_π₂ : e_f ≠ π₂ := by
    intro h
    have hmem : ({false} : Set Bool) ∈ π₂ := h ▸ by simp [e_f]
    rcases hmem with h1 | h2
    · have ht : true ∈ ({false} : Set Bool) := h1 ▸ by simp [f_t]
      simp at ht
    · have ht : true ∈ ({false} : Set Bool) := h2 ▸ Set.mem_univ true
      simp at ht
  have hsub3 : {π₁, π₂, e_f} ⊆ stmtExt v₂ π₁ := by
    rintro y (rfl | rfl | rfl)
    · exact self_mem_stmtExt hπ₁_v₂
    · exact mem_stmtExt_iff.mpr ⟨he₀_v₂,
        Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem f_t (Set.mem_singleton f_u))⟩
    · exact he_f_ext
  have hcard3 : 3 ≤ (stmtExt v₂ π₁).ncard := by
    have hpair : ({π₂, e_f} : Set (Set (Set Bool))).ncard = 2 := Set.ncard_pair he_f_ne_π₂.symm
    have htri : ({π₁, π₂, e_f} : Set (Set (Set Bool))).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hπ₁_ne_π₂, he_f_ne_π₁.symm])
          ((Set.finite_singleton e_f).insert π₂), hpair]
    rw [← htri]
    exact Set.ncard_le_ncard hsub3 (stmtExt_finite Set.finite_univ π₁)
  have hπ₁_cp2 : π₁ ∈ correctPolicies v₂ γ := by
    rw [hcp_v₂]
    exact Set.mem_insert π₁ {π₂}
  have hv₂_fin : v₂.Finite := Set.finite_univ
  have hutil_v₂ : 2 ≤ utility v₂ γ := by
    have hle := le_utility_of_mem_correctPolicies hv₂_fin hπ₁_cp2
    have hout : γ.correctOutputs.ncard = 1 := Set.ncard_singleton e₀
    omega
  refine ⟨v₁, v₂, γ, hsub, hγ, hcp_v₁.trans hcp_v₂.symm, ?_⟩
  omega

/-- Concrete counterexample on `Φ = Fin 3`: even for the canonical restriction map
`v' ↦ restrictTask v' ρ`, there exist `ρ ∈ taskSet Set.univ` and `v ⊂ Set.univ` with
`restrictTask v ρ ∈ taskSet v`, `IsChild (restrictTask v ρ) ρ`, both policy sets nonempty, yet
`utility Set.univ ρ < utility v (restrictTask v ρ)` (`0 < 1`). -/
theorem exists_utility_univ_lt_of_restrictTask :
    ∃ (v : Set (Set (Fin 3))) (ρ : Task (Fin 3)),
      v ⊂ Set.univ ∧
      IsTask (Set.univ : Set (Set (Fin 3))) ρ ∧
      IsTask v (restrictTask v ρ) ∧
      IsChild (restrictTask v ρ) ρ ∧
      (correctPolicies v (restrictTask v ρ)).Nonempty ∧
      (correctPolicies Set.univ ρ).Nonempty ∧
      utility Set.univ ρ < utility v (restrictTask v ρ) := by
  let f₀ : Set (Fin 3) := {0}
  let f₁ : Set (Fin 3) := {1}
  let f₂ : Set (Fin 3) := {2}
  let v : Set (Set (Fin 3)) := {f₀, f₂}
  let s₀ : Set (Set (Fin 3)) := {f₀}
  let s₁ : Set (Set (Fin 3)) := {f₁}
  let s₂ : Set (Set (Fin 3)) := {f₂}
  let ρ : Task (Fin 3) := ⟨{s₀, s₁}, stmtExt (Set.univ : Set (Set (Fin 3))) s₁⟩
  have hf₀_ne_f₁ : f₀ ≠ f₁ := by
    intro h
    have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [h] at h0
    simp [f₁] at h0
  have hf₁_ne_f₂ : f₁ ≠ f₂ := by
    intro h
    have h1 : (1 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [h] at h1
    simp [f₂] at h1
  have hs₀_u : s₀ ∈ language (Set.univ : Set (Set (Fin 3))) :=
    mem_language_iff.mpr ⟨Set.subset_univ _, ⟨0, by simp [s₀, f₀]⟩⟩
  have hs₁_u : s₁ ∈ language (Set.univ : Set (Set (Fin 3))) :=
    mem_language_iff.mpr ⟨Set.subset_univ _, ⟨1, by simp [s₁, f₁]⟩⟩
  have hs₀_v : s₀ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr (Set.mem_insert f₀ {f₂}),
      ⟨0, by simp [s₀, f₀]⟩⟩
  have hs₂_v : s₂ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem f₀ rfl),
      ⟨2, by simp [s₂, f₂]⟩⟩
  have hs₀_not_ext_s₁ : s₀ ∉ stmtExt (Set.univ : Set (Set (Fin 3))) s₁ := by
    intro h
    have hmem : f₁ ∈ s₀ := (mem_stmtExt_iff.mp h).2 (Set.mem_singleton f₁)
    exact hf₀_ne_f₁ (Set.mem_singleton_iff.mp hmem).symm
  have hs₁_not_v : s₁ ∉ language v := by
    intro h
    have hmem : f₁ ∈ v := (mem_language_iff.mp h).1 (Set.mem_singleton f₁)
    rcases hmem with h0 | h2
    · exact hf₀_ne_f₁ h0.symm
    · exact hf₁_ne_f₂ h2
  have hv_ss : v ⊂ Set.univ := by
    rw [Set.ssubset_iff_of_subset (Set.subset_univ v)]
    refine ⟨f₁, Set.mem_univ _, fun hmem ↦ ?_⟩
    rcases hmem with h0 | h2
    · exact hf₀_ne_f₁ h0.symm
    · exact hf₁_ne_f₂ h2
  have hρ_task : IsTask (Set.univ : Set (Set (Fin 3))) ρ := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · have hsub : ρ.inputs ⊆ language (Set.univ : Set (Set (Fin 3))) := by
        rintro x (rfl | rfl) <;> assumption
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨∅, empty_mem_language _, fun hmem ↦ ?_⟩
      rcases hmem with h0 | h1
      · exact Set.singleton_ne_empty f₀ h0.symm
      · exact Set.singleton_ne_empty f₁ h1.symm
    · have hsub : ρ.correctOutputs ⊆ setExt (Set.univ : Set (Set (Fin 3))) ρ.inputs :=
        stmtExt_subset_setExt (Set.mem_insert_of_mem s₀ (Set.mem_singleton s₁))
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨s₀, stmtExt_subset_setExt (Set.mem_insert s₀ {s₁}) (self_mem_stmtExt hs₀_u),
        hs₀_not_ext_s₁⟩
  have hres_inputs : (restrictTask v ρ).inputs = {s₀} := by
    ext x
    simp only [restrictTask_inputs, Set.mem_inter_iff, ρ, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hx_v⟩
      · rfl
      · exact False.elim (hs₁_not_v hx_v)
    · rintro rfl
      exact ⟨Or.inl rfl, hs₀_v⟩
  have hres_outputs : (restrictTask v ρ).correctOutputs = ∅ := by
    ext y
    simp only [restrictTask_correctOutputs, Set.mem_inter_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hy_ρ hy_ext
    have hy_lang : y ∈ language v := setExt_subset_language v _ hy_ext
    have hf₁_y : f₁ ∈ y := (mem_stmtExt_iff.mp hy_ρ).2 (Set.mem_singleton f₁)
    have hf₁_v : f₁ ∈ v := (mem_language_iff.mp hy_lang).1 hf₁_y
    rcases hf₁_v with h0 | h2
    · exact hf₀_ne_f₁ h0.symm
    · exact hf₁_ne_f₂ h2
  have hres_task : IsTask v (restrictTask v ρ) := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [hres_inputs, Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hs₀_v)]
      exact ⟨∅, empty_mem_language v, fun hmem ↦ Set.singleton_ne_empty f₀ hmem.symm⟩
    · rw [hres_outputs, hres_inputs, Set.ssubset_iff_of_subset (Set.empty_subset _)]
      exact ⟨s₀, stmtExt_subset_setExt (Set.mem_singleton s₀) (self_mem_stmtExt hs₀_v),
        Set.notMem_empty s₀⟩
  have hres_child : IsChild (restrictTask v ρ) ρ := by
    refine isChild_iff.mpr ⟨?_, hres_outputs ▸ Set.empty_subset _⟩
    have hsub : ({s₀} : Set (Set (Set (Fin 3)))) ⊆ {s₀, s₁} :=
      Set.singleton_subset_iff.mpr (Set.mem_insert s₀ {s₁})
    rw [hres_inputs, Set.ssubset_iff_of_subset hsub]
    refine ⟨s₁, Set.mem_insert_of_mem s₀ (Set.mem_singleton s₁), fun hmem ↦ ?_⟩
    have hf₀_mem : f₀ ∈ s₁ := (Set.mem_singleton_iff.mp hmem).symm ▸ Set.mem_singleton f₀
    exact hf₀_ne_f₁ (Set.mem_singleton_iff.mp hf₀_mem)
  have hs₂_corr_res : s₂ ∈ correctPolicies v (restrictTask v ρ) := by
    refine mem_correctPolicies_iff.mpr ⟨hs₂_v, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy_in, hy_s₂⟩
      rw [hres_inputs] at hy_in
      rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
      rw [Set.mem_singleton_iff.mp hx_in] at hy_x
      obtain ⟨⟨_, φ, hφ⟩, hs₀_y⟩ := mem_stmtExt_iff.mp hy_x
      have hs₂_y := (mem_stmtExt_iff.mp hy_s₂).2
      have hφ₀ : φ ∈ f₀ := Set.mem_sInter.mp hφ f₀ (hs₀_y (Set.mem_singleton f₀))
      have hφ₂ : φ ∈ f₂ := Set.mem_sInter.mp hφ f₂ (hs₂_y (Set.mem_singleton f₂))
      simp only [f₀, f₂, Set.mem_singleton_iff] at hφ₀ hφ₂
      omega
    · rw [hres_outputs]
      exact Set.empty_subset _
  have hs₁_corr_ρ : s₁ ∈ correctPolicies Set.univ ρ := by
    refine mem_correctPolicies_iff.mpr ⟨hs₁_u, Set.Subset.antisymm Set.inter_subset_right ?_⟩
    exact Set.subset_inter
      (stmtExt_subset_setExt (Set.mem_insert_of_mem s₀ (Set.mem_singleton s₁)))
      Set.Subset.rfl
  have hcp_u_eq : correctPolicies Set.univ ρ = {s₁} := by
    ext π
    rw [Set.mem_singleton_iff]
    constructor
    · intro hπ
      obtain ⟨_, hπ_eq⟩ := mem_correctPolicies_iff.mp hπ
      have hs₁_π : s₁ ∈ stmtExt (Set.univ : Set (Set (Fin 3))) π :=
        correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ (self_mem_stmtExt hs₁_u)
      have hsub : π ⊆ s₁ := (mem_stmtExt_iff.mp hs₁_π).2
      rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
      · exfalso
        have hs₀_mem : s₀ ∈ setExt (Set.univ : Set (Set (Fin 3))) ρ.inputs ∩
            stmtExt (Set.univ : Set (Set (Fin 3))) (∅ : Set (Set (Fin 3))) :=
          ⟨stmtExt_subset_setExt (Set.mem_insert s₀ {s₁}) (self_mem_stmtExt hs₀_u),
            mem_stmtExt_iff.mpr ⟨hs₀_u, Set.empty_subset _⟩⟩
        rw [hπ_eq] at hs₀_mem
        exact hs₀_not_ext_s₁ hs₀_mem
      · rfl
    · rintro rfl
      exact hs₁_corr_ρ
  have hutil_u : utility Set.univ ρ = 0 := by
    have hset : {n : ℕ | ∃ π ∈ correctPolicies Set.univ ρ,
        n = (stmtExt Set.univ π).ncard - ρ.correctOutputs.ncard} = {0} := by
      ext n
      simp [hcp_u_eq, ρ]
    rw [utility_def, hset, csSup_singleton]
  have hv_fin : v.Finite := (Set.finite_singleton f₂).insert f₀
  have hutil_v : 1 ≤ utility v (restrictTask v ρ) := by
    have hle := le_utility_of_mem_correctPolicies hv_fin hs₂_corr_res
    have hpos : 0 < (stmtExt v s₂).ncard :=
      (Set.ncard_pos (stmtExt_finite hv_fin s₂)).mpr ⟨s₂, self_mem_stmtExt hs₂_v⟩
    rw [hres_outputs, Set.ncard_empty] at hle
    omega
  refine ⟨v, ρ, hv_ss, hρ_task, hres_task, hres_child, ⟨s₂, hs₂_corr_res⟩, ⟨s₁, hs₁_corr_ρ⟩, ?_⟩
  omega

end LimitsAndBounds

end Papers.arxiv_2302_00843

end
