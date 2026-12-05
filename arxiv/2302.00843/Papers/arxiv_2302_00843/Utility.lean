module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Timothy Bennett, "Computational Dualism and Objective Superintelligence",
arXiv:2302.00843 (v1), https://arxiv.org/abs/2302.00843 (DOI: 10.1007/978-3-031-65572-2_3).
Original paper copyright (c) 2023 Michael Timothy Bennett, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2302_00843.Learning

/-!
# Utility of Intelligence (`arXiv:2302.00843`)

Formalization of Definition 6 (*utility of intelligence*) from Section 3 of Michael Timothy
Bennett, *Computational Dualism and Objective Superintelligence* (`arXiv:2302.00843v1`,
<https://arxiv.org/abs/2302.00843>).

For a `v`-task `γ` under a finite vocabulary `v : Set (Set Φ)`, `utility v γ` is the maximum
excess cardinality `(stmtExt v π).ncard - γ.correctOutputs.ncard` over correct policies
`π ∈ correctPolicies v γ`, while `policyWeaknessSpan v γ` measures the difference in extension
cardinality between the weakest and strongest correct policies in `correctPolicies v γ`.

## Main declarations

* `Papers.arxiv_2302_00843.utility`, `Papers.arxiv_2302_00843.utility_bddAbove`,
  `Papers.arxiv_2302_00843.le_utility_of_mem_correctPolicies`,
  `Papers.arxiv_2302_00843.exists_mem_correctPolicies_utility_eq`,
  `Papers.arxiv_2302_00843.utility_eq_sub_ncard_of_isMaximalUnder`,
  `Papers.arxiv_2302_00843.utility_add_ncard_eq_stmtExt_of_isMaximalUnder`:
  utility of intelligence and its attainment at `weaknessProxy`-maximal policies.
* `Papers.arxiv_2302_00843.policyWeaknessSpan`,
  `Papers.arxiv_2302_00843.policyWeaknessSpan_le_utility`,
  `Papers.arxiv_2302_00843.policyWeaknessSpan_eq_utility_of_exists_stmtExt_eq`:
  comparison between policy-weakness span and `utility`.
* `Papers.arxiv_2302_00843.exists_policyWeaknessSpan_lt_utility`,
  `Papers.arxiv_2302_00843.exists_utility_pos_correctPolicies_univ_empty`:
  concrete `Fin 3` witnesses separating `policyWeaknessSpan` from `utility` and demonstrating
  positive utility in a restricted vocabulary when `correctPolicies Set.univ γ = ∅`.

## Source correspondence

* Section 3, Definition 6 (`\label{utility}`, `main.tex` lines 258–259):
  `Papers.arxiv_2302_00843.utility`, `Papers.arxiv_2302_00843.policyWeaknessSpan`,
  `Papers.arxiv_2302_00843.policyWeaknessSpan_le_utility`,
  `Papers.arxiv_2302_00843.policyWeaknessSpan_eq_utility_of_exists_stmtExt_eq`,
  `Papers.arxiv_2302_00843.exists_policyWeaknessSpan_lt_utility`.
-/

public section

namespace Papers.arxiv_2302_00843

universe u

section Utility

variable {Φ : Type u}

/-- The *utility of intelligence* `ε(γ)` of task `γ` in vocabulary `v`, defined as the supremum
of `(stmtExt v π).ncard - γ.correctOutputs.ncard` over `π ∈ correctPolicies v γ`
(defaulting to `0` when `correctPolicies v γ` is empty). -/
@[expose]
noncomputable def utility (v : Set (Set Φ)) (γ : Task Φ) : ℕ :=
  sSup {n : ℕ | ∃ π ∈ correctPolicies v γ,
    n = (stmtExt v π).ncard - γ.correctOutputs.ncard}

/-- Definitional unfolding of `utility`. -/
theorem utility_def (v : Set (Set Φ)) (γ : Task Φ) :
    utility v γ = sSup {n : ℕ | ∃ π ∈ correctPolicies v γ,
      n = (stmtExt v π).ncard - γ.correctOutputs.ncard} := rfl

/-- If `correctPolicies v γ` is empty, `utility v γ` is `0`. -/
theorem utility_eq_zero_of_correctPolicies_eq_empty {v : Set (Set Φ)} {γ : Task Φ}
    (h : correctPolicies v γ = ∅) : utility v γ = 0 := by
  rw [utility_def, h]
  simp

/-- Under a finite vocabulary `v`, the set of extension-excess values defining `utility v γ` is
bounded above by `(language v).ncard`. -/
theorem utility_bddAbove {v : Set (Set Φ)} (hv : v.Finite) (γ : Task Φ) :
    BddAbove {n : ℕ | ∃ π ∈ correctPolicies v γ,
      n = (stmtExt v π).ncard - γ.correctOutputs.ncard} := by
  refine ⟨(language v).ncard, ?_⟩
  rintro n ⟨π, _, rfl⟩
  have hle : (stmtExt v π).ncard ≤ (language v).ncard :=
    Set.ncard_le_ncard (stmtExt_subset_language v π) (language_finite hv)
  omega

/-- Under a finite vocabulary `v`, every correct policy `π ∈ correctPolicies v γ` has
`(stmtExt v π).ncard - γ.correctOutputs.ncard ≤ utility v γ`. -/
theorem le_utility_of_mem_correctPolicies {v : Set (Set Φ)} (hv : v.Finite) {γ : Task Φ}
    {π : Set (Set Φ)} (hπ : π ∈ correctPolicies v γ) :
    (stmtExt v π).ncard - γ.correctOutputs.ncard ≤ utility v γ :=
  le_csSup (utility_bddAbove hv γ) ⟨π, hπ, rfl⟩

/-- Under a finite vocabulary `v`, if `(correctPolicies v γ).Nonempty`, then some correct policy
`π ∈ correctPolicies v γ` attains `utility v γ`. -/
theorem exists_mem_correctPolicies_utility_eq {v : Set (Set Φ)} (hv : v.Finite) {γ : Task Φ}
    (hne : (correctPolicies v γ).Nonempty) :
    ∃ π ∈ correctPolicies v γ, utility v γ = (stmtExt v π).ncard - γ.correctOutputs.ncard := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have hmem : utility v γ ∈ {n : ℕ | ∃ π ∈ correctPolicies v γ,
      n = (stmtExt v π).ncard - γ.correctOutputs.ncard} :=
    Nat.sSup_mem ⟨(stmtExt v π₀).ncard - γ.correctOutputs.ncard, π₀, hπ₀, rfl⟩
      (utility_bddAbove hv γ)
  rcases hmem with ⟨π, hπ, heq⟩
  exact ⟨π, hπ, heq⟩

/-- Under a finite vocabulary `v`, any policy `π` maximising `weaknessProxy v` in
`correctPolicies v γ` attains `utility v γ`. -/
theorem utility_eq_sub_ncard_of_isMaximalUnder {v : Set (Set Φ)} (hv : v.Finite) {γ : Task Φ}
    {π : Set (Set Φ)} (hmax : IsMaximalUnder (weaknessProxy v) (correctPolicies v γ) π) :
    utility v γ = (stmtExt v π).ncard - γ.correctOutputs.ncard := by
  obtain ⟨hπ, hno⟩ := isMaximalUnder_iff.mp hmax
  refine le_antisymm ?_ (le_utility_of_mem_correctPolicies hv hπ)
  obtain ⟨π', hπ', heq⟩ := exists_mem_correctPolicies_utility_eq hv ⟨π, hπ⟩
  rw [heq]
  have hle : (stmtExt v π').ncard ≤ (stmtExt v π).ncard := by
    by_contra hgt
    exact hno π' hπ' ((weaknessProxy_iff_ncard hv).mpr (not_le.mp hgt))
  omega

/-- For any policy `π` maximising `weaknessProxy v` in `correctPolicies v γ` under a finite
vocabulary `v`, `(stmtExt v π).ncard = utility v γ + γ.correctOutputs.ncard`. -/
theorem utility_add_ncard_eq_stmtExt_of_isMaximalUnder {v : Set (Set Φ)} (hv : v.Finite)
    {γ : Task Φ} {π : Set (Set Φ)}
    (hmax : IsMaximalUnder (weaknessProxy v) (correctPolicies v γ) π) :
    utility v γ + γ.correctOutputs.ncard = (stmtExt v π).ncard := by
  have hπ : π ∈ correctPolicies v γ := (isMaximalUnder_iff.mp hmax).1
  have hsub : γ.correctOutputs ⊆ stmtExt v π :=
    correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ
  have hle : γ.correctOutputs.ncard ≤ (stmtExt v π).ncard :=
    Set.ncard_le_ncard hsub (stmtExt_finite hv π)
  rw [utility_eq_sub_ncard_of_isMaximalUnder hv hmax]
  omega

/-- The difference `(max |E_π|) - (min |E_π|)` in weakness between the weakest and strongest
correct policies in `correctPolicies v γ`. -/
@[expose]
noncomputable def policyWeaknessSpan (v : Set (Set Φ)) (γ : Task Φ) : ℕ :=
  sSup {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} -
    sInf {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard}

/-- Definitional unfolding of `policyWeaknessSpan`. -/
theorem policyWeaknessSpan_def (v : Set (Set Φ)) (γ : Task Φ) :
    policyWeaknessSpan v γ =
      sSup {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} -
        sInf {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} := rfl

private lemma policyWeakness_bddAbove {v : Set (Set Φ)} (hv : v.Finite) (γ : Task Φ) :
    BddAbove {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} := by
  refine ⟨(language v).ncard, ?_⟩
  rintro n ⟨π, _, rfl⟩
  exact Set.ncard_le_ncard (stmtExt_subset_language v π) (language_finite hv)

/-- Under a finite vocabulary `v` with `(correctPolicies v γ).Nonempty`, the weakness span
`policyWeaknessSpan v γ` between the weakest and strongest correct policies is at most
`utility v γ`. -/
theorem policyWeaknessSpan_le_utility {v : Set (Set Φ)} (hv : v.Finite) {γ : Task Φ}
    (hne : (correctPolicies v γ).Nonempty) :
    policyWeaknessSpan v γ ≤ utility v γ := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have hnon : {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard}.Nonempty :=
    ⟨(stmtExt v π₀).ncard, π₀, hπ₀, rfl⟩
  obtain ⟨πmax, hπmax, heq_max⟩ := Nat.sSup_mem hnon (policyWeakness_bddAbove hv γ)
  obtain ⟨πmin, hπmin, heq_min⟩ := Nat.sInf_mem hnon
  have hsub_min : γ.correctOutputs ⊆ stmtExt v πmin :=
    correctOutputs_subset_stmtExt_of_mem_correctPolicies hπmin
  have hle_min : γ.correctOutputs.ncard ≤ (stmtExt v πmin).ncard :=
    Set.ncard_le_ncard hsub_min (stmtExt_finite hv πmin)
  have hutil := le_utility_of_mem_correctPolicies hv hπmax
  rw [policyWeaknessSpan_def, heq_max, heq_min]
  omega

/-- Under a finite vocabulary `v`, if some correct policy `π ∈ correctPolicies v γ` has
`stmtExt v π = γ.correctOutputs`, then `policyWeaknessSpan v γ = utility v γ`. -/
theorem policyWeaknessSpan_eq_utility_of_exists_stmtExt_eq {v : Set (Set Φ)} (hv : v.Finite)
    {γ : Task Φ} (hstrong : ∃ π ∈ correctPolicies v γ, stmtExt v π = γ.correctOutputs) :
    policyWeaknessSpan v γ = utility v γ := by
  obtain ⟨πs, hπs, hext_s⟩ := hstrong
  have hnon : {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard}.Nonempty :=
    ⟨(stmtExt v πs).ncard, πs, hπs, rfl⟩
  obtain ⟨πmax, hπmax, heq_max⟩ := Nat.sSup_mem hnon (policyWeakness_bddAbove hv γ)
  obtain ⟨πmin, hπmin, heq_min⟩ := Nat.sInf_mem hnon
  have hmin_le : sInf {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} ≤
      γ.correctOutputs.ncard := by
    rw [← hext_s]
    exact Nat.sInf_le ⟨πs, hπs, rfl⟩
  have hle_min : γ.correctOutputs.ncard ≤ (stmtExt v πmin).ncard :=
    Set.ncard_le_ncard (correctOutputs_subset_stmtExt_of_mem_correctPolicies hπmin)
      (stmtExt_finite hv πmin)
  have hmin_eq : sInf {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} =
      γ.correctOutputs.ncard := by
    omega
  obtain ⟨πu, hπu, heq_u⟩ := exists_mem_correctPolicies_utility_eq hv ⟨πs, hπs⟩
  have hle_max : (stmtExt v πu).ncard ≤
      sSup {n : ℕ | ∃ π ∈ correctPolicies v γ, n = (stmtExt v π).ncard} :=
    le_csSup (policyWeakness_bddAbove hv γ) ⟨πu, hπu, rfl⟩
  have hle_util := policyWeaknessSpan_le_utility hv ⟨πs, hπs⟩
  rw [policyWeaknessSpan_def, hmin_eq] at hle_util ⊢
  omega

private lemma fin3_utility_witness_eq_e0 {y : Set (Set (Fin 3))}
    (hy_lang : y ∈ language ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))))
    (h0 : ({0, 1} : Set (Fin 3)) ∈ y) (h1 : ({1, 2} : Set (Fin 3)) ∈ y) :
    y = ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := by
  obtain ⟨hsub_v, φ, hφ⟩ := mem_language_iff.mp hy_lang
  have hφ0 : φ ∈ ({0, 1} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h0
  have hφ1 : φ ∈ ({1, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h1
  have h2_not : ({0, 2} : Set (Fin 3)) ∉ y := by
    intro h2
    have hφ2 : φ ∈ ({0, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ0 hφ1 hφ2
    omega
  ext f
  constructor
  · intro hf
    rcases hsub_v hf with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (h2_not hf)
  · rintro (rfl | rfl) <;> assumption

private lemma fin3_utility_witness_eq_e1 {y : Set (Set (Fin 3))}
    (hy_lang : y ∈ language ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))))
    (h1 : ({1, 2} : Set (Fin 3)) ∈ y) (h2 : ({0, 2} : Set (Fin 3)) ∈ y) :
    y = ({{1, 2}, {0, 2}} : Set (Set (Fin 3))) := by
  obtain ⟨hsub_v, φ, hφ⟩ := mem_language_iff.mp hy_lang
  have hφ1 : φ ∈ ({1, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h1
  have hφ2 : φ ∈ ({0, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h2
  have h0_not : ({0, 1} : Set (Fin 3)) ∉ y := by
    intro h0
    have hφ0 : φ ∈ ({0, 1} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ0 hφ1 hφ2
    omega
  ext f
  constructor
  · intro hf
    rcases hsub_v hf with rfl | rfl | rfl
    · exact False.elim (h0_not hf)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;> assumption

private lemma fin3_cycle_witness_facts :
    let f₀ : Set (Fin 3) := {0, 1}
    let f₁ : Set (Fin 3) := {1, 2}
    let f₂ : Set (Fin 3) := {0, 2}
    let v : Set (Set (Fin 3)) := {f₀, f₁, f₂}
    let γ : Task (Fin 3) := ⟨{{f₀}, {f₂}}, {{f₀, f₁}, {f₁, f₂}}⟩
    let π : Set (Set (Fin 3)) := {f₁}
    v ⊂ Set.univ ∧ v.Finite ∧ IsTask v γ ∧ correctPolicies v γ = {π} ∧
      policyWeaknessSpan v γ = 0 ∧ utility v γ = 1 ∧ correctPolicies Set.univ γ = ∅ := by
  let f₀ : Set (Fin 3) := {0, 1}
  let f₁ : Set (Fin 3) := {1, 2}
  let f₂ : Set (Fin 3) := {0, 2}
  let v : Set (Set (Fin 3)) := {f₀, f₁, f₂}
  let i₀ : Set (Set (Fin 3)) := {f₀}
  let i₁ : Set (Set (Fin 3)) := {f₂}
  let e₀ : Set (Set (Fin 3)) := {f₀, f₁}
  let e₁ : Set (Set (Fin 3)) := {f₁, f₂}
  let γ : Task (Fin 3) := ⟨{i₀, i₁}, {e₀, e₁}⟩
  let π : Set (Set (Fin 3)) := {f₁}
  have hv_ss : v ⊂ Set.univ := by
    rw [Set.ssubset_iff_of_subset (Set.subset_univ v)]
    refine ⟨({1} : Set (Fin 3)), Set.mem_univ _, fun hmem ↦ ?_⟩
    rcases hmem with h0 | h1 | h2
    · have h0' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h0 ▸ by simp [f₀]
      simp at h0'
    · have h2' : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h1 ▸ by simp [f₁]
      simp at h2'
    · have h0' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h2 ▸ by simp [f₂]
      simp at h0'
  have hv_fin : v.Finite := ((Set.finite_singleton f₂).insert f₁).insert f₀
  have hf₀_mem : f₀ ∈ v := Set.mem_insert f₀ _
  have hf₁_mem : f₁ ∈ v := Set.mem_insert_of_mem f₀ (Set.mem_insert f₁ _)
  have hf₂_mem : f₂ ∈ v :=
    Set.mem_insert_of_mem f₀ (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
  have hi₀_lang : i₀ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₀_mem, ⟨0, by simp [i₀, f₀]⟩⟩
  have hi₁_lang : i₁ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₂_mem, ⟨0, by simp [i₁, f₂]⟩⟩
  have he₀_lang : e₀ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨1, by simp [e₀, f₀, f₁]⟩⟩
    rintro f (rfl | rfl) <;> assumption
  have he₁_lang : e₁ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨2, by simp [e₁, f₁, f₂]⟩⟩
    rintro f (rfl | rfl) <;> assumption
  have hπ_lang : π ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₁_mem, ⟨1, by simp [π, f₁]⟩⟩
  have hi₀_ne_e₀ : i₀ ≠ e₀ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₀]
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [Set.mem_singleton_iff.mp hmem] at h2
    simp [f₀] at h2
  have hi₀_ne_e₁ : i₀ ≠ e₁ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₁]
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [Set.mem_singleton_iff.mp hmem] at h2
    simp [f₀] at h2
  have he₀_ne_e₁ : e₀ ≠ e₁ := by
    intro h
    have hmem : f₀ ∈ e₁ := h ▸ by simp [e₀]
    rcases hmem with h0 | h0
    · have h0' : (0 : Fin 3) ∈ f₀ := by simp [f₀]
      rw [h0] at h0'
      simp [f₁] at h0'
    · have h1' : (1 : Fin 3) ∈ f₀ := by simp [f₀]
      rw [h0] at h1'
      simp [f₂] at h1'
  have hγ : IsTask v γ := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · have hsub : γ.inputs ⊆ language v := by
        rintro x (rfl | rfl) <;> assumption
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨∅, empty_mem_language v, fun hmem ↦ ?_⟩
      rcases hmem with h0 | h1
      · exact Set.singleton_ne_empty f₀ h0.symm
      · exact Set.singleton_ne_empty f₂ h1.symm
    · have hsub : γ.correctOutputs ⊆ setExt v γ.inputs := by
        rintro x (rfl | rfl)
        · exact stmtExt_subset_setExt (Set.mem_insert i₀ {i₁})
            (mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩)
        · exact stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))
            (mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩)
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨i₀, stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) (self_mem_stmtExt hi₀_lang),
        fun hmem ↦ ?_⟩
      rcases hmem with h0 | h1
      · exact hi₀_ne_e₀ h0
      · exact hi₀_ne_e₁ h1
  have hπ_corr : π ∈ correctPolicies v γ := by
    refine mem_correctPolicies_iff.mpr ⟨hπ_lang, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy_in, hy_π⟩
      obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy_π
      have hf₁_y : f₁ ∈ y := hπ_sub (Set.mem_singleton f₁)
      rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
      obtain ⟨_, hx_sub⟩ := mem_stmtExt_iff.mp hy_x
      rcases hx_in with rfl | rfl
      · rw [fin3_utility_witness_eq_e0 hy_lang (hx_sub (Set.mem_singleton f₀)) hf₁_y]
        exact Set.mem_insert e₀ {e₁}
      · rw [fin3_utility_witness_eq_e1 hy_lang hf₁_y (hx_sub (Set.mem_singleton f₂))]
        exact Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)
    · rintro y (rfl | rfl)
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert i₀ {i₁})
          (mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩),
          mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩⟩
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁))
          (mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩),
          mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩⟩
  have hcp_eq : correctPolicies v γ = {π} := by
    ext π'
    rw [Set.mem_singleton_iff]
    constructor
    · intro hπ'
      obtain ⟨_, hπ'_eq⟩ := mem_correctPolicies_iff.mp hπ'
      have he₀_sub : e₀ ∈ stmtExt v π' :=
        correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ' (Set.mem_insert e₀ {e₁})
      have he₁_sub : e₁ ∈ stmtExt v π' :=
        correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ'
          (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁))
      have hsub_π : π' ⊆ π := by
        intro f hf
        rcases (mem_stmtExt_iff.mp he₀_sub).2 hf with rfl | rfl
        · rcases (mem_stmtExt_iff.mp he₁_sub).2 hf with h1 | h2
          · exact False.elim (by
              have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
              rw [h1] at h0
              simp [f₁] at h0)
          · exact False.elim (by
              have h1 : (1 : Fin 3) ∈ f₀ := by simp [f₀]
              rw [h2] at h1
              simp [f₂] at h1)
        · exact Set.mem_singleton f₁
      rcases Set.subset_singleton_iff_eq.mp hsub_π with rfl | rfl
      · exfalso
        have hi₀_mem : i₀ ∈ setExt v γ.inputs ∩ stmtExt v (∅ : Set (Set (Fin 3))) :=
          ⟨stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) (self_mem_stmtExt hi₀_lang),
            mem_stmtExt_iff.mpr ⟨hi₀_lang, Set.empty_subset _⟩⟩
        rw [hπ'_eq] at hi₀_mem
        rcases hi₀_mem with h0 | h1
        · exact hi₀_ne_e₀ h0
        · exact hi₀_ne_e₁ h1
      · rfl
    · rintro rfl
      exact hπ_corr
  have hext_eq : stmtExt v π = {π, e₀, e₁} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy_lang, hπ_sub⟩ := mem_stmtExt_iff.mp hy
      have hf₁_y : f₁ ∈ y := hπ_sub (Set.mem_singleton f₁)
      obtain ⟨hsub_v, _⟩ := mem_language_iff.mp hy_lang
      by_cases hf₀_y : f₀ ∈ y
      · rw [fin3_utility_witness_eq_e0 hy_lang hf₀_y hf₁_y]
        exact Set.mem_insert_of_mem π (Set.mem_insert e₀ {e₁})
      · by_cases hf₂_y : f₂ ∈ y
        · rw [fin3_utility_witness_eq_e1 hy_lang hf₁_y hf₂_y]
          exact Set.mem_insert_of_mem π (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁))
        · have hy_eq : y = π := by
            ext f
            constructor
            · intro hf
              rcases hsub_v hf with rfl | rfl | rfl
              · exact False.elim (hf₀_y hf)
              · exact Set.mem_singleton f₁
              · exact False.elim (hf₂_y hf)
            · intro hf
              rw [Set.mem_singleton_iff.mp hf]
              exact hf₁_y
          rw [hy_eq]
          exact Set.mem_insert π {e₀, e₁}
    · rintro (rfl | rfl | rfl)
      · exact self_mem_stmtExt hπ_lang
      · exact mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩
      · exact mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩
  have hπ_ne_e₀ : π ≠ e₀ := by
    intro h
    have hmem : f₀ ∈ π := h.symm ▸ by simp [e₀]
    have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [Set.mem_singleton_iff.mp hmem] at h0
    simp [f₁] at h0
  have hπ_ne_e₁ : π ≠ e₁ := by
    intro h
    have hmem : f₂ ∈ π := h.symm ▸ by simp [e₁]
    have h0 : (0 : Fin 3) ∈ f₂ := by simp [f₂]
    rw [Set.mem_singleton_iff.mp hmem] at h0
    simp [f₁] at h0
  have hcard_ext : (stmtExt v π).ncard = 3 := by
    rw [hext_eq, Set.ncard_insert_of_notMem (by simp [hπ_ne_e₀, hπ_ne_e₁])
        ((Set.finite_singleton e₁).insert e₀),
      Set.ncard_pair he₀_ne_e₁]
  have hcard_out : γ.correctOutputs.ncard = 2 := by
    change ({e₀, e₁} : Set (Set (Set (Fin 3)))).ncard = 2
    exact Set.ncard_pair he₀_ne_e₁
  have hspan : policyWeaknessSpan v γ = 0 := by
    have hset : {n : ℕ | ∃ π' ∈ correctPolicies v γ, n = (stmtExt v π').ncard} = {3} := by
      ext n
      simp [hcp_eq, hcard_ext]
    rw [policyWeaknessSpan_def, hset, csSup_singleton, csInf_singleton, Nat.sub_self]
  have hutil : utility v γ = 1 := by
    have hset : {n : ℕ | ∃ π' ∈ correctPolicies v γ,
        n = (stmtExt v π').ncard - γ.correctOutputs.ncard} = {1} := by
      ext n
      simp [hcp_eq, hcard_ext, hcard_out]
    rw [utility_def, hset, csSup_singleton]
  have hcp_u_empty : correctPolicies Set.univ γ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro π' hπ'
    obtain ⟨_, hπ'_eq⟩ := mem_correctPolicies_iff.mp hπ'
    have he₀_π : e₀ ∈ stmtExt (Set.univ : Set (Set (Fin 3))) π' :=
      correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ' (Set.mem_insert e₀ {e₁})
    have he₁_π : e₁ ∈ stmtExt (Set.univ : Set (Set (Fin 3))) π' :=
      correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ'
        (Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁))
    have hsub_π : π' ⊆ π := by
      intro f hf
      rcases (mem_stmtExt_iff.mp he₀_π).2 hf with rfl | rfl
      · rcases (mem_stmtExt_iff.mp he₁_π).2 hf with h1 | h2
        · exact False.elim (by
            have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
            rw [h1] at h0
            simp [f₁] at h0)
        · exact False.elim (by
            have h1 : (1 : Fin 3) ∈ f₀ := by simp [f₀]
            rw [h2] at h1
            simp [f₂] at h1)
      · exact Set.mem_singleton f₁
    rcases Set.subset_singleton_iff_eq.mp hsub_π with rfl | rfl
    · have hi₀_u : i₀ ∈ language (Set.univ : Set (Set (Fin 3))) :=
        language_mono (Set.subset_univ v) hi₀_lang
      have hi₀_mem : i₀ ∈ setExt (Set.univ : Set (Set (Fin 3))) γ.inputs ∩
          stmtExt (Set.univ : Set (Set (Fin 3))) (∅ : Set (Set (Fin 3))) :=
        ⟨stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) (self_mem_stmtExt hi₀_u),
          mem_stmtExt_iff.mpr ⟨hi₀_u, Set.empty_subset _⟩⟩
      rw [hπ'_eq] at hi₀_mem
      rcases hi₀_mem with h0 | h1
      · exact hi₀_ne_e₀ h0
      · exact hi₀_ne_e₁ h1
    · let y : Set (Set (Fin 3)) := {f₀, f₁, ({1} : Set (Fin 3))}
      have hy_u : y ∈ language (Set.univ : Set (Set (Fin 3))) :=
        mem_language_iff.mpr ⟨Set.subset_univ _, ⟨1, by simp [y, f₀, f₁]⟩⟩
      have hy_in : y ∈ setExt (Set.univ : Set (Set (Fin 3))) γ.inputs :=
        stmtExt_subset_setExt (Set.mem_insert i₀ {i₁})
          (mem_stmtExt_iff.mpr ⟨hy_u, Set.singleton_subset_iff.mpr (by simp [y])⟩)
      have hy_π : y ∈ stmtExt (Set.univ : Set (Set (Fin 3))) π :=
        mem_stmtExt_iff.mpr ⟨hy_u, Set.singleton_subset_iff.mpr (by simp [y])⟩
      have hy_corr : y ∈ γ.correctOutputs := hπ'_eq ▸ ⟨hy_in, hy_π⟩
      have h1_mem : ({1} : Set (Fin 3)) ∈ y := by simp [y]
      rcases hy_corr with h0 | h1
      · rw [h0] at h1_mem
        rcases h1_mem with h_f₀ | h_f₁
        · have h0' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h_f₀ ▸ by simp [f₀]
          simp at h0'
        · have h2' : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h_f₁ ▸ by simp [f₁]
          simp at h2'
      · rw [h1] at h1_mem
        rcases h1_mem with h_f₁ | h_f₂
        · have h2' : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := h_f₁ ▸ by simp [f₁]
          simp at h2'
        · have h0' : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := h_f₂ ▸ by simp [f₂]
          simp at h0'
  exact ⟨hv_ss, hv_fin, hγ, hcp_eq, hspan, hutil, hcp_u_empty⟩

/-- Concrete witness on `Φ = Fin 3` showing that `policyWeaknessSpan v γ` can be strictly
smaller than `utility v γ`: here `γ` is a valid `v`-task with a singleton `correctPolicies v γ`,
so `policyWeaknessSpan v γ = 0` while `utility v γ = 1`. -/
theorem exists_policyWeaknessSpan_lt_utility :
    ∃ (v : Set (Set (Fin 3))) (γ : Task (Fin 3)),
      v.Finite ∧
      IsTask v γ ∧
      (correctPolicies v γ).Nonempty ∧
      policyWeaknessSpan v γ = 0 ∧
      utility v γ = 1 := by
  obtain ⟨_, hv_fin, hγ, hcp_eq, hspan, hutil, _⟩ := fin3_cycle_witness_facts
  exact ⟨_, _, hv_fin, hγ, hcp_eq ▸ Set.singleton_nonempty _, hspan, hutil⟩

/-- Concrete counterexample on `Φ = Fin 3` showing that a proper vocabulary `v ⊂ Set.univ` can
have `0 < utility v γ` for a fixed valid `v`-task `γ` while `correctPolicies Set.univ γ = ∅`
(so `utility Set.univ γ = 0 < utility v γ`). -/
theorem exists_utility_pos_correctPolicies_univ_empty :
    ∃ (v : Set (Set (Fin 3))) (γ : Task (Fin 3)),
      v ⊂ Set.univ ∧
      IsTask v γ ∧
      0 < utility v γ ∧
      correctPolicies Set.univ γ = ∅ ∧
      utility Set.univ γ < utility v γ := by
  obtain ⟨hv_ss, _, hγ, _, _, hutil, hcp_u_empty⟩ := fin3_cycle_witness_facts
  have hutil_u_eq : utility Set.univ
      (⟨{{{0, 1}}, {{0, 2}}}, {{{0, 1}, {1, 2}}, {{1, 2}, {0, 2}}}⟩ : Task (Fin 3)) = 0 :=
    utility_eq_zero_of_correctPolicies_eq_empty hcp_u_empty
  exact ⟨_, _, hv_ss, hγ, by omega, hcp_u_empty, by omega⟩

end Utility

end Papers.arxiv_2302_00843

end
