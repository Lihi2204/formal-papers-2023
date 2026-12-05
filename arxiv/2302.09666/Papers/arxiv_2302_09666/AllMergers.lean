module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_09666.ConflictResolution
public import Papers.arxiv_2302_09666.RefluenceAlgorithm

/-!
# Special Conflict Classification and Four-Pass All-Mergers Algorithm

Formalization of Section 6 (`\label{sec:all-mergers}`, lines 1921–2017) of `arXiv:2302.09666v1`:
the four special conflict classes on jointly refluent canonical sets, the four-pass
nondeterministic merger-generation algorithm, and its soundness and
completeness equivalence with `IsMerger`, proved under standard Lean axioms.

## Main declarations

* `HasType1Conflict`, `HasType2Conflict`, `HasType3Conflict`, `HasType4Conflict`,
  `exists_specialConflict_of_not_isConflictFree_biUnion`,
  `not_isConflictFree_biUnion_iff_specialConflict`.
* `sortedNodes`, `PassList`, `Pass1Step`, `Pass1Rel`, `IsType2Parent`, `Pass2Step`, `Pass2Rel`,
  `Pass3Step`, `Pass3Rel`, `Pass4Step`, `Pass4Rel`, `AlgAllMergers`.
* `isMerger_of_algAllMergers`, `exists_mem_of_fileInput_of_isMerger`,
  `not_mem_destructor_above_of_not_mem_destructor_at_type2`, `algAllMergers_of_isMerger`,
  `algAllMergers_iff_isMerger`.

## Source correspondence

* `\label{sec:all-mergers}` (Section 6, lines 1927–1941): `HasType1Conflict`–`HasType4Conflict`,
  `exists_specialConflict_of_not_isConflictFree_biUnion`.
* `\label{alg:xxx}` (Section 6, Algorithm 7, lines 1942–2017): `Pass1Step`–`Pass4Step`,
  `Pass1Rel`–`Pass4Rel`, `AlgAllMergers`, `isMerger_of_algAllMergers`, `algAllMergers_of_isMerger`,
  `algAllMergers_iff_isMerger`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Joint Refluence Helpers and Special Conflict Classification -/

section RefluenceHelpers

theorem exists_common_fs_spec {ι N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A) :
    ∃ Φ : Filesystem N C,
      (∀ {σ : Cmd N C}, σ ∈ Finset.univ.biUnion A → Φ σ.node = σ.input ∧ σ.input ≠ σ.output) ∧
      (∀ {σ : Cmd N C} {m : N}, σ ∈ Finset.univ.biUnion A → σ.input = .dir → σ.output ≠ .dir →
        IsProperAncestor σ.node m → Φ m ≠ .empty →
        ⟨m, Φ m, .empty⟩ ∈ Finset.univ.biUnion A) ∧
      (∀ {τ : Cmd N C} {m : N}, τ ∈ Finset.univ.biUnion A → τ.input = .empty →
        τ.output ≠ .empty → IsProperAncestor m τ.node → Φ m ≠ .dir →
        ⟨m, Φ m, .dir⟩ ∈ Finset.univ.biUnion A) := by
  obtain ⟨hcan, Φ, hΦ⟩ := areJointlyRefluent_iff.mp hjr
  have hc1 : ∀ i, Claim1Cond (A i) Φ := fun i ↦ (setApplicable_iff_claim1Cond (hcan i)).mp (hΦ i)
  refine ⟨Φ, fun {σ} hσ ↦ ?_, fun {σ m} hσ hσi hσo hm hΦm ↦ ?_, fun {τ m} hτ hτi hτo hm hΦm ↦ ?_⟩
  · obtain ⟨i, _, hσi⟩ := Finset.mem_biUnion.mp hσ
    exact ⟨(claim1Cond_iff.mp (hc1 i) σ hσi).1,
      fun h ↦ (isCanonicalSet_iff.mp (hcan i)).1 σ hσi ((Cmd.isNull_iff σ).mpr h)⟩
  · obtain ⟨i, _, hσiA⟩ := Finset.mem_biUnion.mp hσ
    have hσd : σ.IsDestructor := (Cmd.isDestructor_iff σ).mpr <| by
      rw [hσi, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff]; exact hσo
    have hex : ∃ ρ ∈ A i, ρ.node = m := by
      by_contra hno; push Not at hno
      exact hΦm ((claim1Cond_iff.mp (hc1 i) σ hσiA).2.1 hσd m hm hno)
    obtain ⟨ρ, hρi, rfl⟩ := hex
    have hne : σ.node ≠ ρ.node := (isProperAncestor_iff_isAncestor_and_ne.mp hm).2
    rcases execChain_iff.mp (isExecConnected_iff.mp (isCanonicalSet_iff.mp (hcan i)).2.2 hσiA hρi
        hne (comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor hm)))) with hp | hp
    · rcases (execPath_cases hp).2.2 with ⟨hc, _⟩ | ⟨_, _, _, _, hrev⟩
      · exact absurd ⟨hc, hσd⟩ (Cmd.not_isConstructor_and_isDestructor σ)
      · exact absurd hrev (isProperAncestor_asymm hm)
    · rcases (execPath_cases hp).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨_, _, hρo, _, _⟩
      · exact absurd hrev (isProperAncestor_asymm hm)
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          (show ρ = ⟨ρ.node, Φ ρ.node, .empty⟩ from
            Cmd.ext rfl (claim1Cond_iff.mp (hc1 i) ρ hρi).1.symm hρo) ▸ hρi⟩
  · obtain ⟨j, _, hτjA⟩ := Finset.mem_biUnion.mp hτ
    have hτc : τ.IsConstructor := (Cmd.isConstructor_iff τ).mpr <| by
      rw [hτi, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff]; exact hτo
    have hex : ∃ ρ ∈ A j, ρ.node = m := by
      by_contra hno; push Not at hno
      exact hΦm ((claim1Cond_iff.mp (hc1 j) τ hτjA).2.2 hτc m hm hno)
    obtain ⟨ρ, hρj, rfl⟩ := hex
    have hne : ρ.node ≠ τ.node := (isProperAncestor_iff_isAncestor_and_ne.mp hm).2
    rcases execChain_iff.mp (isExecConnected_iff.mp (isCanonicalSet_iff.mp (hcan j)).2.2 hρj hτjA
        hne (comparable_iff.mpr (Or.inl (isAncestor_of_isProperAncestor hm)))) with hp | hp
    · rcases (execPath_cases hp).2.2 with ⟨_, _, hρo, _, _⟩ | ⟨_, hτd, _⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          (show ρ = ⟨ρ.node, Φ ρ.node, .dir⟩ from
            Cmd.ext rfl (claim1Cond_iff.mp (hc1 j) ρ hρj).1.symm hρo) ▸ hρj⟩
      · exact absurd ⟨hτc, hτd⟩ (Cmd.not_isConstructor_and_isDestructor τ)
    · rcases (execPath_cases hp).2.2 with ⟨_, _, _, _, hrev⟩ | ⟨hτd, _⟩
      · exact absurd hrev (isProperAncestor_asymm hm)
      · exact absurd ⟨hτc, hτd⟩ (Cmd.not_isConstructor_and_isDestructor τ)

private lemma exists_parent_step_on_chain {N : Type*} [ForestNamespace N]
    {P : N → Prop} {m n : N} (hmn : IsProperAncestor m n) (hm : P m) (hn : ¬ P n) :
    ∃ c p : N, ForestNamespace.parent c = some p ∧ IsAncestor m p ∧ IsAncestor c n ∧
      ¬ P c ∧ P p := by
  classical
  rcases isProperAncestor_iff.mp hmn with ⟨k, hk, hiter⟩
  induction k generalizing n with
  | zero => omega
  | succ j ih =>
    rw [parentIter_succ_apply] at hiter
    cases hp : ForestNamespace.parent n with
    | none => simp [hp] at hiter
    | some q =>
      rw [hp, Option.bind_some] at hiter
      by_cases hPq : P q
      · exact ⟨n, q, hp, isAncestor_iff.mpr ⟨j, hiter⟩, isAncestor_refl n, hn, hPq⟩
      · cases j with
        | zero =>
          simp only [parentIter_zero, Option.some.injEq] at hiter
          exact absurd hm (hiter ▸ hPq)
        | succ j' =>
          have h1 : 1 ≤ j' + 1 := Nat.succ_le_succ (Nat.zero_le j')
          obtain ⟨c, p, hcp, hmp, hcq, hnPc, hPp⟩ :=
            ih (isProperAncestor_iff.mpr ⟨j' + 1, h1, hiter⟩) hPq h1 hiter
          exact ⟨c, p, hcp, hmp, isAncestor_trans hcq
            (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hp)), hnPc, hPp⟩

private lemma mem_of_insert_conflictFree {N C : Type*} [ForestNamespace N]
    {U M : Finset (Cmd N C)} (hMU : M ⊆ U) (hMcf : IsConflictFree M)
    (hMmax : ∀ M', M' ⊆ U → IsConflictFree M' → M ⊆ M' → M' = M)
    {τ : Cmd N C} (hτU : τ ∈ U) (hnot : ∀ μ ∈ M, μ.node ≠ τ.node)
    (hup : ∀ μ ∈ M, IsProperAncestor μ.node τ.node → μ.output = .dir ∨ τ.output = .empty)
    (hdown : ∀ μ ∈ M, IsProperAncestor τ.node μ.node → τ.output = .dir ∨ μ.output = .empty) :
    τ ∈ M := by
  classical
  have hcf' : IsConflictFree (insert τ M) := by
    rw [isConflictFree_iff] at hMcf ⊢
    intro a b ha hb hconf
    rcases Finset.mem_insert.mp ha with rfl | haM <;>
      rcases Finset.mem_insert.mp hb with rfl | hbM
    · exact inConflict_irrefl _ hconf
    · rcases inConflict_iff.mp hconf with ⟨_, hn⟩ | ⟨ha', hao, hbo⟩ | ⟨ha', hbo, hao⟩
      · exact hnot b hbM hn.symm
      · exact (hdown b hbM ha').elim hao hbo
      · exact (hup b hbM ha').elim hbo hao
    · rcases inConflict_iff.mp hconf with ⟨_, hn⟩ | ⟨ha', hao, hbo⟩ | ⟨ha', hbo, hao⟩
      · exact hnot a haM hn
      · exact (hup a haM ha').elim hao hbo
      · exact (hdown a haM ha').elim hbo hao
    · exact hMcf haM hbM hconf
  exact hMmax (insert τ M) (Finset.insert_subset hτU hMU) hcf'
    (Finset.subset_insert _ _) ▸ Finset.mem_insert_self τ M

end RefluenceHelpers

section SpecialConflicts

/-- Type (1) special conflict: two distinct commands on the same node with `.file` input. -/
def HasType1Conflict {N C : Type*} (S : Finset (Cmd N C)) : Prop :=
  ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input.tp = .file

theorem hasType1Conflict_iff {N C : Type*} {S : Finset (Cmd N C)} :
    HasType1Conflict S ↔
      ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input.tp = .file := Iff.rfl

/-- Type (2) special conflict: a parent-child pair `(parent n, .dir, ≠.dir)` and
`(n, .empty, ≠.empty)`. -/
def HasType2Conflict {N C : Type*} [ForestNamespace N] (S : Finset (Cmd N C)) : Prop :=
  ∃ σ ∈ S, ∃ τ ∈ S, ForestNamespace.parent τ.node = some σ.node ∧
    σ.input = .dir ∧ σ.output ≠ .dir ∧ τ.input = .empty ∧ τ.output ≠ .empty

theorem hasType2Conflict_iff {N C : Type*} [ForestNamespace N] {S : Finset (Cmd N C)} :
    HasType2Conflict S ↔
      ∃ σ ∈ S, ∃ τ ∈ S, ForestNamespace.parent τ.node = some σ.node ∧
        σ.input = .dir ∧ σ.output ≠ .dir ∧ τ.input = .empty ∧ τ.output ≠ .empty := Iff.rfl

/-- Type (3) special conflict: two distinct commands on the same node with `.empty` input. -/
def HasType3Conflict {N C : Type*} (S : Finset (Cmd N C)) : Prop :=
  ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input = .empty

theorem hasType3Conflict_iff {N C : Type*} {S : Finset (Cmd N C)} :
    HasType3Conflict S ↔
      ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input = .empty := Iff.rfl

/-- Type (4) special conflict: two distinct commands on the same node with `.dir` input. -/
def HasType4Conflict {N C : Type*} (S : Finset (Cmd N C)) : Prop :=
  ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input = .dir

theorem hasType4Conflict_iff {N C : Type*} {S : Finset (Cmd N C)} :
    HasType4Conflict S ↔
      ∃ σ ∈ S, ∃ τ ∈ S, σ ≠ τ ∧ σ.node = τ.node ∧ σ.input = .dir := Iff.rfl

/-- Any conflict of type (1)–(4) in `S` witnesses that `S` is not conflict-free. -/
theorem not_isConflictFree_of_specialConflict {N C : Type*} [ForestNamespace N]
    {S : Finset (Cmd N C)}
    (hsc : HasType1Conflict S ∨ HasType2Conflict S ∨ HasType3Conflict S ∨ HasType4Conflict S) :
    ¬ IsConflictFree S := fun hcf ↦ by
  rw [isConflictFree_iff] at hcf
  rcases hsc with ⟨σ, hσ, τ, hτ, hne, hn, _⟩ | ⟨σ, hσ, τ, hτ, hp, _, hσo, _, hτo⟩ |
      ⟨σ, hσ, τ, hτ, hne, hn, _⟩ | ⟨σ, hσ, τ, hτ, hne, hn, _⟩
  exacts [hcf hσ hτ (inConflict_iff.mpr (Or.inl ⟨hne, hn⟩)),
    hcf hσ hτ (inConflict_iff.mpr
      (Or.inr (Or.inl ⟨isProperAncestor_of_parent_eq_some hp, hσo, hτo⟩))),
    hcf hσ hτ (inConflict_iff.mpr (Or.inl ⟨hne, hn⟩)),
    hcf hσ hτ (inConflict_iff.mpr (Or.inl ⟨hne, hn⟩))]

private lemma same_node_specialConflict {N C : Type*} [ForestNamespace N]
    {S : Finset (Cmd N C)} {σ τ : Cmd N C} (hσ : σ ∈ S) (hτ : τ ∈ S)
    (hne : σ ≠ τ) (hn : σ.node = τ.node) :
    HasType1Conflict S ∨ HasType2Conflict S ∨ HasType3Conflict S ∨ HasType4Conflict S := by
  cases htp : σ.input.tp
  · exact Or.inr (Or.inr (Or.inl ⟨σ, hσ, τ, hτ, hne, hn, NodeVal.tp_eq_empty_iff.mp htp⟩))
  · exact Or.inl ⟨σ, hσ, τ, hτ, hne, hn, htp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨σ, hσ, τ, hτ, hne, hn, NodeVal.tp_eq_dir_iff.mp htp⟩))

/-- If the union `⋃ᵢ Aᵢ` of a jointly refluent canonical family has any conflict, then it exhibits
a special conflict of type (1), (2), (3), or (4). -/
theorem exists_specialConflict_of_not_isConflictFree_biUnion {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) (hcf : ¬ IsConflictFree (Finset.univ.biUnion A)) :
    HasType1Conflict (Finset.univ.biUnion A) ∨ HasType2Conflict (Finset.univ.biUnion A) ∨
      HasType3Conflict (Finset.univ.biUnion A) ∨ HasType4Conflict (Finset.univ.biUnion A) := by
  let U := Finset.univ.biUnion A
  obtain ⟨Φ, hΦ_in, hdestr_down, hcons_up⟩ := exists_common_fs_spec hjr
  rw [isConflictFree_iff] at hcf; push Not at hcf
  obtain ⟨a, b, ha, hb, hconf⟩ := hcf
  have hcomp : ∀ {σ τ : Cmd N C}, σ ∈ U → τ ∈ U → IsProperAncestor σ.node τ.node →
      σ.output ≠ .dir → τ.output ≠ .empty →
      HasType1Conflict U ∨ HasType2Conflict U ∨ HasType3Conflict U ∨ HasType4Conflict U := by
    intro σ τ hσ hτ hanc hσo hτo
    obtain ⟨hσin, _⟩ := hΦ_in hσ; obtain ⟨hτin, _⟩ := hΦ_in hτ
    by_cases hτe : τ.input = .empty
    · by_cases hσd : σ.input = .dir
      · obtain ⟨c, p, hcp, hσp, hcτ, hΦc, hΦp⟩ := exists_parent_step_on_chain
          (P := fun x ↦ Φ x ≠ .empty) hanc (by rw [hσin, hσd]; simp) (by rw [hτin, hτe]; simp)
        push Not at hΦc
        have hτc : ∃ τc ∈ U, τc.node = c ∧ τc.input = .empty ∧ τc.output ≠ .empty :=
          (isAncestor_iff_isProperAncestor_or_eq.mp hcτ).elim
            (fun hcτ' ↦ ⟨⟨c, .empty, .dir⟩,
              hΦc ▸ hcons_up hτ hτe hτo hcτ' (by rw [hΦc]; simp), rfl, rfl, by simp⟩)
            fun h ↦ ⟨τ, hτ, h.symm, hτe, hτo⟩
        obtain ⟨τc, hτcU, rfl, hτci, hτco⟩ := hτc
        by_cases hΦp_dir : Φ p = .dir
        · have hσp' : ∃ σp ∈ U, σp.node = p ∧ σp.input = .dir ∧ σp.output ≠ .dir :=
            (isAncestor_iff_isProperAncestor_or_eq.mp hσp).elim
              (fun h' ↦ ⟨⟨p, .dir, .empty⟩, hΦp_dir ▸ hdestr_down hσ hσd hσo h' hΦp,
                rfl, rfl, by simp⟩)
              fun h ↦ ⟨σ, hσ, h, hσd, hσo⟩
          obtain ⟨σp, hσpU, rfl, hσpi, hσpo⟩ := hσp'
          exact Or.inr (Or.inl ⟨σp, hσpU, τc, hτcU, hcp, hσpi, hσpo, hτci, hτco⟩)
        · have hσp' : IsProperAncestor σ.node p :=
            (isAncestor_iff_isProperAncestor_or_eq.mp hσp).elim id
              fun h ↦ absurd (h ▸ hσin.trans hσd) hΦp_dir
          exact same_node_specialConflict (hdestr_down hσ hσd hσo hσp' hΦp)
            (hcons_up hτcU hτci hτco (isProperAncestor_of_parent_eq_some hcp) hΦp_dir)
            (by simp) rfl
      · exact same_node_specialConflict (hcons_up hτ hτe hτo hanc (hσin ▸ hσd)) hσ
          (fun h ↦ hσo (congrArg Cmd.output h).symm) rfl
    · have hΦτ : Φ τ.node ≠ .empty := hτin ▸ hτe
      have hσd : σ.input = .dir := hσin.symm.trans (Φ.ancestor_eq_dir_of_ne_empty hanc hΦτ)
      exact same_node_specialConflict (hdestr_down hσ hσd hσo hanc hΦτ) hτ
        (fun h ↦ hτo (congrArg Cmd.output h).symm) rfl
  rcases inConflict_iff.mp hconf with ⟨hne, hn⟩ | ⟨hanc, hσo, hτo⟩ | ⟨hanc, hτo, hσo⟩
  exacts [same_node_specialConflict ha hb hne hn, hcomp ha hb hanc hσo hτo,
    hcomp hb ha hanc hτo hσo]

/-- A jointly refluent family union `⋃ᵢ Aᵢ` is conflict-free iff it avoids all special conflicts
of types (1)–(4). -/
theorem not_isConflictFree_biUnion_iff_specialConflict {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) :
    ¬ IsConflictFree (Finset.univ.biUnion A) ↔
      HasType1Conflict (Finset.univ.biUnion A) ∨ HasType2Conflict (Finset.univ.biUnion A) ∨
        HasType3Conflict (Finset.univ.biUnion A) ∨ HasType4Conflict (Finset.univ.biUnion A) :=
  ⟨exists_specialConflict_of_not_isConflictFree_biUnion hjr,
    not_isConflictFree_of_specialConflict⟩

end SpecialConflicts

/-! ### 2. Four-Pass Nondeterministic All-Mergers Algorithm (Algorithm 7) -/

section Algorithm7

/-- Sorted deduplicated list of all nodes occurring in a finite command set `U`. -/
noncomputable def sortedNodes {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) : List N :=
  ((sortCmdFinset U).map Cmd.node).dedup

theorem sortedNodes_def {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) :
    sortedNodes U = ((sortCmdFinset U).map Cmd.node).dedup := by
  unfold sortedNodes; rfl

@[simp]
theorem mem_sortedNodes {N C : Type*} [LinearOrder N] {U : Finset (Cmd N C)} {n : N} :
    n ∈ sortedNodes U ↔ ∃ σ ∈ U, σ.node = n := by
  rw [sortedNodes_def, List.mem_dedup, List.mem_map]
  exact exists_congr fun σ ↦ and_congr_left fun _ ↦ mem_sortCmdFinset

theorem nodup_sortedNodes {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) :
    (sortedNodes U).Nodup :=
  List.nodup_dedup _

theorem pairwise_lt_sortedNodes {N C : Type*} [LinearOrder N] (U : Finset (Cmd N C)) :
    (sortedNodes U).Pairwise (· < ·) := by
  have hle : ((sortCmdFinset U).map Cmd.node).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((pairwise_node_le_sortCmdFinset U).imp fun h ↦ h)
  have hsub := hle.sublist (List.dedup_sublist _)
  rw [List.pairwise_iff_getElem] at hsub ⊢
  intro i j hi hj hij
  have hinj := List.nodup_iff_injective_getElem.mp (nodup_sortedNodes U)
  exact lt_of_le_of_ne (hsub i j hi hj hij) fun h ↦
    Nat.ne_of_lt hij (congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h))

theorem pairwise_gt_reverse_sortedNodes {N C : Type*} [LinearOrder N]
    (U : Finset (Cmd N C)) : (sortedNodes U).reverse.Pairwise (· > ·) :=
  List.pairwise_reverse.mpr ((pairwise_lt_sortedNodes U).imp fun h ↦ h)

/-- Relational iteration of a nondeterministic node-level filtering step `step` along `ns`. -/
inductive PassList {N C : Type*} (step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop) :
    List N → Finset (Cmd N C) → Finset (Cmd N C) → Prop
  | nil (S : Finset (Cmd N C)) : PassList step [] S S
  | cons {n : N} {ns : List N} {S S₁ S₂ : Finset (Cmd N C)} :
      step n S S₁ → PassList step ns S₁ S₂ → PassList step (n :: ns) S S₂

theorem passList_subset {N C : Type*}
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop}
    (hsub : ∀ n A B, step n A B → B ⊆ A)
    {ns : List N} {S₀ S : Finset (Cmd N C)} (h : PassList step ns S₀ S) : S ⊆ S₀ := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | cons h1 _ ih => exact ih.trans (hsub _ _ _ h1)

theorem passList_preserve {N C : Type*}
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop}
    {P : Finset (Cmd N C) → Prop} (hpres : ∀ n A B, step n A B → P A → P B)
    {ns : List N} {S₀ S : Finset (Cmd N C)} (h : PassList step ns S₀ S) (h0 : P S₀) : P S := by
  induction h with
  | nil => exact h0
  | cons h1 _ ih => exact ih (hpres _ _ _ h1 h0)

private lemma passList_exists_of_invariant {N C : Type*}
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop}
    (hsub : ∀ n A B, step n A B → B ⊆ A) {M S₀ : Finset (Cmd N C)}
    (hstep : ∀ n A, M ⊆ A → A ⊆ S₀ → ∃ B, step n A B ∧ M ⊆ B) :
    ∀ (ns : List N) (A : Finset (Cmd N C)), M ⊆ A → A ⊆ S₀ →
      ∃ S, PassList step ns A S ∧ M ⊆ S
  | [], A, hM, _ => ⟨A, .nil A, hM⟩
  | n :: ns, A, hM, hAS => by
    obtain ⟨B, h1, hMB⟩ := hstep n A hM hAS
    obtain ⟨S, hrest, hMS⟩ := passList_exists_of_invariant hsub hstep ns B hMB
      ((hsub n A B h1).trans hAS)
    exact ⟨S, .cons h1 hrest, hMS⟩

/-- Pass 1 step at node `n`: if `S` has a `.file`-input command at `n`, pick a winner `w` at `n`,
delete all other commands on `n`, delete non-empty outputs strictly below `n` if `w.output ≠ .dir`,
and delete destructors strictly above `n` if `w.output ≠ .empty`. -/
def Pass1Step {N C : Type*} [ForestNamespace N] (n : N) (S S' : Finset (Cmd N C)) : Prop :=
  (∃ w ∈ S, w.node = n ∧ w.input.tp = .file ∧
    ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.output ≠ .empty) ∧
      ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir)) ∨
  ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input.tp = .file) ∧ S' = S)

theorem pass1Step_iff {N C : Type*} [ForestNamespace N] {n : N} {S S' : Finset (Cmd N C)} :
    Pass1Step n S S' ↔
      (∃ w ∈ S, w.node = n ∧ w.input.tp = .file ∧
        ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.output ≠ .empty) ∧
          ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧
            τ.input = .dir ∧ τ.output ≠ .dir)) ∨
      ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input.tp = .file) ∧ S' = S) := Iff.rfl

/-- Pass 1 relation across all nodes of `U` in lexicographic order. -/
def Pass1Rel {N C : Type*} [ForestNamespace N] [LinearOrder N]
    (U S₁ : Finset (Cmd N C)) : Prop :=
  PassList Pass1Step (sortedNodes U) U S₁

theorem pass1Rel_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    {U S₁ : Finset (Cmd N C)} :
    Pass1Rel U S₁ ↔ PassList Pass1Step (sortedNodes U) U S₁ := Iff.rfl

/-- Active Type (2) parent condition at node `p` in `S`: `p` has a destructor in `S` and some
child `c` of `p` has a constructor in `S`. -/
def IsType2Parent {N C : Type*} [ForestNamespace N] (S : Finset (Cmd N C)) (p : N) : Prop :=
  (∃ σ ∈ S, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir) ∧
  (∃ τ ∈ S, ForestNamespace.parent τ.node = some p ∧ τ.input = .empty ∧ τ.output ≠ .empty)

theorem isType2Parent_iff {N C : Type*} [ForestNamespace N] {S : Finset (Cmd N C)} {p : N} :
    IsType2Parent S p ↔
      (∃ σ ∈ S, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir) ∧
      (∃ τ ∈ S, ForestNamespace.parent τ.node = some p ∧
        τ.input = .empty ∧ τ.output ≠ .empty) := Iff.rfl

/-- Pass 2 step at node `p`: if `p` is an active Type (2) parent in `S`, either keep destructors
at `p` (deleting non-empty outputs strictly below `p`) or keep child constructors (deleting
destructors at or above `p`). -/
def Pass2Step {N C : Type*} [ForestNamespace N] (p : N) (S S' : Finset (Cmd N C)) : Prop :=
  (IsType2Parent S p ∧
    ((∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (IsProperAncestor p τ.node ∧ τ.output ≠ .empty)) ∨
     (∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (IsAncestor τ.node p ∧ τ.input = .dir ∧ τ.output ≠ .dir)))) ∨
  (¬ IsType2Parent S p ∧ S' = S)

theorem pass2Step_iff {N C : Type*} [ForestNamespace N] {p : N} {S S' : Finset (Cmd N C)} :
    Pass2Step p S S' ↔
      (IsType2Parent S p ∧
        ((∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (IsProperAncestor p τ.node ∧ τ.output ≠ .empty)) ∨
         (∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (IsAncestor τ.node p ∧ τ.input = .dir ∧ τ.output ≠ .dir)))) ∨
      (¬ IsType2Parent S p ∧ S' = S) := Iff.rfl

/-- Pass 2 relation across all nodes of `S₁` in reverse lexicographic (bottom-up) order. -/
def Pass2Rel {N C : Type*} [ForestNamespace N] [LinearOrder N]
    (S₁ S₂ : Finset (Cmd N C)) : Prop :=
  PassList Pass2Step (sortedNodes S₁).reverse S₁ S₂

theorem pass2Rel_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    {S₁ S₂ : Finset (Cmd N C)} :
    Pass2Rel S₁ S₂ ↔ PassList Pass2Step (sortedNodes S₁).reverse S₁ S₂ := Iff.rfl

/-- Pass 3 step at node `n`: if `S` has an `.empty`-input command at `n`, pick a winner `w` at
`n`, delete all other commands on `n`, and if `w.output ≠ .dir`, delete constructors strictly below
`n`. -/
def Pass3Step {N C : Type*} [ForestNamespace N] (n : N) (S S' : Finset (Cmd N C)) : Prop :=
  (∃ w ∈ S, w.node = n ∧ w.input = .empty ∧
    ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.input = .empty ∧ τ.output ≠ .empty)) ∨
  ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input = .empty) ∧ S' = S)

theorem pass3Step_iff {N C : Type*} [ForestNamespace N] {n : N} {S S' : Finset (Cmd N C)} :
    Pass3Step n S S' ↔
      (∃ w ∈ S, w.node = n ∧ w.input = .empty ∧
        ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧
            τ.input = .empty ∧ τ.output ≠ .empty)) ∨
      ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input = .empty) ∧ S' = S) := Iff.rfl

/-- Pass 3 relation across all nodes of `S₂` in lexicographic (top-down) order. -/
def Pass3Rel {N C : Type*} [ForestNamespace N] [LinearOrder N]
    (S₂ S₃ : Finset (Cmd N C)) : Prop :=
  PassList Pass3Step (sortedNodes S₂) S₂ S₃

theorem pass3Rel_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    {S₂ S₃ : Finset (Cmd N C)} :
    Pass3Rel S₂ S₃ ↔ PassList Pass3Step (sortedNodes S₂) S₂ S₃ := Iff.rfl

/-- Pass 4 step at node `n`: if `S` has a `.dir`-input command at `n`, pick a winner `w` at `n`,
delete all other commands on `n`, and if `w.output ≠ .empty`, delete destructors strictly above
`n`. -/
def Pass4Step {N C : Type*} [ForestNamespace N] (n : N) (S S' : Finset (Cmd N C)) : Prop :=
  (∃ w ∈ S, w.node = n ∧ w.input = .dir ∧
    ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
      ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir)) ∨
  ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input = .dir) ∧ S' = S)

theorem pass4Step_iff {N C : Type*} [ForestNamespace N] {n : N} {S S' : Finset (Cmd N C)} :
    Pass4Step n S S' ↔
      (∃ w ∈ S, w.node = n ∧ w.input = .dir ∧
        ∀ τ, τ ∈ S' ↔ τ ∈ S ∧ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧
            τ.input = .dir ∧ τ.output ≠ .dir)) ∨
      ((¬ ∃ σ ∈ S, σ.node = n ∧ σ.input = .dir) ∧ S' = S) := Iff.rfl

/-- Pass 4 relation across all nodes of `S₃` in reverse lexicographic (bottom-up) order. -/
def Pass4Rel {N C : Type*} [ForestNamespace N] [LinearOrder N]
    (S₃ S₄ : Finset (Cmd N C)) : Prop :=
  PassList Pass4Step (sortedNodes S₃).reverse S₃ S₄

theorem pass4Rel_iff {N C : Type*} [ForestNamespace N] [LinearOrder N]
    {S₃ S₄ : Finset (Cmd N C)} :
    Pass4Rel S₃ S₄ ↔ PassList Pass4Step (sortedNodes S₃).reverse S₃ S₄ := Iff.rfl

/-- Algorithm 7: four-pass nondeterministic merger generation from
`⋃ᵢ Aᵢ` via Passes 1–4. -/
def AlgAllMergers {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] (A : ι → Finset (Cmd N C)) (M : Finset (Cmd N C)) : Prop :=
  ∃ S₁ S₂ S₃,
    Pass1Rel (Finset.univ.biUnion A) S₁ ∧ Pass2Rel S₁ S₂ ∧ Pass3Rel S₂ S₃ ∧ Pass4Rel S₃ M

theorem algAllMergers_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    AlgAllMergers A M ↔
      ∃ S₁ S₂ S₃,
        Pass1Rel (Finset.univ.biUnion A) S₁ ∧ Pass2Rel S₁ S₂ ∧ Pass3Rel S₂ S₃ ∧ Pass4Rel S₃ M :=
  Iff.rfl

end Algorithm7

/-! ### 3. Soundness of Algorithm 7 -/

section Soundness

private def DestrDownClosed {N C : Type*} [ForestNamespace N] (U S : Finset (Cmd N C)) : Prop :=
  ∀ ⦃x y : Cmd N C⦄, x ∈ S → y ∈ U → IsProperAncestor x.node y.node →
    x.input = .dir → x.output ≠ .dir → y.input = .dir → y.output = .empty → y ∈ S

theorem pass1Step_subset {N C : Type*} [ForestNamespace N]
    (n : N) (A B : Finset (Cmd N C)) (h : Pass1Step n A B) : B ⊆ A := by
  rcases h with ⟨_, _, _, _, hB⟩ | ⟨_, rfl⟩
  · exact fun x hx ↦ ((hB x).mp hx).1
  · exact Finset.Subset.rfl

theorem pass2Step_subset {N C : Type*} [ForestNamespace N]
    (p : N) (A B : Finset (Cmd N C)) (h : Pass2Step p A B) : B ⊆ A := by
  rcases h with ⟨_, h1 | h2⟩ | ⟨_, rfl⟩
  · exact fun x hx ↦ ((h1 x).mp hx).1
  · exact fun x hx ↦ ((h2 x).mp hx).1
  · exact Finset.Subset.rfl

theorem pass3Step_subset {N C : Type*} [ForestNamespace N]
    (n : N) (A B : Finset (Cmd N C)) (h : Pass3Step n A B) : B ⊆ A := by
  rcases h with ⟨_, _, _, _, hB⟩ | ⟨_, rfl⟩
  · exact fun x hx ↦ ((hB x).mp hx).1
  · exact Finset.Subset.rfl

theorem pass4Step_subset {N C : Type*} [ForestNamespace N]
    (n : N) (A B : Finset (Cmd N C)) (h : Pass4Step n A B) : B ⊆ A := by
  rcases h with ⟨_, _, _, _, hB⟩ | ⟨_, rfl⟩
  · exact fun x hx ↦ ((hB x).mp hx).1
  · exact Finset.Subset.rfl

private lemma passList_preserve_mem {N C : Type*}
    {step : N → Finset (Cmd N C) → Finset (Cmd N C) → Prop} {Q : Finset (Cmd N C) → Prop}
    (hQ : ∀ n A B, Q A → step n A B → Q B) {P : N → Cmd N C → Prop}
    (hstep : ∀ n A B, Q A → step n A B → ∀ w ∈ A, P n w → w ∈ B) :
    ∀ {ns : List N} {A B : Finset (Cmd N C)},
      Q A → PassList step ns A B → ∀ {w : Cmd N C}, w ∈ A → (∀ m ∈ ns, P m w) → w ∈ B
  | _, _, _, _, .nil _, _, hw, _ => hw
  | n :: _, _, _, hQA, .cons h1 hrest, w, hw, hP =>
    passList_preserve_mem hQ hstep (hQ n _ _ hQA h1) hrest
      (hstep n _ _ hQA h1 w hw (hP n List.mem_cons_self))
      fun m hm ↦ hP m (List.mem_cons_of_mem n hm)

private lemma pass1Step_preserves_file {N C : Type*} [ForestNamespace N]
    {U A B : Finset (Cmd N C)} (Φ : Filesystem N C)
    (hΦ : ∀ {σ}, σ ∈ U → Φ σ.node = σ.input ∧ σ.input ≠ σ.output)
    (hAU : A ⊆ U) {m : N} (hstep : Pass1Step m A B) {w : Cmd N C}
    (hw : w ∈ A) (hwf : w.input.tp = .file) (hne : w.node ≠ m) : w ∈ B := by
  rcases hstep with ⟨w', hw'A, rfl, hw'f, hB⟩ | ⟨_, rfl⟩
  · refine (hB w).mpr ⟨hw, fun h ↦ hne h.1, fun ⟨_, hanc, _⟩ ↦ ?_, fun ⟨_, hanc, _⟩ ↦ ?_⟩
    · have hdir := Φ.ancestor_eq_dir_of_ne_empty hanc
        (by rw [(hΦ (hAU hw)).1]; intro h; simp [h] at hwf)
      rw [(hΦ (hAU hw'A)).1] at hdir; simp [hdir] at hw'f
    · have hdir := Φ.ancestor_eq_dir_of_ne_empty hanc
        (by rw [(hΦ (hAU hw'A)).1]; intro h; simp [h] at hw'f)
      rw [(hΦ (hAU hw)).1] at hdir; simp [hdir] at hwf
  · exact hw

private lemma pass1Rel_spec {ι N C : Type*} [ForestNamespace N] [LinearOrder N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A)
    {S₁ : Finset (Cmd N C)} (hp1 : Pass1Rel (Finset.univ.biUnion A) S₁) :
    S₁ ⊆ Finset.univ.biUnion A ∧ DestrDownClosed (Finset.univ.biUnion A) S₁ ∧
      (∀ w ∈ S₁, ∀ σ ∈ S₁, w.input.tp = .file → ¬ InConflict w σ) ∧
      (∀ x ∈ Finset.univ.biUnion A, x ∉ S₁ →
        ∃ w ∈ S₁, w.input.tp = .file ∧ InConflict w x) := by
  let U := Finset.univ.biUnion A
  obtain ⟨Φ, hΦ_in, _, _⟩ := exists_common_fs_spec hjr
  have hmain : ∀ {rem : List N} {S₀ S : Finset (Cmd N C)},
      rem.Pairwise (· < ·) → S₀ ⊆ U → DestrDownClosed U S₀ → PassList Pass1Step rem S₀ S →
      S ⊆ S₀ ∧ DestrDownClosed U S ∧
        (∀ w ∈ S, ∀ σ ∈ S, w.node ∈ rem → w.input.tp = .file → ¬ InConflict w σ) ∧
        (∀ x ∈ S₀, x ∉ S → ∃ w ∈ S, w.input.tp = .file ∧ InConflict w x) := by
    intro rem S₀ S hrem hS₀U hdd0 hp
    induction hp with
    | nil S => exact ⟨Finset.Subset.rfl, hdd0, fun _ _ _ _ hm ↦ absurd hm List.not_mem_nil,
        fun _ hx0 hx ↦ absurd hx0 hx⟩
    | @cons n suf C D S hstep hrest ih =>
      have hDC := pass1Step_subset n C D hstep
      have hDU := hDC.trans hS₀U
      have hddD : DestrDownClosed U D := fun x y hxD hyU hanc hxi hxo hyi hyo ↦ by
        have hyC := hdd0 (hDC hxD) hyU hanc hxi hxo hyi hyo
        rcases hstep with ⟨w, hwC, rfl, hwf, hD⟩ | ⟨_, rfl⟩
        · refine (hD y).mpr ⟨hyC, fun ⟨hyw, _⟩ ↦ ?_, fun ⟨_, _, hye⟩ ↦ hye hyo,
            fun ⟨hwo, hyw, _⟩ ↦ ((hD x).mp hxD).2.2.2
              ⟨hwo, isProperAncestor_trans hanc hyw, hxi, hxo⟩⟩
          have hΦy : Φ y.node = .dir := by rw [(hΦ_in hyU).1, hyi]
          rw [hyw, (hΦ_in (hS₀U hwC)).1] at hΦy; simp [hΦy] at hwf
        · exact hyC
      obtain ⟨hSD, hddS, hfileS, hdelS⟩ := ih hrem.tail hDU hddD
      refine ⟨hSD.trans hDC, hddS, fun w hwS σ hσS hwrem hwf hconf ↦ ?_, fun x hxC hxnS ↦ ?_⟩
      · rcases List.mem_cons.mp hwrem with hwn | hwsuf
        · rcases hstep with ⟨w', hw'C, rfl, hw'f, hD⟩ | ⟨hno, rfl⟩
          · have hweq : w = w' := by_contra fun hne ↦ ((hD w).mp (hSD hwS)).2.1 ⟨hwn, hne⟩
            subst hweq
            rcases (hD σ).mp (hSD hσS) with ⟨hσC, hσ1, hσ2, hσ3⟩
            rcases inConflict_iff.mp hconf with ⟨hne, hn⟩ | ⟨hanc, hwo, hσo⟩ | ⟨hanc, hσo, hwo⟩
            exacts [hσ1 ⟨hn.symm, hne.symm⟩, hσ2 ⟨hwo, hanc, hσo⟩,
              hσ3 ⟨hwo, hanc, (hΦ_in (hS₀U hσC)).1.symm.trans (Φ.ancestor_eq_dir_of_ne_empty hanc
                (by rw [(hΦ_in (hS₀U hw'C)).1]; intro h; simp [h] at hwf)), hσo⟩]
          · exact hno ⟨w, hSD hwS, hwn, hwf⟩
        · exact hfileS w hwS σ hσS hwsuf hwf hconf
      · by_cases hxD : x ∈ D
        · exact hdelS x hxD hxnS
        · rcases hstep with ⟨w, hwC, rfl, hwf, hD⟩ | ⟨_, rfl⟩
          · have hwD : w ∈ D := (hD w).mpr ⟨hwC, fun h ↦ h.2 rfl,
              fun ⟨_, h, _⟩ ↦ isProperAncestor_irrefl _ h,
              fun ⟨_, h, _⟩ ↦ isProperAncestor_irrefl _ h⟩
            have hwS : w ∈ S := passList_preserve_mem (step := Pass1Step) (Q := (· ⊆ U))
              (fun m _ _ hA h1 ↦ (pass1Step_subset m _ _ h1).trans hA)
              (P := fun m τ ↦ τ.input.tp = .file ∧ τ.node ≠ m)
              (fun _ _ _ hAU h1 _ hx ⟨hf, hne⟩ ↦ pass1Step_preserves_file Φ hΦ_in hAU h1 hx hf hne)
              hDU hrest hwD fun m hm ↦
                ⟨hwf, fun h ↦ lt_irrefl w.node (h ▸ (List.pairwise_cons.mp hrem).1 m hm)⟩
            refine ⟨w, hwS, hwf, by_contra fun hnc ↦ hxD ((hD x).mpr ⟨hxC,
              fun ⟨hn, hne⟩ ↦ hnc (inConflict_iff.mpr (Or.inl ⟨hne.symm, hn.symm⟩)),
              fun ⟨hwo, hanc, hxo⟩ ↦ hnc (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hwo, hxo⟩))),
              fun ⟨hwo, hanc, _, hxd⟩ ↦
                hnc (inConflict_iff.mpr (Or.inr (Or.inr ⟨hanc, hxd, hwo⟩)))⟩)⟩
          · exact absurd hxC hxD
  obtain ⟨hSU, hddS, hfileS, hdelS⟩ :=
    hmain (pairwise_lt_sortedNodes U) Finset.Subset.rfl (fun _ _ _ hyU _ _ _ _ _ ↦ hyU) hp1
  exact ⟨hSU, hddS, fun w hw σ hσ hwf ↦
    hfileS w hw σ hσ (mem_sortedNodes.mpr ⟨w, hSU hw, rfl⟩) hwf, hdelS⟩

private def Pass2WitnessA {N C : Type*} [ForestNamespace N] [LinearOrder N]
    (rem : List N) (S : Finset (Cmd N C)) (x : Cmd N C) : Prop :=
  ∃ p : N, (∀ r ∈ rem, r < p) ∧ IsProperAncestor p x.node ∧ x.output ≠ .empty ∧
    (∃ σ ∈ S, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir) ∧
    (∀ τ ∈ S, IsProperAncestor p τ.node → τ.output = .empty)

private def Pass2WitnessB {N C : Type*} [ForestNamespace N]
    (S : Finset (Cmd N C)) (x : Cmd N C) : Prop :=
  ∃ τ ∈ S, IsProperAncestor x.node τ.node ∧ x.input = .dir ∧ x.output ≠ .dir ∧
    τ.input = .empty ∧ τ.output ≠ .empty ∧
    (∀ σ ∈ S, IsProperAncestor σ.node τ.node → σ.input = .dir → σ.output = .dir)

private lemma pass2List_preserves_witnessA {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] : ∀ {rem : List N} {A B : Finset (Cmd N C)} {x : Cmd N C},
      rem.Pairwise (· > ·) → PassList Pass2Step rem A B → Pass2WitnessA rem A x →
      Pass2WitnessA [] B x
  | _, _, _, _, _, .nil _, h => h
  | q :: suf, _, _, x, hpw, .cons (S₁ := D) h1 hrest,
      ⟨p, hp_rem, hpx, hxo, ⟨σ, hσA, hσn, hσi, hσo⟩, hall⟩ => by
    have hq_lt : q < p := hp_rem q List.mem_cons_self
    have hsuf_lt : ∀ r ∈ suf, r < p := fun r hr ↦ hp_rem r (List.mem_cons_of_mem q hr)
    refine pass2List_preserves_witnessA hpw.tail hrest ?_
    rcases h1 with ⟨⟨⟨σq, hσqA, hqn, hσqi, hσqo⟩, _⟩, hD | hD⟩ | ⟨_, rfl⟩
    · by_cases hσD : σ ∈ D
      · exact ⟨p, hsuf_lt, hpx, hxo, ⟨σ, hσD, hσn, hσi, hσo⟩,
          fun τ hτD hanc ↦ hall τ ((hD τ).mp hτD).1 hanc⟩
      · have hnot : IsProperAncestor q σ.node ∧ σ.output ≠ .empty := by
          by_contra hn; exact hσD ((hD σ).mpr ⟨hσA, hn⟩)
        exact ⟨q, (List.pairwise_cons.mp hpw).1, isProperAncestor_trans (hσn ▸ hnot.1) hpx, hxo,
          ⟨σq, (hD σq).mpr ⟨hσqA, fun ⟨h, _⟩ ↦ isProperAncestor_irrefl q (hqn ▸ h)⟩,
            hqn, hσqi, hσqo⟩,
          fun τ hτD hanc ↦ by_contra fun hne ↦ ((hD τ).mp hτD).2 ⟨hanc, hne⟩⟩
    · exact ⟨p, hsuf_lt, hpx, hxo, ⟨σ, (hD σ).mpr ⟨hσA, fun ⟨hanc, _⟩ ↦
          not_lt_of_ge (le_of_isAncestor (hσn ▸ hanc)) hq_lt⟩, hσn, hσi, hσo⟩,
        fun τ hτD hanc ↦ hall τ ((hD τ).mp hτD).1 hanc⟩
    · exact ⟨p, hsuf_lt, hpx, hxo, ⟨σ, hσA, hσn, hσi, hσo⟩, hall⟩

private lemma pass2Rel_spec {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {U S₁ S₂ : Finset (Cmd N C)}
    (hdd₁ : DestrDownClosed U S₁)
    (hfile₁ : ∀ w ∈ S₁, ∀ σ ∈ S₁, w.input.tp = .file → ¬ InConflict w σ)
    (hp2 : Pass2Rel S₁ S₂) :
    S₂ ⊆ S₁ ∧ DestrDownClosed U S₂ ∧ ¬ HasType2Conflict S₂ ∧
      (∀ w ∈ S₁, w.input.tp = .file → w ∈ S₂) ∧
      ∀ x ∈ S₁, x ∉ S₂ → Pass2WitnessA [] S₂ x ∨ Pass2WitnessB S₂ x := by
  have hstep_dd : ∀ p A B, Pass2Step p A B → DestrDownClosed U A → DestrDownClosed U B := by
    intro p A B hstep hdd x y hxB hyU hanc hxi hxo hyi hyo
    have hyA := hdd (pass2Step_subset p A B hstep hxB) hyU hanc hxi hxo hyi hyo
    rcases hstep with ⟨_, hB | hB⟩ | ⟨_, rfl⟩
    · exact (hB y).mpr ⟨hyA, fun ⟨_, hne⟩ ↦ hne hyo⟩
    · exact (hB y).mpr ⟨hyA, fun ⟨hyp, _, _⟩ ↦
        ((hB x).mp hxB).2 ⟨isAncestor_trans (isAncestor_of_isProperAncestor hanc) hyp, hxi, hxo⟩⟩
    · exact hyA
  have hstep_wB : ∀ (q : N) (A B : Finset (Cmd N C)) (x : Cmd N C),
      Pass2Step q A B → Pass2WitnessB A x → Pass2WitnessB B x := by
    rintro q A B x h1 ⟨τ, hτA, hxτ, hxi, hxo, hτi, hτo, hall⟩
    have hτB : τ ∈ B := by
      rcases h1 with ⟨⟨⟨σq, hσqA, rfl, hσqi, hσqo⟩, _⟩, hB | hB⟩ | ⟨_, rfl⟩
      · exact (hB τ).mpr ⟨hτA, fun ⟨hanc, _⟩ ↦ hσqo (hall σq hσqA hanc hσqi)⟩
      · exact (hB τ).mpr ⟨hτA, fun ⟨_, hτd, _⟩ ↦ by rw [hτi] at hτd; cases hτd⟩
      · exact hτA
    exact ⟨τ, hτB, hxτ, hxi, hxo, hτi, hτo,
      fun σ hσB ↦ hall σ (pass2Step_subset q A B h1 hσB)⟩
  have hmain : ∀ {rem : List N} {S₀ S : Finset (Cmd N C)},
      rem.Pairwise (· > ·) → DestrDownClosed U S₀ → PassList Pass2Step rem S₀ S →
      S ⊆ S₀ ∧ DestrDownClosed U S ∧ (∀ p ∈ rem, ¬ IsType2Parent S p) ∧
        ∀ x ∈ S₀, x ∉ S → Pass2WitnessA [] S x ∨ Pass2WitnessB S x := by
    intro rem S₀ S hrem hdd0 hp
    induction hp with
    | nil S => exact ⟨Finset.Subset.rfl, hdd0, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ hx hn ↦ absurd hx hn⟩
    | @cons p suf S₀ D S hstep hrest ih =>
      have hDS₀ := pass2Step_subset p S₀ D hstep
      obtain ⟨hSD, hddS, ht2S, hdelS⟩ := ih hrem.tail (hstep_dd p S₀ D hstep hdd0)
      refine ⟨hSD.trans hDS₀, hddS, fun q hq ht2 ↦ ?_, fun x hxS₀ hxnS ↦ ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hqsuf
        · rcases hstep with ⟨_, hD | hD⟩ | ⟨hno, rfl⟩
          · obtain ⟨_, ⟨τ, hτS, hpar, _, hτo⟩⟩ := ht2
            exact ((hD τ).mp (hSD hτS)).2 ⟨isProperAncestor_of_parent_eq_some hpar, hτo⟩
          · obtain ⟨⟨σ, hσS, rfl, hσi, hσo⟩, _⟩ := ht2
            exact ((hD σ).mp (hSD hσS)).2 ⟨isAncestor_refl _, hσi, hσo⟩
          · exact hno ⟨⟨ht2.1.choose, hSD ht2.1.choose_spec.1, ht2.1.choose_spec.2⟩,
              ⟨ht2.2.choose, hSD ht2.2.choose_spec.1, ht2.2.choose_spec.2⟩⟩
        · exact ht2S q hqsuf ht2
      · by_cases hxD : x ∈ D
        · exact hdelS x hxD hxnS
        · rcases hstep with ⟨⟨⟨σ, hσS₀, rfl, hσi, hσo⟩, ⟨τ, hτS₀, hpar, hτi, hτo⟩⟩, hD | hD⟩ |
              ⟨_, rfl⟩
          · have hnot : IsProperAncestor σ.node x.node ∧ x.output ≠ .empty := by
              by_contra hn; exact hxD ((hD x).mpr ⟨hxS₀, hn⟩)
            exact Or.inl (pass2List_preserves_witnessA hrem.tail hrest
              ⟨σ.node, (List.pairwise_cons.mp hrem).1, hnot.1, hnot.2,
                ⟨σ, (hD σ).mpr ⟨hσS₀, fun ⟨h, _⟩ ↦ isProperAncestor_irrefl _ h⟩, rfl, hσi, hσo⟩,
                fun ρ hρD hanc ↦ by_contra fun hne ↦ ((hD ρ).mp hρD).2 ⟨hanc, hne⟩⟩)
          · have hnot : IsAncestor x.node σ.node ∧ x.input = .dir ∧ x.output ≠ .dir := by
              by_contra hn; exact hxD ((hD x).mpr ⟨hxS₀, hn⟩)
            have hτD : τ ∈ D := (hD τ).mpr ⟨hτS₀, fun ⟨_, hτd, _⟩ ↦ by rw [hτi] at hτd; cases hτd⟩
            exact Or.inr (passList_preserve (step := Pass2Step) (P := fun B ↦ Pass2WitnessB B x)
              (fun q _ _ h1 hB ↦ hstep_wB q _ _ x h1 hB) hrest
              ⟨τ, hτD, isProperAncestor_of_isAncestor_of_isProperAncestor hnot.1
                (isProperAncestor_of_parent_eq_some hpar), hnot.2.1, hnot.2.2, hτi, hτo,
                fun ρ hρD hanc hρi ↦ by_contra fun hρo ↦ ((hD ρ).mp hρD).2
                  ⟨isAncestor_parent_of_isProperAncestor hanc hpar, hρi, hρo⟩⟩)
          · exact absurd hxS₀ hxD
  obtain ⟨hS₂S₁, hdd₂, ht2, hdel⟩ := hmain (pairwise_gt_reverse_sortedNodes S₁) hdd₁ hp2
  refine ⟨hS₂S₁, hdd₂, fun ⟨σ, hσ, τ, hτ, hp, hσi, hσo, hτi, hτo⟩ ↦
      ht2 σ.node (List.mem_reverse.mpr (mem_sortedNodes.mpr ⟨σ, hS₂S₁ hσ, rfl⟩))
        ⟨⟨σ, hσ, rfl, hσi, hσo⟩, ⟨τ, hτ, hp, hτi, hτo⟩⟩,
    fun w hw hwf ↦ passList_preserve_mem (step := Pass2Step)
      (Q := fun A ↦ ∀ w ∈ A, ∀ σ ∈ A, w.input.tp = .file → ¬ InConflict w σ)
      (fun p A B hno h1 x hx σ hσ ↦ hno x (pass2Step_subset p A B h1 hx) σ
        (pass2Step_subset p A B h1 hσ))
      (P := fun _ τ ↦ τ.input.tp = .file) (fun p A B hno h1 x hx hxf ↦ by
        rcases h1 with ⟨⟨⟨σ, hσ, rfl, _, hσo⟩, _⟩, hB | hB⟩ | ⟨_, rfl⟩
        · exact (hB x).mpr ⟨hx, fun ⟨hanc, hxo⟩ ↦
            hno x hx σ hσ hxf (inConflict_iff.mpr (Or.inr (Or.inr ⟨hanc, hσo, hxo⟩)))⟩
        · exact (hB x).mpr ⟨hx, fun ⟨_, hxi, _⟩ ↦ by simp [hxi] at hxf⟩
        · exact hx)
      hfile₁ hp2 hw fun _ _ ↦ hwf, hdel⟩

private lemma pass3Rel_spec {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {U S₂ S₃ : Finset (Cmd N C)} (Φ : Filesystem N C)
    (hΦ : ∀ {σ}, σ ∈ U → Φ σ.node = σ.input ∧ σ.input ≠ σ.output)
    (hS₂U : S₂ ⊆ U) (hdd₂ : DestrDownClosed U S₂) (hp3 : Pass3Rel S₂ S₃) :
    S₃ ⊆ S₂ ∧ DestrDownClosed U S₃ ∧ ¬ HasType3Conflict S₃ ∧
      (∀ w ∈ S₂, w.input ≠ .empty → w ∈ S₃) ∧
      (∀ σ ∈ S₃, ∀ τ ∈ S₃, σ.input = .empty → IsProperAncestor σ.node τ.node →
        σ.output = .dir ∨ τ.output = .empty) ∧
      (∀ x ∈ S₂, x ∉ S₃ → ∃ w ∈ S₃, w.input = .empty ∧ w.output ≠ .empty ∧
        IsAncestor w.node x.node ∧ InConflict w x) := by
  have hstep_ne : ∀ n A B, A ⊆ U → Pass3Step n A B →
      ∀ w ∈ A, w.input ≠ .empty → w ∈ B := fun n A B hAU hstep w hw hwne ↦ by
    rcases hstep with ⟨w', hw'A, rfl, hw'i, hB⟩ | ⟨_, rfl⟩
    · refine (hB w).mpr ⟨hw, fun ⟨hn, _⟩ ↦ ?_, fun ⟨_, _, hwi, _⟩ ↦ hwne hwi⟩
      exact hwne ((hΦ (hAU hw)).1.symm.trans (hn ▸ (hΦ (hAU hw'A)).1) |>.trans hw'i)
    · exact hw
  have hmain : ∀ {rem : List N} {S₀ S : Finset (Cmd N C)},
      rem.Pairwise (· < ·) → S₀ ⊆ U → DestrDownClosed U S₀ → PassList Pass3Step rem S₀ S →
      S ⊆ S₀ ∧ DestrDownClosed U S ∧
        (∀ n ∈ rem, ∀ σ ∈ S, ∀ τ ∈ S, σ.node = n → τ.node = n → σ.input = .empty → σ = τ) ∧
        (∀ σ ∈ S, ∀ τ ∈ S, σ.node ∈ rem → σ.input = .empty → IsProperAncestor σ.node τ.node →
          σ.output = .dir ∨ τ.output = .empty) ∧
        (∀ x ∈ S₀, x ∉ S → ∃ w ∈ S, w.input = .empty ∧ w.output ≠ .empty ∧
          IsAncestor w.node x.node ∧ InConflict w x) := by
    intro rem S₀ S hrem hS₀U hdd0 hp
    induction hp with
    | nil S => exact ⟨Finset.Subset.rfl, hdd0, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ _ _ _ h ↦ absurd h List.not_mem_nil, fun _ hx hn ↦ absurd hx hn⟩
    | @cons n suf S₀ D S hstep hrest ih =>
      have hDS₀ := pass3Step_subset n S₀ D hstep
      have hDU := hDS₀.trans hS₀U
      obtain ⟨hSD, hddS, huniqS, hconfS, hdelS⟩ := ih hrem.tail hDU
        fun x y hxD hyU hanc hxi hxo hyi hyo ↦ hstep_ne n S₀ D hS₀U hstep y
          (hdd0 (hDS₀ hxD) hyU hanc hxi hxo hyi hyo) (by simp [hyi])
      refine ⟨hSD.trans hDS₀, hddS, fun m hm σ hσS τ hτS hσm hτm hσi ↦ ?_,
        fun σ hσS τ hτS hσrem hσi hanc ↦ ?_, fun x hxS₀ hxnS ↦ ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hmsuf
        · rcases hstep with ⟨w, _, rfl, _, hD⟩ | ⟨hno, rfl⟩
          · exact (by_contra fun hne ↦ ((hD σ).mp (hSD hσS)).2.1 ⟨hσm, hne⟩).trans
              (by_contra fun hne ↦ ((hD τ).mp (hSD hτS)).2.1 ⟨hτm, hne⟩).symm
          · exact absurd ⟨σ, hSD hσS, hσm, hσi⟩ hno
        · exact huniqS m hmsuf σ hσS τ hτS hσm hτm hσi
      · rcases List.mem_cons.mp hσrem with rfl | hσsuf
        · rcases hstep with ⟨w, hwS₀, hwn, _, hD⟩ | ⟨hno, rfl⟩
          · have hσeq : σ = w := by_contra fun hne ↦ ((hD σ).mp (hSD hσS)).2.1 ⟨rfl, hne⟩
            rw [hσeq]; by_cases hwd : w.output = .dir
            · exact Or.inl hwd
            · right; by_contra hτe
              have hΦτ : Φ τ.node = .empty := Φ.descendant_eq_empty_of_ne_dir (hwn.symm ▸ hanc)
                (by rw [(hΦ (hS₀U hwS₀)).1, ← hσeq, hσi]; simp)
              exact ((hD τ).mp (hSD hτS)).2.2
                ⟨hwd, hwn.symm ▸ hanc, (hΦ (hS₀U (hDS₀ (hSD hτS)))).1.symm.trans hΦτ, hτe⟩
          · exact absurd ⟨σ, hSD hσS, rfl, hσi⟩ hno
        · exact hconfS σ hσS τ hτS hσsuf hσi hanc
      · by_cases hxD : x ∈ D
        · exact hdelS x hxD hxnS
        · rcases hstep with ⟨w, hwS₀, rfl, hwi, hD⟩ | ⟨_, rfl⟩
          · have hwD : w ∈ D := (hD w).mpr
              ⟨hwS₀, fun h ↦ h.2 rfl, fun ⟨_, h, _⟩ ↦ isProperAncestor_irrefl _ h⟩
            have hwS : w ∈ S := passList_preserve_mem (Q := fun _ ↦ True)
              (fun _ _ _ _ _ ↦ trivial) (P := fun m τ ↦ τ.node < m)
              (fun _ _ _ _ h1 _ hx hn ↦ by
                rcases h1 with ⟨_, _, rfl, _, hB⟩ | ⟨_, rfl⟩
                · exact (hB _).mpr ⟨hx, fun ⟨heq, _⟩ ↦ lt_irrefl _ (heq ▸ hn),
                    fun ⟨_, hanc, _⟩ ↦ lt_asymm hn (IsLexConsistent.lt_of_isProperAncestor hanc)⟩
                · exact hx)
              trivial hrest hwD (List.pairwise_cons.mp hrem).1
            refine ⟨w, hwS, hwi, fun h ↦ (hΦ (hS₀U hwS₀)).2 (hwi.trans h.symm),
              by_contra fun hna ↦ hxD ((hD x).mpr ⟨hxS₀,
                fun ⟨hn, _⟩ ↦ hna (hn ▸ isAncestor_refl _),
                fun ⟨_, hanc, _⟩ ↦ hna (isAncestor_of_isProperAncestor hanc)⟩),
              by_contra fun hnc ↦ hxD ((hD x).mpr ⟨hxS₀,
                fun ⟨hn, hne⟩ ↦ hnc (inConflict_iff.mpr (Or.inl ⟨hne.symm, hn.symm⟩)),
                fun ⟨hwd, hanc, _, hxo⟩ ↦
                  hnc (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hwd, hxo⟩)))⟩)⟩
          · exact absurd hxS₀ hxD
  obtain ⟨hS₃S₂, hdd₃, huniq, hconf, hdel⟩ := hmain (pairwise_lt_sortedNodes S₂) hS₂U hdd₂ hp3
  exact ⟨hS₃S₂, hdd₃, fun ⟨σ, hσ, τ, hτ, hne, hn, hσi⟩ ↦
      hne (huniq σ.node (mem_sortedNodes.mpr ⟨σ, hS₃S₂ hσ, rfl⟩) σ hσ τ hτ rfl hn.symm hσi),
    fun w hw hwne ↦ passList_preserve_mem (Q := (· ⊆ U))
      (fun m _ _ hA h1 ↦ (pass3Step_subset m _ _ h1).trans hA)
      (P := fun _ τ ↦ τ.input ≠ .empty) hstep_ne hS₂U hp3 hw fun _ _ ↦ hwne,
    fun σ hσ τ hτ hσi hanc ↦ hconf σ hσ τ hτ (mem_sortedNodes.mpr ⟨σ, hS₃S₂ hσ, rfl⟩) hσi hanc,
    hdel⟩

private lemma pass4Rel_spec {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] {U S₃ M : Finset (Cmd N C)} (Φ : Filesystem N C)
    (hΦ : ∀ {σ}, σ ∈ U → Φ σ.node = σ.input ∧ σ.input ≠ σ.output)
    (hS₃U : S₃ ⊆ U) (hp4 : Pass4Rel S₃ M) :
    M ⊆ S₃ ∧ ¬ HasType4Conflict M ∧
      (∀ w ∈ S₃, w.input ≠ .dir → w ∈ M) ∧
      (∀ τ ∈ M, τ.input = .dir → ∀ σ ∈ M, IsProperAncestor σ.node τ.node →
        σ.output = .dir ∨ τ.output = .empty) ∧
      (∀ p : N, (∃ σ ∈ S₃, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir) →
        (∀ ρ ∈ S₃, IsProperAncestor p ρ.node → ρ.output = .empty) →
        ∃ w ∈ M, w.node = p ∧ w.input = .dir ∧ w.output ≠ .dir) ∧
      (∀ x ∈ S₃, x ∉ M → ∃ w ∈ M, InConflict w x) := by
  have hstep_nd : ∀ n A B, A ⊆ U → Pass4Step n A B →
      ∀ w ∈ A, w.input ≠ .dir → w ∈ B := fun n A B hAU hstep w hw hwnd ↦ by
    rcases hstep with ⟨w', hw'A, rfl, hw'i, hB⟩ | ⟨_, rfl⟩
    · refine (hB w).mpr ⟨hw, fun ⟨hn, _⟩ ↦ ?_, fun ⟨_, _, hwi, _⟩ ↦ hwnd hwi⟩
      exact hwnd ((hΦ (hAU hw)).1.symm.trans (hn ▸ (hΦ (hAU hw'A)).1) |>.trans hw'i)
    · exact hw
  have hstep_gt : ∀ rem A B, PassList Pass4Step rem A B →
      ∀ {w : Cmd N C}, w ∈ A → (∀ m ∈ rem, m < w.node) → w ∈ B := fun rem A B hp w hw hgt ↦
    passList_preserve_mem (Q := fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
      (P := fun m τ ↦ m < τ.node) (fun _ _ _ _ h1 _ hx hn ↦ by
        rcases h1 with ⟨_, _, rfl, _, hB⟩ | ⟨_, rfl⟩
        · exact (hB _).mpr ⟨hx, fun ⟨heq, _⟩ ↦ lt_irrefl _ (heq ▸ hn),
            fun ⟨_, hanc, _⟩ ↦ lt_asymm hn (IsLexConsistent.lt_of_isProperAncestor hanc)⟩
        · exact hx) trivial hp hw hgt
  have hmain : ∀ {rem : List N} {S₀ S : Finset (Cmd N C)},
      rem.Pairwise (· > ·) → S₀ ⊆ U → PassList Pass4Step rem S₀ S →
      S ⊆ S₀ ∧
        (∀ n ∈ rem, ∀ σ ∈ S, ∀ τ ∈ S, σ.node = n → τ.node = n → σ.input = .dir → σ = τ) ∧
        (∀ τ ∈ S, τ.node ∈ rem → τ.input = .dir → ∀ σ ∈ S, IsProperAncestor σ.node τ.node →
          σ.output = .dir ∨ τ.output = .empty) ∧
        (∀ p ∈ rem, (∃ σ ∈ S₀, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir) →
          (∀ ρ ∈ S₀, IsProperAncestor p ρ.node → ρ.output = .empty) →
          ∃ w ∈ S, w.node = p ∧ w.input = .dir ∧ w.output ≠ .dir) ∧
        (∀ x ∈ S₀, x ∉ S → ∃ w ∈ S, InConflict w x) := by
    intro rem S₀ S hrem hS₀U hp
    induction hp with
    | nil S => exact ⟨Finset.Subset.rfl, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ hx hn ↦ absurd hx hn⟩
    | @cons n suf S₀ D S hstep hrest ih =>
      have hDS₀ := pass4Step_subset n S₀ D hstep
      obtain ⟨hSD, huniqS, hconfS, hkeepS, hdelS⟩ := ih hrem.tail (hDS₀.trans hS₀U)
      refine ⟨hSD.trans hDS₀, fun m hm σ hσS τ hτS hσm hτm hσi ↦ ?_,
        fun τ hτS hτrem hτi σ hσS hanc ↦ ?_, fun p hp hσp hallp ↦ ?_, fun x hxS₀ hxnS ↦ ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hmsuf
        · rcases hstep with ⟨w, _, rfl, _, hD⟩ | ⟨hno, rfl⟩
          · exact (by_contra fun hne ↦ ((hD σ).mp (hSD hσS)).2.1 ⟨hσm, hne⟩).trans
              (by_contra fun hne ↦ ((hD τ).mp (hSD hτS)).2.1 ⟨hτm, hne⟩).symm
          · exact absurd ⟨σ, hSD hσS, hσm, hσi⟩ hno
        · exact huniqS m hmsuf σ hσS τ hτS hσm hτm hσi
      · rcases List.mem_cons.mp hτrem with rfl | hτsuf
        · rcases hstep with ⟨w, hwS₀, hwn, _, hD⟩ | ⟨hno, rfl⟩
          · have hτeq : τ = w := by_contra fun hne ↦ ((hD τ).mp (hSD hτS)).2.1 ⟨rfl, hne⟩
            rw [hτeq]; by_cases hwe : w.output = .empty
            · exact Or.inr hwe
            · left; by_contra hσd
              have hΦσ : Φ σ.node = .dir := Φ.ancestor_eq_dir_of_ne_empty (hwn.symm ▸ hanc)
                (by rw [(hΦ (hS₀U hwS₀)).1, ← hτeq, hτi]; simp)
              exact ((hD σ).mp (hSD hσS)).2.2
                ⟨hwe, hwn.symm ▸ hanc, (hΦ (hS₀U (hDS₀ (hSD hσS)))).1.symm.trans hΦσ, hσd⟩
          · exact absurd ⟨τ, hSD hτS, rfl, hτi⟩ hno
        · exact hconfS τ hτS hτsuf hτi σ hσS hanc
      · rcases List.mem_cons.mp hp with rfl | hpsuf
        · rcases hσp with ⟨σ, hσS₀, rfl, hσi, _⟩
          rcases hstep with ⟨w, hwS₀, hwn, hwi, hD⟩ | ⟨hno, rfl⟩
          · have hwD : w ∈ D := (hD w).mpr
              ⟨hwS₀, fun h ↦ h.2 rfl, fun ⟨_, h, _⟩ ↦ isProperAncestor_irrefl _ (hwn ▸ h)⟩
            exact ⟨w, hstep_gt suf D S hrest hwD (hwn ▸ (List.pairwise_cons.mp hrem).1),
              hwn, hwi, fun h ↦ (hΦ (hS₀U hwS₀)).2 (hwi.trans h.symm)⟩
          · exact absurd ⟨σ, hσS₀, rfl, hσi⟩ hno
        · obtain ⟨σ, hσS₀, rfl, hσi, hσo⟩ := hσp
          have hσD : σ ∈ D := by
            rcases hstep with ⟨w, hwS₀, rfl, _, hD⟩ | ⟨_, rfl⟩
            · exact (hD σ).mpr ⟨hσS₀, fun ⟨hn, _⟩ ↦
                lt_irrefl _ (hn ▸ (List.pairwise_cons.mp hrem).1 _ hpsuf),
                fun ⟨hwo, hanc, _⟩ ↦ hwo (hallp w hwS₀ hanc)⟩
            · exact hσS₀
          exact hkeepS σ.node hpsuf ⟨σ, hσD, rfl, hσi, hσo⟩
            (fun ρ hρD hanc ↦ hallp ρ (hDS₀ hρD) hanc)
      · by_cases hxD : x ∈ D
        · exact hdelS x hxD hxnS
        · rcases hstep with ⟨w, hwS₀, rfl, _, hD⟩ | ⟨_, rfl⟩
          · have hwD : w ∈ D := (hD w).mpr
              ⟨hwS₀, fun h ↦ h.2 rfl, fun ⟨_, h, _⟩ ↦ isProperAncestor_irrefl _ h⟩
            refine ⟨w, hstep_gt suf D S hrest hwD (List.pairwise_cons.mp hrem).1,
              by_contra fun hnc ↦ hxD ((hD x).mpr ⟨hxS₀,
                fun ⟨hn, hne⟩ ↦ hnc (inConflict_iff.mpr (Or.inl ⟨hne.symm, hn.symm⟩)),
                fun ⟨hwo, hanc, _, hxd⟩ ↦
                  hnc (inConflict_iff.mpr (Or.inr (Or.inr ⟨hanc, hxd, hwo⟩)))⟩)⟩
          · exact absurd hxS₀ hxD
  obtain ⟨hMS₃, huniq, hconf, hkeep, hdel⟩ := hmain (pairwise_gt_reverse_sortedNodes S₃) hS₃U hp4
  refine ⟨hMS₃, fun ⟨σ, hσ, τ, hτ, hne, hn, hσi⟩ ↦
      hne (huniq σ.node (List.mem_reverse.mpr (mem_sortedNodes.mpr ⟨σ, hMS₃ hσ, rfl⟩))
        σ hσ τ hτ rfl hn.symm hσi),
    fun w hw hwnd ↦ passList_preserve_mem (Q := (· ⊆ U))
      (fun m _ _ hA h1 ↦ (pass4Step_subset m _ _ h1).trans hA)
      (P := fun _ τ ↦ τ.input ≠ .dir) hstep_nd hS₃U hp4 hw fun _ _ ↦ hwnd,
    fun τ hτ hτi σ hσ hanc ↦
      hconf τ hτ (List.mem_reverse.mpr (mem_sortedNodes.mpr ⟨τ, hMS₃ hτ, rfl⟩)) hτi σ hσ hanc,
    fun p ⟨σ₀, hσ₀, hpn, hσ₀i, hσ₀o⟩ hall ↦ hkeep p
      (List.mem_reverse.mpr (mem_sortedNodes.mpr ⟨σ₀, hσ₀, hpn⟩))
      ⟨σ₀, hσ₀, hpn, hσ₀i, hσ₀o⟩ hall,
    hdel⟩

/-- Soundness of Algorithm 7: every output `M` of `AlgAllMergers A` on
jointly refluent canonical sets `Aᵢ` is a merger of `A`. -/
theorem isMerger_of_algAllMergers {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (halg : AlgAllMergers A M) :
    IsMerger A M := by
  obtain ⟨S₁, S₂, S₃, hp1, hp2, hp3, hp4⟩ := algAllMergers_def.mp halg
  let U := Finset.univ.biUnion A
  obtain ⟨Φ, hΦ_in, hdestr_down, hcons_up⟩ := exists_common_fs_spec hjr
  obtain ⟨hS₁U, hdd₁, hfile₁, hdel₁⟩ := pass1Rel_spec hjr hp1
  obtain ⟨hS₂S₁, hdd₂, hnt2, hfile₂, hdel₂⟩ := pass2Rel_spec hdd₁ hfile₁ hp2
  have hS₂U : S₂ ⊆ U := hS₂S₁.trans hS₁U
  obtain ⟨hS₃S₂, _, hnt3, hkeep₃, hconf₃, hdel₃⟩ := pass3Rel_spec Φ hΦ_in hS₂U hdd₂ hp3
  have hS₃U : S₃ ⊆ U := hS₃S₂.trans hS₂U
  obtain ⟨hMS₃, hnt4, hkeep₄, hconf₄, hkeepP₄, hdel₄⟩ := pass4Rel_spec Φ hΦ_in hS₃U hp4
  have hMS₂ : M ⊆ S₂ := hMS₃.trans hS₃S₂
  have hMS₁ : M ⊆ S₁ := hMS₂.trans hS₂S₁
  have hMU : M ⊆ U := hMS₁.trans hS₁U
  have hno_anc : ∀ {a b : Cmd N C}, a ∈ M → b ∈ M → IsProperAncestor a.node b.node →
      a.output ≠ .dir → b.output ≠ .empty → False := by
    intro a b haM hbM hanc hao hbo
    by_cases haf : a.input.tp = .file
    · exact hfile₁ a (hMS₁ haM) b (hMS₁ hbM) haf
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hao, hbo⟩)))
    by_cases hbf : b.input.tp = .file
    · exact hfile₁ b (hMS₁ hbM) a (hMS₁ haM) hbf
        (inConflict_iff.mpr (Or.inr (Or.inr ⟨hanc, hao, hbo⟩)))
    by_cases hbd : b.input = .dir
    · exact (hconf₄ b hbM hbd a haM hanc).elim hao hbo
    by_cases hae : a.input = .empty
    · exact (hconf₃ a (hMS₃ haM) b (hMS₃ hbM) hae hanc).elim hao hbo
    have had : a.input = .dir := by
      cases ht : a.input.tp
      · exact absurd (NodeVal.tp_eq_empty_iff.mp ht) hae
      · exact absurd ht haf
      · exact NodeVal.tp_eq_dir_iff.mp ht
    have hbe : b.input = .empty := by
      cases ht : b.input.tp
      · exact NodeVal.tp_eq_empty_iff.mp ht
      · exact absurd ht hbf
      · exact absurd (NodeVal.tp_eq_dir_iff.mp ht) hbd
    obtain ⟨c, p, hcp, hap, hcb, hΦc, hΦp⟩ := exists_parent_step_on_chain
      (P := fun x ↦ Φ x ≠ .empty) hanc (by rw [(hΦ_in (hMU haM)).1, had]; simp)
      (by rw [(hΦ_in (hMU hbM)).1, hbe]; simp)
    push Not at hΦc
    have hτc : ∃ τc ∈ S₂, τc.node = c ∧ τc.input = .empty ∧ τc.output ≠ .empty := by
      rcases isAncestor_iff_isProperAncestor_or_eq.mp hcb with hcb' | rfl
      · let τc : Cmd N C := ⟨c, .empty, .dir⟩
        have hτcU : τc ∈ U := by
          have h := hcons_up (hMU hbM) hbe hbo hcb' (by rw [hΦc]; simp); rw [hΦc] at h; exact h
        have hτcS₁ : τc ∈ S₁ := by
          by_contra hnc
          obtain ⟨w, hwS₁, hwf, hconf⟩ := hdel₁ τc hτcU hnc
          rcases inConflict_iff.mp hconf with ⟨_, hwn⟩ | ⟨hwc, hwo, _⟩ | ⟨_, hτco, _⟩
          · have hΦw := (hΦ_in (hS₁U hwS₁)).1
            rw [hwn, hΦc] at hΦw; rw [← hΦw] at hwf; cases hwf
          · exact hfile₁ w hwS₁ b (hMS₁ hbM) hwf
              (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hwc hcb', hwo, hbo⟩)))
          · exact hτco rfl
        have hτcS₂ : τc ∈ S₂ := by
          by_contra hnc
          rcases hdel₂ τc hτcS₁ hnc with ⟨_, _, hp₀c, _, _, hall⟩ | ⟨_, _, _, hτcd, _⟩
          · exact hbo (hall b (hMS₂ hbM) (isProperAncestor_trans hp₀c hcb'))
          · cases hτcd
        exact ⟨τc, hτcS₂, rfl, rfl, by simp [τc]⟩
      · exact ⟨b, hMS₂ hbM, rfl, hbe, hbo⟩
    obtain ⟨τc, hτcS₂, rfl, hτci, hτco⟩ := hτc
    have hΦpd : Φ p = .dir := by
      by_contra hnpd
      have hap' : IsProperAncestor a.node p :=
        (isAncestor_iff_isProperAncestor_or_eq.mp hap).elim id
          fun h ↦ absurd (h ▸ (hΦ_in (hMU haM)).1.trans had) hnpd
      have hpb : IsProperAncestor p b.node := (isAncestor_iff_isProperAncestor_or_eq.mp hcb).elim
        (fun hcb' ↦ isProperAncestor_trans (isProperAncestor_of_parent_eq_some hcp) hcb')
        fun hcb' ↦ hcb' ▸ isProperAncestor_of_parent_eq_some hcp
      let ρ₂ : Cmd N C := ⟨p, Φ p, .dir⟩
      have hρ₂U := hcons_up (hS₂U hτcS₂) hτci hτco (isProperAncestor_of_parent_eq_some hcp) hnpd
      have hρ₂f : ρ₂.input.tp = .file := by
        cases ht : (Φ p).tp
        · exact absurd (NodeVal.tp_eq_empty_iff.mp ht) hΦp
        · rfl
        · exact absurd (NodeVal.tp_eq_dir_iff.mp ht) hnpd
      have hw : ∃ w ∈ S₁, w.input.tp = .file ∧
          (w.node = p ∨ IsProperAncestor w.node p ∧ w.output ≠ .dir) := by
        by_cases hρ₂S₁ : ρ₂ ∈ S₁
        · exact ⟨ρ₂, hρ₂S₁, hρ₂f, Or.inl rfl⟩
        · obtain ⟨w, hwS₁, hwf, hconf⟩ := hdel₁ ρ₂ hρ₂U hρ₂S₁
          rcases inConflict_iff.mp hconf with ⟨_, hwn⟩ | ⟨hwc, hwo, _⟩ | ⟨_, hρ₂o, _⟩
          exacts [⟨w, hwS₁, hwf, Or.inl hwn⟩, ⟨w, hwS₁, hwf, Or.inr ⟨hwc, hwo⟩⟩, absurd rfl hρ₂o]
      obtain ⟨w, hwS₁, hwf, hwn | ⟨hwp, hwo⟩⟩ := hw
      · have hwe : w.output = .empty := by_contra fun hne ↦ hfile₁ w hwS₁ a (hMS₁ haM) hwf
          (inConflict_iff.mpr (Or.inr (Or.inr ⟨hwn ▸ hap', hao, hne⟩)))
        have hwd : w.output = .dir := by_contra fun hnd ↦ hfile₁ w hwS₁ b (hMS₁ hbM) hwf
          (inConflict_iff.mpr (Or.inr (Or.inl ⟨hwn ▸ hpb, hnd, hbo⟩)))
        exact absurd (hwe.symm.trans hwd) (by simp)
      · exact hfile₁ w hwS₁ b (hMS₁ hbM) hwf
          (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hwp hpb, hwo, hbo⟩)))
    have hσp : ∃ σp ∈ S₂, σp.node = p ∧ σp.input = .dir ∧ σp.output ≠ .dir := by
      rcases isAncestor_iff_isProperAncestor_or_eq.mp hap with hap' | rfl
      · let σp : Cmd N C := ⟨p, .dir, .empty⟩
        have hσpU : σp ∈ U := by
          have h := hdestr_down (hMU haM) had hao hap' hΦp; rw [hΦpd] at h; exact h
        exact ⟨σp, hdd₂ (hMS₂ haM) hσpU hap' had hao rfl (by simp [σp]), rfl, rfl, by simp [σp]⟩
      · exact ⟨a, hMS₂ haM, rfl, had, hao⟩
    obtain ⟨σp, hσpS₂, rfl, hσpi, hσpo⟩ := hσp
    exact hnt2 ⟨σp, hσpS₂, τc, hτcS₂, hcp, hσpi, hσpo, hτci, hτco⟩
  have hMcf : IsConflictFree M := isConflictFree_iff.mpr fun a b haM hbM hconf ↦ by
    rcases inConflict_iff.mp hconf with ⟨hne, hn⟩ | ⟨hanc, hao, hbo⟩ | ⟨hanc, hbo, hao⟩
    · have hin := (hΦ_in (hMU haM)).1.symm.trans (hn ▸ (hΦ_in (hMU hbM)).1)
      cases htp : a.input.tp
      · exact hnt3 ⟨a, hMS₃ haM, b, hMS₃ hbM, hne, hn, NodeVal.tp_eq_empty_iff.mp htp⟩
      · exact hfile₁ a (hMS₁ haM) b (hMS₁ hbM) htp hconf
      · exact hnt4 ⟨a, haM, b, hbM, hne, hn, NodeVal.tp_eq_dir_iff.mp htp⟩
    · exact hno_anc haM hbM hanc hao hbo
    · exact hno_anc hbM haM hanc hbo hao
  refine (isMerger_iff_maximal_isConflictFree hjr hMU).mpr ⟨hMcf, fun M' hM'U hM'cf hMM' ↦
    Finset.Subset.antisymm (fun x hxM' ↦ by_contra fun hxM ↦ ?_) hMM'⟩
  have hex : ∃ w ∈ M, InConflict w x := by
    by_cases hx₁ : x ∈ S₁
    · by_cases hx₂ : x ∈ S₂
      · by_cases hx₃ : x ∈ S₃
        · exact hdel₄ x hx₃ hxM
        · obtain ⟨w, hwS₃, hwi, _, _, hconf⟩ := hdel₃ x hx₂ hx₃
          exact ⟨w, hkeep₄ w hwS₃ (by simp [hwi]), hconf⟩
      · rcases hdel₂ x hx₁ hx₂ with ⟨p, _, hpx, hxo, ⟨σ, hσS₂, rfl, hσi, hσo⟩, hall⟩ |
            ⟨τ, hτS₂, hxτ, hxi, hxo, hτi, hτo, _⟩
        · obtain ⟨w, hwM, hwn, _, hwo⟩ := hkeepP₄ σ.node
            ⟨σ, hkeep₃ σ hσS₂ (by simp [hσi]), rfl, hσi, hσo⟩ (fun ρ hρS₃ ↦ hall ρ (hS₃S₂ hρS₃))
          exact ⟨w, hwM, inConflict_iff.mpr (Or.inr (Or.inl ⟨hwn.symm ▸ hpx, hwo, hxo⟩))⟩
        · obtain ⟨w, hwM, hwi, hwo, hwτ⟩ : ∃ w ∈ M, w.input = .empty ∧ w.output ≠ .empty ∧
              IsAncestor w.node τ.node := by
            by_cases hτ₃ : τ ∈ S₃
            · exact ⟨τ, hkeep₄ τ hτ₃ (by simp [hτi]), hτi, hτo, isAncestor_refl _⟩
            · obtain ⟨w, hwS₃, hwi, hwo, hanc, _⟩ := hdel₃ τ hτS₂ hτ₃
              exact ⟨w, hkeep₄ w hwS₃ (by simp [hwi]), hwi, hwo, hanc⟩
          have hxnw : x.node ≠ w.node := fun hnw ↦ by
            have hΦeq := (hΦ_in (hM'U hxM')).1.symm.trans (hnw ▸ (hΦ_in (hMU hwM)).1)
            rw [hxi, hwi] at hΦeq; cases hΦeq
          rcases isAncestor_or_isAncestor_of_isAncestor hwτ
              (isAncestor_of_isProperAncestor hxτ) with hwx | hxw
          · exact absurd ((hΦ_in (hM'U hxM')).1.symm.trans (Φ.descendant_eq_empty_of_ne_dir
              (isProperAncestor_iff_isAncestor_and_ne.mpr ⟨hwx, hxnw.symm⟩)
              (by rw [(hΦ_in (hMU hwM)).1, hwi]; simp))) (by simp [hxi])
          · exact ⟨w, hwM, inConflict_iff.mpr (Or.inr (Or.inr
              ⟨isProperAncestor_iff_isAncestor_and_ne.mpr ⟨hxw, hxnw⟩, hxo, hwo⟩))⟩
    · obtain ⟨w, hwS₁, hwf, hconf⟩ := hdel₁ x (hM'U hxM') hx₁
      exact ⟨w, hkeep₄ w (hkeep₃ w (hfile₂ w hwS₁ hwf) (by intro h; simp [h] at hwf))
        (by intro h; simp [h] at hwf), hconf⟩
  obtain ⟨w, hwM, hconf⟩ := hex
  exact (isConflictFree_iff.mp hM'cf) (hMM' hwM) hxM' hconf

end Soundness

/-! ### 4. Completeness of Algorithm 7 -/

section Completeness

private lemma not_exists_below_of_not_mem_node_empty {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : IsMerger A M) {n : N}
    (hno : ∀ μ ∈ M, μ.node ≠ n)
    (hn_empty : ∃ σ ∈ Finset.univ.biUnion A, σ.node = n ∧ σ.input = .empty) :
    ∀ μ ∈ M, IsProperAncestor n μ.node → μ.output = .empty := by
  obtain ⟨Φ, hΦ_in, _, hcons_up⟩ := exists_common_fs_spec hjr
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
  obtain ⟨σ₀, hσ₀U, rfl, hσ₀i⟩ := hn_empty
  have hΦn : Φ σ₀.node = .empty := (hΦ_in hσ₀U).1.trans hσ₀i
  intro μ hμM hanc; by_contra hμo
  have hμi : μ.input = .empty := (hΦ_in (hMU hμM)).1.symm.trans
    (Φ.descendant_eq_empty_of_ne_dir hanc (by rw [hΦn]; simp))
  let τ : Cmd N C := ⟨σ₀.node, .empty, .dir⟩
  have hτU : τ ∈ Finset.univ.biUnion A := by
    have h := hcons_up (hMU hμM) hμi hμo hanc (by rw [hΦn]; simp); rw [hΦn] at h; exact h
  exact hno τ (mem_of_insert_conflictFree hMU hMcf hMmax hτU hno (fun ν hνM hνn ↦ by
    by_contra hne; push Not at hne; exact (isConflictFree_iff.mp hMcf) hνM hμM
      (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hνn hanc, hne.1, hμo⟩))))
    (fun _ _ _ ↦ Or.inl rfl)) rfl

private lemma not_exists_above_of_not_mem_node_dir {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : IsMerger A M) {n : N}
    (hno : ∀ μ ∈ M, μ.node ≠ n)
    (hn_dir : ∃ σ ∈ Finset.univ.biUnion A, σ.node = n ∧ σ.input = .dir) :
    ∀ μ ∈ M, IsProperAncestor μ.node n → μ.output = .dir := by
  obtain ⟨Φ, hΦ_in, hdestr_down, _⟩ := exists_common_fs_spec hjr
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
  obtain ⟨σ₀, hσ₀U, rfl, hσ₀i⟩ := hn_dir
  have hΦn : Φ σ₀.node = .dir := (hΦ_in hσ₀U).1.trans hσ₀i
  intro μ hμM hanc; by_contra hμo
  have hμi : μ.input = .dir := (hΦ_in (hMU hμM)).1.symm.trans
    (Φ.ancestor_eq_dir_of_ne_empty hanc (by rw [hΦn]; simp))
  let τ : Cmd N C := ⟨σ₀.node, .dir, .empty⟩
  have hτU : τ ∈ Finset.univ.biUnion A := by
    have h := hdestr_down (hMU hμM) hμi hμo hanc (by rw [hΦn]; simp); rw [hΦn] at h; exact h
  exact hno τ (mem_of_insert_conflictFree hMU hMcf hMmax hτU hno (fun _ _ _ ↦ Or.inr rfl)
    (fun ν hνM hnν ↦ by
      by_contra hne; push Not at hne; exact (isConflictFree_iff.mp hMcf) hμM hνM
        (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hanc hnν, hμo, hne.2⟩))))) rfl

/-- Any `.file`-input command in `⋃ᵢ Aᵢ` has its node represented in every merger `M` of `A`. -/
theorem exists_mem_of_fileInput_of_isMerger {ι N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : IsMerger A M)
    {σ : Cmd N C} (hσU : σ ∈ Finset.univ.biUnion A) (hσf : σ.input.tp = .file) :
    ∃ w ∈ M, w.node = σ.node := by
  by_contra hno; push Not at hno
  obtain ⟨Φ, hΦ_in, hdestr_down, hcons_up⟩ := exists_common_fs_spec hjr
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
  have hΦσ := (hΦ_in hσU).1
  have hΦne : Φ σ.node ≠ .empty := by rw [hΦσ]; intro h; simp [h] at hσf
  have hΦnd : Φ σ.node ≠ .dir := by rw [hΦσ]; intro h; simp [h] at hσf
  by_cases hup : ∃ μ ∈ M, IsProperAncestor μ.node σ.node ∧ μ.output ≠ .dir
  · obtain ⟨μ, hμM, hanc, hμo⟩ := hup
    let τ : Cmd N C := ⟨σ.node, Φ σ.node, .empty⟩
    have hτU := hdestr_down (hMU hμM) ((hΦ_in (hMU hμM)).1.symm.trans
      (Φ.ancestor_eq_dir_of_ne_empty hanc hΦne)) hμo hanc hΦne
    exact hno τ (mem_of_insert_conflictFree hMU hMcf hMmax hτU hno (fun _ _ _ ↦ Or.inr rfl)
      (fun ν hνM hσν ↦ by
        by_contra hne; push Not at hne; exact (isConflictFree_iff.mp hMcf) hμM hνM
          (inConflict_iff.mpr
            (Or.inr (Or.inl ⟨isProperAncestor_trans hanc hσν, hμo, hne.2⟩))))) rfl
  · by_cases hdown : ∃ ν ∈ M, IsProperAncestor σ.node ν.node ∧ ν.output ≠ .empty
    · obtain ⟨ν, hνM, hanc, hνo⟩ := hdown
      let τ : Cmd N C := ⟨σ.node, Φ σ.node, .dir⟩
      have hτU := hcons_up (hMU hνM) ((hΦ_in (hMU hνM)).1.symm.trans
        (Φ.descendant_eq_empty_of_ne_dir hanc hΦnd)) hνo hanc hΦnd
      exact hno τ (mem_of_insert_conflictFree hMU hMcf hMmax hτU hno (fun μ hμM hμσ ↦ by
        by_contra hne; push Not at hne; exact (isConflictFree_iff.mp hMcf) hμM hνM
          (inConflict_iff.mpr (Or.inr (Or.inl ⟨isProperAncestor_trans hμσ hanc, hne.1, hνo⟩))))
        (fun _ _ _ ↦ Or.inl rfl)) rfl
    · push Not at hup hdown
      exact hno σ (mem_of_insert_conflictFree hMU hMcf hMmax hσU hno
        (fun μ hμM hμσ ↦ Or.inl (hup μ hμM hμσ)) (fun ν hνM hσν ↦ Or.inr (hdown ν hνM hσν))) rfl

/-- If a Type-(2) conflict parent node `p` in `⋃ᵢ Aᵢ` has no destructor command in a merger `M`,
then `M` contains no destructor command on any ancestor of `p`. -/
theorem not_mem_destructor_above_of_not_mem_destructor_at_type2 {ι N C : Type*}
    [ForestNamespace N] [DecidableEq N] [DecidableEq C] [Fintype ι]
    {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)}
    (hM : IsMerger A M) {p : N}
    (hp : ∃ σ ∈ Finset.univ.biUnion A, σ.node = p ∧ σ.input = .dir ∧ σ.output ≠ .dir)
    (hno : ∀ μ ∈ M, μ.node = p → μ.input = .dir → μ.output = .dir) :
    ∀ μ ∈ M, IsAncestor μ.node p → μ.input = .dir → μ.output = .dir := by
  obtain ⟨Φ, hΦ_in, _, _⟩ := exists_common_fs_spec hjr
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨σ₀, hσ₀U, rfl, hσ₀i, _⟩ := hp
  have hno_node : ∀ μ ∈ M, μ.node ≠ σ₀.node := fun μ hμM hμn ↦ by
    have hμi := (hΦ_in (hMU hμM)).1.symm.trans (hμn ▸ (hΦ_in hσ₀U).1.trans hσ₀i)
    exact (hΦ_in (hMU hμM)).2 (hμi.trans (hno μ hμM hμn hμi).symm)
  intro μ hμM hanc _
  exact (isAncestor_iff_isProperAncestor_or_eq.mp hanc).elim
    (fun hanc' ↦ not_exists_above_of_not_mem_node_dir hjr hM hno_node
      ⟨σ₀, hσ₀U, rfl, hσ₀i⟩ μ hμM hanc')
    fun heq ↦ absurd heq (hno_node μ hμM)

/-- Completeness of Algorithm 7: every merger `M` of jointly refluent
canonical sets `Aᵢ` can be generated by `AlgAllMergers A`. -/
theorem algAllMergers_of_isMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)} (hM : IsMerger A M) :
    AlgAllMergers A M := by
  let U := Finset.univ.biUnion A
  obtain ⟨hMU, _, _⟩ := isMerger_iff.mp hM
  obtain ⟨Φ, hΦ_in, _, _⟩ := exists_common_fs_spec hjr
  have hMcf : IsConflictFree M := isConflictFree_of_isCanonicalSet (isMerger_iff.mp hM).2.1
  have hm_inj : ∀ a ∈ M, ∀ b ∈ M, a.node = b.node → a = b := fun a ha b hb hn ↦ by
    by_contra hne; exact (isConflictFree_iff.mp hMcf) ha hb (inConflict_iff.mpr (Or.inl ⟨hne, hn⟩))
  have hm_anc : ∀ a ∈ M, ∀ b ∈ M, IsProperAncestor a.node b.node →
      a.output = .dir ∨ b.output = .empty := fun a ha b hb hanc ↦ by
    by_contra hnot; push Not at hnot
    exact (isConflictFree_iff.mp hMcf) ha hb (inConflict_iff.mpr (Or.inr (Or.inl ⟨hanc, hnot⟩)))
  classical
  have hP1 : ∃ S₁, Pass1Rel U S₁ ∧ M ⊆ S₁ :=
    passList_exists_of_invariant pass1Step_subset (fun n S hMS hSU ↦ by
      by_cases hex : ∃ σ ∈ S, σ.node = n ∧ σ.input.tp = .file
      · obtain ⟨σ, hσS, hσn, hσf⟩ := hex
        obtain ⟨w, hwM, hwn⟩ := exists_mem_of_fileInput_of_isMerger hjr hM (hSU hσS) hσf
        have hwn' : w.node = n := hwn.trans hσn
        have hwi : w.input.tp = .file := by
          have := (hΦ_in (hMU hwM)).1.symm.trans (hwn ▸ (hΦ_in (hSU hσS)).1)
          simpa [this] using hσf
        let B := S.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.output ≠ .empty) ∧
          ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir)
        exact ⟨B, Or.inl ⟨w, hMS hwM, hwn', hwi, fun τ ↦ by simp [B]⟩, fun τ hτM ↦
          Finset.mem_filter.mpr ⟨hMS hτM,
            fun ⟨hτn, hne⟩ ↦ hne (hm_inj τ hτM w hwM (hτn.trans hwn'.symm)),
            fun ⟨hwo, hanc, hτo⟩ ↦ (hm_anc w hwM τ hτM (hwn' ▸ hanc)).elim hwo hτo,
            fun ⟨hwo, hanc, _, hτo⟩ ↦ (hm_anc τ hτM w hwM (hwn' ▸ hanc)).elim hτo hwo⟩⟩
      · exact ⟨S, Or.inr ⟨hex, rfl⟩, hMS⟩) (sortedNodes U) U hMU Finset.Subset.rfl
  obtain ⟨S₁, hp1, hMS₁⟩ := hP1
  have hS₁U : S₁ ⊆ U := passList_subset pass1Step_subset hp1
  have hP2 : ∃ S₂, Pass2Rel S₁ S₂ ∧ M ⊆ S₂ :=
    passList_exists_of_invariant pass2Step_subset (fun p S hMS hSS₁ ↦ by
      by_cases ht2 : IsType2Parent S p
      · by_cases hw : ∃ w ∈ M, w.node = p ∧ w.input = .dir ∧ w.output ≠ .dir
        · obtain ⟨w, hwM, hwn, _, hwo⟩ := hw
          let B := S.filter fun τ ↦ ¬ (IsProperAncestor p τ.node ∧ τ.output ≠ .empty)
          exact ⟨B, Or.inl ⟨ht2, Or.inl fun τ ↦ by simp [B]⟩, fun τ hτM ↦ Finset.mem_filter.mpr
            ⟨hMS hτM, fun ⟨hanc, hτo⟩ ↦ (hm_anc w hwM τ hτM (hwn ▸ hanc)).elim hwo hτo⟩⟩
        · push Not at hw
          obtain ⟨σ₀, hσ₀S, hσ₀n, hσ₀i, hσ₀o⟩ := ht2.1
          have hno_above := not_mem_destructor_above_of_not_mem_destructor_at_type2 hjr hM
            ⟨σ₀, hS₁U (hSS₁ hσ₀S), hσ₀n, hσ₀i, hσ₀o⟩ hw
          let B := S.filter fun τ ↦ ¬ (IsAncestor τ.node p ∧ τ.input = .dir ∧ τ.output ≠ .dir)
          exact ⟨B, Or.inl ⟨ht2, Or.inr fun τ ↦ by simp [B]⟩, fun τ hτM ↦ Finset.mem_filter.mpr
            ⟨hMS hτM, fun ⟨hanc, hτi, hτo⟩ ↦ hτo (hno_above τ hτM hanc hτi)⟩⟩
      · exact ⟨S, Or.inr ⟨ht2, rfl⟩, hMS⟩) (sortedNodes S₁).reverse S₁ hMS₁ Finset.Subset.rfl
  obtain ⟨S₂, hp2, hMS₂⟩ := hP2
  have hS₂U : S₂ ⊆ U := (passList_subset pass2Step_subset hp2).trans hS₁U
  have hP3 : ∃ S₃, Pass3Rel S₂ S₃ ∧ M ⊆ S₃ :=
    passList_exists_of_invariant pass3Step_subset (fun n S hMS hSS₂ ↦ by
      by_cases hex : ∃ σ ∈ S, σ.node = n ∧ σ.input = .empty
      · obtain ⟨σ₀, hσ₀S, hσ₀n, hσ₀i⟩ := hex
        obtain ⟨w, hwS, hwn, hwi, hkeep⟩ : ∃ w ∈ S, w.node = n ∧ w.input = .empty ∧
            (∀ τ ∈ M, ¬ (τ.node = n ∧ τ ≠ w) ∧
              ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧
                τ.input = .empty ∧ τ.output ≠ .empty)) := by
          by_cases hm : ∃ w ∈ M, w.node = n
          · obtain ⟨w, hwM, hwn⟩ := hm
            exact ⟨w, hMS hwM, hwn, (hΦ_in (hMU hwM)).1.symm.trans
                (hwn ▸ hσ₀n ▸ ((hΦ_in (hS₂U (hSS₂ hσ₀S))).1.trans hσ₀i)),
              fun τ hτM ↦ ⟨fun ⟨hτn, hne⟩ ↦ hne (hm_inj τ hτM w hwM (hτn.trans hwn.symm)),
                fun ⟨hwo, hanc, _, hτo⟩ ↦ (hm_anc w hwM τ hτM (hwn ▸ hanc)).elim hwo hτo⟩⟩
          · push Not at hm
            have hno := not_exists_below_of_not_mem_node_empty hjr hM hm
              ⟨σ₀, hS₂U (hSS₂ hσ₀S), hσ₀n, hσ₀i⟩
            exact ⟨σ₀, hσ₀S, hσ₀n, hσ₀i, fun τ hτM ↦ ⟨fun ⟨hτn, _⟩ ↦ hm τ hτM hτn,
              fun ⟨_, hanc, _, hτo⟩ ↦ hτo (hno τ hτM hanc)⟩⟩
        let B := S.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .dir ∧ IsProperAncestor n τ.node ∧ τ.input = .empty ∧ τ.output ≠ .empty)
        exact ⟨B, Or.inl ⟨w, hwS, hwn, hwi, fun τ ↦ by simp [B]⟩,
          fun τ hτM ↦ Finset.mem_filter.mpr ⟨hMS hτM, hkeep τ hτM⟩⟩
      · exact ⟨S, Or.inr ⟨hex, rfl⟩, hMS⟩) (sortedNodes S₂) S₂ hMS₂ Finset.Subset.rfl
  obtain ⟨S₃, hp3, hMS₃⟩ := hP3
  have hS₃U : S₃ ⊆ U := (passList_subset pass3Step_subset hp3).trans hS₂U
  have hP4 : ∃ M', Pass4Rel S₃ M' ∧ M ⊆ M' :=
    passList_exists_of_invariant pass4Step_subset (fun n S hMS hSS₃ ↦ by
      by_cases hex : ∃ σ ∈ S, σ.node = n ∧ σ.input = .dir
      · obtain ⟨σ₀, hσ₀S, hσ₀n, hσ₀i⟩ := hex
        obtain ⟨w, hwS, hwn, hwi, hkeep⟩ : ∃ w ∈ S, w.node = n ∧ w.input = .dir ∧
            (∀ τ ∈ M, ¬ (τ.node = n ∧ τ ≠ w) ∧
              ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧
                τ.input = .dir ∧ τ.output ≠ .dir)) := by
          by_cases hm : ∃ w ∈ M, w.node = n
          · obtain ⟨w, hwM, hwn⟩ := hm
            exact ⟨w, hMS hwM, hwn, (hΦ_in (hMU hwM)).1.symm.trans
                (hwn ▸ hσ₀n ▸ ((hΦ_in (hS₃U (hSS₃ hσ₀S))).1.trans hσ₀i)),
              fun τ hτM ↦ ⟨fun ⟨hτn, hne⟩ ↦ hne (hm_inj τ hτM w hwM (hτn.trans hwn.symm)),
                fun ⟨hwo, hanc, _, hτo⟩ ↦ (hm_anc τ hτM w hwM (hwn ▸ hanc)).elim hτo hwo⟩⟩
          · push Not at hm
            have hno := not_exists_above_of_not_mem_node_dir hjr hM hm
              ⟨σ₀, hS₃U (hSS₃ hσ₀S), hσ₀n, hσ₀i⟩
            exact ⟨σ₀, hσ₀S, hσ₀n, hσ₀i, fun τ hτM ↦ ⟨fun ⟨hτn, _⟩ ↦ hm τ hτM hτn,
              fun ⟨_, hanc, _, hτo⟩ ↦ hτo (hno τ hτM hanc)⟩⟩
        let B := S.filter fun τ ↦ ¬ (τ.node = n ∧ τ ≠ w) ∧
          ¬ (w.output ≠ .empty ∧ IsProperAncestor τ.node n ∧ τ.input = .dir ∧ τ.output ≠ .dir)
        exact ⟨B, Or.inl ⟨w, hwS, hwn, hwi, fun τ ↦ by simp [B]⟩,
          fun τ hτM ↦ Finset.mem_filter.mpr ⟨hMS hτM, hkeep τ hτM⟩⟩
      · exact ⟨S, Or.inr ⟨hex, rfl⟩, hMS⟩) (sortedNodes S₃).reverse S₃ hMS₃ Finset.Subset.rfl
  obtain ⟨M', hp4, hMM'⟩ := hP4
  have halg' : AlgAllMergers A M' := ⟨S₁, S₂, S₃, hp1, hp2, hp3, hp4⟩
  have hM' := isMerger_of_algAllMergers hjr halg'
  have hM'eq : M' = M := ((isMerger_iff_maximal_isConflictFree hjr hMU).mp hM).2 M'
    (isMerger_iff.mp hM').1 (isConflictFree_of_isCanonicalSet (isMerger_iff.mp hM').2.1) hMM'
  exact hM'eq ▸ halg'

/-- Exact soundness and completeness characterization of Algorithm 7:
`AlgAllMergers A M` holds if and only if `M` is a merger of `A`. -/
theorem algAllMergers_iff_isMerger {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq C] [Fintype ι] {A : ι → Finset (Cmd N C)}
    (hjr : AreJointlyRefluent A) (M : Finset (Cmd N C)) :
    AlgAllMergers A M ↔ IsMerger A M :=
  ⟨isMerger_of_algAllMergers hjr, algAllMergers_of_isMerger hjr⟩

end Completeness

end Papers.arxiv_2302_09666
end
