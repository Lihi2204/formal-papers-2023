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
public import Papers.arxiv_2302_09666.BasicAlgorithms

/-!
# Operational Synchronization, Three-Replica Example, and Asynchronous Replicas

Operational characterization of mergers, non-applicability of rolled-back commands, the
three-replica four-merger concrete example, and asynchronous / offline synchronization from
`arXiv:2302.09666v1`, proved under standard Lean axioms.

## Main declarations

* `isCanonicalSet_inter_merger`, `isCanonicalSet_sdiff_merger`,
  `isCanonicalSet_image_inv_sdiff_merger`, `isCanonicalSet_merger_sdiff`,
  `execSet_eq_bind_inter_sdiff`, `execSet_rollback_eq_inter`, `execSet_rollback_forward`,
  `execSeq_rollback_forward`, `semEquiv_rollback_forward`,
  `not_applicable_of_mem_sdiff_merger`.
* `ex3A`, `ex3M₁`, `ex3M₂`, `ex3M₃`, `ex3M₄`, `ex3InitFs`, `areJointlyRefluent_ex3A`,
  `isMerger_ex3A_iff`, `ex3M_pairwise_distinct`, `execSet_ex3M₃_traces`.
* `pairFamily`, `areJointlyRefluent_pairFamily`, `exists_isMerger_superset_pairFamily`,
  `isInitialSegment_of_isMerger_pair`, `asyncSync_commutes`.

## Source correspondence

* `\label{subsec:operational}` (Section 3.5, lines 1069–1122):
  `isCanonicalSet_inter_merger`, `isCanonicalSet_sdiff_merger`,
  `isCanonicalSet_image_inv_sdiff_merger`, `isCanonicalSet_merger_sdiff`,
  `execSet_eq_bind_inter_sdiff`, `execSet_rollback_eq_inter`, `execSet_rollback_forward`,
  `execSeq_rollback_forward`, `semEquiv_rollback_forward`, `not_applicable_of_mem_sdiff_merger`.
* Section 3.2 & Section 3.5 (lines 1013–1042, 1097–1110): `ex3A`, `ex3M₁`, `ex3M₂`, `ex3M₃`,
  `ex3M₄`, `ex3InitFs`, `areJointlyRefluent_ex3A`, `isMerger_ex3A_iff`,
  `ex3M_pairwise_distinct`, `execSet_ex3M₃_traces`.
* `\label{subsec:async-sync}` (Section 3.7, lines 1185–1229): `pairFamily`,
  `areJointlyRefluent_pairFamily`, `exists_isMerger_superset_pairFamily`,
  `isInitialSegment_of_isMerger_pair`, `asyncSync_commutes`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Operational Characterization of Mergers -/

section OperationalCharacterization

variable {ι N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]

omit [DecidableEq N] [DecidableEq C] in
/-- Any merger `M` and replica command set `A i` are pairwise refluent on `Φ`. -/
theorem areRefluent_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : AreRefluent M (A i) :=
  areRefluent_iff.mpr
    ⟨(isMerger_def.mp hM).2.1, hcan i, Φ, setApplicable_of_isMerger hcan hM happ, happ i⟩

/-- `M ∩ A i` is an initial segment of the merger `M`. -/
theorem isInitialSegment_inter_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsInitialSegment (M ∩ A i) M :=
  isInitialSegment_inter_of_areRefluent (areRefluent_merger hcan hM happ i)

/-- `M ∩ A i` is an initial segment of the replica command set `A i`. -/
theorem isInitialSegment_inter_replica {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsInitialSegment (M ∩ A i) (A i) :=
  isInitialSegment_inter_right_of_areRefluent (areRefluent_merger hcan hM happ i)

/-- `M ∩ A i` is canonical. -/
theorem isCanonicalSet_inter_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsCanonicalSet (M ∩ A i) :=
  isCanonicalSet_of_isInitialSegment (isInitialSegment_inter_merger hcan hM happ i)

/-- The rolled-back command set `A i \ M` is canonical. -/
theorem isCanonicalSet_sdiff_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsCanonicalSet (A i \ M) := by
  have hs : A i \ (M ∩ A i) = A i \ M := by ext; simp
  exact hs ▸ isCanonicalSet_sdiff_of_isInitialSegment
    (isInitialSegment_inter_replica hcan hM happ i)

/-- The inverse of the rolled-back command set `(A i \ M).image Cmd.inv` is canonical. -/
theorem isCanonicalSet_image_inv_sdiff_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsCanonicalSet ((A i \ M).image Cmd.inv) :=
  isCanonicalSet_image_inv (isCanonicalSet_sdiff_merger hcan hM happ i)

/-- The forward command set `M \ A i` is canonical. -/
theorem isCanonicalSet_merger_sdiff {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) : IsCanonicalSet (M \ A i) := by
  have hs : M \ (M ∩ A i) = M \ A i := by ext; simp
  exact hs ▸ isCanonicalSet_sdiff_of_isInitialSegment (isInitialSegment_inter_merger hcan hM happ i)

/-- Decomposition of replica `A i`: `A i` executes as `(M ∩ A i)` followed by `(A i \ M)`. -/
theorem execSet_eq_bind_inter_sdiff {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) :
    execSet (A i) Φ = (execSet (M ∩ A i) Φ).bind (execSet (A i \ M)) := by
  have hs : A i \ (M ∩ A i) = A i \ M := by ext; simp
  rw [← hs]
  exact execSet_eq_bind_of_isInitialSegment (isInitialSegment_inter_replica hcan hM happ i) Φ

/-- Decomposition of merger `M`: `M` executes as `(M ∩ A i)` followed by `(M \ A i)`. -/
theorem execSet_merger_eq_bind_inter_sdiff {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (i : ι) :
    execSet M Φ = (execSet (M ∩ A i) Φ).bind (execSet (M \ A i)) := by
  have hs : M \ (M ∩ A i) = M \ A i := by ext; simp
  rw [← hs]
  exact execSet_eq_bind_of_isInitialSegment (isInitialSegment_inter_merger hcan hM happ i) Φ

/-- Rolling back `A i \ M` from replica state `Φ_i` yields `execSet (M ∩ A i) Φ`. -/
theorem execSet_rollback_eq_inter {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ Φ_i : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) {i : ι} (hexec : execSet (A i) Φ = some Φ_i) :
    execSet ((A i \ M).image Cmd.inv) Φ_i = execSet (M ∩ A i) Φ := by
  rw [execSet_eq_bind_inter_sdiff hcan hM happ i] at hexec
  rcases Option.bind_eq_some_iff.mp hexec with ⟨Θ, hΘ, hΦi⟩
  rw [hΘ, execSet_image_inv_of_execSet_eq_some hΦi]

/-- Operational characterization: executing rollback `(A i \ M)⁻¹` on `Φ_i` followed by forward
commands `M \ A i` produces the merged filesystem `execSet M Φ`. -/
theorem execSet_rollback_forward {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ Φ_i : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) {i : ι} (hexec : execSet (A i) Φ = some Φ_i) :
    (execSet ((A i \ M).image Cmd.inv) Φ_i).bind (execSet (M \ A i)) = execSet M Φ := by
  rw [execSet_rollback_eq_inter hcan hM happ hexec,
    ← execSet_merger_eq_bind_inter_sdiff hcan hM happ i]

/-- Sequence-level operational characterization: executing `seqInv γ ++ δ` on `Φ_i` yields
`execSeq μ Φ`. -/
theorem execSeq_rollback_forward {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ Φ_i : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) {i : ι} {α γ δ μ : List (Cmd N C)}
    (hα : IsCanonicalSeq α) (hαs : α.toFinset = A i)
    (hγ : IsCanonicalSeq γ) (hγs : γ.toFinset = A i \ M)
    (hδ : IsCanonicalSeq δ) (hδs : δ.toFinset = M \ A i)
    (hμ : IsCanonicalSeq μ) (hμs : μ.toFinset = M)
    (hexec : execSeq α Φ = some Φ_i) :
    execSeq (seqInv γ ++ δ) Φ_i = execSeq μ Φ := by
  have hAexec : execSet (A i) Φ = some Φ_i := by
    rwa [execSet_eq_execSeq_of_isCanonicalSeq hα hαs]
  have hfb := execSet_rollback_forward hcan hM happ hAexec
  have hδeq : execSeq δ = execSet (M \ A i) :=
    funext fun Θ ↦ (execSet_eq_execSeq_of_isCanonicalSeq hδ hδs Θ).symm
  rw [execSeq_append,
    ← execSet_eq_execSeq_of_isCanonicalSeq (isCanonicalSeq_seqInv hγ)
      (by rw [toFinset_seqInv, hγs]),
    hδeq, hfb, execSet_eq_execSeq_of_isCanonicalSeq hμ hμs]

/-- Sequence equivalences `A_i ≡ (M ∩ A_i) ∘ (A_i \ M)` and `M ≡ (M ∩ A_i) ∘ (M \ A_i)`,
together with `SemLe ((α ++ seqInv γ) ++ δ) μ`. -/
theorem semEquiv_rollback_forward {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) {i : ι} {α β γ δ μ : List (Cmd N C)}
    (hα : IsCanonicalSeq α) (hαs : α.toFinset = A i)
    (hβ : IsCanonicalSeq β) (hβs : β.toFinset = M ∩ A i)
    (hγ : IsCanonicalSeq γ) (hγs : γ.toFinset = A i \ M)
    (hδ : IsCanonicalSeq δ) (hδs : δ.toFinset = M \ A i)
    (hμ : IsCanonicalSeq μ) (hμs : μ.toFinset = M) :
    SemEquiv α (β ++ γ) ∧ SemEquiv μ (β ++ δ) ∧ SemLe ((α ++ seqInv γ) ++ δ) μ := by
  have hAeq : SemEquiv α (β ++ γ) := by
    have hs : A i ∩ M = M ∩ A i := Finset.inter_comm _ _
    exact semEquiv_inter_sdiff_of_areRefluent
      (areRefluent_symm (areRefluent_merger hcan hM happ i)) hα hαs hβ (hβs.trans hs.symm) hγ hγs
  have hMeq : SemEquiv μ (β ++ δ) :=
    semEquiv_inter_sdiff_of_areRefluent (areRefluent_merger hcan hM happ i)
      hμ hμs hβ hβs hδ hδs
  refine ⟨hAeq, hMeq, semLe_iff.mpr fun Ψ hΨ ↦ ?_⟩
  rcases (seqApplicable_append (α ++ seqInv γ) δ Ψ).mp hΨ with ⟨Θ, h1, _⟩
  have h1' : (execSeq α Ψ).bind (execSeq (seqInv γ)) = some Θ := by rwa [← execSeq_append]
  rcases Option.bind_eq_some_iff.mp h1' with ⟨Ψ_i, hαΨ, hinvΘ⟩
  have hβγ : execSeq (β ++ γ) Ψ = some Ψ_i := (semEquiv_iff.mp hAeq Ψ).symm.trans hαΨ
  rw [execSeq_append] at hβγ
  rcases Option.bind_eq_some_iff.mp hβγ with ⟨Θ', hβΨ, hγΘ'⟩
  have hΘeq : Θ = Θ' :=
    Option.some.inj (hinvΘ.symm.trans (execSeq_seqInv_of_execSeq_eq_some hγΘ'))
  rw [execSeq_append, h1, Option.bind_some, hΘeq, semEquiv_iff.mp hMeq Ψ,
    execSeq_append, hβΨ, Option.bind_some]

omit [DecidableEq N] [DecidableEq C] in
private lemma exists_mem_inConflict_of_not_mem_merger {U M : Finset (Cmd N C)} {σ : Cmd N C}
    (hMU : M ⊆ U) (hMcf : IsConflictFree M)
    (hMmax : ∀ M' : Finset (Cmd N C), M' ⊆ U → IsConflictFree M' → M ⊆ M' → M' = M)
    (hσU : σ ∈ U) (hσnM : σ ∉ M) : ∃ τ ∈ M, InConflict τ σ := by
  classical
  have hnot_cf : ¬ IsConflictFree (insert σ M) := fun hcf' ↦
    hσnM (hMmax (insert σ M) (Finset.insert_subset hσU hMU) hcf'
      (Finset.subset_insert _ _) ▸ Finset.mem_insert_self σ M)
  rw [isConflictFree_iff] at hnot_cf; push Not at hnot_cf
  obtain ⟨a, b, ha, hb, hconf⟩ := hnot_cf
  rcases Finset.mem_insert.mp ha with rfl | haM <;>
    rcases Finset.mem_insert.mp hb with rfl | hbM
  exacts [absurd hconf (inConflict_irrefl _), ⟨b, hbM, inConflict_symm.mp hconf⟩,
    ⟨a, haM, hconf⟩, absurd hconf ((isConflictFree_iff.mp hMcf) haM hbM)]

/-- None of the rolled-back commands `σ ∈ A i \ M` is applicable on the merged state `Ψ`. -/
theorem not_applicable_of_mem_sdiff_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ Ψ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (hexec : execSet M Φ = some Ψ)
    {i : ι} {σ : Cmd N C} (hσ : σ ∈ A i \ M) : ¬ σ.Applicable Ψ := by
  classical
  intro hσ_app
  rcases Finset.mem_sdiff.mp hσ with ⟨hσA, hσnM⟩
  have hsupp : ∀ μ : M, ∃ k : ι, μ.1 ∈ A k := fun μ ↦ (isMerger_def.mp hM).1 μ.1 μ.2
  let s : Finset ι := insert i (M.attach.image fun μ ↦ (hsupp μ).choose)
  let A' : s → Finset (Cmd N C) := fun k ↦ A k.1
  have hjr' : AreJointlyRefluent A' :=
    areJointlyRefluent_iff.mpr ⟨fun k ↦ hcan k.1, Φ, fun k ↦ happ k.1⟩
  have hMU' : M ⊆ Finset.univ.biUnion A' := fun μ hμ ↦
    Finset.mem_biUnion.mpr ⟨⟨(hsupp ⟨μ, hμ⟩).choose, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨μ, hμ⟩, Finset.mem_attach _ _, rfl⟩)⟩, Finset.mem_univ _,
      (hsupp ⟨μ, hμ⟩).choose_spec⟩
  have hM' : IsMerger A' M := isMerger_def.mpr
    ⟨fun μ hμ ↦ let ⟨k, _, hμk⟩ := Finset.mem_biUnion.mp (hMU' hμ); ⟨k, hμk⟩,
      (isMerger_def.mp hM).2.1, fun M' hM' hM'can hMM' ↦ (isMerger_def.mp hM).2.2 M'
        (fun μ hμ ↦ let ⟨k, hk⟩ := hM' μ hμ; ⟨k.1, hk⟩) hM'can hMM'⟩
  have hMcan : IsCanonicalSet M := (isMerger_def.mp hM).2.1
  obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr' hMU').mp hM'
  have hσU : σ ∈ Finset.univ.biUnion A' :=
    Finset.mem_biUnion.mpr ⟨⟨i, Finset.mem_insert_self _ _⟩, Finset.mem_univ _, hσA⟩
  obtain ⟨τ, hτM, hconf⟩ := exists_mem_inConflict_of_not_mem_merger hMU' hMcf hMmax hσU hσnM
  have hΨτ : Ψ τ.node = τ.output := val_eq_output_of_execSet_eq_some hexec hτM
  rcases (Cmd.applicable_iff_ancestors_descendants σ Ψ).mp hσ_app with ⟨hΨσ, hσanc, hσdesc⟩
  rcases inConflict_iff.mp hconf with ⟨_, hnode⟩ | ⟨hanc, hτo, hσo⟩ | ⟨hanc, hσo, hτo⟩
  · obtain ⟨j, _, hτj⟩ := Finset.mem_biUnion.mp (hMU' hτM)
    have hΦσ : Φ σ.node = σ.input :=
      (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan i)).mp (happ i)) σ hσA).1
    have hΦτ : Φ τ.node = τ.input :=
      (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond (hcan j.1)).mp (happ j.1)) τ hτj).1
    apply (isCanonicalSet_iff.mp hMcan).1 τ hτM
    rw [Cmd.isNull_iff]
    calc
      τ.input = Φ τ.node := hΦτ.symm
      _ = Φ σ.node := by rw [hnode]
      _ = σ.input := hΦσ
      _ = Ψ σ.node := hΨσ.symm
      _ = Ψ τ.node := by rw [hnode]
      _ = τ.output := hΨτ
  · exact hτo (hΨτ.symm.trans (hσanc hσo τ.node hanc))
  · exact hτo (hΨτ.symm.trans (hσdesc hσo τ.node hanc))

/-- Every rolled-back command `σ ∈ A i \ M` evaluates to `none` on `Ψ`. -/
theorem execCmd_eq_none_of_mem_sdiff_merger {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)}
    {Φ Ψ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ) (hexec : execSet M Φ = some Ψ)
    {i : ι} {σ : Cmd N C} (hσ : σ ∈ A i \ M) : execCmd σ Ψ = none :=
  execCmd_eq_none_iff.mpr (not_applicable_of_mem_sdiff_merger hcan hM happ hexec hσ)

/-- Executing `{σ}` for any rolled-back command `σ ∈ A i \ M` on `Ψ` returns `none`. -/
theorem execSet_singleton_eq_none_of_mem_sdiff_merger {A : ι → Finset (Cmd N C)}
    {M : Finset (Cmd N C)} {Φ Ψ : Filesystem N C} (hcan : ∀ i, IsCanonicalSet (A i))
    (hM : IsMerger A M) (happ : ∀ i, SetApplicable (A i) Φ) (hexec : execSet M Φ = some Ψ)
    {i : ι} {σ : Cmd N C} (hσ : σ ∈ A i \ M) : execSet {σ} Ψ = none := by
  have hnull : ¬ σ.IsNull := (isCanonicalSet_iff.mp (hcan i)).1 σ (Finset.mem_sdiff.mp hσ).1
  have hset : IsCanonicalSet ({σ} : Finset (Cmd N C)) := isCanonicalSet_iff.mpr
    ⟨fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hnull,
     fun x y hx hy _ ↦ (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm,
     isExecConnected_iff.mpr fun x y hx hy hne _ ↦
       absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm ▸ rfl) hne⟩
  have hseq : IsCanonicalSeq [σ] := isCanonicalSeq_iff.mpr
    ⟨List.nodup_singleton σ, by simpa using hset, honorsExecOrder_iff.mpr fun i j hi hj ho ↦ by
      simp only [List.length_singleton] at hi hj
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; exact absurd ho (execOrder_irrefl _)⟩
  rw [execSet_eq_execSeq_of_isCanonicalSeq hseq (by simp), execSeq_singleton]
  exact execCmd_eq_none_of_mem_sdiff_merger hcan hM happ hexec hσ

end OperationalCharacterization

/-! ### 2. Three-Replica Four-Merger Concrete Example -/

section ThreeReplicaExample

/-- Command $\sigma_1 = \langle \mathrm{/a/b/c}, \mathrm{file}(f_o), \bot \rangle$. -/
def ex3Sigma1 {C : Type*} (f_o : C) : Cmd PathNode C :=
  ⟨((PathNode.root.child "a").child "b").child "c", .file f_o, .empty⟩

/-- Command $\sigma_2 = \mathrm{rmdir}(\mathrm{/a/b})$. -/
def ex3Sigma2 {C : Type*} : Cmd PathNode C := rmdir ((PathNode.root.child "a").child "b")

/-- Command $\sigma_3 = \mathrm{rmdir}(\mathrm{/a})$. -/
def ex3Sigma3 {C : Type*} : Cmd PathNode C := rmdir (PathNode.root.child "a")

/-- Command $\tau = \langle \mathrm{/a/b/z}, \bot, \mathrm{file}(f_z) \rangle$. -/
def ex3Tau {C : Type*} (f_z : C) : Cmd PathNode C :=
  ⟨((PathNode.root.child "a").child "b").child "z", .empty, .file f_z⟩

/-- Command $\rho_1 = \langle \mathrm{/a/z}, \bot, \mathrm{file}(f_u) \rangle$. -/
def ex3Rho1 {C : Type*} (f_u : C) : Cmd PathNode C :=
  ⟨(PathNode.root.child "a").child "z", .empty, .file f_u⟩

/-- Command $\rho_2 = \langle \mathrm{/a/b/z}, \bot, \mathrm{file}(f_u) \rangle$. -/
def ex3Rho2 {C : Type*} (f_u : C) : Cmd PathNode C :=
  ⟨((PathNode.root.child "a").child "b").child "z", .empty, .file f_u⟩

theorem ex3Sigma1_def {C : Type*} (f_o : C) :
    ex3Sigma1 f_o = ⟨((PathNode.root.child "a").child "b").child "c", .file f_o, .empty⟩ := by
  unfold ex3Sigma1; rfl
theorem ex3Sigma2_def {C : Type*} :
    (ex3Sigma2 : Cmd PathNode C) = rmdir ((PathNode.root.child "a").child "b") := by
  unfold ex3Sigma2; rfl
theorem ex3Sigma3_def {C : Type*} :
    (ex3Sigma3 : Cmd PathNode C) = rmdir (PathNode.root.child "a") := by
  unfold ex3Sigma3; rfl
theorem ex3Tau_def {C : Type*} (f_z : C) :
    ex3Tau f_z = ⟨((PathNode.root.child "a").child "b").child "z", .empty, .file f_z⟩ := by
  unfold ex3Tau; rfl
theorem ex3Rho1_def {C : Type*} (f_u : C) :
    ex3Rho1 f_u = ⟨(PathNode.root.child "a").child "z", .empty, .file f_u⟩ := by
  unfold ex3Rho1; rfl
theorem ex3Rho2_def {C : Type*} (f_u : C) :
    ex3Rho2 f_u = ⟨((PathNode.root.child "a").child "b").child "z", .empty, .file f_u⟩ := by
  unfold ex3Rho2; rfl

private lemma ex3Sigma1_node {C : Type*} (f_o : C) :
    (ex3Sigma1 f_o).node = ((PathNode.root.child "a").child "b").child "c" := rfl
private lemma ex3Sigma2_node {C : Type*} :
    (ex3Sigma2 : Cmd PathNode C).node = (PathNode.root.child "a").child "b" := rfl
private lemma ex3Sigma3_node {C : Type*} :
    (ex3Sigma3 : Cmd PathNode C).node = PathNode.root.child "a" := rfl
private lemma ex3Tau_node {C : Type*} (f_z : C) :
    (ex3Tau f_z).node = ((PathNode.root.child "a").child "b").child "z" := rfl
private lemma ex3Rho1_node {C : Type*} (f_u : C) :
    (ex3Rho1 f_u).node = (PathNode.root.child "a").child "z" := rfl
private lemma ex3Rho2_node {C : Type*} (f_u : C) :
    (ex3Rho2 f_u).node = ((PathNode.root.child "a").child "b").child "z" := rfl

private lemma pathNode_ne {p q : PathNode} (h : p.components ≠ q.components) : p ≠ q :=
  fun hp ↦ h (congrArg PathNode.components hp)

/-- Three-replica command family `(A_0, A_1, A_2)` over `PathNode` from Sections 3.2 and 3.5. -/
def ex3A {C : Type*} [DecidableEq C] (f_o f_z f_u : C) : Fin 3 → Finset (Cmd PathNode C)
  | ⟨0, _⟩ => {ex3Sigma1 f_o, ex3Sigma2, ex3Sigma3}
  | ⟨1, _⟩ => {ex3Tau f_z}
  | ⟨2, _⟩ => {ex3Rho1 f_u, ex3Rho2 f_u}

@[simp] theorem ex3A_zero {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    ex3A f_o f_z f_u 0 = {ex3Sigma1 f_o, ex3Sigma2, ex3Sigma3} := by unfold ex3A; rfl
@[simp] theorem ex3A_one {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    ex3A f_o f_z f_u 1 = {ex3Tau f_z} := by unfold ex3A; rfl
@[simp] theorem ex3A_two {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    ex3A f_o f_z f_u 2 = {ex3Rho1 f_u, ex3Rho2 f_u} := by unfold ex3A; rfl

/-- First merger $M_1 = \{\sigma_1, \sigma_2, \sigma_3\}$. -/
def ex3M₁ {C : Type*} [DecidableEq C] (f_o : C) : Finset (Cmd PathNode C) :=
  {ex3Sigma1 f_o, ex3Sigma2, ex3Sigma3}

/-- Second merger $M_2 = \{\sigma_1, \sigma_2, \rho_1\}$. -/
def ex3M₂ {C : Type*} [DecidableEq C] (f_o f_u : C) : Finset (Cmd PathNode C) :=
  {ex3Sigma1 f_o, ex3Sigma2, ex3Rho1 f_u}

/-- Third merger $M_3 = \{\sigma_1, \tau, \rho_1\}$. -/
def ex3M₃ {C : Type*} [DecidableEq C] (f_o f_z f_u : C) : Finset (Cmd PathNode C) :=
  {ex3Sigma1 f_o, ex3Tau f_z, ex3Rho1 f_u}

/-- Fourth merger $M_4 = \{\sigma_1, \rho_1, \rho_2\}$. -/
def ex3M₄ {C : Type*} [DecidableEq C] (f_o f_u : C) : Finset (Cmd PathNode C) :=
  {ex3Sigma1 f_o, ex3Rho1 f_u, ex3Rho2 f_u}

theorem ex3M₁_def {C : Type*} [DecidableEq C] (f_o : C) :
    ex3M₁ f_o = {ex3Sigma1 f_o, ex3Sigma2, ex3Sigma3} := by unfold ex3M₁; rfl
theorem ex3M₂_def {C : Type*} [DecidableEq C] (f_o f_u : C) :
    ex3M₂ f_o f_u = {ex3Sigma1 f_o, ex3Sigma2, ex3Rho1 f_u} := by unfold ex3M₂; rfl
theorem ex3M₃_def {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    ex3M₃ f_o f_z f_u = {ex3Sigma1 f_o, ex3Tau f_z, ex3Rho1 f_u} := by unfold ex3M₃; rfl
theorem ex3M₄_def {C : Type*} [DecidableEq C] (f_o f_u : C) :
    ex3M₄ f_o f_u = {ex3Sigma1 f_o, ex3Rho1 f_u, ex3Rho2 f_u} := by unfold ex3M₄; rfl

/-- Initial filesystem containing directories `/`, `/a`, `/a/b` and file `/a/b/c` with `f_o`. -/
def ex3InitFs {C : Type*} (f_o : C) : Filesystem PathNode C where
  val n :=
    if n = PathNode.root then .dir
    else if n = PathNode.root.child "a" then .dir
    else if n = (PathNode.root.child "a").child "b" then .dir
    else if n = ((PathNode.root.child "a").child "b").child "c" then .file f_o
    else .empty
  tree_prop := hasTreeProperty_iff.mpr fun p n hp hn ↦ by
    change n.parent = some p at hp
    split_ifs at hn with h0 h1 h2 h3
    · subst h0; rw [PathNode.parent_root] at hp; cases hp
    · subst h1; rw [PathNode.parent_child] at hp; cases hp; exact ite_eq_left rfl
    · subst h2; rw [PathNode.parent_child] at hp; cases hp
      rw [ite_eq_right (pathNode_ne (by decide))]; exact ite_eq_left rfl
    · subst h3; rw [PathNode.parent_child] at hp; cases hp
      rw [ite_eq_right (pathNode_ne (by decide)), ite_eq_right (pathNode_ne (by decide))]
      exact ite_eq_left rfl
    · exact absurd rfl hn

theorem ex3InitFs_apply {C : Type*} (f_o : C) (n : PathNode) :
    ex3InitFs f_o n =
      if n = PathNode.root then .dir
      else if n = PathNode.root.child "a" then .dir
      else if n = (PathNode.root.child "a").child "b" then .dir
      else if n = ((PathNode.root.child "a").child "b").child "c" then .file f_o
      else .empty := by
  unfold ex3InitFs; rfl

private lemma ex3InitFs_pts {C : Type*} (f_o : C) :
    ex3InitFs f_o PathNode.root = .dir ∧
    ex3InitFs f_o (PathNode.root.child "a") = .dir ∧
    ex3InitFs f_o ((PathNode.root.child "a").child "b") = .dir ∧
    ex3InitFs f_o (((PathNode.root.child "a").child "b").child "c") = .file f_o ∧
    ex3InitFs f_o ((PathNode.root.child "a").child "z") = .empty ∧
    ex3InitFs f_o (((PathNode.root.child "a").child "b").child "z") = .empty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ex3InitFs_apply] <;>
    repeat first | exact ite_eq_left rfl | rw [ite_eq_right (pathNode_ne (by decide))]

private lemma isProperAncestor_root_iff {n : PathNode} :
    IsProperAncestor n PathNode.root ↔ False := by
  rw [iff_false, isProperAncestor_iff_exists_parent]
  rintro ⟨p, hp, _⟩
  have hroot : ForestNamespace.parent PathNode.root = none := PathNode.parent_root
  rw [hroot] at hp; cases hp

private lemma isProperAncestor_child_iff {n p : PathNode} {seg : String} :
    IsProperAncestor n (p.child seg) ↔ n = p ∨ IsProperAncestor n p := by
  rw [isProperAncestor_iff_parent_or_exists]
  have hpar : ForestNamespace.parent (p.child seg) = some p := PathNode.parent_child p seg
  rw [hpar]; simp [eq_comm]

private lemma ex3_eq_of_node_ne {C : Type*} {a b : Cmd PathNode C} {p q : PathNode}
    (ha : a.node = p) (hb : b.node = q) (hpq : p.components ≠ q.components)
    (h : a.node = b.node) : a = b :=
  absurd (ha.symm.trans (h.trans hb)) (pathNode_ne hpq)

private lemma ex3A0_canonical {C : Type*} [DecidableEq C] (f_o : C) :
    IsCanonicalSet ({ex3Sigma1 f_o, ex3Sigma2, ex3Sigma3} : Finset (Cmd PathNode C)) := by
  let s1 := ex3Sigma1 f_o; let s2 : Cmd PathNode C := ex3Sigma2
  let s3 : Cmd PathNode C := ex3Sigma3
  have h12 : IsDestructorPair s1 s2 := isDestructorPair_iff.mpr
    ⟨rfl, by simp [s1, ex3Sigma1_def], rfl, rfl, by simp [s2, ex3Sigma2_def]⟩
  have h23 : IsDestructorPair s2 s3 := isDestructorPair_iff.mpr
    ⟨rfl, by simp [s2, ex3Sigma2_def], rfl, rfl, by simp [s3, ex3Sigma3_def]⟩
  refine isCanonicalSet_iff.mpr ⟨fun σ hσ ↦ ?_, fun σ τ hσ hτ hn ↦ ?_,
    isExecConnected_iff.mpr fun σ τ hσ hτ hne _ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl <;>
      simp [Cmd.isNull_iff, ex3Sigma1_def, ex3Sigma2_def, ex3Sigma3_def]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
    exacts [rfl,
      ex3_eq_of_node_ne (ex3Sigma1_node f_o) ex3Sigma2_node (by decide) hn,
      ex3_eq_of_node_ne (ex3Sigma1_node f_o) ex3Sigma3_node (by decide) hn,
      ex3_eq_of_node_ne ex3Sigma2_node (ex3Sigma1_node f_o) (by decide) hn,
      rfl,
      ex3_eq_of_node_ne ex3Sigma2_node ex3Sigma3_node (by decide) hn,
      ex3_eq_of_node_ne ex3Sigma3_node (ex3Sigma1_node f_o) (by decide) hn,
      ex3_eq_of_node_ne ex3Sigma3_node ex3Sigma2_node (by decide) hn,
      rfl]
  · have e12 : ExecPath {s1, s2, s3} s1 s2 :=
      execPath_iff.mpr (.single ⟨by simp, by simp, execOrder_iff.mpr (Or.inl h12)⟩)
    have e23 : ExecPath {s1, s2, s3} s2 s3 :=
      execPath_iff.mpr (.single ⟨by simp, by simp, execOrder_iff.mpr (Or.inl h23)⟩)
    have e13 : ExecPath {s1, s2, s3} s1 s3 := execPath_trans e12 e23
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl
    exacts [absurd rfl hne, execChain_iff.mpr (Or.inl e12), execChain_iff.mpr (Or.inl e13),
      execChain_iff.mpr (Or.inr e12), absurd rfl hne, execChain_iff.mpr (Or.inl e23),
      execChain_iff.mpr (Or.inr e13), execChain_iff.mpr (Or.inr e23), absurd rfl hne]

private lemma ex3A2_canonical {C : Type*} [DecidableEq C] (f_u : C) :
    IsCanonicalSet ({ex3Rho1 f_u, ex3Rho2 f_u} : Finset (Cmd PathNode C)) := by
  have hnc : ¬ Comparable ((PathNode.root.child "a").child "z")
      (((PathNode.root.child "a").child "b").child "z") := fun h ↦ by
    rcases comparable_iff_isProperAncestor_or_eq_or_isProperAncestor.mp h with h | h | h
    · rw [PathNode.isProperAncestor_iff] at h; exact absurd h.1 (by decide)
    · exact pathNode_ne (by decide) h
    · rw [PathNode.isProperAncestor_iff] at h; exact absurd h.1 (by decide)
  refine isCanonicalSet_iff.mpr ⟨fun σ hσ ↦ ?_, fun σ τ hσ hτ hn ↦ ?_,
    isExecConnected_iff.mpr fun σ τ hσ hτ hne hcomp ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl <;> simp [Cmd.isNull_iff, ex3Rho1_def, ex3Rho2_def]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    exacts [rfl, ex3_eq_of_node_ne (ex3Rho1_node f_u) (ex3Rho2_node f_u) (by decide) hn,
      ex3_eq_of_node_ne (ex3Rho2_node f_u) (ex3Rho1_node f_u) (by decide) hn, rfl]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hσ hτ
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact absurd rfl hne
    · rw [ex3Rho1_node, ex3Rho2_node] at hcomp; exact absurd hcomp hnc
    · rw [ex3Rho2_node, ex3Rho1_node] at hcomp; exact absurd (comparable_symm.mp hcomp) hnc
    · exact absurd rfl hne

/-- Every replica command set `ex3A f_o f_z f_u i` is canonical. -/
theorem isCanonicalSet_ex3A {C : Type*} [DecidableEq C] (f_o f_z f_u : C) (i : Fin 3) :
    IsCanonicalSet (ex3A f_o f_z f_u i) := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change IsCanonicalSet (ex3A f_o f_z f_u 0); rw [ex3A_zero]; exact ex3A0_canonical f_o
  · change IsCanonicalSet (ex3A f_o f_z f_u 1); rw [ex3A_one]
    exact isCanonicalSet_iff.mpr
      ⟨fun σ hσ ↦ by rw [Finset.mem_singleton.mp hσ, Cmd.isNull_iff, ex3Tau_def]; simp,
       fun σ τ hσ hτ _ ↦ (Finset.mem_singleton.mp hσ).trans (Finset.mem_singleton.mp hτ).symm,
       isExecConnected_iff.mpr fun σ τ hσ hτ hne _ ↦
         absurd ((Finset.mem_singleton.mp hσ).trans (Finset.mem_singleton.mp hτ).symm ▸ rfl) hne⟩
  · change IsCanonicalSet (ex3A f_o f_z f_u 2); rw [ex3A_two]; exact ex3A2_canonical f_u
  · omega

private lemma ex3InitFs_ancestor_dir {C : Type*} (f_o : C) {n m : PathNode}
    (hm : m = (PathNode.root.child "a").child "z" ∨
      m = ((PathNode.root.child "a").child "b").child "z")
    (hnm : IsProperAncestor n m) : ex3InitFs f_o n = .dir := by
  obtain ⟨h0, ha, hab, _⟩ := ex3InitFs_pts f_o
  rcases hm with rfl | rfl
  · rw [isProperAncestor_child_iff, isProperAncestor_child_iff, isProperAncestor_root_iff] at hnm
    rcases hnm with rfl | rfl | hf
    exacts [ha, h0, False.elim hf]
  · rw [isProperAncestor_child_iff, isProperAncestor_child_iff,
      isProperAncestor_child_iff, isProperAncestor_root_iff] at hnm
    rcases hnm with rfl | rfl | rfl | hf
    exacts [hab, ha, h0, False.elim hf]

/-- Every replica command set `ex3A f_o f_z f_u i` is applicable to `ex3InitFs f_o`. -/
theorem setApplicable_ex3A_initFs {C : Type*} [DecidableEq C] (f_o f_z f_u : C) (i : Fin 3) :
    SetApplicable (ex3A f_o f_z f_u i) (ex3InitFs f_o) := by
  obtain ⟨_, ha, hab, habc, haz, habz⟩ := ex3InitFs_pts f_o
  refine (setApplicable_iff_claim1Cond (isCanonicalSet_ex3A f_o f_z f_u i)).mpr
    (claim1Cond_iff.mpr fun σ hσ ↦ ?_)
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change σ ∈ ex3A f_o f_z f_u 0 at hσ
    rw [ex3A_zero] at hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    have hnot_cons : ¬ σ.IsConstructor := by
      rcases hσ with rfl | rfl | rfl <;>
        simp [Cmd.isConstructor_iff, ex3Sigma1_def, ex3Sigma2_def, ex3Sigma3_def]
    have hval : ex3InitFs f_o σ.node = σ.input := by
      rcases hσ with rfl | rfl | rfl
      · rw [ex3Sigma1_def]; exact habc
      · rw [ex3Sigma2_def]; exact hab
      · rw [ex3Sigma3_def]; exact ha
    refine ⟨hval, fun _ n' hanc hno ↦ ?_, fun hc ↦ absurd hc hnot_cons⟩
    rw [ex3InitFs_apply]
    split_ifs with h0 h1 h2 h3
    · rw [h0] at hanc; exact False.elim (isProperAncestor_root_iff.mp hanc)
    · exact absurd h1.symm (ex3Sigma3_node ▸ hno ex3Sigma3 (by simp [ex3A_zero]))
    · exact absurd h2.symm (ex3Sigma2_node ▸ hno ex3Sigma2 (by simp [ex3A_zero]))
    · exact absurd h3.symm (ex3Sigma1_node f_o ▸ hno (ex3Sigma1 f_o) (by simp [ex3A_zero]))
    · rfl
  · change σ ∈ ex3A f_o f_z f_u 1 at hσ; rw [ex3A_one, Finset.mem_singleton] at hσ; subst hσ
    refine ⟨by rw [ex3Tau_def]; exact habz,
      fun hd ↦ absurd hd (by simp [Cmd.isDestructor_iff, ex3Tau_def]),
      fun _ n' hanc _ ↦ ex3InitFs_ancestor_dir f_o (Or.inr (ex3Tau_node f_z)) hanc⟩
  · change σ ∈ ex3A f_o f_z f_u 2 at hσ
    rw [ex3A_two] at hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    have hnot_dest : ¬ σ.IsDestructor := by
      rcases hσ with rfl | rfl <;> simp [Cmd.isDestructor_iff, ex3Rho1_def, ex3Rho2_def]
    have hval : ex3InitFs f_o σ.node = σ.input := by
      rcases hσ with rfl | rfl
      · rw [ex3Rho1_def]; exact haz
      · rw [ex3Rho2_def]; exact habz
    refine ⟨hval, fun hd ↦ absurd hd hnot_dest, fun _ n' hanc _ ↦ ?_⟩
    rcases hσ with rfl | rfl
    · exact ex3InitFs_ancestor_dir f_o (Or.inl (ex3Rho1_node f_u)) hanc
    · exact ex3InitFs_ancestor_dir f_o (Or.inr (ex3Rho2_node f_u)) hanc
  · omega

/-- The three-replica family `ex3A f_o f_z f_u` is jointly refluent via `ex3InitFs f_o`. -/
theorem areJointlyRefluent_ex3A {C : Type*} [DecidableEq C] (f_o f_z f_u : C) :
    AreJointlyRefluent (ex3A f_o f_z f_u) :=
  areJointlyRefluent_iff.mpr
    ⟨isCanonicalSet_ex3A f_o f_z f_u, ex3InitFs f_o, setApplicable_ex3A_initFs f_o f_z f_u⟩

private lemma ex3_inConflict_of_properAnc {C : Type*} {a b : Cmd PathNode C} {p q : PathNode}
    (ha : a.node = p) (hb : b.node = q) (hpref : p.components.reverse <+: q.components.reverse)
    (hne : p.components ≠ q.components) (hao : a.output ≠ .dir) (hbo : b.output ≠ .empty) :
    InConflict a b :=
  inConflict_iff.mpr (Or.inr (Or.inl ⟨by
    rw [ha, hb, PathNode.isProperAncestor_iff]; exact ⟨hpref, pathNode_ne hne⟩, hao, hbo⟩))

private lemma ex3_not_inConflict_of_node {C : Type*} {a b : Cmd PathNode C} {p q : PathNode}
    (ha : a.node = p) (hb : b.node = q) (hne : p.components ≠ q.components)
    (h1 : p.components.reverse <+: q.components.reverse → a.output = .dir ∨ b.output = .empty)
    (h2 : q.components.reverse <+: p.components.reverse → b.output = .dir ∨ a.output = .empty) :
    ¬ InConflict a b := by
  rw [inConflict_iff]; rintro (⟨_, hn⟩ | ⟨hanc, hao, hbo⟩ | ⟨hanc, hbo, hao⟩)
  · exact pathNode_ne hne (ha.symm.trans (hn.trans hb))
  · rw [ha, hb, PathNode.isProperAncestor_iff] at hanc; exact (h1 hanc.1).elim hao hbo
  · rw [hb, ha, PathNode.isProperAncestor_iff] at hanc; exact (h2 hanc.1).elim hbo hao

private lemma ex3_conflicts {C : Type*} (f_z f_u : C) :
    InConflict (ex3Sigma3 : Cmd PathNode C) (ex3Tau f_z) ∧
    InConflict (ex3Sigma3 : Cmd PathNode C) (ex3Rho1 f_u) ∧
    InConflict (ex3Sigma3 : Cmd PathNode C) (ex3Rho2 f_u) ∧
    InConflict (ex3Sigma2 : Cmd PathNode C) (ex3Tau f_z) ∧
    InConflict (ex3Sigma2 : Cmd PathNode C) (ex3Rho2 f_u) :=
  ⟨ex3_inConflict_of_properAnc ex3Sigma3_node (ex3Tau_node f_z) (by decide) (by decide)
    (by simp [ex3Sigma3_def]) (by simp [ex3Tau_def]),
   ex3_inConflict_of_properAnc ex3Sigma3_node (ex3Rho1_node f_u) (by decide) (by decide)
    (by simp [ex3Sigma3_def]) (by simp [ex3Rho1_def]),
   ex3_inConflict_of_properAnc ex3Sigma3_node (ex3Rho2_node f_u) (by decide) (by decide)
    (by simp [ex3Sigma3_def]) (by simp [ex3Rho2_def]),
   ex3_inConflict_of_properAnc ex3Sigma2_node (ex3Tau_node f_z) (by decide) (by decide)
    (by simp [ex3Sigma2_def]) (by simp [ex3Tau_def]),
   ex3_inConflict_of_properAnc ex3Sigma2_node (ex3Rho2_node f_u) (by decide) (by decide)
    (by simp [ex3Sigma2_def]) (by simp [ex3Rho2_def])⟩

private lemma ex3_sigma1_no_conflict {C : Type*} (f_o f_z f_u : C) {ξ : Cmd PathNode C}
    (hξ : ξ = ex3Sigma1 f_o ∨ ξ = ex3Sigma2 ∨ ξ = ex3Sigma3 ∨
      ξ = ex3Tau f_z ∨ ξ = ex3Rho1 f_u ∨ ξ = ex3Rho2 f_u) :
    ¬ InConflict (ex3Sigma1 f_o) ξ := by
  rcases hξ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inConflict_irrefl _
  · exact ex3_not_inConflict_of_node (ex3Sigma1_node f_o) ex3Sigma2_node (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ Or.inr (by simp [ex3Sigma1_def]))
  · exact ex3_not_inConflict_of_node (ex3Sigma1_node f_o) ex3Sigma3_node (by decide)
      (fun h ↦ absurd h (by decide)) (fun _ ↦ Or.inr (by simp [ex3Sigma1_def]))
  · exact ex3_not_inConflict_of_node (ex3Sigma1_node f_o) (ex3Tau_node f_z) (by decide)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
  · exact ex3_not_inConflict_of_node (ex3Sigma1_node f_o) (ex3Rho1_node f_u) (by decide)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
  · exact ex3_not_inConflict_of_node (ex3Sigma1_node f_o) (ex3Rho2_node f_u) (by decide)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))

private lemma ex3_non_conflicts {C : Type*} (f_z f_u : C) :
    ¬ InConflict (ex3Sigma2 : Cmd PathNode C) ex3Sigma3 ∧
    ¬ InConflict (ex3Sigma2 : Cmd PathNode C) (ex3Rho1 f_u) ∧
    ¬ InConflict (ex3Tau f_z) (ex3Rho1 f_u) ∧
    ¬ InConflict (ex3Rho1 f_u) (ex3Rho2 f_u) :=
  ⟨ex3_not_inConflict_of_node ex3Sigma2_node ex3Sigma3_node (by decide)
    (fun h ↦ absurd h (by decide)) (fun _ ↦ Or.inr (by simp [ex3Sigma2_def])),
   ex3_not_inConflict_of_node ex3Sigma2_node (ex3Rho1_node f_u) (by decide)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
   ex3_not_inConflict_of_node (ex3Tau_node f_z) (ex3Rho1_node f_u) (by decide)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)),
   ex3_not_inConflict_of_node (ex3Rho1_node f_u) (ex3Rho2_node f_u) (by decide)
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))⟩

private lemma isConflictFree_triple {N C : Type*} [ForestNamespace N] [DecidableEq N]
    [DecidableEq C] {x y z : Cmd N C} (hxy : ¬ InConflict x y) (hxz : ¬ InConflict x z)
    (hyz : ¬ InConflict y z) : IsConflictFree ({x, y, z} : Finset (Cmd N C)) := by
  rw [isConflictFree_iff]; intro a b ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  exacts [inConflict_irrefl _, hxy, hxz, fun h ↦ hxy (inConflict_symm.mp h),
    inConflict_irrefl _, hyz, fun h ↦ hxz (inConflict_symm.mp h),
    fun h ↦ hyz (inConflict_symm.mp h), inConflict_irrefl _]

private lemma mem_biUnion_ex3A_iff {C : Type*} [DecidableEq C] (f_o f_z f_u : C)
    (ξ : Cmd PathNode C) :
    ξ ∈ Finset.univ.biUnion (ex3A f_o f_z f_u) ↔
      ξ = ex3Sigma1 f_o ∨ ξ = ex3Sigma2 ∨ ξ = ex3Sigma3 ∨
        ξ = ex3Tau f_z ∨ ξ = ex3Rho1 f_u ∨ ξ = ex3Rho2 f_u := by
  rw [Finset.mem_biUnion]; constructor
  · rintro ⟨i, _, hi⟩; rcases i with ⟨_ | _ | _ | k, hk⟩
    · change ξ ∈ ex3A f_o f_z f_u 0 at hi
      rw [ex3A_zero] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; tauto
    · change ξ ∈ ex3A f_o f_z f_u 1 at hi; rw [ex3A_one, Finset.mem_singleton] at hi; tauto
    · change ξ ∈ ex3A f_o f_z f_u 2 at hi
      rw [ex3A_two] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; tauto
    · omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, Finset.mem_univ _, by simp [ex3A_zero]⟩,
      ⟨0, Finset.mem_univ _, by simp [ex3A_zero]⟩, ⟨0, Finset.mem_univ _, by simp [ex3A_zero]⟩,
      ⟨1, Finset.mem_univ _, by simp [ex3A_one]⟩, ⟨2, Finset.mem_univ _, by simp [ex3A_two]⟩,
      ⟨2, Finset.mem_univ _, by simp [ex3A_two]⟩]

private lemma mem_of_maximal_not_inConflict {N C : Type*} [ForestNamespace N]
    {U M : Finset (Cmd N C)}
    (hMmax : ∀ M', M' ⊆ U → IsConflictFree M' → M ⊆ M' → M' = M)
    (hMU : M ⊆ U) (hMcf : IsConflictFree M) {y : Cmd N C} (hyU : y ∈ U)
    (hno : ∀ x ∈ M, ¬ InConflict y x) : y ∈ M := by
  classical
  have hcf' : IsConflictFree (insert y M) := by
    rw [isConflictFree_iff] at hMcf ⊢; intro a b ha hb
    rcases Finset.mem_insert.mp ha with rfl | haM <;>
      rcases Finset.mem_insert.mp hb with rfl | hbM
    exacts [inConflict_irrefl _, hno b hbM, fun h ↦ hno a haM (inConflict_symm.mp h), hMcf haM hbM]
  exact hMmax _ (Finset.insert_subset hyU hMU) hcf' (Finset.subset_insert _ _) ▸
    Finset.mem_insert_self _ _

private lemma isMerger_of_kill {ι N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    [Fintype ι] {A : ι → Finset (Cmd N C)} (hjr : AreJointlyRefluent A) {M : Finset (Cmd N C)}
    (hMU : M ⊆ Finset.univ.biUnion A) (hMcf : IsConflictFree M)
    (hkill : ∀ x ∈ Finset.univ.biUnion A, x ∉ M → ∃ y ∈ M, InConflict y x) :
    IsMerger A M := by
  refine (isMerger_iff_maximal_isConflictFree hjr hMU).mpr ⟨hMcf, fun M' hM'U hM'cf hsub ↦ ?_⟩
  refine Finset.Subset.antisymm (fun x hx ↦ by_contra fun hxM ↦ ?_) hsub
  obtain ⟨y, hyM, hconf⟩ := hkill x (hM'U hx) hxM
  exact (isConflictFree_iff.mp hM'cf) (hsub hyM) hx hconf

/-- The family `ex3A f_o f_z f_u` has exactly the four mergers `ex3M₁`, `ex3M₂`, `ex3M₃`,
and `ex3M₄`. -/
theorem isMerger_ex3A_iff {C : Type*} [DecidableEq C] (f_o f_z f_u : C)
    (M : Finset (Cmd PathNode C)) :
    IsMerger (ex3A f_o f_z f_u) M ↔
      M = ex3M₁ f_o ∨ M = ex3M₂ f_o f_u ∨ M = ex3M₃ f_o f_z f_u ∨ M = ex3M₄ f_o f_u := by
  have hjr := areJointlyRefluent_ex3A f_o f_z f_u
  let U := Finset.univ.biUnion (ex3A f_o f_z f_u)
  have hmemU : ∀ {ξ}, ξ ∈ U → ξ = ex3Sigma1 f_o ∨ ξ = ex3Sigma2 ∨ ξ = ex3Sigma3 ∨
      ξ = ex3Tau f_z ∨ ξ = ex3Rho1 f_u ∨ ξ = ex3Rho2 f_u :=
    fun h ↦ (mem_biUnion_ex3A_iff f_o f_z f_u _).mp h
  obtain ⟨c3t, c3r1, c3r2, c2t, c2r2⟩ := ex3_conflicts f_z f_u
  obtain ⟨nc23, nc2r1, nctr1, ncr12⟩ := ex3_non_conflicts f_z f_u
  have hs1 := fun {ξ} h ↦ ex3_sigma1_no_conflict f_o f_z f_u (ξ := ξ) h
  have cf1 : IsConflictFree (ex3M₁ f_o) := by
    rw [ex3M₁_def]; exact isConflictFree_triple (hs1 (by tauto)) (hs1 (by tauto)) nc23
  have cf2 : IsConflictFree (ex3M₂ f_o f_u) := by
    rw [ex3M₂_def]; exact isConflictFree_triple (hs1 (by tauto)) (hs1 (by tauto)) nc2r1
  have cf3 : IsConflictFree (ex3M₃ f_o f_z f_u) := by
    rw [ex3M₃_def]; exact isConflictFree_triple (hs1 (by tauto)) (hs1 (by tauto)) nctr1
  have cf4 : IsConflictFree (ex3M₄ f_o f_u) := by
    rw [ex3M₄_def]; exact isConflictFree_triple (hs1 (by tauto)) (hs1 (by tauto)) ncr12
  have hs1U : ex3Sigma1 f_o ∈ U := (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have hs2U : (ex3Sigma2 : Cmd PathNode C) ∈ U :=
    (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have hs3U : (ex3Sigma3 : Cmd PathNode C) ∈ U :=
    (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have htU : ex3Tau f_z ∈ U := (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have hr1U : ex3Rho1 f_u ∈ U := (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have hr2U : ex3Rho2 f_u ∈ U := (mem_biUnion_ex3A_iff f_o f_z f_u _).mpr (by tauto)
  have hsub3 : ∀ {x y z : Cmd PathNode C}, x ∈ U → y ∈ U → z ∈ U → {x, y, z} ⊆ U :=
    fun hx hy hz ↦ Finset.insert_subset hx (Finset.insert_subset hy (by simpa using hz))
  have hM1U : ex3M₁ f_o ⊆ U := by rw [ex3M₁_def]; exact hsub3 hs1U hs2U hs3U
  have hM2U : ex3M₂ f_o f_u ⊆ U := by rw [ex3M₂_def]; exact hsub3 hs1U hs2U hr1U
  have hM3U : ex3M₃ f_o f_z f_u ⊆ U := by rw [ex3M₃_def]; exact hsub3 hs1U htU hr1U
  have hM4U : ex3M₄ f_o f_u ⊆ U := by rw [ex3M₄_def]; exact hsub3 hs1U hr1U hr2U
  have htr2 : f_z ≠ f_u → InConflict (ex3Tau f_z) (ex3Rho2 f_u) := fun hzu ↦
    inConflict_iff.mpr (Or.inl ⟨fun heq ↦ hzu (by injection heq with _ _ hout; cases hout; rfl),
      by simp [ex3Tau_def, ex3Rho2_def]⟩)
  constructor
  · intro hM
    have hMU := (isMerger_iff.mp hM).1
    obtain ⟨hMcf, hMmax⟩ := (isMerger_iff_maximal_isConflictFree hjr hMU).mp hM
    have hs1M : ex3Sigma1 f_o ∈ M :=
      mem_of_maximal_not_inConflict hMmax hMU hMcf hs1U (fun x hx ↦ hs1 (hmemU (hMU hx)))
    by_cases hs3M : ex3Sigma3 ∈ M
    · refine Or.inl (hMmax (ex3M₁ f_o) hM1U cf1 fun x hx ↦ ?_).symm
      rw [ex3M₁_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmemU (hMU hx) with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl),
        absurd c3t (isConflictFree_iff.mp hMcf hs3M hx),
        absurd c3r1 (isConflictFree_iff.mp hMcf hs3M hx),
        absurd c3r2 (isConflictFree_iff.mp hMcf hs3M hx)]
    · by_cases hs2M : ex3Sigma2 ∈ M
      · refine Or.inr (Or.inl (hMmax (ex3M₂ f_o f_u) hM2U cf2 fun x hx ↦ ?_).symm)
        rw [ex3M₂_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hmemU (hMU hx) with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), absurd hx hs3M,
          absurd c2t (isConflictFree_iff.mp hMcf hs2M hx), Or.inr (Or.inr rfl),
          absurd c2r2 (isConflictFree_iff.mp hMcf hs2M hx)]
      · have hr1M : ex3Rho1 f_u ∈ M :=
          mem_of_maximal_not_inConflict hMmax hMU hMcf hr1U fun x hx ↦ by
            rcases hmemU (hMU hx) with rfl | rfl | rfl | rfl | rfl | rfl
            exacts [fun h ↦ hs1 (by tauto) (inConflict_symm.mp h),
              fun h ↦ nc2r1 (inConflict_symm.mp h), absurd hx hs3M,
              fun h ↦ nctr1 (inConflict_symm.mp h), inConflict_irrefl _, ncr12]
        by_cases htM : ex3Tau f_z ∈ M
        · refine Or.inr (Or.inr (Or.inl (hMmax (ex3M₃ f_o f_z f_u) hM3U cf3 fun x hx ↦ ?_).symm))
          rw [ex3M₃_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmemU (hMU hx) with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, absurd hx hs2M, absurd hx hs3M, Or.inr (Or.inl rfl),
            Or.inr (Or.inr rfl), if hzu : f_z = f_u then by rw [hzu]; exact Or.inr (Or.inl rfl)
              else absurd (htr2 hzu) (isConflictFree_iff.mp hMcf htM hx)]
        · refine Or.inr (Or.inr (Or.inr (hMmax (ex3M₄ f_o f_u) hM4U cf4 fun x hx ↦ ?_).symm))
          rw [ex3M₄_def]; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmemU (hMU hx) with rfl | rfl | rfl | rfl | rfl | rfl
          exacts [Or.inl rfl, absurd hx hs2M, absurd hx hs3M, absurd hx htM,
            Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl | rfl)
    · refine isMerger_of_kill hjr hM1U cf1 fun x hxU hxn ↦ ?_
      rcases hmemU hxU with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [absurd (by simp [ex3M₁_def]) hxn, absurd (by simp [ex3M₁_def]) hxn,
        absurd (by simp [ex3M₁_def]) hxn, ⟨ex3Sigma3, by simp [ex3M₁_def], c3t⟩,
        ⟨ex3Sigma3, by simp [ex3M₁_def], c3r1⟩, ⟨ex3Sigma3, by simp [ex3M₁_def], c3r2⟩]
    · refine isMerger_of_kill hjr hM2U cf2 fun x hxU hxn ↦ ?_
      rcases hmemU hxU with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [absurd (by simp [ex3M₂_def]) hxn, absurd (by simp [ex3M₂_def]) hxn,
        ⟨ex3Rho1 f_u, by simp [ex3M₂_def], inConflict_symm.mp c3r1⟩,
        ⟨ex3Sigma2, by simp [ex3M₂_def], c2t⟩, absurd (by simp [ex3M₂_def]) hxn,
        ⟨ex3Sigma2, by simp [ex3M₂_def], c2r2⟩]
    · refine isMerger_of_kill hjr hM3U cf3 fun x hxU hxn ↦ ?_
      rcases hmemU hxU with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [absurd (by simp [ex3M₃_def]) hxn,
        ⟨ex3Tau f_z, by simp [ex3M₃_def], inConflict_symm.mp c2t⟩,
        ⟨ex3Tau f_z, by simp [ex3M₃_def], inConflict_symm.mp c3t⟩,
        absurd (by simp [ex3M₃_def]) hxn, absurd (by simp [ex3M₃_def]) hxn,
        ⟨ex3Tau f_z, by simp [ex3M₃_def],
          htr2 fun h ↦ hxn (by simp [ex3M₃_def, h, ex3Tau_def, ex3Rho2_def])⟩]
    · refine isMerger_of_kill hjr hM4U cf4 fun x hxU hxn ↦ ?_
      rcases hmemU hxU with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [absurd (by simp [ex3M₄_def]) hxn,
        ⟨ex3Rho2 f_u, by simp [ex3M₄_def], inConflict_symm.mp c2r2⟩,
        ⟨ex3Rho1 f_u, by simp [ex3M₄_def], inConflict_symm.mp c3r1⟩,
        ⟨ex3Rho2 f_u, by simp [ex3M₄_def],
          inConflict_symm.mp (htr2 fun h ↦ hxn (by simp [ex3M₄_def, h, ex3Tau_def, ex3Rho2_def]))⟩,
        absurd (by simp [ex3M₄_def]) hxn, absurd (by simp [ex3M₄_def]) hxn]

private lemma ex3_ne_of_node {C : Type*} {a b : Cmd PathNode C} {p q : PathNode}
    (ha : a.node = p) (hb : b.node = q) (hpq : p.components ≠ q.components) : a ≠ b :=
  fun hab ↦ hpq (congrArg PathNode.components (ha.symm.trans ((congrArg Cmd.node hab).trans hb)))

private lemma not_mem_triple {α : Type*} [DecidableEq α] {x a b c : α}
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : x ∉ ({a, b, c} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha, hb, hc⟩

/-- When `f_z ≠ f_u`, the four mergers `ex3M₁`, `ex3M₂`, `ex3M₃`, and `ex3M₄` are pairwise
distinct. -/
theorem ex3M_pairwise_distinct {C : Type*} [DecidableEq C] {f_o f_z f_u : C}
    (hzu : f_z ≠ f_u) :
    ex3M₁ f_o ≠ ex3M₂ f_o f_u ∧ ex3M₁ f_o ≠ ex3M₃ f_o f_z f_u ∧
      ex3M₁ f_o ≠ ex3M₄ f_o f_u ∧ ex3M₂ f_o f_u ≠ ex3M₃ f_o f_z f_u ∧
      ex3M₂ f_o f_u ≠ ex3M₄ f_o f_u ∧ ex3M₃ f_o f_z f_u ≠ ex3M₄ f_o f_u := by
  have hs3_2 : (ex3Sigma3 : Cmd PathNode C) ∉ ex3M₂ f_o f_u := by
    rw [ex3M₂_def]
    exact not_mem_triple (ex3_ne_of_node ex3Sigma3_node (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node ex3Sigma3_node ex3Sigma2_node (by decide))
      (ex3_ne_of_node ex3Sigma3_node (ex3Rho1_node f_u) (by decide))
  have hs3_3 : (ex3Sigma3 : Cmd PathNode C) ∉ ex3M₃ f_o f_z f_u := by
    rw [ex3M₃_def]
    exact not_mem_triple (ex3_ne_of_node ex3Sigma3_node (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node ex3Sigma3_node (ex3Tau_node f_z) (by decide))
      (ex3_ne_of_node ex3Sigma3_node (ex3Rho1_node f_u) (by decide))
  have hs3_4 : (ex3Sigma3 : Cmd PathNode C) ∉ ex3M₄ f_o f_u := by
    rw [ex3M₄_def]
    exact not_mem_triple (ex3_ne_of_node ex3Sigma3_node (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node ex3Sigma3_node (ex3Rho1_node f_u) (by decide))
      (ex3_ne_of_node ex3Sigma3_node (ex3Rho2_node f_u) (by decide))
  have hs2_3 : (ex3Sigma2 : Cmd PathNode C) ∉ ex3M₃ f_o f_z f_u := by
    rw [ex3M₃_def]
    exact not_mem_triple (ex3_ne_of_node ex3Sigma2_node (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node ex3Sigma2_node (ex3Tau_node f_z) (by decide))
      (ex3_ne_of_node ex3Sigma2_node (ex3Rho1_node f_u) (by decide))
  have hs2_4 : (ex3Sigma2 : Cmd PathNode C) ∉ ex3M₄ f_o f_u := by
    rw [ex3M₄_def]
    exact not_mem_triple (ex3_ne_of_node ex3Sigma2_node (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node ex3Sigma2_node (ex3Rho1_node f_u) (by decide))
      (ex3_ne_of_node ex3Sigma2_node (ex3Rho2_node f_u) (by decide))
  have ht_4 : ex3Tau f_z ∉ ex3M₄ f_o f_u := by
    rw [ex3M₄_def]
    exact not_mem_triple (ex3_ne_of_node (ex3Tau_node f_z) (ex3Sigma1_node f_o) (by decide))
      (ex3_ne_of_node (ex3Tau_node f_z) (ex3Rho1_node f_u) (by decide))
      fun h ↦ hzu (by injection h with _ _ hout; cases hout; rfl)
  refine ⟨fun h ↦ hs3_2 (h ▸ by simp [ex3M₁_def]), fun h ↦ hs3_3 (h ▸ by simp [ex3M₁_def]),
    fun h ↦ hs3_4 (h ▸ by simp [ex3M₁_def]), fun h ↦ hs2_3 (h ▸ by simp [ex3M₂_def]),
    fun h ↦ hs2_4 (h ▸ by simp [ex3M₂_def]), fun h ↦ ht_4 (h ▸ by simp [ex3M₃_def])⟩

/-- Explicit operational rollback and forward command sets and execution traces for merger
`ex3M₃ f_o f_z f_u` across all three replicas. -/
theorem execSet_ex3M₃_traces {C : Type*} [DecidableEq C] {f_o f_z f_u : C} (hzu : f_z ≠ f_u) :
    let Φ₀ := ex3InitFs f_o
    let A := ex3A f_o f_z f_u
    let M₃ := ex3M₃ f_o f_z f_u
    A 0 \ M₃ = {ex3Sigma2, ex3Sigma3} ∧ M₃ \ A 0 = {ex3Tau f_z, ex3Rho1 f_u} ∧
    A 1 \ M₃ = ∅ ∧ M₃ \ A 1 = {ex3Sigma1 f_o, ex3Rho1 f_u} ∧
    A 2 \ M₃ = {ex3Rho2 f_u} ∧ M₃ \ A 2 = {ex3Tau f_z, ex3Sigma1 f_o} ∧
    ∃ Φ₀' Φ₁' Φ₂' Ψ : Filesystem PathNode C,
      execSet (A 0) Φ₀ = some Φ₀' ∧ execSet (A 1) Φ₀ = some Φ₁' ∧
      execSet (A 2) Φ₀ = some Φ₂' ∧ execSet M₃ Φ₀ = some Ψ ∧
      (execSet {ex3Sigma2.inv, ex3Sigma3.inv} Φ₀').bind (execSet {ex3Tau f_z, ex3Rho1 f_u}) =
        some Ψ ∧
      execSet {ex3Sigma1 f_o, ex3Rho1 f_u} Φ₁' = some Ψ ∧
      ¬ (ex3Tau f_z).Applicable Φ₂' ∧
      (execSet {(ex3Rho2 f_u).inv} Φ₂').bind (execSet {ex3Tau f_z, ex3Sigma1 f_o}) = some Ψ ∧
      ¬ ex3Sigma2.Applicable Ψ ∧ ¬ ex3Sigma3.Applicable Ψ ∧ ¬ (ex3Rho2 f_u).Applicable Ψ := by
  intro Φ₀ A M₃
  have hcan := isCanonicalSet_ex3A f_o f_z f_u
  have happ := setApplicable_ex3A_initFs f_o f_z f_u
  have hM₃ : IsMerger A M₃ := (isMerger_ex3A_iff f_o f_z f_u M₃).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have n1t := ex3_ne_of_node (ex3Sigma1_node f_o) (ex3Tau_node f_z) (by decide)
  have n1r1 := ex3_ne_of_node (ex3Sigma1_node f_o) (ex3Rho1_node f_u) (by decide)
  have n1r2 := ex3_ne_of_node (ex3Sigma1_node f_o) (ex3Rho2_node f_u) (by decide)
  have n2t := ex3_ne_of_node ex3Sigma2_node (ex3Tau_node f_z) (by decide)
  have n2r1 := ex3_ne_of_node ex3Sigma2_node (ex3Rho1_node f_u) (by decide)
  have n3t := ex3_ne_of_node ex3Sigma3_node (ex3Tau_node f_z) (by decide)
  have n3r1 := ex3_ne_of_node ex3Sigma3_node (ex3Rho1_node f_u) (by decide)
  have ntr1 := ex3_ne_of_node (ex3Tau_node f_z) (ex3Rho1_node f_u) (by decide)
  have nr12 := ex3_ne_of_node (ex3Rho1_node f_u) (ex3Rho2_node f_u) (by decide)
  have n12 := ex3_ne_of_node (ex3Sigma1_node f_o) ex3Sigma2_node (by decide)
  have n13 := ex3_ne_of_node (ex3Sigma1_node f_o) ex3Sigma3_node (by decide)
  have ntr2 : ex3Tau f_z ≠ ex3Rho2 f_u :=
    fun h ↦ hzu (by injection h with _ _ hout; cases hout; rfl)
  have h0s : A 0 \ M₃ = {ex3Sigma2, ex3Sigma3} := by
    ext σ; simp only [A, M₃, ex3A_zero, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩
               exacts [absurd (Or.inl rfl) hnot, Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl)
         · exact ⟨Or.inr (Or.inl rfl),
             by rintro (h | h | h); exacts [n12.symm h, n2t h, n2r1 h]⟩
         · exact ⟨Or.inr (Or.inr rfl),
             by rintro (h | h | h); exacts [n13.symm h, n3t h, n3r1 h]⟩⟩
  have h0f : M₃ \ A 0 = {ex3Tau f_z, ex3Rho1 f_u} := by
    ext σ; simp only [A, M₃, ex3A_zero, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩
               exacts [absurd (Or.inl rfl) hnot, Or.inl rfl, Or.inr rfl],
      by rintro (rfl | rfl)
         · exact ⟨Or.inr (Or.inl rfl),
             by rintro (h | h | h); exacts [n1t.symm h, n2t.symm h, n3t.symm h]⟩
         · exact ⟨Or.inr (Or.inr rfl),
             by rintro (h | h | h); exacts [n1r1.symm h, n2r1.symm h, n3r1.symm h]⟩⟩
  have h1s : A 1 \ M₃ = ∅ := by
    ext σ; simp only [A, M₃, ex3A_one, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_not]
    rintro rfl; exact Or.inr (Or.inl rfl)
  have h1f : M₃ \ A 1 = {ex3Sigma1 f_o, ex3Rho1 f_u} := by
    ext σ; simp only [A, M₃, ex3A_one, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩; exacts [Or.inl rfl, absurd rfl hnot, Or.inr rfl],
      by rintro (rfl | rfl); exacts [⟨Or.inl rfl, n1t⟩, ⟨Or.inr (Or.inr rfl), ntr1.symm⟩]⟩
  have h2s : A 2 \ M₃ = {ex3Rho2 f_u} := by
    ext σ; simp only [A, M₃, ex3A_two, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl, hnot⟩; exacts [absurd (Or.inr (Or.inr rfl)) hnot, rfl],
      by rintro rfl
         exact ⟨Or.inr rfl,
           by rintro (h | h | h); exacts [n1r2.symm h, ntr2 h.symm, nr12.symm h]⟩⟩
  have h2f : M₃ \ A 2 = {ex3Tau f_z, ex3Sigma1 f_o} := by
    ext σ; simp only [A, M₃, ex3A_two, ex3M₃_def, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩
               exacts [Or.inr rfl, Or.inl rfl, absurd (Or.inl rfl) hnot],
      by rintro (rfl | rfl)
         · exact ⟨Or.inr (Or.inl rfl), by rintro (h | h); exacts [ntr1 h, ntr2 h]⟩
         · exact ⟨Or.inl rfl, by rintro (h | h); exacts [n1r1 h, n1r2 h]⟩⟩
  obtain ⟨Φ₀', hΦ₀'⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr (happ 0))
  obtain ⟨Φ₁', hΦ₁'⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr (happ 1))
  obtain ⟨Φ₂', hΦ₂'⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr (happ 2))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (isSome_execSet_of_isMerger hcan hM₃ happ)
  have htr0 := execSet_rollback_forward hcan hM₃ happ hΦ₀'
  rw [h0s, h0f, Finset.image_insert, Finset.image_singleton, hΨ] at htr0
  have htr1 := execSet_rollback_forward hcan hM₃ happ hΦ₁'
  rw [h1s, h1f, Finset.image_empty, execSet_empty, Option.bind_some, hΨ] at htr1
  have htr2 := execSet_rollback_forward hcan hM₃ happ hΦ₂'
  rw [h2s, h2f, Finset.image_singleton, hΨ] at htr2
  have hnot_tau : ¬ (ex3Tau f_z).Applicable Φ₂' := fun h ↦ by
    have hval := val_eq_output_of_execSet_eq_some hΦ₂'
      (show ex3Rho2 f_u ∈ A 2 by simp [A, ex3A_two])
    have hin := ((Cmd.applicable_iff _ _).mp h).1
    rw [ex3Tau_node] at hin; rw [ex3Rho2_node] at hval
    have heq := hin.symm.trans hval
    simp only [ex3Tau_def, ex3Rho2_def] at heq; cases heq
  refine ⟨h0s, h0f, h1s, h1f, h2s, h2f, Φ₀', Φ₁', Φ₂', Ψ, hΦ₀', hΦ₁', hΦ₂', hΨ,
    htr0, htr1, hnot_tau, htr2,
    not_applicable_of_mem_sdiff_merger hcan hM₃ happ hΨ
      (h0s ▸ (by simp : (ex3Sigma2 : Cmd PathNode C) ∈ {ex3Sigma2, ex3Sigma3})),
    not_applicable_of_mem_sdiff_merger hcan hM₃ happ hΨ
      (h0s ▸ (by simp : (ex3Sigma3 : Cmd PathNode C) ∈ {ex3Sigma2, ex3Sigma3})),
    not_applicable_of_mem_sdiff_merger hcan hM₃ happ hΨ
      (h2s ▸ Finset.mem_singleton_self (ex3Rho2 f_u))⟩

end ThreeReplicaExample

/-! ### 3. Asynchronous and Offline Synchronization -/

section AsyncAndOfflineSync

/-- Two-element family `(A'_i, M)` indexed by `Bool` (`true ↦ A'_i`, `false ↦ M`). -/
def pairFamily {N C : Type*} (A'_i M : Finset (Cmd N C)) : Bool → Finset (Cmd N C)
  | true => A'_i
  | false => M

theorem pairFamily_def {N C : Type*} (A'_i M : Finset (Cmd N C)) :
    pairFamily A'_i M = fun b ↦ match b with | true => A'_i | false => M := by
  funext b; cases b <;> rfl

@[simp] theorem pairFamily_true {N C : Type*} (A'_i M : Finset (Cmd N C)) :
    pairFamily A'_i M true = A'_i := by unfold pairFamily; rfl

@[simp] theorem pairFamily_false {N C : Type*} (A'_i M : Finset (Cmd N C)) :
    pairFamily A'_i M false = M := by unfold pairFamily; rfl

section AsyncTheory

variable {N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]

omit [DecidableEq N] [DecidableEq C] in
/-- Any canonical command set `A'_i` and canonical merger `M` both applicable to `Φ` form a
jointly refluent pair family `pairFamily A'_i M`. -/
theorem areJointlyRefluent_pairFamily_of_setApplicable {A'_i M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hA' : IsCanonicalSet A'_i) (hMcan : IsCanonicalSet M)
    (hA'app : SetApplicable A'_i Φ) (hMapp : SetApplicable M Φ) :
    AreJointlyRefluent (pairFamily A'_i M) :=
  areJointlyRefluent_iff.mpr ⟨Bool.rec hMcan hA', Φ, Bool.rec hMapp hA'app⟩

omit [DecidableEq N] [DecidableEq C] in
/-- An unlocked/latecomer canonical command set `A'_i` applicable to `Φ` and a merger `M` of
`A` form a jointly refluent family `pairFamily A'_i M`. -/
theorem areJointlyRefluent_pairFamily {ι : Type*} {A : ι → Finset (Cmd N C)}
    {M A'_i : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ)
    (hA' : IsCanonicalSet A'_i) (hA'app : SetApplicable A'_i Φ) :
    AreJointlyRefluent (pairFamily A'_i M) :=
  areJointlyRefluent_pairFamily_of_setApplicable hA' (isMerger_def.mp hM).2.1 hA'app
    (setApplicable_of_isMerger hcan hM happ)

omit [DecidableEq N] [DecidableEq C] in
/-- There exists a merger `M*` of `pairFamily A'_i M` containing `M`. -/
theorem exists_isMerger_superset_pairFamily_of_setApplicable {A'_i M : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hA' : IsCanonicalSet A'_i) (hMcan : IsCanonicalSet M)
    (hA'app : SetApplicable A'_i Φ) (hMapp : SetApplicable M Φ) :
    ∃ Mstar : Finset (Cmd N C), M ⊆ Mstar ∧ IsMerger (pairFamily A'_i M) Mstar := by
  classical
  have hsub : M ⊆ Finset.univ.biUnion (pairFamily A'_i M) := fun σ hσ ↦
    Finset.mem_biUnion.mpr ⟨false, Finset.mem_univ false, hσ⟩
  exact exists_isMerger_superset
    (areJointlyRefluent_pairFamily_of_setApplicable hA' hMcan hA'app hMapp) hsub hMcan

omit [DecidableEq N] [DecidableEq C] in
/-- There exists a merger `M*` of `pairFamily A'_i M` extending a server merger `M` of `A`. -/
theorem exists_isMerger_superset_pairFamily {ι : Type*} {A : ι → Finset (Cmd N C)}
    {M A'_i : Finset (Cmd N C)} {Φ : Filesystem N C}
    (hcan : ∀ i, IsCanonicalSet (A i)) (hM : IsMerger A M)
    (happ : ∀ i, SetApplicable (A i) Φ)
    (hA' : IsCanonicalSet A'_i) (hA'app : SetApplicable A'_i Φ) :
    ∃ Mstar : Finset (Cmd N C), M ⊆ Mstar ∧ IsMerger (pairFamily A'_i M) Mstar :=
  exists_isMerger_superset_pairFamily_of_setApplicable hA' (isMerger_def.mp hM).2.1 hA'app
    (setApplicable_of_isMerger hcan hM happ)

/-- For any merger `M*` of `pairFamily A'_i M` containing `M`, `M` is an initial segment of `M*`
and `M* \ M` is canonical. -/
theorem isInitialSegment_of_isMerger_pair {A'_i M Mstar : Finset (Cmd N C)}
    {Φ : Filesystem N C} (hA' : IsCanonicalSet A'_i) (hMcan : IsCanonicalSet M)
    (hA'app : SetApplicable A'_i Φ) (hMapp : SetApplicable M Φ)
    (hMstar : IsMerger (pairFamily A'_i M) Mstar) (hsub : M ⊆ Mstar) :
    IsInitialSegment M Mstar ∧ IsCanonicalSet (Mstar \ M) := by
  have hcanB : ∀ b : Bool, IsCanonicalSet (pairFamily A'_i M b) := Bool.rec hMcan hA'
  have happB : ∀ b : Bool, SetApplicable (pairFamily A'_i M b) Φ := Bool.rec hMapp hA'app
  have hseg : IsInitialSegment M Mstar := by
    have h := isInitialSegment_inter_merger hcanB hMstar happB false
    rwa [pairFamily_false, Finset.inter_eq_right.mpr hsub] at h
  exact ⟨hseg, isCanonicalSet_sdiff_of_isInitialSegment hseg⟩

/-- Asynchronous and offline synchronization commutes: rolling back `A'_i \ M*` from `Φ'_i` and
executing `M* \ A'_i` yields the same valid filesystem `execSet M* Φ` as executing the residual
canonical set `M* \ M` on the synchronized state `Ψ`. -/
theorem asyncSync_commutes {A'_i M Mstar : Finset (Cmd N C)} {Φ Φ'_i Ψ : Filesystem N C}
    (hMstar : IsMerger (pairFamily A'_i M) Mstar) (hsub : M ⊆ Mstar)
    (hA'exec : execSet A'_i Φ = some Φ'_i) (hMexec : execSet M Φ = some Ψ) :
    (execSet ((A'_i \ Mstar).image Cmd.inv) Φ'_i).bind (execSet (Mstar \ A'_i)) =
      execSet (Mstar \ M) Ψ ∧
    execSet (Mstar \ M) Ψ = execSet Mstar Φ ∧
    (execSet Mstar Φ).isSome = true := by
  have hA' : IsCanonicalSet A'_i := (execSet_eq_some_iff.mp hA'exec).1
  have hA'app : SetApplicable A'_i Φ := (execSet_eq_some_iff.mp hA'exec).2.1
  have hMcan : IsCanonicalSet M := (execSet_eq_some_iff.mp hMexec).1
  have hMapp : SetApplicable M Φ := (execSet_eq_some_iff.mp hMexec).2.1
  have hcanB : ∀ b : Bool, IsCanonicalSet (pairFamily A'_i M b) := Bool.rec hMcan hA'
  have happB : ∀ b : Bool, SetApplicable (pairFamily A'_i M b) Φ := Bool.rec hMapp hA'app
  have hleft := execSet_rollback_forward hcanB hMstar happB (i := true) hA'exec
  rw [pairFamily_true] at hleft
  have hseg := (isInitialSegment_of_isMerger_pair hA' hMcan hA'app hMapp hMstar hsub).1
  have hright : execSet (Mstar \ M) Ψ = execSet Mstar Φ := by
    rw [execSet_eq_bind_of_isInitialSegment hseg Φ, hMexec, Option.bind_some]
  exact ⟨hleft.trans hright.symm, hright, isSome_execSet_of_isMerger hcanB hMstar happB⟩

omit [DecidableEq N] [DecidableEq C] in
/-- An offline replica with no local modifications (`A'_i = ∅`) has unique merger `M* = M`. -/
theorem isMerger_pairFamily_empty_iff {M Mstar : Finset (Cmd N C)} (hMcan : IsCanonicalSet M) :
    IsMerger (pairFamily ∅ M) Mstar ↔ Mstar = M := by
  classical
  have hU : Finset.univ.biUnion (pairFamily (∅ : Finset (Cmd N C)) M) = M := by
    ext σ; simp
  rw [isMerger_iff, hU]
  refine ⟨fun ⟨hsub, _, hmax⟩ ↦ (hmax M Finset.Subset.rfl hMcan hsub).symm, ?_⟩
  rintro rfl
  exact ⟨Finset.Subset.rfl, hMcan, fun M' hM' _ hMM' ↦ hM'.antisymm hMM'⟩

end AsyncTheory

end AsyncAndOfflineSync

end Papers.arxiv_2302_09666
end
