module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning, "The
   minmin coalition number in graphs", arXiv:2307.01222, https://arxiv.org/abs/2307.01222.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts

/-!
# Minimal Coalition Partitions and the Minmin Coalition Number

Foundational definitions and bounds for minimal coalition partitions and the minmin coalition
number $c_{\min}(G)$ of a finite simple graph `G`:
- Minimal coalition partitions (`IsMinimalCoalitionPartition`), the minmin coalition number
  `minCoalitionNumber` ($c_{\min}(G)$), and $c_{\min}$-partitions (`IsMinMinCoalitionPartition`).
- Merging two parts whose union is not dominating (`mergeParts`, `isCoalitionPartition_mergeParts`).
- General upper bounds `minCoalitionNumber_le_card_parts`, `minCoalitionNumber_le_card`, and
  `minCoalitionNumber_le_coalitionNumber`.
- Universal vertex reduction (`minCoalitionNumber_eq_deleteUniversalVerts_add` and
  `minCoalitionNumber_eq_induce_nonUniversal_add`).
- Lower and exact bounds for empty, singleton, nontrivial, and complete graphs
  (`two_le_minCoalitionNumber`, `minCoalitionNumber_of_isEmpty`, `minCoalitionNumber_of_unique`,
  `minCoalitionNumber_top`).
-/

@[expose] public section

namespace Papers.arxiv_2307_01222

open SimpleGraph

section MinimalCoalitionPartition

variable {V W : Type*}

/-- A coalition partition `π` of `G` is **minimal** if it is not a proper refinement of any
other coalition partition of `G` (in Mathlib's `Finpartition` refinement order, there is no
coalition partition `π'` with `π < π'`). -/
def IsMinimalCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  G.IsCoalitionPartition π ∧ ∀ π', G.IsCoalitionPartition π' → ¬ (π < π')

lemma isMinimalCoalitionPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsMinimalCoalitionPartition G π =
      (G.IsCoalitionPartition π ∧ ∀ π', G.IsCoalitionPartition π' → ¬ (π < π')) := rfl

@[simp, grind =]
lemma isMinimalCoalitionPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsMinimalCoalitionPartition G π ↔
      G.IsCoalitionPartition π ∧ ∀ π', G.IsCoalitionPartition π' → ¬ (π < π') := Iff.rfl

lemma IsMinimalCoalitionPartition.isCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinimalCoalitionPartition G π) : G.IsCoalitionPartition π := h.1

lemma IsMinimalCoalitionPartition.not_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinimalCoalitionPartition G π) {π' : Finpartition (Finset.univ : Finset V)}
    (hπ' : G.IsCoalitionPartition π') : ¬ (π < π') := h.2 π' hπ'

lemma IsMinimalCoalitionPartition.eq_of_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinimalCoalitionPartition G π) {π' : Finpartition (Finset.univ : Finset V)}
    (hπ' : G.IsCoalitionPartition π') (hle : π ≤ π') : π = π' :=
  eq_of_le_of_not_lt hle (h.2 π' hπ')

private lemma mapFinpartition_le_imp [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π₁ π₂ : Finpartition (Finset.univ : Finset V)} (hle : π₁ ≤ π₂) :
    e.mapFinpartition π₁ ≤ e.mapFinpartition π₂ := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π₁ B).mp hB
  obtain ⟨C, hC, hAC⟩ := hle hA
  exact ⟨C.map e.toEquiv.toEmbedding, (e.mem_parts_mapFinpartition_iff π₂ _).mpr ⟨C, hC, rfl⟩,
    Finset.map_subset_map.mpr hAC⟩

private lemma Iso.mapFinpartition_le_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π₁ π₂ : Finpartition (Finset.univ : Finset V)) :
    e.mapFinpartition π₁ ≤ e.mapFinpartition π₂ ↔ π₁ ≤ π₂ :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using mapFinpartition_le_imp e.symm h,
    mapFinpartition_le_imp e⟩

private lemma Iso.mapFinpartition_lt_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π₁ π₂ : Finpartition (Finset.univ : Finset V)) :
    e.mapFinpartition π₁ < e.mapFinpartition π₂ ↔ π₁ < π₂ := by
  simp only [lt_iff_le_not_ge, Iso.mapFinpartition_le_iff e]

lemma Iso.isMinimalCoalitionPartition_map_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsMinimalCoalitionPartition H (e.mapFinpartition π) ↔ IsMinimalCoalitionPartition G π := by
  simp only [isMinimalCoalitionPartition_iff, e.isCoalitionPartition_map_iff]
  refine and_congr Iff.rfl ⟨fun h π' hπ' hlt ↦ ?_, fun h σ hσ hlt ↦ ?_⟩
  · exact h (e.mapFinpartition π') ((e.isCoalitionPartition_map_iff π').mpr hπ')
      ((Iso.mapFinpartition_lt_iff e π π').mpr hlt)
  · have hlt' : π < e.symm.mapFinpartition σ := by
      simpa [e.symm_mapFinpartition] using
        (Iso.mapFinpartition_lt_iff e.symm (e.mapFinpartition π) σ).mpr hlt
    exact h (e.symm.mapFinpartition σ) ((e.symm.isCoalitionPartition_map_iff σ).mpr hσ) hlt'

/-- The **minmin coalition number** $c_{\min}(G)$ of a finite graph `G`: the minimum
cardinality of a minimal coalition partition of `G`. -/
noncomputable def minCoalitionNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k | ∃ π : Finpartition (Finset.univ : Finset V),
    IsMinimalCoalitionPartition G π ∧ π.parts.card = k}

lemma minCoalitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    minCoalitionNumber G =
      sInf {k | ∃ π : Finpartition (Finset.univ : Finset V),
        IsMinimalCoalitionPartition G π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sInf ℕ _ {k | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsMinimalCoalitionPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

/-- A minimal coalition partition `π` of `G` is a **$c_{\min}$-partition** if its number of
parts equals `minCoalitionNumber G`. -/
def IsMinMinCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsMinimalCoalitionPartition G π ∧ π.parts.card = minCoalitionNumber G

lemma isMinMinCoalitionPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsMinMinCoalitionPartition G π =
      (IsMinimalCoalitionPartition G π ∧ π.parts.card = minCoalitionNumber G) := rfl

@[simp, grind =]
lemma isMinMinCoalitionPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    IsMinMinCoalitionPartition G π ↔
      IsMinimalCoalitionPartition G π ∧ π.parts.card = minCoalitionNumber G := Iff.rfl

lemma IsMinMinCoalitionPartition.isMinimalCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinMinCoalitionPartition G π) : IsMinimalCoalitionPartition G π := h.1

lemma IsMinMinCoalitionPartition.isCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinMinCoalitionPartition G π) : G.IsCoalitionPartition π := h.1.1

lemma IsMinMinCoalitionPartition.card_parts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (h : IsMinMinCoalitionPartition G π) : π.parts.card = minCoalitionNumber G := h.2

private lemma card_parts_lt_of_lt [DecidableEq V] {s : Finset V} {π π' : Finpartition s}
    (hlt : π < π') : π'.parts.card < π.parts.card := by
  classical
  have hle : π'.parts.card ≤ π.parts.card := Finpartition.card_mono hlt.le
  by_contra hnot
  have heq : π.parts.card = π'.parts.card := le_antisymm (by omega) hle
  have hex : ∀ b ∈ π'.parts, ∃ a ∈ π.parts, a ⊆ b := fun b hb ↦
    Finpartition.exists_le_of_le hlt.le hb
  choose f hf_mem hf_sub using hex
  let g : π'.parts → π.parts := fun b ↦ ⟨f b.1 b.2, hf_mem b.1 b.2⟩
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ hb
    have hfeq : f b₁.1 b₁.2 = f b₂.1 b₂.2 := Subtype.ext_iff.mp hb
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (hf_mem b₁.1 b₁.2)
    have hxb₁ : x ∈ b₁.1 := hf_sub b₁.1 b₁.2 hx
    have hxb₂ : x ∈ b₂.1 := hf_sub b₂.1 b₂.2 (hfeq ▸ hx)
    exact Subtype.ext (π'.eq_of_mem_parts b₁.2 b₂.2 hxb₁ hxb₂)
  have hg_surj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [heq]⟩).surjective
  have hle' : π' ≤ π := by
    intro b hb
    refine ⟨f b hb, hf_mem b hb, fun x hx ↦ ?_⟩
    obtain ⟨a', ha', hxa'⟩ := π.exists_mem (π'.le hb hx)
    obtain ⟨⟨b', hb'⟩, hab'⟩ := hg_surj ⟨a', ha'⟩
    have ha'_eq : f b' hb' = a' := Subtype.ext_iff.mp hab'
    have hxb' : x ∈ b' := hf_sub b' hb' (ha'_eq ▸ hxa')
    have hbb' : b = b' := π'.eq_of_mem_parts hb hb' hx hxb'
    subst hbb'
    exact ha'_eq ▸ hxa'
  exact (lt_iff_le_not_ge.mp hlt).2 hle'

/-- Every coalition partition of a finite graph is refined by (`≤` in Mathlib's order) at least
one minimal coalition partition. -/
theorem exists_isMinimalCoalitionPartition_of_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) :
    ∃ π', π ≤ π' ∧ IsMinimalCoalitionPartition G π' := by
  suffices h : ∀ n : ℕ, ∀ σ : Finpartition (Finset.univ : Finset V),
      σ.parts.card = n → G.IsCoalitionPartition σ →
        ∃ π', σ ≤ π' ∧ IsMinimalCoalitionPartition G π' from
    h π.parts.card π rfl hπ
  intro n
  refine Nat.strongRecOn n fun m ih σ hm hσ ↦ ?_
  by_cases hmin : IsMinimalCoalitionPartition G σ
  · exact ⟨σ, le_rfl, hmin⟩
  · simp only [IsMinimalCoalitionPartition, hσ, true_and, not_forall, not_not] at hmin
    obtain ⟨σ₁, hσ₁, hlt⟩ := hmin
    have hlt_card : σ₁.parts.card < m := hm ▸ card_parts_lt_of_lt hlt
    obtain ⟨π', hle', hmin'⟩ := ih σ₁.parts.card hlt_card σ₁ rfl hσ₁
    exact ⟨π', hlt.le.trans hle', hmin'⟩

/-- Every finite simple graph admits a minimal coalition partition. -/
theorem exists_isMinimalCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V), IsMinimalCoalitionPartition G π := by
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  obtain ⟨π', _, hmin⟩ := exists_isMinimalCoalitionPartition_of_le hπ
  exact ⟨π', hmin⟩

/-- Every finite simple graph admits a minimal coalition partition whose number of parts equals
`minCoalitionNumber G`. -/
theorem exists_isMinMinCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V), IsMinMinCoalitionPartition G π := by
  obtain ⟨π, hπ⟩ := exists_isMinimalCoalitionPartition G
  have hmem := Nat.sInf_mem
    (s := {k | ∃ π : Finpartition (Finset.univ : Finset V),
      IsMinimalCoalitionPartition G π ∧ π.parts.card = k})
    ⟨π.parts.card, π, hπ, rfl⟩
  rw [← minCoalitionNumber_def] at hmem
  exact hmem

lemma minCoalitionNumber_le_of_isMinimalCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : IsMinimalCoalitionPartition G π) : minCoalitionNumber G ≤ π.parts.card := by
  rw [minCoalitionNumber_def]
  exact Nat.sInf_le ⟨π, hπ, rfl⟩

lemma Iso.minCoalitionNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minCoalitionNumber G = minCoalitionNumber H := by
  classical
  rw [minCoalitionNumber_def, minCoalitionNumber_def]; congr 1; ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (Iso.isMinimalCoalitionPartition_map_iff e π).mpr hπ,
      by simp [hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (Iso.isMinimalCoalitionPartition_map_iff e.symm σ).mpr hσ,
      by simp [hk]⟩

end MinimalCoalitionPartition

/-! ### Merging Non-Dominating Parts -/

section MergeParts

variable {V : Type*}

private lemma union_notMem_erase_erase [DecidableEq V] {s : Finset V} (π : Finpartition s)
    {A B : Finset V} (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B) :
    A ∪ B ∉ (π.parts.erase A).erase B := by
  intro hmem
  have hmem' : A ∪ B ∈ π.parts := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
  have hdisjAB : Disjoint A B := π.disjoint hA hB hAB
  have hne : A ∪ B ≠ A := fun heq ↦ π.ne_empty hB <| by
    simpa [Finset.inter_eq_right.mpr (heq ▸ Finset.subset_union_right)] using
      Finset.disjoint_iff_inter_eq_empty.mp hdisjAB
  have hdisj : Disjoint (A ∪ B) A := π.disjoint hmem' hA hne
  exact (π.nonempty_of_mem_parts hA).ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
    (Finset.disjoint_left.mp hdisj) (Finset.mem_union_left B hx) hx)

/-- Coarsen a finite partition `π` by replacing two distinct parts `A` and `B` with `A ∪ B`. -/
def mergeParts [DecidableEq V] {s : Finset V} (π : Finpartition s) {A B : Finset V}
    (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B) : Finpartition s where
  parts := insert (A ∪ B) ((π.parts.erase A).erase B)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro X hX Y hY hXY
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
      ne_eq] at hX hY
    rcases hX with rfl | ⟨hXB, hXA, hXπ⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYπ⟩
    · exact absurd rfl hXY
    · exact Finset.disjoint_union_left.mpr
        ⟨π.disjoint hA hYπ (Ne.symm hYA), π.disjoint hB hYπ (Ne.symm hYB)⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨π.disjoint hXπ hA hXA, π.disjoint hXπ hB hXB⟩
    · exact π.disjoint hXπ hYπ hXY
  sup_parts := by
    rw [Finset.sup_insert, id_eq]
    have hB' : B ∈ π.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
    have hsupB : B ∪ ((π.parts.erase A).erase B).sup id = (π.parts.erase A).sup id := by
      simpa [id_eq] using (Finset.sup_insert (s := (π.parts.erase A).erase B) (b := B)
        (f := id)).symm.trans (by rw [Finset.insert_erase hB'])
    have hsupA : A ∪ (π.parts.erase A).sup id = s := by
      simpa [id_eq] using (Finset.sup_insert (s := π.parts.erase A) (b := A)
        (f := id)).symm.trans (by rw [Finset.insert_erase hA, π.sup_parts])
    change (A ∪ B) ∪ ((π.parts.erase A).erase B).sup id = s
    rw [Finset.union_assoc, hsupB, hsupA]
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, ne_eq, not_or, not_and]
    exact ⟨fun heq ↦ (π.nonempty_of_mem_parts hA).ne_empty
        (Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)),
      fun _ _ h ↦ π.bot_notMem h⟩

@[simp]
lemma parts_mergeParts [DecidableEq V] {s : Finset V} (π : Finpartition s) {A B : Finset V}
    (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B) :
    (mergeParts π hA hB hAB).parts = insert (A ∪ B) ((π.parts.erase A).erase B) := rfl

lemma card_parts_mergeParts [DecidableEq V] {s : Finset V} (π : Finpartition s) {A B : Finset V}
    (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B) :
    (mergeParts π hA hB hAB).parts.card = π.parts.card - 1 := by
  rw [parts_mergeParts, Finset.card_insert_of_notMem (union_notMem_erase_erase π hA hB hAB)]
  have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
  have hc2 := Finset.card_erase_add_one hA
  omega

@[simp]
lemma lt_mergeParts [DecidableEq V] {s : Finset V} (π : Finpartition s) {A B : Finset V}
    (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B) :
    π < mergeParts π hA hB hAB := by
  have hle : π ≤ mergeParts π hA hB hAB := by
    intro C hC
    by_cases hCA : C = A
    · subst hCA
      exact ⟨C ∪ B, by simp, Finset.subset_union_left⟩
    · by_cases hCB : C = B
      · subst hCB
        exact ⟨A ∪ C, by simp, Finset.subset_union_right⟩
      · exact ⟨C, by simp [hCA, hCB, hC], le_rfl⟩
  refine lt_of_le_not_ge hle fun hge ↦ ?_
  have hcard1 := Finpartition.card_mono hge
  have hcard2 := card_parts_mergeParts π hA hB hAB
  have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
  have hc2 := Finset.card_erase_add_one hA
  omega

/-- Merging two parts of a coalition partition whose union is not a dominating set yields a
coalition partition of which the original partition is a proper refinement. -/
theorem isCoalitionPartition_mergeParts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {A B : Finset V} (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B)
    (hnAB : ¬ G.IsDominatingSet ((A ∪ B : Finset V) : Set V)) :
    G.IsCoalitionPartition (mergeParts π hA hB hAB) ∧ π < mergeParts π hA hB hAB := by
  refine ⟨⟨fun X hX hnX ↦ ?_, fun X hX hdomX ↦ ?_⟩, lt_mergeParts π hA hB hAB⟩
  · simp only [parts_mergeParts, Finset.mem_insert, Finset.mem_erase, ne_eq] at hX
    have hnA : ¬ G.IsDominatingSet (A : Set V) := fun hdomA ↦
      hnAB (hdomA.mono (by simp))
    rcases hX with rfl | ⟨hXB, hXA, hXπ⟩
    · obtain ⟨C, hCπ, hcoalAC⟩ := hπ.1 A hA hnA
      have hCA : C ≠ A := by
        rintro rfl
        exact hcoalAC.ne rfl
      have hCB : C ≠ B := by
        rintro rfl
        apply hnAB
        simpa [Finset.coe_union] using hcoalAC.isDominatingSet_union
      have hC_mem : C ∈ (mergeParts π hA hB hAB).parts := by
        simp [hCB, hCA, hCπ]
      refine ⟨C, hC_mem, ?_⟩
      refine ⟨Finset.disjoint_coe.mpr ((mergeParts π hA hB hAB).disjoint
        (by simp) hC_mem (fun heq ↦ (union_notMem_erase_erase π hA hB hAB)
          (heq ▸ Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hCπ⟩⟩))),
        hnAB, hcoalAC.not_isDominatingSet_right, ?_⟩
      exact hcoalAC.isDominatingSet_union.mono
        (Set.union_subset_union_left _ (by simp))
    · obtain ⟨Y, hYπ, hcoalXY⟩ := hπ.1 X hXπ hnX
      have hX_mem : X ∈ (mergeParts π hA hB hAB).parts := by
        simp [hXB, hXA, hXπ]
      by_cases hYAB : Y = A ∨ Y = B
      · have hAB_mem : A ∪ B ∈ (mergeParts π hA hB hAB).parts := by simp
        have hne : X ≠ A ∪ B := fun heq ↦
          (union_notMem_erase_erase π hA hB hAB)
            (heq ▸ Finset.mem_erase.mpr ⟨hXB, Finset.mem_erase.mpr ⟨hXA, hXπ⟩⟩)
        refine ⟨A ∪ B, hAB_mem, Finset.disjoint_coe.mpr
          ((mergeParts π hA hB hAB).disjoint hX_mem hAB_mem hne), hnX, hnAB, ?_⟩
        rcases hYAB with rfl | rfl
        · exact hcoalXY.isDominatingSet_union.mono
            (Set.union_subset_union_right _ (by simp))
        · exact hcoalXY.isDominatingSet_union.mono
            (Set.union_subset_union_right _ (by simp))
      · push Not at hYAB
        have hY_mem : Y ∈ (mergeParts π hA hB hAB).parts := by
          simp [hYAB.2, hYAB.1, hYπ]
        exact ⟨Y, hY_mem, hcoalXY⟩
  · simp only [parts_mergeParts, Finset.mem_insert, Finset.mem_erase, ne_eq] at hX
    rcases hX with rfl | ⟨_, _, hXπ⟩
    · exact absurd hdomX hnAB
    · exact hπ.2 X hXπ hdomX

end MergeParts

/-! ### General Upper Bounds -/

section UpperBounds

variable {V : Type*}

/-- The minmin coalition number of `G` is at most the number of parts in any coalition
partition of `G`. -/
theorem minCoalitionNumber_le_card_parts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π) :
    minCoalitionNumber G ≤ π.parts.card := by
  obtain ⟨π', hle, hmin⟩ := exists_isMinimalCoalitionPartition_of_le hπ
  exact (minCoalitionNumber_le_of_isMinimalCoalitionPartition hmin).trans
    (Finpartition.card_mono hle)

lemma minCoalitionNumber_eq_sInf_isCoalitionPartition [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    minCoalitionNumber G =
      sInf {k | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsCoalitionPartition π ∧ π.parts.card = k} := by
  rw [minCoalitionNumber_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
      exact ⟨π.parts.card, π, hπ, rfl⟩
    · rintro k ⟨π, hπ, rfl⟩
      rw [← minCoalitionNumber_def]
      exact minCoalitionNumber_le_card_parts hπ
  · exact csInf_le_csInf (OrderBot.bddBelow _)
      (by obtain ⟨π, hπ⟩ := exists_isMinimalCoalitionPartition G; exact ⟨π.parts.card, π, hπ, rfl⟩)
      fun k ⟨π, hπ, hk⟩ ↦ ⟨π, hπ.isCoalitionPartition, hk⟩

/-- The minmin coalition number of a finite graph is at most its order. -/
theorem minCoalitionNumber_le_card [Fintype V] (G : SimpleGraph V) :
    minCoalitionNumber G ≤ Fintype.card V := by
  classical
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  exact (minCoalitionNumber_le_card_parts hπ).trans
    (π.card_parts_le_card.trans_eq Finset.card_univ)

/-- The minmin coalition number of a finite graph is at most its coalition number. -/
theorem minCoalitionNumber_le_coalitionNumber [Fintype V] (G : SimpleGraph V) :
    minCoalitionNumber G ≤ G.coalitionNumber := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  exact hcard ▸ minCoalitionNumber_le_card_parts hπ

end UpperBounds

/-! ### Universal Vertex Reduction -/

section UniversalVerts

variable {V : Type*}

/-- Every universal vertex of `G` forms a singleton part in every coalition partition of `G`. -/
lemma singleton_mem_of_isUniversal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π)
    {u : V} (hu : G.IsUniversal u) : ({u} : Finset V) ∈ π.parts := by
  obtain ⟨A, hA, huA⟩ := π.exists_mem (Finset.mem_univ u)
  have hdom_sing : G.IsDominatingSet ({u} : Set V) := fun w hw ↦
    ⟨u, rfl, (hu (fun heq ↦ hw (heq ▸ rfl))).symm⟩
  have hdomA : G.IsDominatingSet (A : Set V) :=
    hdom_sing.mono
      (Finset.coe_singleton u ▸ Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr huA))
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hπ.2 A hA hdomA)
  obtain rfl : u = x := Finset.mem_singleton.mp huA
  exact hA

private lemma mem_deleteUniversalVerts_verts (G : SimpleGraph V) (v : V) :
    v ∈ G.deleteUniversalVerts.verts ↔ ¬ G.IsUniversal v := by
  simp [deleteUniversalVerts, universalVerts]

private lemma deleteUniversalVerts_coe_adj (G : SimpleGraph V)
    (x y : G.deleteUniversalVerts.verts) :
    G.deleteUniversalVerts.coe.Adj x y ↔ G.Adj x.1 y.1 := by
  simp only [deleteUniversalVerts]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨x.2, y.2, h⟩⟩

/-- In a non-complete graph `G`, a set of non-universal vertices dominates
`G.deleteUniversalVerts.coe` if and only if its image dominates `G`. -/
lemma isDominatingSet_coe_deleteUniversalVerts_iff {G : SimpleGraph V} (hG : G ≠ ⊤)
    (S : Set G.deleteUniversalVerts.verts) :
    G.deleteUniversalVerts.coe.IsDominatingSet S ↔ G.IsDominatingSet (Subtype.val '' S) := by
  refine ⟨fun hS u hu ↦ ?_, fun hS u hu ↦ ?_⟩
  · have hex : ∃ w₀ : V, ¬ G.IsUniversal w₀ := by
      simpa [eq_top_iff_forall_isUniversal] using hG
    obtain ⟨w₀, hw₀⟩ := hex
    let w₀' : G.deleteUniversalVerts.verts :=
      ⟨w₀, (mem_deleteUniversalVerts_verts G w₀).mpr hw₀⟩
    have hSne : S.Nonempty := by
      by_cases hw₀S : w₀' ∈ S
      · exact ⟨w₀', hw₀S⟩
      · obtain ⟨v, hv, _⟩ := hS w₀' hw₀S
        exact ⟨v, hv⟩
    by_cases hu_univ : G.IsUniversal u
    · obtain ⟨v, hv⟩ := hSne
      have huv : u ≠ v.1 := fun heq ↦ hu ⟨v, hv, heq.symm⟩
      exact ⟨v.1, ⟨v, hv, rfl⟩, hu_univ huv⟩
    · let u' : G.deleteUniversalVerts.verts :=
        ⟨u, (mem_deleteUniversalVerts_verts G u).mpr hu_univ⟩
      have hu'S : u' ∉ S := fun hmem ↦ hu ⟨u', hmem, rfl⟩
      obtain ⟨v, hv, hadj⟩ := hS u' hu'S
      exact ⟨v.1, ⟨v, hv, rfl⟩, (deleteUniversalVerts_coe_adj G u' v).mp hadj⟩
  · have hu' : u.1 ∉ Subtype.val '' S := fun ⟨v, hv, heq⟩ ↦
      hu (Subtype.ext heq ▸ hv)
    obtain ⟨w, ⟨v, hv, rfl⟩, hadj⟩ := hS u.1 hu'
    exact ⟨v, hv, (deleteUniversalVerts_coe_adj G u v).mpr hadj⟩

/-- Canonical isomorphism between `G.deleteUniversalVerts.coe` and the subgraph induced on
non-universal vertices. -/
def deleteUniversalVertsCoeIsoInduce (G : SimpleGraph V) :
    G.deleteUniversalVerts.coe ≃g G.induce {v : V | ¬ G.IsUniversal v} where
  toFun v := ⟨v.1, v.2.2⟩
  invFun v := ⟨v.1, ⟨Set.mem_univ v.1, v.2⟩⟩
  map_rel_iff' := by intro a b; rw [induce_adj, deleteUniversalVerts_coe_adj]; rfl

private lemma isCoalition_coe_deleteUniversalVerts_iff {G : SimpleGraph V} (hG : G ≠ ⊤)
    (A B : Set G.deleteUniversalVerts.verts) :
    G.deleteUniversalVerts.coe.IsCoalition A B ↔
      G.IsCoalition (Subtype.val '' A) (Subtype.val '' B) := by
  simp only [isCoalition_iff, Set.disjoint_image_iff Subtype.val_injective,
    ← Set.image_union, isDominatingSet_coe_deleteUniversalVerts_iff hG]

/-- Removing all universal vertices from a non-complete graph `G` reduces `minCoalitionNumber G`
by the number of universal vertices. -/
theorem minCoalitionNumber_eq_deleteUniversalVerts_add [Fintype V] {G : SimpleGraph V}
    [Fintype G.deleteUniversalVerts.verts] (hG : G ≠ ⊤) :
    minCoalitionNumber G =
      minCoalitionNumber G.deleteUniversalVerts.coe + Nat.card G.universalVerts := by
  classical
  let G' := G.deleteUniversalVerts.coe
  let V' := G.deleteUniversalVerts.verts
  let U : Finset V := Finset.univ.filter G.IsUniversal
  have hU_card : Nat.card G.universalVerts = U.card := by
    have hset : G.universalVerts = (U : Set V) := by
      ext v; simp [U, universalVerts]
    simp [hset]
  rw [hU_card]
  let valEmb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let emb : Finset V' ↪ Finset V := (Finset.mapEmbedding valEmb).toEmbedding
  have hemb_apply : ∀ A' : Finset V', emb A' = A'.map valEmb := fun _ ↦ rfl
  have hemb_coe : ∀ A' : Finset V', ((emb A' : Finset V) : Set V) = Subtype.val '' (A' : Set V') :=
    fun A' ↦ by simp [emb, valEmb]
  let singEmb : V ↪ Finset V := ⟨singleton, Finset.singleton_injective⟩
  let S_U : Finset (Finset V) := U.map singEmb
  refine le_antisymm ?_ ?_
  · obtain ⟨σ', hσ'_min, hσ'_card⟩ := exists_isMinMinCoalitionPartition G'
    have hσ' : G'.IsCoalitionPartition σ' := hσ'_min.isCoalitionPartition
    have hdisj_parts : Disjoint (σ'.parts.map emb) S_U := by
      rw [Finset.disjoint_left]
      rintro X hX1 hX2
      rw [Finset.mem_map] at hX1 hX2
      obtain ⟨A', hA', rfl⟩ := hX1
      obtain ⟨u, huU, hu_eq⟩ := hX2
      obtain ⟨x, hxA'⟩ := σ'.nonempty_of_mem_parts hA'
      have hx_mem : x.1 ∈ emb A' := Finset.mem_map.mpr ⟨x, hxA', rfl⟩
      rw [← hu_eq] at hx_mem
      have hxu : x.1 = u := Finset.mem_singleton.mp hx_mem
      have hx_not_univ : ¬ G.IsUniversal x.1 := (mem_deleteUniversalVerts_verts G x.1).mp x.2
      exact hx_not_univ (hxu ▸ (Finset.mem_filter.mp huU).2)
    let σ : Finpartition (Finset.univ : Finset V) := {
      parts := σ'.parts.map emb ∪ S_U
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro X hX Y hY hXY
        dsimp only [Function.onFun, id_eq]
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_map,
          S_U] at hX hY
        rcases hX with ⟨A', hA', rfl⟩ | ⟨u, huU, rfl⟩ <;>
          rcases hY with ⟨B', hB', rfl⟩ | ⟨v, hvU, rfl⟩
        · have hne : A' ≠ B' := fun heq ↦ hXY (congrArg emb heq)
          have hdisjA'B' : Disjoint (A' : Set V') (B' : Set V') :=
            Finset.disjoint_coe.mpr (σ'.disjoint hA' hB' hne)
          have hdisj_set : Disjoint (Subtype.val '' (A' : Set V')) (Subtype.val '' (B' : Set V')) :=
            (Set.disjoint_image_iff Subtype.val_injective).mpr hdisjA'B'
          rw [← hemb_coe A', ← hemb_coe B'] at hdisj_set
          exact Finset.disjoint_coe.mp hdisj_set
        · change Disjoint (emb A') {v}
          rw [Finset.disjoint_singleton_right, hemb_apply, Finset.mem_map]
          rintro ⟨x, _, hxv⟩
          change x.1 = v at hxv
          exact ((mem_deleteUniversalVerts_verts G x.1).mp x.2)
            (hxv ▸ (Finset.mem_filter.mp hvU).2)
        · change Disjoint {u} (emb B')
          rw [Finset.disjoint_singleton_left, hemb_apply, Finset.mem_map]
          rintro ⟨y, _, hyu⟩
          change y.1 = u at hyu
          exact ((mem_deleteUniversalVerts_verts G y.1).mp y.2)
            (hyu ▸ (Finset.mem_filter.mp huU).2)
        · exact Finset.disjoint_singleton.mpr fun heq ↦ hXY (congrArg singEmb heq)
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, Finset.mem_union, Finset.mem_map, S_U, id_eq,
          Finset.mem_univ, iff_true]
        by_cases hxU : x ∈ U
        · exact ⟨{x}, Or.inr ⟨x, hxU, rfl⟩, Finset.mem_singleton_self x⟩
        · have hxV' : x ∈ V' := (mem_deleteUniversalVerts_verts G x).mpr
            (by simpa [U] using hxU)
          obtain ⟨A', hA', hxA'⟩ := σ'.exists_mem (Finset.mem_univ ⟨x, hxV'⟩)
          exact ⟨emb A', Or.inl ⟨A', hA', rfl⟩, Finset.mem_map.mpr ⟨⟨x, hxV'⟩, hxA', rfl⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_union, Finset.mem_map, S_U, not_or]
        refine ⟨fun ⟨A', hA', hAe⟩ ↦ σ'.bot_notMem ?_, fun ⟨u, _, hue⟩ ↦ ?_⟩
        · have hA_empty : A' = ⊥ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
            have : x.1 ∈ (∅ : Finset V) := hAe ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
            exact Finset.notMem_empty _ this
          exact hA_empty ▸ hA'
        · exact Finset.singleton_ne_empty u hue }
    have hσ : G.IsCoalitionPartition σ := by
      refine ⟨fun X hX hnX ↦ ?_, fun X hX hdomX ↦ ?_⟩
      · simp only [σ, Finset.mem_union, Finset.mem_map, S_U] at hX
        rcases hX with ⟨A', hA', rfl⟩ | ⟨u, huU, rfl⟩
        · have hnA' : ¬ G'.IsDominatingSet (A' : Set V') := by
            rwa [isDominatingSet_coe_deleteUniversalVerts_iff hG, ← hemb_coe]
          obtain ⟨B', hB', hcoal⟩ := hσ'.1 A' hA' hnA'
          refine ⟨emb B', Finset.mem_union_left _ (Finset.mem_map.mpr ⟨B', hB', rfl⟩), ?_⟩
          rw [hemb_coe, hemb_coe]
          exact (isCoalition_coe_deleteUniversalVerts_iff hG _ _).mp hcoal
        · exfalso
          apply hnX
          intro w hw
          have hu_univ : G.IsUniversal u := (Finset.mem_filter.mp huU).2
          have huw : u ≠ w := fun heq ↦ hw (by simp [singEmb, heq])
          exact ⟨u, by simp [singEmb], (hu_univ huw).symm⟩
      · simp only [σ, Finset.mem_union, Finset.mem_map, S_U] at hX
        rcases hX with ⟨A', hA', rfl⟩ | ⟨u, _, rfl⟩
        · have hdomA' : G'.IsDominatingSet (A' : Set V') := by
            rw [isDominatingSet_coe_deleteUniversalVerts_iff hG, ← hemb_coe]
            exact hdomX
          have hcard1 := hσ'.2 A' hA' hdomA'
          simpa [emb] using hcard1
        · simp [singEmb]
    have hle := minCoalitionNumber_le_card_parts hσ
    have hcard_σ : σ.parts.card = minCoalitionNumber G' + U.card := by
      change (σ'.parts.map emb ∪ S_U).card = minCoalitionNumber G' + U.card
      rw [Finset.card_union_of_disjoint hdisj_parts, Finset.card_map, Finset.card_map, hσ'_card]
    dsimp [G'] at hle hcard_σ
    omega
  · obtain ⟨π, hπ_min, hπ_card⟩ := exists_isMinMinCoalitionPartition G
    have hπ : G.IsCoalitionPartition π := hπ_min.isCoalitionPartition
    have hSU_sub : S_U ⊆ π.parts := by
      intro X hX
      rw [Finset.mem_map] at hX
      obtain ⟨u, huU, rfl⟩ := hX
      exact singleton_mem_of_isUniversal hπ (Finset.mem_filter.mp huU).2
    have hmem_V' : ∀ A ∈ π.parts \ S_U, ∀ x ∈ A, x ∈ V' := by
      intro A hA x hxA
      rw [mem_deleteUniversalVerts_verts]
      intro hx_univ
      have hx_sing : ({x} : Finset V) ∈ S_U :=
        Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_univ⟩, rfl⟩
      have hA_eq : A = {x} := π.eq_of_mem_parts (Finset.mem_sdiff.mp hA).1 (hSU_sub hx_sing)
        hxA (Finset.mem_singleton_self x)
      exact (Finset.mem_sdiff.mp hA).2 (hA_eq ▸ hx_sing)
    have hin_range : ∀ A ∈ π.parts \ S_U, ∃ A' : Finset V', emb A' = A := by
      intro A hA
      refine ⟨A.subtype (· ∈ V'), ?_⟩
      ext x
      simp only [hemb_apply, Finset.mem_map, Finset.mem_subtype, valEmb,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hyA, hyx⟩ ↦ hyx ▸ hyA,
        fun hxA ↦ ⟨⟨x, hmem_V' A hA x hxA⟩, hxA, rfl⟩⟩
    let parts' : Finset (Finset V') := (π.parts \ S_U).preimage emb emb.injective.injOn
    have hmem_parts' : ∀ A' : Finset V', A' ∈ parts' ↔ emb A' ∈ π.parts \ S_U := fun A' ↦
      Finset.mem_preimage
    let π' : Finpartition (Finset.univ : Finset V') := {
      parts := parts'
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro A' hA' B' hB' hAB'
        dsimp only [Function.onFun, id_eq]
        have h1 : emb A' ∈ π.parts := (Finset.mem_sdiff.mp ((hmem_parts' A').mp hA')).1
        have h2 : emb B' ∈ π.parts := (Finset.mem_sdiff.mp ((hmem_parts' B').mp hB')).1
        have hne : emb A' ≠ emb B' := fun heq ↦ hAB' (emb.injective heq)
        have hdisj : Disjoint (emb A' : Set V) (emb B' : Set V) :=
          Finset.disjoint_coe.mpr (π.disjoint h1 h2 hne)
        rw [hemb_coe A', hemb_coe B', Set.disjoint_image_iff Subtype.val_injective] at hdisj
        exact Finset.disjoint_coe.mp hdisj
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
        obtain ⟨A, hAπ, hxA⟩ := π.exists_mem (Finset.mem_univ x.1)
        have hA_not_SU : A ∉ S_U := by
          intro hASU
          rw [Finset.mem_map] at hASU
          obtain ⟨u, huU, rfl⟩ := hASU
          have hxu : x.1 = u := Finset.mem_singleton.mp hxA
          exact ((mem_deleteUniversalVerts_verts G x.1).mp x.2)
            (hxu ▸ (Finset.mem_filter.mp huU).2)
        obtain ⟨A', hA'_eq⟩ := hin_range A (Finset.mem_sdiff.mpr ⟨hAπ, hA_not_SU⟩)
        refine ⟨A', (hmem_parts' A').mpr (hA'_eq ▸ Finset.mem_sdiff.mpr ⟨hAπ, hA_not_SU⟩), ?_⟩
        rw [← hA'_eq, hemb_apply, Finset.mem_map] at hxA
        obtain ⟨y, hyA', hyx⟩ := hxA
        exact Subtype.ext hyx ▸ hyA'
      bot_notMem := by
        rw [hmem_parts']
        intro hmem
        have hempty : emb ⊥ = ⊥ := by simp [emb]
        exact π.bot_notMem (hempty ▸ (Finset.mem_sdiff.mp hmem).1) }
    have hπ' : G'.IsCoalitionPartition π' := by
      refine ⟨fun A' hA' hnA' ↦ ?_, fun A' hA' hdomA' ↦ ?_⟩
      · have hA_sdiff : emb A' ∈ π.parts \ S_U := (hmem_parts' A').mp hA'
        have hnA : ¬ G.IsDominatingSet ((emb A' : Finset V) : Set V) := by
          rw [hemb_coe, ← isDominatingSet_coe_deleteUniversalVerts_iff hG]
          exact hnA'
        obtain ⟨B, hBπ, hcoal⟩ := hπ.1 (emb A') (Finset.mem_sdiff.mp hA_sdiff).1 hnA
        have hB_not_SU : B ∉ S_U := by
          intro hBSU
          rw [Finset.mem_map] at hBSU
          obtain ⟨u, huU, rfl⟩ := hBSU
          apply hcoal.not_isDominatingSet_right
          intro w hw
          have huw : u ≠ w := fun heq ↦ hw (by simp [singEmb, heq])
          exact ⟨u, by simp [singEmb], ((Finset.mem_filter.mp huU).2 huw).symm⟩
        obtain ⟨B', rfl⟩ := hin_range B (Finset.mem_sdiff.mpr ⟨hBπ, hB_not_SU⟩)
        refine ⟨B', (hmem_parts' B').mpr (Finset.mem_sdiff.mpr ⟨hBπ, hB_not_SU⟩), ?_⟩
        rw [isCoalition_coe_deleteUniversalVerts_iff hG, ← hemb_coe, ← hemb_coe]
        exact hcoal
      · have hA_sdiff : emb A' ∈ π.parts \ S_U := (hmem_parts' A').mp hA'
        have hdomA : G.IsDominatingSet ((emb A' : Finset V) : Set V) := by
          rw [hemb_coe, ← isDominatingSet_coe_deleteUniversalVerts_iff hG]
          exact hdomA'
        have hcard1 := hπ.2 (emb A') (Finset.mem_sdiff.mp hA_sdiff).1 hdomA
        simpa [emb] using hcard1
    have hle := minCoalitionNumber_le_card_parts hπ'
    have hcard_parts' : π'.parts.card = (π.parts \ S_U).card := by
      change ((π.parts \ S_U).preimage emb emb.injective.injOn).card = (π.parts \ S_U).card
      rw [Finset.card_preimage, Finset.filter_true_of_mem]
      intro A hA
      obtain ⟨A', rfl⟩ := hin_range A hA
      exact ⟨A', rfl⟩
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hSU_sub
    have hcard_SU : S_U.card = U.card := Finset.card_map _
    dsimp [G'] at hle
    omega

/-- Removing all universal vertices from a non-complete graph `G` reduces `minCoalitionNumber G`
by `(Finset.univ.filter G.IsUniversal).card`. -/
theorem minCoalitionNumber_eq_induce_nonUniversal_add [Fintype V]
    {G : SimpleGraph V} [DecidablePred G.IsUniversal] (hG : G ≠ ⊤) :
    minCoalitionNumber G =
      minCoalitionNumber (G.induce {v : V | ¬ G.IsUniversal v}) +
        (Finset.univ.filter G.IsUniversal).card := by
  classical
  have h1 := minCoalitionNumber_eq_deleteUniversalVerts_add hG
  have hiso : minCoalitionNumber G.deleteUniversalVerts.coe =
      minCoalitionNumber (G.induce {v : V | ¬ G.IsUniversal v}) :=
    Iso.minCoalitionNumber_eq (deleteUniversalVertsCoeIsoInduce G)
  have hcard : Nat.card G.universalVerts = (Finset.univ.filter G.IsUniversal).card := by
    have hset : G.universalVerts = ((Finset.univ.filter G.IsUniversal : Finset V) : Set V) := by
      ext v; simp [universalVerts]
    simp [hset]
  rw [h1, hiso, hcard]

end UniversalVerts

/-! ### Basic Bounds and Small Evaluations -/

section BoundsAndSmallValues

variable {V : Type*}

/-- Every graph of order at least `2` has minmin coalition number at least `2`. -/
theorem two_le_minCoalitionNumber [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : 2 ≤ minCoalitionNumber G := by
  classical
  obtain ⟨π, hπ, hcard⟩ := exists_isMinMinCoalitionPartition G
  rw [← hcard]
  exact G.two_le_card_parts_of_isCoalitionPartition hV hπ.isCoalitionPartition

@[simp]
lemma minCoalitionNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    minCoalitionNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((minCoalitionNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[simp]
lemma minCoalitionNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    minCoalitionNumber G = 1 := by
  classical
  refine le_antisymm ((minCoalitionNumber_le_card G).trans_eq Fintype.card_unique) ?_
  obtain ⟨π, hπ, hcard⟩ := exists_isMinMinCoalitionPartition G
  rw [← hcard]
  have hne : (Finset.univ : Finset V) ≠ ∅ := Finset.univ_nonempty.ne_empty
  exact Finset.card_pos.mpr (π.parts_nonempty hne)

@[simp]
lemma minCoalitionNumber_top [Fintype V] :
    minCoalitionNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  classical
  refine le_antisymm (minCoalitionNumber_le_card (⊤ : SimpleGraph V)) ?_
  obtain ⟨π, hπ, hcard⟩ := exists_isMinMinCoalitionPartition (⊤ : SimpleGraph V)
  rw [← hcard]
  have hsub : (Finset.univ.map ⟨singleton, Finset.singleton_injective⟩) ⊆ π.parts := by
    intro X hX
    rw [Finset.mem_map] at hX
    obtain ⟨u, _, rfl⟩ := hX
    exact singleton_mem_of_isUniversal hπ.isCoalitionPartition IsUniversal.top
  simpa using Finset.card_le_card hsub

end BoundsAndSmallValues

end Papers.arxiv_2307_01222
