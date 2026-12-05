module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Finite matchability under the
   matroidal Hall's condition", arXiv:2305.12803, https://arxiv.org/abs/2305.12803, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.006. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12803.Prelims

/-!
# Negligible Sets and Stable Sets

This module formalizes Section 3.1 (negligible sets, reduction and iteration of negligible sets,
existence of maximal negligible sets, stable sets, chain unions, and merging of stable sets) of
Attila Joó, "Finite matchability under the matroidal Hall's condition" (`arXiv:2305.12803`), in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_12803.IsNegligible`: `(M, N)`-negligible sets `G ⊆ M.E`, with loop-free
  characterization `Papers.arxiv_2305_12803.isNegligible_iff_no_loops`, finite-matchability
  reduction `Papers.arxiv_2305_12803.isFinitelyMatchable_of_isNegligible`, minor iteration
  `Papers.arxiv_2305_12803.isNegligible_union_of_delete_contract`, chain unions
  `Papers.arxiv_2305_12803.isNegligible_sUnion_of_chain`, Zorn maximality
  `Papers.arxiv_2305_12803.exists_maximal_isNegligible`, and positive/negative witnesses on
  `[Nontrivial α]`.
- `Papers.arxiv_2305_12803.IsStable`: `(M, N)`-stable sets, with union characterization
  `Papers.arxiv_2305_12803.isStable_iff_union`, chain unions
  `Papers.arxiv_2305_12803.isStable_sUnion_of_chain`, merging
  `Papers.arxiv_2305_12803.exists_isStable_subset_sUnion_closure`, largest stable set
  `Papers.arxiv_2305_12803.exists_isStable_closure_all`, and positive/negative witnesses on
  `[Nontrivial α]`.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`):
- `\label{def: negli}` (and trivial empty negligible set): `IsNegligible`, `isNegligible_def`,
  `IsNegligible.subset_ground`, `IsNegligible.exists_indep_closure`, `isNegligible_empty`.
- `\label{obs: negliDef}`: `isNegligible_iff_no_loops`.
- `\label{lem: negl the negl}`: `isFinitelyMatchable_of_isNegligible`.
- `\label{lem: negl iterateable}`: `isNegligible_union_of_delete_contract`,
  `not_nonempty_isNegligible_of_maximal`.
- `\label{cor: max negl}` (and chain-union observation): `isNegligible_sUnion_of_chain`,
  `exists_maximal_isNegligible`.
- `\label{def: stable}` (and empty stable set): `IsStable`, `isStable_def`, `IsStable.indep_left`,
  `IsStable.indep_right`, `IsStable.contract_indep_right`, `isStable_iff_union`,
  `IsStable.indep_union_right`, `isStable_empty`.
- `\label{obs: union of stable}`: `isStable_sUnion_of_chain`.
- `\label{lem: merge stable}`: `exists_isStable_subset_sUnion_closure`.
- `\label{cor: largest stable}`: `exists_isStable_closure_all`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2305_12803

private lemma exists_mem_subset_of_finite_sUnion_chain {α : Type*} {𝒞 : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) 𝒞) {F : Set α} (hFfin : F.Finite) (hF : F ⊆ ⋃₀ 𝒞)
    (hFne : F.Nonempty) : ∃ S ∈ 𝒞, F ⊆ S := by
  induction F, hFfin using Set.Finite.induction_on with
  | empty => simp at hFne
  | @insert a s has hsfin ih =>
    obtain ⟨S₁, hS₁, haS₁⟩ := mem_sUnion.mp (hF (mem_insert a s))
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact ⟨S₁, hS₁, insert_subset haS₁ (empty_subset _)⟩
    · obtain ⟨S₂, hS₂, hsS₂⟩ := ih (subset_trans (subset_insert a s) hF) hsne
      obtain h12 | h21 := hchain.total hS₁ hS₂
      · exact ⟨S₂, hS₂, insert_subset (h12 haS₁) hsS₂⟩
      · exact ⟨S₁, hS₁, insert_subset haS₁ (hsS₂.trans h21)⟩

/-! ### 1. Negligible Sets -/

section Negligible

variable {α : Type*} {M N : Matroid α} {G G' X Y : Set α}

/-- A set `G ⊆ M.E` is `(M, N)`-negligible if for all finite `X ⊆ G` and `Y ⊆ M.E \ G`, there is
an `(M ／ Y)`-independent set `I` that `N`-spans `X`. -/
def IsNegligible (M N : Matroid α) (G : Set α) : Prop :=
  G ⊆ M.E ∧
    ∀ X ⊆ G, X.Finite → ∀ Y ⊆ M.E \ G, Y.Finite → ∃ I, (M ／ Y).Indep I ∧ X ⊆ N.closure I

/-- Definitional expansion of `IsNegligible`. -/
lemma isNegligible_def (M N : Matroid α) (G : Set α) :
    IsNegligible M N G ↔
      G ⊆ M.E ∧
        ∀ X ⊆ G, X.Finite → ∀ Y ⊆ M.E \ G, Y.Finite → ∃ I, (M ／ Y).Indep I ∧ X ⊆ N.closure I :=
  Iff.rfl

/-- Every `(M, N)`-negligible set is contained in `M.E`. -/
lemma IsNegligible.subset_ground (h : IsNegligible M N G) : G ⊆ M.E := h.1

/-- Witness extraction from `IsNegligible`. -/
lemma IsNegligible.exists_indep_closure (h : IsNegligible M N G) (hXG : X ⊆ G) (hXfin : X.Finite)
    (hYM : Y ⊆ M.E \ G) (hYfin : Y.Finite) : ∃ I, (M ／ Y).Indep I ∧ X ⊆ N.closure I :=
  h.2 X hXG hXfin Y hYM hYfin

/-- The empty set is always `(M, N)`-negligible (the trivial negligible set). -/
@[simp, grind .]
theorem isNegligible_empty (M N : Matroid α) : IsNegligible M N ∅ :=
  ⟨empty_subset _, fun X hX _ Y _ _ ↦
    ⟨∅, (M ／ Y).empty_indep, by rw [subset_empty_iff.mp hX]; exact empty_subset _⟩⟩

/-- Positive non-vacuity witness on `[Nontrivial α]`: there exist distinct finitary matroids
`M ≠ N` on a common ground set admitting a nonempty proper `(M, N)`-negligible set. -/
theorem exists_isNegligible_nonempty (α : Type*) [Nontrivial α] :
    ∃ (M N : Matroid α) (G : Set α),
      M.Finitary ∧ N.Finitary ∧ M.E = N.E ∧ M ≠ N ∧ G.Nonempty ∧ G ⊂ M.E ∧ IsNegligible M N G := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := freeOn E
  let N : Matroid α := unifOn E 1
  let G : Set α := {a}
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  have hne : M ≠ N := by
    intro heq
    have hEind : M.Indep E := freeOn_indep Subset.rfl
    rw [heq, unifOn_indep_iff, h2] at hEind
    exact absurd (Nat.cast_le (α := ℕ∞).mp hEind.2) (by decide)
  have hGE : G ⊂ M.E := by
    refine ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr (mem_insert a {b}), fun heq ↦ ?_⟩
    have hbG : b ∈ G := heq.symm ▸ mem_insert_of_mem a rfl
    exact hab.symm (mem_singleton_iff.mp hbG)
  refine ⟨M, N, G, inferInstance, inferInstance, rfl, hne, ⟨a, rfl⟩, hGE, hGE.subset, ?_⟩
  intro X hXG _ Y hYM _
  have hYE : Y ⊆ E := hYM.trans sdiff_subset
  have hYM_indep : M.Indep Y := freeOn_indep hYE
  have hdisj : Disjoint X Y :=
    disjoint_left.2 fun x hxX hxY ↦ (hYM hxY).2 (hXG hxX)
  have hXY_indep : M.Indep (X ∪ Y) := freeOn_indep (union_subset (hXG.trans hGE.subset) hYE)
  have hXN : X ⊆ N.E := hXG.trans hGE.subset
  exact ⟨X, hYM_indep.contract_indep_iff.mpr ⟨hdisj, hXY_indep⟩, N.subset_closure X hXN⟩

/-- Negative witness on `[Nontrivial α]`: there exist finitary matroids `M, N` on a nonempty
common ground set and a nonempty `G ⊆ M.E` that is not `(M, N)`-negligible. -/
theorem exists_not_isNegligible (α : Type*) [Nontrivial α] :
    ∃ (M N : Matroid α) (G : Set α),
      M.Finitary ∧ N.Finitary ∧ M.E = N.E ∧ G.Nonempty ∧ G ⊆ M.E ∧ ¬ IsNegligible M N G := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := unifOn E 1
  let N : Matroid α := freeOn E
  let G : Set α := {a}
  have hGM : G ⊆ M.E := singleton_subset_iff.mpr (mem_insert a {b})
  refine ⟨M, N, G, inferInstance, inferInstance, rfl, ⟨a, rfl⟩, hGM, fun hnegl ↦ ?_⟩
  have hbY : ({b} : Set α) ⊆ M.E \ G := by
    rw [singleton_subset_iff, mem_sdiff]
    exact ⟨mem_insert_of_mem a rfl, fun hba ↦ hab.symm (mem_singleton_iff.mp hba)⟩
  obtain ⟨I, hIM, haI⟩ :=
    hnegl.exists_indep_closure Subset.rfl (finite_singleton a) hbY (finite_singleton b)
  have hbM : M.Indep {b} := by
    rw [unifOn_indep_iff, encard_singleton]
    exact ⟨hbY.trans sdiff_subset, le_rfl⟩
  obtain ⟨hdisj, hIb⟩ := hbM.contract_indep_iff.1 hIM
  have hbI : b ∉ I := fun hb ↦ hdisj.notMem_of_mem_left hb rfl
  have hcard : (insert b I).encard ≤ ((1 : ℕ) : ℕ∞) := by
    have hcard' := (unifOn_indep_iff.mp hIb).2
    simpa [union_singleton] using hcard'
  rcases I.eq_empty_or_nonempty with rfl | ⟨x, hxI⟩
  · rw [freeOn_closure_eq, empty_inter, subset_empty_iff] at haI
    exact singleton_ne_empty a haI
  · have hbx : b ≠ x := fun heq ↦ hbI (heq ▸ hxI)
    have h2 : ({b, x} : Set α).encard = ((2 : ℕ) : ℕ∞) := encard_pair hbx
    have hsub : {b, x} ⊆ insert b I := pair_subset (mem_insert _ _) (mem_insert_of_mem _ hxI)
    have hle : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := h2 ▸ (encard_mono hsub).trans hcard
    exact absurd (Nat.cast_le (α := ℕ∞).mp hle) (by decide)

/-- To verify `IsNegligible M N G`, it suffices to check `X ⊆ G` containing no `N`-loops and
`Y ⊆ M.E \ G` containing no `M`-loops. -/
theorem isNegligible_iff_no_loops :
    IsNegligible M N G ↔
      G ⊆ M.E ∧
        ∀ X ⊆ G, X.Finite → (∀ x ∈ X, ¬ N.IsLoop x) →
        ∀ Y ⊆ M.E \ G, Y.Finite → (∀ y ∈ Y, ¬ M.IsLoop y) →
          ∃ I, (M ／ Y).Indep I ∧ X ⊆ N.closure I := by
  refine ⟨fun h ↦ ⟨h.subset_ground, fun X hXG hXfin _ Y hYM hYfin _ ↦
    h.exists_indep_closure hXG hXfin hYM hYfin⟩,
    fun ⟨hGE, h⟩ ↦ ⟨hGE, fun X hXG hXfin Y hYM hYfin ↦ ?_⟩⟩
  let X' : Set α := {x ∈ X | ¬ N.IsLoop x}
  let Y' : Set α := {y ∈ Y | ¬ M.IsLoop y}
  have hX'sub : X' ⊆ G := (sep_subset X _).trans hXG
  have hX'fin : X'.Finite := hXfin.subset (sep_subset X _)
  have hX'nl : ∀ x ∈ X', ¬ N.IsLoop x := fun _ hx ↦ hx.2
  have hY'sub : Y' ⊆ M.E \ G := (sep_subset Y _).trans hYM
  have hY'fin : Y'.Finite := hYfin.subset (sep_subset Y _)
  have hY'nl : ∀ y ∈ Y', ¬ M.IsLoop y := fun _ hy ↦ hy.2
  obtain ⟨I, hIY', hXI⟩ := h X' hX'sub hX'fin hX'nl Y' hY'sub hY'fin hY'nl
  refine ⟨I, ?_, ?_⟩
  · have hY_loops : Y \ Y' ⊆ M.loops := by
      intro y ⟨hyY, hyY'⟩
      by_contra hy_nloop
      exact hyY' ⟨hyY, hy_nloop⟩
    have hY_con_loops : Y \ Y' ⊆ (M ／ Y').loops := by
      rw [contract_loops_eq]
      intro y hy
      exact ⟨M.closure_mono (empty_subset Y') (hY_loops hy), hy.2⟩
    have hMY_eq : M ／ Y = (M ／ Y') ＼ (Y \ Y') := by
      rw [← contract_eq_delete_of_subset_loops hY_con_loops, contract_contract,
        union_sdiff_cancel (sep_subset Y _)]
    have hdisj : Disjoint I (Y \ Y') := hIY'.of_contract.disjoint_loops.mono_right hY_loops
    rw [hMY_eq, delete_indep_iff]
    exact ⟨hIY', hdisj⟩
  · intro x hxX
    by_cases hloop : N.IsLoop x
    · exact hloop.mem_closure I
    · exact hXI ⟨hxX, hloop⟩

/-- Reduction of finite matchability by a negligible set: if `G` is `(M, N)`-negligible and
`(M ＼ G, N ／ G)` is finitely matchable, then `(M, N)` is finitely matchable. -/
theorem isFinitelyMatchable_of_isNegligible [N.Finitary] (hE : M.E = N.E)
    (hG : IsNegligible M N G) (hfm : IsFinitelyMatchable (M ＼ G) (N ／ G)) :
    IsFinitelyMatchable M N := by
  intro F hFN hFfin
  have hF'N : F \ G ⊆ (N ／ G).E := by
    rw [contract_ground]
    exact sdiff_subset_sdiff_left hFN
  obtain ⟨I₀, hI₀M, hI₀fin, hF'cl⟩ := hfm.exists_finite_indep hF'N hFfin.sdiff
  rw [contract_closure_eq] at hF'cl
  obtain ⟨J, hJI₀G, hJfin, -, hF'J⟩ :=
    exists_subset_finite_closure_of_subset_closure hFfin.sdiff (hF'cl.trans sdiff_subset)
  let G₀ : Set α := J ∩ G
  have hG₀G : G₀ ⊆ G := inter_subset_right
  have hG₀fin : G₀.Finite := hJfin.inter_of_left G
  have hJsub : J ⊆ I₀ ∪ G₀ := fun x hxJ ↦
    (hJI₀G hxJ).elim Or.inl (fun hxG ↦ Or.inr ⟨hxJ, hxG⟩)
  have hF'cl' : F \ G ⊆ N.closure (I₀ ∪ G₀) := hF'J.trans (N.closure_mono hJsub)
  have hI₀M_ground : I₀ ⊆ M.E \ G := by simpa [delete_ground] using hI₀M.subset_ground
  obtain ⟨I₁, hI₁M, hXcl⟩ := hG.exists_indep_closure (union_subset hG₀G inter_subset_right)
    (hG₀fin.union (hFfin.inter_of_left G)) hI₀M_ground hI₀fin
  refine ⟨I₀ ∪ I₁, ?_, ?_⟩
  · have hM_ind := (hI₀M.of_delete.contract_indep_iff.1 hI₁M).2
    rwa [union_comm]
  · have hI₀N : I₀ ⊆ N.E := hI₀M_ground.trans (sdiff_subset.trans hE.subset)
    have hI₀_cl : I₀ ⊆ N.closure (I₀ ∪ I₁) :=
      N.subset_closure_of_subset' subset_union_left hI₀N
    have hX_cl : G₀ ∪ (F ∩ G) ⊆ N.closure (I₀ ∪ I₁) :=
      hXcl.trans (N.closure_mono subset_union_right)
    have hI₀G₀_cl : N.closure (I₀ ∪ G₀) ⊆ N.closure (I₀ ∪ I₁) :=
      closure_subset_closure_of_subset_closure
        (union_subset hI₀_cl (subset_union_left.trans hX_cl))
    rw [← sdiff_union_inter F G]
    exact union_subset (hF'cl'.trans hI₀G₀_cl) (subset_union_right.trans hX_cl)

/-- Iterating negligible sets: if `G` is `(M, N)`-negligible and `G'` is
`(M ＼ G, N ／ G)`-negligible, then `G ∪ G'` is `(M, N)`-negligible. -/
theorem isNegligible_union_of_delete_contract [N.Finitary] (hE : M.E = N.E)
    (hG : IsNegligible M N G) (hG' : IsNegligible (M ＼ G) (N ／ G) G') :
    IsNegligible M N (G ∪ G') := by
  refine ⟨union_subset hG.subset_ground (hG'.subset_ground.trans (M.delete_subset_ground G)), ?_⟩
  intro X hXGG' hXfin Y hYM hYfin
  have hXG' : X \ G ⊆ G' := fun x ⟨hxX, hxG⟩ ↦ (hXGG' hxX).elim (fun h ↦ (hxG h).elim) id
  have hY_del : Y ⊆ (M ＼ G).E \ G' := by
    rw [delete_ground, Set.sdiff_sdiff]
    exact hYM
  obtain ⟨I₀', hI₀'M, hX'cl⟩ := hG'.exists_indep_closure hXG' hXfin.sdiff hY_del hYfin
  obtain ⟨I', hI'I₀', hI'fin, -, hX'I'⟩ :=
    exists_subset_finite_closure_of_subset_closure hXfin.sdiff hX'cl
  have hI'M : ((M ＼ G) ／ Y).Indep I' := hI₀'M.subset hI'I₀'
  rw [contract_closure_eq] at hX'I'
  obtain ⟨J, hJI'G, hJfin, -, hX'J⟩ :=
    exists_subset_finite_closure_of_subset_closure hXfin.sdiff (hX'I'.trans sdiff_subset)
  let G₀ : Set α := J ∩ G
  have hG₀G : G₀ ⊆ G := inter_subset_right
  have hG₀fin : G₀.Finite := hJfin.inter_of_left G
  have hJsub : J ⊆ I' ∪ G₀ := fun x hxJ ↦
    (hJI'G hxJ).elim Or.inl (fun hxG ↦ Or.inr ⟨hxJ, hxG⟩)
  have hX'cl' : X \ G ⊆ N.closure (I' ∪ G₀) := hX'J.trans (N.closure_mono hJsub)
  have hI'_ground : I' ⊆ (M.E \ G) \ Y := by
    simpa [contract_ground, delete_ground] using hI'M.subset_ground
  have hYI'_ground : Y ∪ I' ⊆ M.E \ G :=
    union_subset (hYM.trans (sdiff_subset_sdiff_right subset_union_left))
      (hI'_ground.trans sdiff_subset)
  obtain ⟨I, hIM, hXGcl⟩ := hG.exists_indep_closure (union_subset hG₀G inter_subset_right)
    (hG₀fin.union (hXfin.inter_of_left G)) hYI'_ground (hYfin.union hI'fin)
  have hYG : Disjoint Y G :=
    disjoint_left.2 fun y hyY hyG ↦ (hYM hyY).2 (Or.inl hyG)
  have hI'MY : (M ／ Y).Indep I' := by
    rw [← M.contract_delete_comm hYG] at hI'M
    exact hI'M.of_delete
  rw [← M.contract_contract Y I'] at hIM
  refine ⟨I ∪ I', (hI'MY.contract_indep_iff.1 hIM).2, ?_⟩
  have hI'N : I' ⊆ N.E :=
    (hI'_ground.trans (sdiff_subset.trans sdiff_subset)).trans hE.subset
  have hI'_cl : I' ⊆ N.closure (I ∪ I') :=
    N.subset_closure_of_subset' subset_union_right hI'N
  have hX_cl : G₀ ∪ (X ∩ G) ⊆ N.closure (I ∪ I') :=
    hXGcl.trans (N.closure_mono subset_union_left)
  have hI'G₀_cl : N.closure (I' ∪ G₀) ⊆ N.closure (I ∪ I') :=
    closure_subset_closure_of_subset_closure
      (union_subset hI'_cl (subset_union_left.trans hX_cl))
  rw [← sdiff_union_inter X G]
  exact union_subset (hX'cl'.trans hI'G₀_cl) (subset_union_right.trans hX_cl)

/-- If `G` is a maximal `(M, N)`-negligible set, then `(M ＼ G, N ／ G)` has no nonempty
negligible set. -/
theorem not_nonempty_isNegligible_of_maximal [N.Finitary] (hE : M.E = N.E)
    (hG : Maximal (IsNegligible M N) G) (hG' : IsNegligible (M ＼ G) (N ／ G) G') : G' = ∅ := by
  have hGG' := isNegligible_union_of_delete_contract hE hG.prop hG'
  have hsub : G' ⊆ G := (hG.eq_of_superset hGG' subset_union_left) ▸ subset_union_right
  have hdisj : Disjoint G' G := by
    have hground : G' ⊆ M.E \ G := by simpa [delete_ground] using hG'.subset_ground
    exact disjoint_of_subset_left hground disjoint_sdiff_left
  exact disjoint_self.mp (hdisj.mono_right hsub)

/-- The union of a `⊆`-chain of `(M, N)`-negligible sets is `(M, N)`-negligible. -/
theorem isNegligible_sUnion_of_chain {𝒞 : Set (Set α)} (hchain : IsChain (· ⊆ ·) 𝒞)
    (hnegl : ∀ G ∈ 𝒞, IsNegligible M N G) : IsNegligible M N (⋃₀ 𝒞) := by
  refine ⟨sUnion_subset fun G hG ↦ (hnegl G hG).subset_ground, ?_⟩
  intro X hX hXfin Y hYM _
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨∅, (M ／ Y).empty_indep, empty_subset _⟩
  · obtain ⟨G, hG𝒞, hXG⟩ := exists_mem_subset_of_finite_sUnion_chain hchain hXfin hX hXne
    have hYG : Y ⊆ M.E \ G :=
      hYM.trans (sdiff_subset_sdiff_right (subset_sUnion_of_mem hG𝒞))
    exact (hnegl G hG𝒞).exists_indep_closure hXG hXfin hYG ‹Y.Finite›

/-- Every ordered pair of matroids admits a `⊆`-maximal negligible set. -/
theorem exists_maximal_isNegligible (M N : Matroid α) : ∃ G, Maximal (IsNegligible M N) G :=
  zorn_subset {G | IsNegligible M N G} fun 𝒞 h𝒞 hchain ↦
    ⟨⋃₀ 𝒞, isNegligible_sUnion_of_chain hchain (fun _ hG ↦ h𝒞 hG),
      fun _ ↦ subset_sUnion_of_mem⟩

end Negligible

/-! ### 2. Stable Sets -/

section Stable

variable {α : Type*} {M N : Matroid α} {I J : Set α}

/-- A common independent set `I` of `M` and `N` is `(M, N)`-stable if every set independent in both
`M ／ I` and `N` is also independent in `N ／ I`. -/
def IsStable (M N : Matroid α) (I : Set α) : Prop :=
  M.Indep I ∧ N.Indep I ∧ ∀ J, (M ／ I).Indep J → N.Indep J → (N ／ I).Indep J

/-- Definitional expansion of `IsStable`. -/
lemma isStable_def (M N : Matroid α) (I : Set α) :
    IsStable M N I ↔
      M.Indep I ∧ N.Indep I ∧ ∀ J, (M ／ I).Indep J → N.Indep J → (N ／ I).Indep J :=
  Iff.rfl

/-- An `(M, N)`-stable set is independent in `M`. -/
lemma IsStable.indep_left (h : IsStable M N I) : M.Indep I := h.1

/-- An `(M, N)`-stable set is independent in `N`. -/
lemma IsStable.indep_right (h : IsStable M N I) : N.Indep I := h.2.1

/-- An `(M, N)`-stable set is contained in `M.E`. -/
lemma IsStable.subset_ground_left (h : IsStable M N I) : I ⊆ M.E := h.indep_left.subset_ground

/-- An `(M, N)`-stable set is contained in `N.E`. -/
lemma IsStable.subset_ground_right (h : IsStable M N I) : I ⊆ N.E := h.indep_right.subset_ground

/-- Elimination lemma for `IsStable`: if `J` is `(M ／ I)`-independent and `N`-independent, then
`J` is `(N ／ I)`-independent. -/
lemma IsStable.contract_indep_right (h : IsStable M N I) (hJM : (M ／ I).Indep J)
    (hJN : N.Indep J) : (N ／ I).Indep J :=
  h.2.2 J hJM hJN

/-- Disjoint-union characterization of `IsStable`: `I` is `(M, N)`-stable iff `I` is a common
independent set and for every `N`-independent `J` disjoint from `I`, `M`-independence of `I ∪ J`
implies `N`-independence of `I ∪ J`. -/
theorem isStable_iff_union :
    IsStable M N I ↔
      M.Indep I ∧ N.Indep I ∧
        ∀ J, Disjoint I J → M.Indep (I ∪ J) → N.Indep J → N.Indep (I ∪ J) := by
  refine ⟨fun h ↦ ⟨h.indep_left, h.indep_right, fun J hdisj hMIJ hNJ ↦ ?_⟩,
    fun ⟨hIM, hIN, h⟩ ↦ ⟨hIM, hIN, fun J hJM hJN ↦ ?_⟩⟩
  · have hJM : (M ／ I).Indep J :=
      h.indep_left.contract_indep_iff.2 ⟨hdisj.symm, union_comm I J ▸ hMIJ⟩
    have hJN : (N ／ I).Indep J := h.contract_indep_right hJM hNJ
    rw [union_comm]
    exact (h.indep_right.contract_indep_iff.1 hJN).2
  · obtain ⟨hdisj, hMJI⟩ := hIM.contract_indep_iff.1 hJM
    refine hIN.contract_indep_iff.2 ⟨hdisj, ?_⟩
    rw [union_comm]
    exact h J hdisj.symm (union_comm J I ▸ hMJI) hJN

/-- If `I` is `(M, N)`-stable, `M.Indep (I ∪ J)`, and `N.Indep J`, then `N.Indep (I ∪ J)`. -/
lemma IsStable.indep_union_right (h : IsStable M N I) (hMIJ : M.Indep (I ∪ J))
    (hNJ : N.Indep J) : N.Indep (I ∪ J) := by
  rw [← union_sdiff_self] at hMIJ ⊢
  exact (isStable_iff_union.1 h).2.2 (J \ I) disjoint_sdiff_self_right hMIJ (hNJ.sdiff I)

/-- The empty set is always `(M, N)`-stable. -/
@[simp, grind .]
theorem isStable_empty (M N : Matroid α) : IsStable M N ∅ :=
  ⟨M.empty_indep, N.empty_indep, fun _ hM hN ↦ by simpa [contract_empty] using hN⟩

/-- Positive non-vacuity witness on `[Nontrivial α]`: there exist distinct finitary matroids
`M ≠ N` on a common ground set admitting a nonempty `(M, N)`-stable set. -/
theorem exists_isStable_nonempty (α : Type*) [Nontrivial α] :
    ∃ (M N : Matroid α) (I : Set α),
      M.Finitary ∧ N.Finitary ∧ M.E = N.E ∧ M ≠ N ∧ I.Nonempty ∧ IsStable M N I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := unifOn E 1
  let N : Matroid α := freeOn E
  let I : Set α := {a}
  have h2 : E.encard = ((2 : ℕ) : ℕ∞) := by simpa [E] using encard_pair hab
  have hne : M ≠ N := by
    intro heq
    have hEind : N.Indep E := freeOn_indep Subset.rfl
    rw [← heq, unifOn_indep_iff, h2] at hEind
    exact absurd (Nat.cast_le (α := ℕ∞).mp hEind.2) (by decide)
  have haE : I ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have hIM : M.Indep I := (unifOn_indep_iff.mpr ⟨haE, by simp [I]⟩)
  have hIN : N.Indep I := freeOn_indep haE
  refine ⟨M, N, I, inferInstance, inferInstance, rfl, hne, ⟨a, rfl⟩,
    isStable_iff_union.mpr ⟨hIM, hIN, fun J _ hMIJ _ ↦ freeOn_indep hMIJ.subset_ground⟩⟩

/-- Negative witness on `[Nontrivial α]`: there exist finitary matroids `M, N` on a common ground
set and a nonempty common independent set `I` that is not `(M, N)`-stable. -/
theorem exists_not_isStable (α : Type*) [Nontrivial α] :
    ∃ (M N : Matroid α) (I : Set α),
      M.Finitary ∧ N.Finitary ∧ M.E = N.E ∧ M.Indep I ∧ N.Indep I ∧ I.Nonempty ∧
        ¬ IsStable M N I := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M : Matroid α := freeOn E
  let N : Matroid α := unifOn E 1
  let I : Set α := {a}
  have haE : I ⊆ E := singleton_subset_iff.mpr (mem_insert a {b})
  have hbE : ({b} : Set α) ⊆ E := singleton_subset_iff.mpr (mem_insert_of_mem a rfl)
  have hIM : M.Indep I := freeOn_indep haE
  have hIN : N.Indep I := unifOn_indep_iff.mpr ⟨haE, by simp [I]⟩
  refine ⟨M, N, I, inferInstance, inferInstance, rfl, hIM, hIN, ⟨a, rfl⟩, fun hstab ↦ ?_⟩
  have hdisj : Disjoint I {b} := disjoint_singleton.mpr hab
  have hMIb : M.Indep (I ∪ {b}) := freeOn_indep (union_subset haE hbE)
  have hNb : N.Indep {b} := unifOn_indep_iff.mpr ⟨hbE, by simp⟩
  have hNIb : N.Indep (I ∪ {b}) := (isStable_iff_union.1 hstab).2.2 {b} hdisj hMIb hNb
  have h2 : (I ∪ {b}).encard = ((2 : ℕ) : ℕ∞) := by simpa [I] using encard_pair hab.symm
  have hle : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := h2 ▸ (unifOn_indep_iff.mp hNIb).2
  exact absurd (Nat.cast_le (α := ℕ∞).mp hle) (by decide)

/-- In finitary matroids `M` and `N`, the union of a `⊆`-chain of `(M, N)`-stable sets is
`(M, N)`-stable. -/
theorem isStable_sUnion_of_chain [M.Finitary] [N.Finitary] {𝒞 : Set (Set α)}
    (hchain : IsChain (· ⊆ ·) 𝒞) (hstab : ∀ I ∈ 𝒞, IsStable M N I) :
    IsStable M N (⋃₀ 𝒞) := by
  have hIM : M.Indep (⋃₀ 𝒞) := by
    refine indep_of_forall_finite_subset_indep _ fun F hF hFfin ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact M.empty_indep
    · obtain ⟨I', hI'𝒞, hFI'⟩ := exists_mem_subset_of_finite_sUnion_chain hchain hFfin hF hFne
      exact (hstab I' hI'𝒞).indep_left.subset hFI'
  have hIN : N.Indep (⋃₀ 𝒞) := by
    refine indep_of_forall_finite_subset_indep _ fun F hF hFfin ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · exact N.empty_indep
    · obtain ⟨I', hI'𝒞, hFI'⟩ := exists_mem_subset_of_finite_sUnion_chain hchain hFfin hF hFne
      exact (hstab I' hI'𝒞).indep_right.subset hFI'
  refine isStable_iff_union.mpr ⟨hIM, hIN, fun J hdisj hMIJ hNJ ↦ ?_⟩
  refine indep_of_forall_finite_subset_indep _ fun F hF hFfin ↦ ?_
  let FI : Set α := F ∩ ⋃₀ 𝒞
  have hFIfin : FI.Finite := hFfin.inter_of_left _
  rcases FI.eq_empty_or_nonempty with hFI_empty | hFI_ne
  · have hFJ : F ⊆ J := fun x hxF ↦
      (hF hxF).elim (fun hxU ↦ (eq_empty_iff_forall_notMem.mp hFI_empty x ⟨hxF, hxU⟩).elim) id
    exact hNJ.subset hFJ
  · obtain ⟨I', hI'𝒞, hFII'⟩ :=
      exists_mem_subset_of_finite_sUnion_chain hchain hFIfin inter_subset_right hFI_ne
    have hFI'J : F ⊆ I' ∪ J := fun x hxF ↦
      (hF hxF).elim (fun hxU ↦ Or.inl (hFII' ⟨hxF, hxU⟩)) Or.inr
    have hdisj' : Disjoint I' J := hdisj.mono_left (subset_sUnion_of_mem hI'𝒞)
    have hMI'J : M.Indep (I' ∪ J) :=
      hMIJ.subset (union_subset_union_left J (subset_sUnion_of_mem hI'𝒞))
    have hNI'J : N.Indep (I' ∪ J) :=
      (isStable_iff_union.1 (hstab I' hI'𝒞)).2.2 J hdisj' hMI'J hNJ
    exact hNI'J.subset hFI'J

private lemma contract_indep_of_subset_closure {α : Type*} {M : Matroid α} {K I' J : Set α}
    (hK : M.Indep K) (hJM : (M ／ K).Indep J) (hsub : I' ⊆ M.closure K) :
    (M ／ I').Indep J := by
  obtain ⟨hdisj, hMJK⟩ := hK.contract_indep_iff.1 hJM
  have hdisj_cl : Disjoint J (M.closure K) := by
    rw [disjoint_left]
    intro e heJ hecl
    have heK : e ∉ K := hdisj.notMem_of_mem_left heJ
    have hins : M.Indep (insert e K) :=
      hMJK.subset (insert_subset (Or.inl heJ) subset_union_right)
    exact ((hK.insert_indep_iff_of_notMem heK).1 hins).2 hecl
  have hdel : ((M ／ K) ＼ (M.closure K \ K)).Indep J :=
    delete_indep_iff.mpr ⟨hJM, hdisj_cl.mono_right sdiff_subset⟩
  rw [← M.contract_closure_eq_contract_delete K] at hdel
  have hcon : M ／ M.closure K = (M ／ I') ／ (M.closure K \ I') := by
    rw [contract_contract, union_sdiff_cancel hsub]
  rw [hcon] at hdel
  exact hdel.of_contract

/-- Merging stable sets: for any family `ℱ` of `(M, N)`-stable sets in finitary matroids `M` and
`N`, there is an `(M, N)`-stable set `I ⊆ ⋃₀ ℱ` that `M`-spans `⋃₀ ℱ`. -/
theorem exists_isStable_subset_sUnion_closure [M.Finitary] [N.Finitary] {ℱ : Set (Set α)}
    (hℱ : ∀ J ∈ ℱ, IsStable M N J) :
    ∃ I, IsStable M N I ∧ I ⊆ ⋃₀ ℱ ∧ ⋃₀ ℱ ⊆ M.closure I := by
  let 𝒮 : Set (Set α) := {I | IsStable M N I ∧ I ⊆ ⋃₀ ℱ}
  obtain ⟨I, hImax⟩ := zorn_subset 𝒮 fun 𝒞 h𝒞 hchain ↦
    ⟨⋃₀ 𝒞, ⟨isStable_sUnion_of_chain hchain fun _ hJ ↦ (h𝒞 hJ).1,
      sUnion_subset fun _ hJ ↦ (h𝒞 hJ).2⟩, fun _ ↦ subset_sUnion_of_mem⟩
  obtain ⟨hI, hIsub⟩ := hImax.prop
  refine ⟨I, hI, hIsub, fun x hxU ↦ ?_⟩
  by_contra hxcl
  obtain ⟨I', hI'ℱ, hxI'⟩ := mem_sUnion.mp hxU
  have hI' : IsStable M N I' := hℱ I' hI'ℱ
  have hII'M : I ∪ I' ⊆ M.E := union_subset hI.subset_ground_left hI'.subset_ground_left
  obtain ⟨K, hK_basis, hIK⟩ := hI.indep_left.subset_isBasis_of_subset subset_union_left hII'M
  have hKM : M.Indep K := hK_basis.indep
  have hK_sub_union : K ⊆ I ∪ I' := hK_basis.subset
  have hK_sub_ℱ : K ⊆ ⋃₀ ℱ :=
    hK_sub_union.trans (union_subset hIsub (subset_sUnion_of_mem hI'ℱ))
  let D : Set α := K \ I
  have hDI' : D ⊆ I' := fun z ⟨hzK, hzI⟩ ↦
    (hK_sub_union hzK).elim (fun h ↦ (hzI h).elim) id
  have hK_eq : I ∪ D = K := union_sdiff_cancel hIK
  have hKN : N.Indep K := by
    rw [← hK_eq]
    exact hI.indep_union_right (hK_eq.symm ▸ hKM) (hI'.indep_right.subset hDI')
  have hI'cl : I' ⊆ M.closure K := subset_union_right.trans hK_basis.subset_closure
  have hK_stable : IsStable M N K := by
    refine ⟨hKM, hKN, fun J hJM hJN ↦ ?_⟩
    have hJM' : (M ／ I').Indep J := contract_indep_of_subset_closure hKM hJM hI'cl
    have hJN' : (N ／ I').Indep J := hI'.contract_indep_right hJM' hJN
    have hNDJ : (N ／ D).Indep J := by
      have hcon : N ／ I' = (N ／ D) ／ (I' \ D) := by
        rw [contract_contract, union_sdiff_cancel hDI']
      rw [hcon] at hJN'
      exact hJN'.of_contract
    have hDN : N.Indep D := hI'.indep_right.subset hDI'
    obtain ⟨-, hNJD⟩ := hDN.contract_indep_iff.1 hNDJ
    have hdisj_JK : Disjoint J K := (hKM.contract_indep_iff.1 hJM).1
    have hM_JK : M.Indep (J ∪ K) := (hKM.contract_indep_iff.1 hJM).2
    have hdisj_I_JD : Disjoint I (J ∪ D) :=
      disjoint_union_right.mpr ⟨hdisj_JK.symm.mono_left hIK, disjoint_sdiff_self_right⟩
    have hIJD_eq : I ∪ (J ∪ D) = J ∪ K := by
      rw [union_left_comm, hK_eq, union_comm]
    have hN_JK : N.Indep (J ∪ K) := by
      rw [← hIJD_eq]
      exact (isStable_iff_union.1 hI).2.2 (J ∪ D) hdisj_I_JD (hIJD_eq.symm ▸ hM_JK) hNJD
    exact hKN.contract_indep_iff.2 ⟨hdisj_JK, hN_JK⟩
  have hK_eq_I : K = I := hImax.eq_of_superset ⟨hK_stable, hK_sub_ℱ⟩ hIK
  rw [hK_eq_I] at hI'cl
  exact hxcl (hI'cl hxI')

/-- Largest stable set: in finitary matroids `M` and `N`, there exists an `(M, N)`-stable set that
`M`-spans every `(M, N)`-stable set. -/
theorem exists_isStable_closure_all (M N : Matroid α) [M.Finitary] [N.Finitary] :
    ∃ I, IsStable M N I ∧ ∀ J, IsStable M N J → J ⊆ M.closure I := by
  obtain ⟨I, hI, -, hcl⟩ :=
    exists_isStable_subset_sUnion_closure (ℱ := {J | IsStable M N J}) fun _ h ↦ h
  exact ⟨I, hI, fun J hJ ↦ (subset_sUnion_of_mem hJ).trans hcl⟩

end Stable

end Papers.arxiv_2305_12803
