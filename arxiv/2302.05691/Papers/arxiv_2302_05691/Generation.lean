module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zanyar A. Ameen, Baravan A. Asaad, and Ramadhan A Mohammed, "Methods of generating soft topologies
and soft separation axioms", arXiv:2302.05691, https://arxiv.org/abs/2302.05691. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2302_05691/README.md. -/

public import PaperLib.Topology.SoftTopology.Basic
public import PaperLib.Topology.SoftTopology.Generation
public import PaperLib.Topology.SoftTopology.Separation

/-!
# Soft Topology Generation and Non-Uniqueness (Sections 2–4)

Formalization of Sections 2–4 of Ameen, Asaad, and Mohammed, *Methods of generating soft topologies
and soft separation axioms* (`arXiv:2302.05691`):

1. **Preliminaries (Section 2)**: soft-point disjointness implies non-membership, image
   description of $\Sigma_e$, generated soft topology of a union via pairwise intersections, and
   Min's constant-crisp-topology lemma for soft regular spaces.
2. **Methods of generating soft topologies (Section 3)**: inclusion into the associated soft
   topology, Alcantud's soft base from crisp bases, generation from an indexed union via finite
   intersections, and Formula 2 commutation
   $T(\widetilde{\bigcup}_{e \in E} \hat{\mathcal{T}}(\Sigma_e)) =
   \hat{\mathcal{T}}(T(\bigcup_{e \in E} \Sigma_e))$.
3. **Example 1 and Diagram 1 (Section 3)**: concrete 6-set soft topology $\Sigma$ on `Fin 3` over
   `Bool`, exact descriptions of $\Sigma_{e_1}$, $\Sigma_{e_2}$, $\hat{\mathcal{T}}(\Sigma_{e_1})$,
   $\hat{\mathcal{T}}(\Sigma_{e_2})$, the 6-set soft topology
   $T(\hat{\mathcal{T}}(\Sigma_{e_1}) \cup \hat{\mathcal{T}}(\Sigma_{e_2}))$, the 12-set
   associated soft topology $\mathcal{T}(\mathbf{\Sigma})$, and Diagram 1 relations.
4. **Non-uniqueness of the associated soft topology (Section 4)**: concrete second soft topology
   $\Sigma'$ incomparable with $\Sigma$ and their union soft topology $\hat{\Sigma} = \Sigma \cup
   \Sigma'$ strictly finer than both, all sharing the same crisp slices and associated topology.

## Main declarations

- Section 2: `Papers.arxiv_2302_05691.point_inter_empty_notMem`,
  `Papers.arxiv_2302_05691.crispTopology_eq_image`,
  `Papers.arxiv_2302_05691.generateFrom_union_eq_inter`,
  `Papers.arxiv_2302_05691.crispTopology_eq_of_softRegular_paper`.
- Section 3: `Papers.arxiv_2302_05691.subset_associated_paper`,
  `Papers.arxiv_2302_05691.isSoftBase_formula1Base_of_isTopologicalBasis`,
  `Papers.arxiv_2302_05691.formula1_eq_generateFrom_formula1Base_of_isTopologicalBasis`,
  `Papers.arxiv_2302_05691.generateFrom_iUnion_eq_finiteInter`,
  `Papers.arxiv_2302_05691.generateFrom_iUnion_formula2_over`,
  `Papers.arxiv_2302_05691.generateFrom_iUnion_formula2_eq_formula2_generateFrom`.
- Example 1 & Diagram 1: `Papers.arxiv_2302_05691.softBoolPair`,
  `Papers.arxiv_2302_05691.exam1F1`, `Papers.arxiv_2302_05691.exam1F2`,
  `Papers.arxiv_2302_05691.exam1F3`, `Papers.arxiv_2302_05691.exam1F4`,
  `Papers.arxiv_2302_05691.exam1Sigma`, `Papers.arxiv_2302_05691.isSoftOpen_exam1Sigma_iff`,
  `Papers.arxiv_2302_05691.exam1_crispTopology_false`,
  `Papers.arxiv_2302_05691.exam1_crispTopology_true`,
  `Papers.arxiv_2302_05691.exam1_formula2_false`, `Papers.arxiv_2302_05691.exam1_formula2_true`,
  `Papers.arxiv_2302_05691.exam1UnionFormula2`,
  `Papers.arxiv_2302_05691.exam1_union_formula2_mem_iff`,
  `Papers.arxiv_2302_05691.exam1_associated_mem_iff`,
  `Papers.arxiv_2302_05691.exam1_subset_associated`,
  `Papers.arxiv_2302_05691.exam1_ssubset_associated`,
  `Papers.arxiv_2302_05691.exam1_diagram1_formula2_eq`,
  `Papers.arxiv_2302_05691.exam1_diagram1_incomparable`,
  `Papers.arxiv_2302_05691.exam1_incomparable_union_formula2`,
  `Papers.arxiv_2302_05691.exam1_union_formula2_incomparable_associated`.
- Section 4: `Papers.arxiv_2302_05691.exam3R1`, `Papers.arxiv_2302_05691.exam3R2`,
  `Papers.arxiv_2302_05691.exam3R3`, `Papers.arxiv_2302_05691.exam3R4`,
  `Papers.arxiv_2302_05691.exam3Sigma'`, `Papers.arxiv_2302_05691.isSoftOpen_exam3Sigma'_iff`,
  `Papers.arxiv_2302_05691.exam3SigmaHat`,
  `Papers.arxiv_2302_05691.isSoftOpen_exam3SigmaHat_iff`,
  `Papers.arxiv_2302_05691.exam3_hat_eq_generateFrom_union`,
  `Papers.arxiv_2302_05691.exam3_incomparable`, `Papers.arxiv_2302_05691.exam3_hat_finer`,
  `Papers.arxiv_2302_05691.exam3_same_crisp`, `Papers.arxiv_2302_05691.exam3_same_associated`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.05691`):
- `\label{se2}`, `\label{te1=te2}` (lines 87–142):
  `point_inter_empty_notMem`, `crispTopology_eq_image`, `generateFrom_union_eq_inter`,
  `crispTopology_eq_of_softRegular_paper`.
- `\label{l1}`, `\label{l2}` (lines 170–197):
  `subset_associated_paper`, `isSoftBase_formula1Base_of_isTopologicalBasis`,
  `formula1_eq_generateFrom_formula1Base_of_isTopologicalBasis`,
  `generateFrom_iUnion_eq_finiteInter`, `generateFrom_iUnion_formula2_over`,
  `generateFrom_iUnion_formula2_eq_formula2_generateFrom`.
- `\label{exam1}` and Diagram 1 (lines 200–272): `exam1F1`–`exam1F4`, `exam1Sigma`,
  `exam1_crispTopology_false`, `exam1_crispTopology_true`, `exam1_formula2_false`,
  `exam1_formula2_true`, `exam1UnionFormula2`, `exam1_union_formula2_mem_iff`,
  `exam1_associated_mem_iff`, `exam1_subset_associated`, `exam1_ssubset_associated`,
  `exam1_diagram1_formula2_eq`, `exam1_diagram1_incomparable`,
  `exam1_incomparable_union_formula2`, `exam1_union_formula2_incomparable_associated`.
- `\label{exam3}` (lines 278–287): `exam3R1`–`exam3R4`, `exam3Sigma'`, `exam3SigmaHat`,
  `exam3_hat_eq_generateFrom_union`, `exam3_incomparable`, `exam3_hat_finer`, `exam3_same_crisp`,
  `exam3_same_associated`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_05691

open SoftTopologicalSpace

section Preliminaries

open scoped Topology

/-- If the soft point at `x` is soft disjoint from `F` over a nonempty parameter set `E`, then
`x` does not belong to `F`. -/
theorem point_inter_empty_notMem {X E : Type*} [Nonempty E] {x : X} {F : SoftSet X E}
    (h : SoftSet.point x ∩ F = ∅) : x ∉ F :=
  SoftSet.notMem_of_point_inter_empty h

/-- The open sets of the parameterized crisp topology `τ.crispTopology e` are precisely the
`e`-slices `{F e | F ∈ τ}` of `τ`-soft open sets. -/
theorem crispTopology_eq_image {X E : Type*} (τ : SoftTopologicalSpace X E) (e : E) :
    {U : Set X | IsOpen[τ.crispTopology e] U} =
      (fun F : SoftSet X E ↦ F e) '' {F | τ.IsSoftOpen F} := by
  ext U
  simp only [Set.mem_ofPred_eq, Set.mem_image, isOpen_crispTopology_iff]

/-- The soft topology generated by the union of two soft topologies `τ₁` and `τ₂` coincides with
the soft topology generated by all binary soft intersections `F₁ ∩ F₂` with `F₁ ∈ τ₁` and
`F₂ ∈ τ₂`. -/
theorem generateFrom_union_eq_inter {X E : Type*} (τ₁ τ₂ : SoftTopologicalSpace X E) :
    generateFrom ({F | τ₁.IsSoftOpen F} ∪ {F | τ₂.IsSoftOpen F}) =
      generateFrom {F | ∃ F₁ F₂, τ₁.IsSoftOpen F₁ ∧ τ₂.IsSoftOpen F₂ ∧ F = F₁ ∩ F₂} := by
  apply SoftTopologicalSpace.subset_antisymm
  · rw [generateFrom_subset_iff]
    rintro F (hF₁ | hF₂)
    · refine isSoftOpen_generateFrom_of_mem ⟨F, SoftSet.univ, hF₁, τ₂.isSoftOpen_univ, ?_⟩
      exact (SoftSet.inter_univ F).symm
    · refine isSoftOpen_generateFrom_of_mem ⟨SoftSet.univ, F, τ₁.isSoftOpen_univ, hF₂, ?_⟩
      exact (SoftSet.univ_inter F).symm
  · rw [generateFrom_subset_iff]
    rintro F ⟨F₁, F₂, hF₁, hF₂, rfl⟩
    exact (generateFrom _).isSoftOpen_inter F₁ F₂
      (isSoftOpen_generateFrom_of_mem (Or.inl hF₁))
      (isSoftOpen_generateFrom_of_mem (Or.inr hF₂))

/-- In a soft regular space, all parameterized crisp topologies `τ.crispTopology e` coincide. -/
theorem crispTopology_eq_of_softRegular_paper {X E : Type*} (τ : SoftTopologicalSpace X E)
    [hτ : @SoftRegularSpace X E τ] (e e' : E) :
    τ.crispTopology e = τ.crispTopology e' :=
  @crispTopology_eq_of_softRegular X E τ hτ e e'

end Preliminaries

section Generation

open scoped Topology

/-- Every soft topology `τ` is coarser than the Formula 1 soft topology built from its
parameterized crisp topologies `τ.crispTopology`. -/
theorem subset_associated_paper {X E : Type*} (τ : SoftTopologicalSpace X E) :
    τ ⊆ formula1 τ.crispTopology := by
  rw [← associated_def]
  exact subset_associated τ

/-- If each `β e` is a `TopologicalSpace.IsTopologicalBasis` for `τ e`, then
`SoftTopologicalSpace.formula1Base β` is a soft base for `SoftTopologicalSpace.formula1 τ`. -/
theorem isSoftBase_formula1Base_of_isTopologicalBasis {X E : Type*}
    {τ : E → TopologicalSpace X} {β : E → Set (Set X)}
    (hβ : ∀ e, @TopologicalSpace.IsTopologicalBasis X (τ e) (β e)) :
    IsSoftBase (formula1 τ) (formula1Base β) :=
  isSoftBase_formula1Base
    (fun e _ hU ↦ by let _ := τ e; exact (hβ e).isOpen hU)
    (fun e _ hU ↦ by let _ := τ e; exact (hβ e).open_eq_sUnion hU)

/-- If each `β e` is a `TopologicalSpace.IsTopologicalBasis` for `τ e`, then
`SoftTopologicalSpace.formula1 τ` is generated by `SoftTopologicalSpace.formula1Base β`. -/
theorem formula1_eq_generateFrom_formula1Base_of_isTopologicalBasis {X E : Type*}
    {τ : E → TopologicalSpace X} {β : E → Set (Set X)}
    (hβ : ∀ e, @TopologicalSpace.IsTopologicalBasis X (τ e) (β e)) :
    formula1 τ = generateFrom (formula1Base β) :=
  (generateFrom_eq_of_isSoftBase (isSoftBase_formula1Base_of_isTopologicalBasis hβ)).symm

/-- The soft topology generated by the union of a family of soft topologies `σ : E →
SoftTopologicalSpace X E'` coincides with the soft topology generated by all nonempty finite
soft intersections of sets chosen from the union. -/
theorem generateFrom_iUnion_eq_finiteInter {X E E' : Type*}
    (σ : E → SoftTopologicalSpace X E') :
    generateFrom (⋃ e : E, {F | (σ e).IsSoftOpen F}) =
      generateFrom {F | ∃ (n : ℕ) (_ : 0 < n) (f : Fin n → SoftSet X E'),
        (∀ i, ∃ e, (σ e).IsSoftOpen (f i)) ∧ F = SoftSet.iInter f} := by
  apply SoftTopologicalSpace.subset_antisymm
  · rw [generateFrom_subset_iff]
    intro F hF
    rw [Set.mem_iUnion] at hF
    obtain ⟨e, he⟩ := hF
    refine isSoftOpen_generateFrom_of_mem ⟨1, Nat.one_pos, fun _ ↦ F, fun _ ↦ ⟨e, he⟩, ?_⟩
    refine SoftSet.ext fun e' ↦ Set.ext fun x ↦ ?_
    simp only [SoftSet.iInter_apply, Set.mem_iInter, forall_const]
  · rw [generateFrom_subset_iff]
    rintro F ⟨n, _, f, hf, rfl⟩
    refine (generateFrom _).isSoftOpen_iInter_of_finite fun i ↦ ?_
    obtain ⟨e, he⟩ := hf i
    exact isSoftOpen_generateFrom_of_mem (Set.mem_iUnion.mpr ⟨e, he⟩)

/-- Over any parameter set `E'`, generating a soft topology from the union of the single-set
soft topologies `formula2 (τ e)` equals `formula2` of the crisp topology generated by the union of
`τ e`. -/
theorem generateFrom_iUnion_formula2_over {X E : Type*} (E' : Type*)
    (τ : E → TopologicalSpace X) :
    generateFrom (⋃ e : E, {F : SoftSet X E' | (formula2 (τ e)).IsSoftOpen F}) =
      formula2 (TopologicalSpace.generateFrom (⋃ e : E, {U : Set X | IsOpen[τ e] U})) := by
  rw [_root_.generateFrom_iUnion_isOpen]
  apply SoftTopologicalSpace.subset_antisymm
  · rw [generateFrom_subset_iff]
    intro F hF
    rw [Set.mem_iUnion] at hF
    obtain ⟨e, he⟩ := hF
    obtain ⟨U, hU, hFU⟩ := isSoftOpen_formula2_iff.mp he
    exact isSoftOpen_formula2_iff.mpr ⟨U, hU.mono (iInf_le τ e), hFU⟩
  · let σ : SoftTopologicalSpace X E' :=
      generateFrom (⋃ e : E, {F : SoftSet X E' | (formula2 (τ e)).IsSoftOpen F})
    let t : TopologicalSpace X :=
      { IsOpen := fun U ↦ σ.IsSoftOpen (SoftSet.const U)
        isOpen_univ := by rw [SoftSet.const_univ]; exact σ.isSoftOpen_univ
        isOpen_inter := fun U V hU hV ↦ by
          rw [← SoftSet.const_inter]; exact σ.isSoftOpen_inter _ _ hU hV
        isOpen_sUnion := fun S hS ↦ by
          rw [← SoftSet.const_sUnion]
          exact σ.isSoftOpen_sUnion _ fun F ⟨U, hUS, hFU⟩ ↦ hFU ▸ hS U hUS }
    have htle : t ≤ ⨅ e : E, τ e := le_iInf fun e U hU ↦
      isSoftOpen_generateFrom_of_mem (Set.mem_iUnion.mpr ⟨e, isSoftOpen_formula2_const hU⟩)
    intro F hF
    obtain ⟨U, hU, hFU⟩ := isSoftOpen_formula2_iff.mp hF
    have hconst : F = SoftSet.const U :=
      SoftSet.ext fun e' ↦ (hFU e').trans (SoftSet.const_apply U e').symm
    rw [hconst]
    exact hU.mono htle

/-- Generating a soft topology from the union of single-set soft topologies `formula2 (τ e)` equals
`formula2` applied to the crisp topology generated by the union of the crisp open sets of `τ e`. -/
theorem generateFrom_iUnion_formula2_eq_formula2_generateFrom {X E : Type*}
    (τ : E → TopologicalSpace X) :
    generateFrom (⋃ e : E, {F : SoftSet X E | (formula2 (τ e)).IsSoftOpen F}) =
      formula2 (TopologicalSpace.generateFrom (⋃ e : E, {U : Set X | IsOpen[τ e] U})) := by
  rw [generateFrom_iUnion_formula2, _root_.generateFrom_iUnion_isOpen]

end Generation

section BoolFin3Helpers

/-- A soft set over `X` indexed by `Bool` with slice `U` at `false` ($e_1$) and slice `V` at
`true` ($e_2$). -/
def softBoolPair {X : Type*} (U V : Set X) : SoftSet X Bool :=
  ⟨fun e ↦ match e with | false => U | true => V⟩

/-- Evaluates `softBoolPair U V` at `false` to `U`. -/
@[simp]
lemma softBoolPair_false {X : Type*} (U V : Set X) : softBoolPair U V false = U := rfl

/-- Evaluates `softBoolPair U V` at `true` to `V`. -/
@[simp]
lemma softBoolPair_true {X : Type*} (U V : Set X) : softBoolPair U V true = V := rfl

/-- Definitional unfolding of `softBoolPair`. -/
lemma softBoolPair_def {X : Type*} (U V : Set X) :
    softBoolPair U V = ⟨fun e ↦ match e with | false => U | true => V⟩ := rfl

private lemma fin3_cases (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ x : Fin 3, P x := by
  rintro ⟨_ | _ | _ | n, hn⟩ <;> first | exact h0 | exact h1 | exact h2 | omega

private lemma set_fin3_eq {A B : Set (Fin 3)}
    (h0 : (0 : Fin 3) ∈ A ↔ (0 : Fin 3) ∈ B) (h1 : (1 : Fin 3) ∈ A ↔ (1 : Fin 3) ∈ B)
    (h2 : (2 : Fin 3) ∈ A ↔ (2 : Fin 3) ∈ B) : A = B :=
  Set.ext (fin3_cases _ h0 h1 h2)

private lemma set_fin3_subset {A B : Set (Fin 3)}
    (h0 : (0 : Fin 3) ∈ A → (0 : Fin 3) ∈ B) (h1 : (1 : Fin 3) ∈ A → (1 : Fin 3) ∈ B)
    (h2 : (2 : Fin 3) ∈ A → (2 : Fin 3) ∈ B) : A ⊆ B :=
  fin3_cases _ h0 h1 h2

private lemma soft_fin3_bool_eq {F G : SoftSet (Fin 3) Bool}
    (hf0 : (0 : Fin 3) ∈ F false ↔ (0 : Fin 3) ∈ G false)
    (hf1 : (1 : Fin 3) ∈ F false ↔ (1 : Fin 3) ∈ G false)
    (hf2 : (2 : Fin 3) ∈ F false ↔ (2 : Fin 3) ∈ G false)
    (ht0 : (0 : Fin 3) ∈ F true ↔ (0 : Fin 3) ∈ G true)
    (ht1 : (1 : Fin 3) ∈ F true ↔ (1 : Fin 3) ∈ G true)
    (ht2 : (2 : Fin 3) ∈ F true ↔ (2 : Fin 3) ∈ G true) : F = G := by
  refine SoftSet.ext fun e ↦ ?_
  cases e
  · exact set_fin3_eq hf0 hf1 hf2
  · exact set_fin3_eq ht0 ht1 ht2

private lemma soft_fin3_bool_subset {F G : SoftSet (Fin 3) Bool}
    (hf0 : (0 : Fin 3) ∈ F false → (0 : Fin 3) ∈ G false)
    (hf1 : (1 : Fin 3) ∈ F false → (1 : Fin 3) ∈ G false)
    (hf2 : (2 : Fin 3) ∈ F false → (2 : Fin 3) ∈ G false)
    (ht0 : (0 : Fin 3) ∈ F true → (0 : Fin 3) ∈ G true)
    (ht1 : (1 : Fin 3) ∈ F true → (1 : Fin 3) ∈ G true)
    (ht2 : (2 : Fin 3) ∈ F true → (2 : Fin 3) ∈ G true) : F ⊆ G := by
  intro e
  cases e
  · exact set_fin3_subset hf0 hf1 hf2
  · exact set_fin3_subset ht0 ht1 ht2

private lemma soft_inter_eq_left {X E : Type*} {A B : SoftSet X E} (h : A ⊆ B) : A ∩ B = A :=
  SoftSet.ext fun e ↦ Set.inter_eq_left.mpr (h e)
private lemma soft_inter_eq_right {X E : Type*} {A B : SoftSet X E} (h : B ⊆ A) : A ∩ B = B :=
  SoftSet.ext fun e ↦ Set.inter_eq_right.mpr (h e)
private lemma soft_union_eq_right {X E : Type*} {A B : SoftSet X E} (h : A ⊆ B) : A ∪ B = B :=
  SoftSet.ext fun e ↦ Set.union_eq_right.mpr (h e)
private lemma soft_union_eq_left {X E : Type*} {A B : SoftSet X E} (h : B ⊆ A) : A ∪ B = A :=
  SoftSet.ext fun e ↦ Set.union_eq_left.mpr (h e)
private lemma soft_union_self {X E : Type*} (A : SoftSet X E) : A ∪ A = A :=
  SoftSet.ext fun _ ↦ Set.union_self _
private lemma soft_inter_self {X E : Type*} (A : SoftSet X E) : A ∩ A = A :=
  SoftSet.ext fun _ ↦ Set.inter_self _
private lemma soft_union_comm {X E : Type*} (A B : SoftSet X E) : A ∪ B = B ∪ A :=
  SoftSet.ext fun _ ↦ Set.union_comm _ _

private lemma split_6 {α : Type*} {x a b c d e f : α}
    (h : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f) :
    x = a ∨ x = f ∨ (x = b ∨ x = c ∨ x = d ∨ x = e) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

private lemma mem_foldr_soft_union_iff {X E : Type*} (l : List (SoftSet X E)) (e : E) (x : X) :
    x ∈ (l.foldr (· ∪ ·) (∅ : SoftSet X E)) e ↔ ∃ F ∈ l, x ∈ F e := by
  induction l with
  | nil => simp [SoftSet.empty_apply]
  | cons hd tl ih =>
    simp only [List.foldr_cons, SoftSet.union_apply, Set.mem_union, ih, List.mem_cons,
      exists_eq_or_imp]

private lemma soft_sUnion_of_list {X E : Type*} (L : List (SoftSet X E))
    (P : SoftSet X E → Prop) (hP0 : P ∅) (hPun : ∀ A B, P A → P B → P (A ∪ B))
    (hL : ∀ F, P F → F ∈ L) {S : Set (SoftSet X E)} (hS : ∀ F ∈ S, P F) :
    P (SoftSet.sUnion S) := by
  classical
  let M : List (SoftSet X E) := L.filter (fun F ↦ decide (F ∈ S))
  have hM : ∀ F, F ∈ M ↔ F ∈ S := fun F ↦ by
    simp only [M, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hFS ↦ ⟨hL F (hS F hFS), hFS⟩⟩
  have hEq : SoftSet.sUnion S = M.foldr (· ∪ ·) ∅ := by
    refine SoftSet.ext fun e ↦ Set.ext fun x ↦ ?_
    simp only [SoftSet.sUnion_apply, Set.mem_iUnion, exists_prop, mem_foldr_soft_union_iff, hM]
  rw [hEq]
  have hfold : ∀ l : List (SoftSet X E), (∀ F ∈ l, P F) → P (l.foldr (· ∪ ·) ∅) := by
    intro l hl
    induction l with
    | nil => exact hP0
    | cons hd tl ih =>
      rw [List.foldr_cons]
      exact hPun hd _ (hl hd List.mem_cons_self)
        (ih fun F hF ↦ hl F (List.mem_cons_of_mem hd hF))
  exact hfold M fun F hF ↦ hS F ((hM F).mp hF)

private lemma set_sUnion_of_list {α : Type*} (L : List (Set α))
    (P : Set α → Prop) (hP0 : P ∅) (hPun : ∀ A B, P A → P B → P (A ∪ B))
    (hL : ∀ U, P U → U ∈ L) {S : Set (Set α)} (hS : ∀ U ∈ S, P U) :
    P (⋃₀ S) := by
  have hQ : P ((SoftSet.sUnion ((SoftSet.const : Set α → SoftSet α Unit) '' S)) ()) := by
    refine soft_sUnion_of_list (L.map SoftSet.const) (fun F ↦ P (F ())) hP0
      (fun A B hA hB ↦ hPun _ _ hA hB) (fun F hF ↦ ?_) (fun _ ⟨U, hUS, hU⟩ ↦ hU ▸ hS U hUS)
    refine List.mem_map.mpr ⟨F (), hL (F ()) hF, SoftSet.ext fun u ↦ ?_⟩
    cases u
    exact SoftSet.const_apply _ _
  simpa [SoftSet.const_sUnion, SoftSet.const_apply] using hQ

end BoolFin3Helpers

section Example1

open scoped Topology

/-- The soft set `{(false, {0}), (true, ∅)}` over `Fin 3` and `Bool`. -/
def exam1F1 : SoftSet (Fin 3) Bool := softBoolPair {0} ∅
/-- Definitional unfolding of `exam1F1`. -/
lemma exam1F1_def : exam1F1 = softBoolPair {0} ∅ := rfl

/-- The soft set `{(false, {0, 1}), (true, Set.univ)}` over `Fin 3` and `Bool`. -/
def exam1F2 : SoftSet (Fin 3) Bool := softBoolPair {0, 1} Set.univ
/-- Definitional unfolding of `exam1F2`. -/
lemma exam1F2_def : exam1F2 = softBoolPair {0, 1} Set.univ := rfl

/-- The soft set `{(false, ∅), (true, {2})}` over `Fin 3` and `Bool`. -/
def exam1F3 : SoftSet (Fin 3) Bool := softBoolPair ∅ {2}
/-- Definitional unfolding of `exam1F3`. -/
lemma exam1F3_def : exam1F3 = softBoolPair ∅ {2} := rfl

/-- The soft set `{(false, {0}), (true, {2})}` over `Fin 3` and `Bool`. -/
def exam1F4 : SoftSet (Fin 3) Bool := softBoolPair {0} {2}
/-- Definitional unfolding of `exam1F4`. -/
lemma exam1F4_def : exam1F4 = softBoolPair {0} {2} := rfl

private lemma exam1F1_sub_F4 : exam1F1 ⊆ exam1F4 := by
  apply soft_fin3_bool_subset <;> simp [exam1F1, exam1F4]
private lemma exam1F3_sub_F4 : exam1F3 ⊆ exam1F4 := by
  apply soft_fin3_bool_subset <;> simp [exam1F3, exam1F4]
private lemma exam1F4_sub_F2 : exam1F4 ⊆ exam1F2 := by
  apply soft_fin3_bool_subset <;> simp [exam1F4, exam1F2]
private lemma exam1F1_sub_F2 : exam1F1 ⊆ exam1F2 :=
  SoftSet.subset_trans exam1F1_sub_F4 exam1F4_sub_F2
private lemma exam1F3_sub_F2 : exam1F3 ⊆ exam1F2 :=
  SoftSet.subset_trans exam1F3_sub_F4 exam1F4_sub_F2
private lemma exam1F1_inter_F3 : exam1F1 ∩ exam1F3 = ∅ := by
  apply soft_fin3_bool_eq <;> simp [exam1F1, exam1F3]
private lemma exam1F1_union_F3 : exam1F1 ∪ exam1F3 = exam1F4 := by
  apply soft_fin3_bool_eq <;> simp [exam1F1, exam1F3, exam1F4]

private lemma exam1_union_closed {F G : SoftSet (Fin 3) Bool}
    (hF : F = ∅ ∨ F = exam1F1 ∨ F = exam1F2 ∨ F = exam1F3 ∨ F = exam1F4 ∨ F = SoftSet.univ)
    (hG : G = ∅ ∨ G = exam1F1 ∨ G = exam1F2 ∨ G = exam1F3 ∨ G = exam1F4 ∨ G = SoftSet.univ) :
    F ∪ G = ∅ ∨ F ∪ G = exam1F1 ∨ F ∪ G = exam1F2 ∨ F ∪ G = exam1F3 ∨
      F ∪ G = exam1F4 ∨ F ∪ G = SoftSet.univ := by
  rcases split_6 hF with rfl | rfl | hF'
  · rw [soft_union_eq_right (fun _ ↦ Set.empty_subset _)]; exact hG
  · rw [soft_union_eq_left (fun _ ↦ Set.subset_univ _)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases split_6 hG with rfl | rfl | hG'
  · rw [soft_union_eq_left (fun _ ↦ Set.empty_subset _)]; exact hF
  · rw [soft_union_eq_right (fun _ ↦ Set.subset_univ _)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hF' with rfl | rfl | rfl | rfl <;> rcases hG' with rfl | rfl | rfl | rfl
  all_goals first
    | rw [soft_union_self] | rw [soft_union_eq_right exam1F1_sub_F2]
    | rw [soft_union_eq_left exam1F1_sub_F2] | rw [soft_union_eq_right exam1F1_sub_F4]
    | rw [soft_union_eq_left exam1F1_sub_F4] | rw [soft_union_eq_right exam1F3_sub_F2]
    | rw [soft_union_eq_left exam1F3_sub_F2] | rw [soft_union_eq_right exam1F3_sub_F4]
    | rw [soft_union_eq_left exam1F3_sub_F4] | rw [soft_union_eq_right exam1F4_sub_F2]
    | rw [soft_union_eq_left exam1F4_sub_F2] | rw [exam1F1_union_F3]
    | rw [soft_union_comm exam1F3 exam1F1, exam1F1_union_F3]
  all_goals repeat (first | exact Or.inl rfl | apply Or.inr)

/-- The 6-element soft topology `Σ = {∅, F₁, F₂, F₃, F₄, univ}` on `Fin 3` over `Bool` generated
by `exam1F1`, `exam1F2`, `exam1F3`, and `exam1F4`. -/
@[instance_reducible]
def exam1Sigma : SoftTopologicalSpace (Fin 3) Bool where
  IsSoftOpen F :=
    F = ∅ ∨ F = exam1F1 ∨ F = exam1F2 ∨ F = exam1F3 ∨ F = exam1F4 ∨ F = SoftSet.univ
  isSoftOpen_empty := Or.inl rfl
  isSoftOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isSoftOpen_inter F G hF hG := by
    rcases split_6 hF with rfl | rfl | hF'
    · rw [SoftSet.empty_inter]; exact Or.inl rfl
    · rw [SoftSet.univ_inter]; exact hG
    rcases split_6 hG with rfl | rfl | hG'
    · rw [SoftSet.inter_empty]; exact Or.inl rfl
    · rw [SoftSet.inter_univ]; exact hF
    rcases hF' with rfl | rfl | rfl | rfl <;> rcases hG' with rfl | rfl | rfl | rfl
    all_goals first
      | rw [soft_inter_self] | rw [soft_inter_eq_left exam1F1_sub_F2]
      | rw [soft_inter_eq_right exam1F1_sub_F2] | rw [soft_inter_eq_left exam1F1_sub_F4]
      | rw [soft_inter_eq_right exam1F1_sub_F4] | rw [soft_inter_eq_left exam1F3_sub_F2]
      | rw [soft_inter_eq_right exam1F3_sub_F2] | rw [soft_inter_eq_left exam1F3_sub_F4]
      | rw [soft_inter_eq_right exam1F3_sub_F4] | rw [soft_inter_eq_left exam1F4_sub_F2]
      | rw [soft_inter_eq_right exam1F4_sub_F2] | rw [exam1F1_inter_F3]
      | rw [SoftSet.inter_comm exam1F3 exam1F1, exam1F1_inter_F3]
    all_goals repeat (first | exact Or.inl rfl | apply Or.inr)
  isSoftOpen_sUnion _ hS := by
    exact soft_sUnion_of_list [∅, exam1F1, exam1F2, exam1F3, exam1F4, SoftSet.univ]
      (fun F ↦ F = ∅ ∨ F = exam1F1 ∨ F = exam1F2 ∨ F = exam1F3 ∨ F = exam1F4 ∨ F = SoftSet.univ)
      (Or.inl rfl) (fun _ _ hA hB ↦ exam1_union_closed hA hB)
      (fun F hF ↦ by rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hS

/-- Characterization of soft openness in `exam1Sigma`. -/
lemma isSoftOpen_exam1Sigma_iff {F : SoftSet (Fin 3) Bool} :
    exam1Sigma.IsSoftOpen F ↔
      F = ∅ ∨ F = exam1F1 ∨ F = exam1F2 ∨ F = exam1F3 ∨ F = exam1F4 ∨ F = SoftSet.univ :=
  Iff.rfl

/-- The crisp topology of `exam1Sigma` at `false` ($e_1$) has open sets
`{∅, {0}, {0, 1}, Set.univ}`. -/
theorem exam1_crispTopology_false (U : Set (Fin 3)) :
    IsOpen[exam1Sigma.crispTopology false] U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ := by
  rw [isOpen_crispTopology_iff]; constructor
  · rintro ⟨F, hF, rfl⟩
    rcases isSoftOpen_exam1Sigma_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨∅, exam1Sigma.isSoftOpen_empty, rfl⟩, ⟨exam1F1, Or.inr (Or.inl rfl), rfl⟩,
      ⟨exam1F2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
      ⟨SoftSet.univ, exam1Sigma.isSoftOpen_univ, rfl⟩]

/-- The crisp topology of `exam1Sigma` at `true` ($e_2$) has open sets `{∅, {2}, Set.univ}`. -/
theorem exam1_crispTopology_true (U : Set (Fin 3)) :
    IsOpen[exam1Sigma.crispTopology true] U ↔ U = ∅ ∨ U = {2} ∨ U = Set.univ := by
  rw [isOpen_crispTopology_iff]; constructor
  · rintro ⟨F, hF, rfl⟩
    rcases isSoftOpen_exam1Sigma_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
  · rintro (rfl | rfl | rfl)
    exacts [⟨∅, exam1Sigma.isSoftOpen_empty, rfl⟩,
      ⟨exam1F3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩,
      ⟨SoftSet.univ, exam1Sigma.isSoftOpen_univ, rfl⟩]

/-- Characterization of the Formula 2 soft topology generated by `exam1Sigma.crispTopology false`
($\hat{\mathcal{T}}(\Sigma_{e_1})$). -/
theorem exam1_formula2_false (F : SoftSet (Fin 3) Bool) :
    (formula2 (E := Bool) (exam1Sigma.crispTopology false)).IsSoftOpen F ↔
      F = ∅ ∨ F = SoftSet.const {0} ∨ F = SoftSet.const {0, 1} ∨ F = SoftSet.univ := by
  rw [isSoftOpen_formula2_iff]
  constructor
  · rintro ⟨U, hU, hFU⟩
    have hF : F = SoftSet.const U :=
      SoftSet.ext fun e ↦ (hFU e).trans (SoftSet.const_apply U e).symm
    subst hF
    rcases (exam1_crispTopology_false U).mp hU with rfl | rfl | rfl | rfl
    exacts [Or.inl SoftSet.const_empty, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr SoftSet.const_univ))]
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨_, (exam1_crispTopology_false _).mpr
        (by repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)), fun _ ↦ rfl⟩

/-- Characterization of the Formula 2 soft topology generated by `exam1Sigma.crispTopology true`
($\hat{\mathcal{T}}(\Sigma_{e_2})$). -/
theorem exam1_formula2_true (F : SoftSet (Fin 3) Bool) :
    (formula2 (E := Bool) (exam1Sigma.crispTopology true)).IsSoftOpen F ↔
      F = ∅ ∨ F = SoftSet.const {2} ∨ F = SoftSet.univ := by
  rw [isSoftOpen_formula2_iff]
  constructor
  · rintro ⟨U, hU, hFU⟩
    have hF : F = SoftSet.const U :=
      SoftSet.ext fun e ↦ (hFU e).trans (SoftSet.const_apply U e).symm
    subst hF
    rcases (exam1_crispTopology_true U).mp hU with rfl | rfl | rfl
    exacts [Or.inl SoftSet.const_empty, Or.inr (Or.inl rfl), Or.inr (Or.inr SoftSet.const_univ)]
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨_, (exam1_crispTopology_true _).mpr
        (by repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)), fun _ ↦ rfl⟩

/-- The soft topology generated by the union of the Formula 2 topologies
$\hat{\mathcal{T}}(\Sigma_{e_1})$ and $\hat{\mathcal{T}}(\Sigma_{e_2})$ of `exam1Sigma`. -/
@[instance_reducible]
def exam1UnionFormula2 : SoftTopologicalSpace (Fin 3) Bool :=
  generateFrom
    (⋃ e : Bool, {F : SoftSet (Fin 3) Bool | (formula2 (exam1Sigma.crispTopology e)).IsSoftOpen F})

/-- Definitional unfolding of `exam1UnionFormula2`. -/
lemma exam1UnionFormula2_def :
    exam1UnionFormula2 =
      generateFrom (⋃ e : Bool,
        {F : SoftSet (Fin 3) Bool | (formula2 (exam1Sigma.crispTopology e)).IsSoftOpen F}) :=
  rfl

private lemma exam1_iInf_crisp_open_iff (U : Set (Fin 3)) :
    IsOpen[⨅ e : Bool, exam1Sigma.crispTopology e] U ↔
      U = ∅ ∨ U = {0} ∨ U = {2} ∨ U = {0, 1} ∨ U = {0, 2} ∨ U = Set.univ := by
  have h0_2 : ({0} : Set (Fin 3)) ∪ {2} = {0, 2} := by apply set_fin3_eq <;> simp
  have h01_2 : ({0, 1} : Set (Fin 3)) ∪ {2} = Set.univ := by apply set_fin3_eq <;> simp
  have h01_02 : ({0, 1} : Set (Fin 3)) ∪ {0, 2} = Set.univ := by apply set_fin3_eq <;> simp
  have h0_01 : ({0} : Set (Fin 3)) ⊆ {0, 1} := by apply set_fin3_subset <;> simp
  have h0_02 : ({0} : Set (Fin 3)) ⊆ {0, 2} := by apply set_fin3_subset <;> simp
  have h2_02 : ({2} : Set (Fin 3)) ⊆ {0, 2} := by apply set_fin3_subset <;> simp
  have h0_i_2 : ({0} : Set (Fin 3)) ∩ {2} = ∅ := by apply set_fin3_eq <;> simp
  have h2_i_01 : ({2} : Set (Fin 3)) ∩ {0, 1} = ∅ := by apply set_fin3_eq <;> simp
  have h01_i_02 : ({0, 1} : Set (Fin 3)) ∩ {0, 2} = {0} := by apply set_fin3_eq <;> simp
  let t : TopologicalSpace (Fin 3) :=
    { IsOpen := fun V ↦
        V = ∅ ∨ V = {0} ∨ V = {2} ∨ V = {0, 1} ∨ V = {0, 2} ∨ V = Set.univ
      isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      isOpen_inter := fun A B hA hB ↦ by
        rcases split_6 hA with rfl | rfl | hA'
        · rw [Set.empty_inter]; exact Or.inl rfl
        · rw [Set.univ_inter]; exact hB
        rcases split_6 hB with rfl | rfl | hB'
        · rw [Set.inter_empty]; exact Or.inl rfl
        · rw [Set.inter_univ]; exact hA
        rcases hA' with rfl | rfl | rfl | rfl <;> rcases hB' with rfl | rfl | rfl | rfl
        all_goals first
          | rw [Set.inter_self] | rw [Set.inter_eq_left.mpr h0_01]
          | rw [Set.inter_eq_right.mpr h0_01] | rw [Set.inter_eq_left.mpr h0_02]
          | rw [Set.inter_eq_right.mpr h0_02] | rw [Set.inter_eq_left.mpr h2_02]
          | rw [Set.inter_eq_right.mpr h2_02] | rw [h0_i_2]
          | rw [Set.inter_comm {2} {0}, h0_i_2] | rw [h2_i_01]
          | rw [Set.inter_comm {0, 1} {2}, h2_i_01] | rw [h01_i_02]
          | rw [Set.inter_comm {0, 2} {0, 1}, h01_i_02]
        all_goals repeat (first | exact Or.inl rfl | apply Or.inr)
      isOpen_sUnion := fun _ hS ↦
        set_sUnion_of_list [∅, {0}, {2}, {0, 1}, {0, 2}, Set.univ]
          (fun V ↦ V = ∅ ∨ V = {0} ∨ V = {2} ∨ V = {0, 1} ∨ V = {0, 2} ∨ V = Set.univ)
          (Or.inl rfl) (by
            intro A B hA hB
            rcases split_6 hA with rfl | rfl | hA'
            · rw [Set.empty_union]; exact hB
            · rw [Set.univ_union]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            rcases split_6 hB with rfl | rfl | hB'
            · rw [Set.union_empty]; exact hA
            · rw [Set.union_univ]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            rcases hA' with rfl | rfl | rfl | rfl <;> rcases hB' with rfl | rfl | rfl | rfl
            all_goals first
              | rw [Set.union_self] | rw [Set.union_eq_right.mpr h0_01]
              | rw [Set.union_eq_left.mpr h0_01] | rw [Set.union_eq_right.mpr h0_02]
              | rw [Set.union_eq_left.mpr h0_02] | rw [Set.union_eq_right.mpr h2_02]
              | rw [Set.union_eq_left.mpr h2_02] | rw [h0_2] | rw [Set.union_comm {2} {0}, h0_2]
              | rw [h01_2] | rw [Set.union_comm {2} {0, 1}, h01_2] | rw [h01_02]
              | rw [Set.union_comm {0, 2} {0, 1}, h01_02]
            all_goals repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr))
          (fun _ hV ↦ by rcases hV with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hS }
  have hle : ∀ e : Bool,
      (⨅ i : Bool, exam1Sigma.crispTopology i) ≤ exam1Sigma.crispTopology e :=
    fun e ↦ iInf_le _ e
  have hteq : (⨅ e : Bool, exam1Sigma.crispTopology e) = t := by
    refine le_antisymm ?_ (le_iInf fun e ↦ ?_)
    · rintro V (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact @isOpen_empty _ (⨅ e : Bool, exam1Sigma.crispTopology e)
      · exact hle false _ ((exam1_crispTopology_false {0}).mpr (Or.inr (Or.inl rfl)))
      · exact hle true _ ((exam1_crispTopology_true {2}).mpr (Or.inr (Or.inl rfl)))
      · exact hle false _ ((exam1_crispTopology_false {0, 1}).mpr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [← h0_2]; let _ := ⨅ e : Bool, exam1Sigma.crispTopology e
        exact IsOpen.union
          (hle false _ ((exam1_crispTopology_false {0}).mpr (Or.inr (Or.inl rfl))))
          (hle true _ ((exam1_crispTopology_true {2}).mpr (Or.inr (Or.inl rfl))))
      · exact @isOpen_univ _ (⨅ e : Bool, exam1Sigma.crispTopology e)
    · cases e <;> intro V hV
      · rcases (exam1_crispTopology_false V).mp hV with rfl | rfl | rfl | rfl <;>
          repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
      · rcases (exam1_crispTopology_true V).mp hV with rfl | rfl | rfl <;>
          repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
  rw [hteq]
  rfl

/-- Characterization of the 6 soft open sets of `exam1UnionFormula2`
($T(\hat{\mathcal{T}}(\Sigma_{e_1}) \cup \hat{\mathcal{T}}(\Sigma_{e_2}))$). -/
theorem exam1_union_formula2_mem_iff (F : SoftSet (Fin 3) Bool) :
    exam1UnionFormula2.IsSoftOpen F ↔
      F = ∅ ∨ F = SoftSet.const {0} ∨ F = SoftSet.const {2} ∨
        F = SoftSet.const {0, 1} ∨ F = SoftSet.const {0, 2} ∨ F = SoftSet.univ := by
  have heq : exam1UnionFormula2 = formula2 (⨅ e : Bool, exam1Sigma.crispTopology e) :=
    generateFrom_iUnion_formula2 exam1Sigma.crispTopology
  rw [heq, isSoftOpen_formula2_iff]
  constructor
  · rintro ⟨U, hU, hFU⟩
    have hF : F = SoftSet.const U :=
      SoftSet.ext fun e ↦ (hFU e).trans (SoftSet.const_apply U e).symm
    subst hF
    rcases (exam1_iInf_crisp_open_iff U).mp hU with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl SoftSet.const_empty, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr SoftSet.const_univ))))]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨_, (exam1_iInf_crisp_open_iff _).mpr
        (by repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)), fun _ ↦ rfl⟩

private lemma softBoolPair_of_slices {X : Type*} {F : SoftSet X Bool} {U V : Set X}
    (hf : F false = U) (ht : F true = V) : F = softBoolPair U V := by
  refine SoftSet.ext fun e ↦ ?_
  cases e <;> simp [hf, ht]

/-- Characterization of the 12 soft open sets of `associated exam1Sigma`
($\mathcal{T}(\mathbf{\Sigma}) = \{\widetilde{\Phi}, H_1, \dots, H_{10}, \widetilde{X}\}$). -/
theorem exam1_associated_mem_iff (F : SoftSet (Fin 3) Bool) :
    (associated exam1Sigma).IsSoftOpen F ↔
      F = ∅ ∨ F = softBoolPair ∅ Set.univ ∨ F = softBoolPair ∅ {2} ∨
        F = softBoolPair Set.univ ∅ ∨ F = softBoolPair Set.univ {2} ∨
        F = softBoolPair {0} ∅ ∨ F = softBoolPair {0} Set.univ ∨
        F = softBoolPair {0} {2} ∨ F = softBoolPair {0, 1} ∅ ∨
        F = softBoolPair {0, 1} Set.univ ∨ F = softBoolPair {0, 1} {2} ∨
        F = SoftSet.univ := by
  rw [isSoftOpen_associated_iff, Bool.forall_bool, exam1_crispTopology_false,
    exam1_crispTopology_true]
  constructor
  · rintro ⟨hf, ht⟩
    rcases hf with hf | hf | hf | hf
    · rcases ht with ht | ht | ht
      · exact Or.inl (SoftSet.ext fun e ↦ by cases e <;> simp [hf, ht, SoftSet.empty_apply])
      · rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr)
      · rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr)
    · rcases ht with ht | ht | ht <;>
        (rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr))
    · rcases ht with ht | ht | ht <;>
        (rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr))
    · rcases ht with ht | ht | ht
      · rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr)
      · rw [softBoolPair_of_slices hf ht]; repeat (first | exact Or.inl rfl | apply Or.inr)
      · have huniv : F = SoftSet.univ :=
          SoftSet.ext fun e ↦ by cases e <;> simp [hf, ht, SoftSet.univ_apply]
        rw [huniv]; (repeat apply Or.inr); rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [SoftSet.empty_apply, SoftSet.univ_apply]

/-- The finite soft topology `exam1Sigma` is coarser than its associated soft topology
`associated exam1Sigma`. -/
theorem exam1_subset_associated : exam1Sigma ⊆ associated exam1Sigma :=
  subset_associated exam1Sigma

/-- The finite soft topology `exam1Sigma` is strictly coarser than `associated exam1Sigma`. -/
theorem exam1_ssubset_associated :
    exam1Sigma ⊆ associated exam1Sigma ∧ exam1Sigma ≠ associated exam1Sigma := by
  refine ⟨exam1_subset_associated, fun heq ↦ ?_⟩
  have hmem : exam1Sigma.IsSoftOpen (softBoolPair (∅ : Set (Fin 3)) Set.univ) := by
    rw [heq]
    exact (exam1_associated_mem_iff _).mpr (Or.inr (Or.inl rfl))
  have himp : (0 : Fin 3) ∈ (softBoolPair (∅ : Set (Fin 3)) Set.univ) true →
      (0 : Fin 3) ∈ (softBoolPair (∅ : Set (Fin 3)) Set.univ) false := by
    rcases isSoftOpen_exam1Sigma_iff.mp hmem with h | h | h | h | h | h <;> rw [h] <;>
      simp [exam1F1, exam1F2, exam1F3, exam1F4, SoftSet.empty_apply, SoftSet.univ_apply]
  have h0 : (0 : Fin 3) ∈ (softBoolPair (∅ : Set (Fin 3)) Set.univ) false := himp (by simp)
  simp at h0

private lemma exam1F1_not_isSoftOpen_union_formula2 : ¬ exam1UnionFormula2.IsSoftOpen exam1F1 := by
  intro hF1
  have hconst : exam1F1 false = exam1F1 true := by
    rcases (exam1_union_formula2_mem_iff exam1F1).mp hF1 with h | h | h | h | h | h <;>
      rw [h] <;> simp [SoftSet.empty_apply, SoftSet.univ_apply, SoftSet.const_apply]
  have hm : (0 : Fin 3) ∈ exam1F1 false := by simp [exam1F1]
  rw [hconst] at hm
  simp [exam1F1] at hm

private lemma const0_not_isSoftOpen_associated :
    ¬ (associated exam1Sigma).IsSoftOpen (SoftSet.const {0}) := by
  intro hG1
  have htrue : IsOpen[exam1Sigma.crispTopology true] {0} := by
    simpa [SoftSet.const_apply] using isSoftOpen_associated_iff.mp hG1 true
  rcases (exam1_crispTopology_true {0}).mp htrue with h | h | h
  · exact absurd (h ▸ (by simp : (0 : Fin 3) ∈ ({0} : Set (Fin 3)))) (by simp)
  · exact absurd (h ▸ (by simp : (0 : Fin 3) ∈ ({0} : Set (Fin 3)))) (by simp)
  · exact absurd (h.symm ▸ (by simp : (2 : Fin 3) ∈ (Set.univ : Set (Fin 3)))) (by simp)

/-- The soft topologies `exam1Sigma` and `exam1UnionFormula2` are incomparable. -/
theorem exam1_incomparable_union_formula2 :
    ¬ (exam1Sigma ⊆ exam1UnionFormula2) ∧ ¬ (exam1UnionFormula2 ⊆ exam1Sigma) :=
  ⟨fun hsub ↦ exam1F1_not_isSoftOpen_union_formula2 (hsub exam1F1 (Or.inr (Or.inl rfl))),
   fun hsub ↦ const0_not_isSoftOpen_associated
     (exam1_subset_associated _
       (hsub _ ((exam1_union_formula2_mem_iff _).mpr (Or.inr (Or.inl rfl)))))⟩

/-- The soft topologies `exam1UnionFormula2` and `associated exam1Sigma` are incomparable. -/
theorem exam1_union_formula2_incomparable_associated :
    ¬ (exam1UnionFormula2 ⊆ associated exam1Sigma) ∧
      ¬ (associated exam1Sigma ⊆ exam1UnionFormula2) :=
  ⟨fun hsub ↦ const0_not_isSoftOpen_associated
     (hsub _ ((exam1_union_formula2_mem_iff _).mpr (Or.inr (Or.inl rfl)))),
   fun hsub ↦ exam1F1_not_isSoftOpen_union_formula2
     (hsub exam1F1 (exam1_subset_associated exam1F1 (Or.inr (Or.inl rfl))))⟩

/-- Diagram 1 node identity: `exam1UnionFormula2` coincides with `formula2` applied to the
crisp topology generated by the slices of `exam1Sigma`. -/
theorem exam1_diagram1_formula2_eq :
    exam1UnionFormula2 =
      formula2 (TopologicalSpace.generateFrom
        (⋃ e : Bool, {U : Set (Fin 3) | IsOpen[exam1Sigma.crispTopology e] U})) :=
  generateFrom_iUnion_formula2_eq_formula2_generateFrom exam1Sigma.crispTopology

/-- Diagram 1 independence: `exam1Sigma` is incomparable with `formula2` applied to the crisp
topology generated by its slices. -/
theorem exam1_diagram1_incomparable :
    let τ₂ := formula2 (TopologicalSpace.generateFrom
      (⋃ e : Bool, {U : Set (Fin 3) | IsOpen[exam1Sigma.crispTopology e] U}))
    ¬ (exam1Sigma ⊆ τ₂) ∧ ¬ (τ₂ ⊆ exam1Sigma) := by
  intro τ₂
  have hτ₂ : τ₂ = exam1UnionFormula2 := exam1_diagram1_formula2_eq.symm
  rw [hτ₂]
  exact exam1_incomparable_union_formula2

end Example1

section Example3

open scoped Topology

/-- The soft set `{(false, {0}), (true, ∅)}` over `Fin 3` and `Bool` coinciding with `exam1F1`. -/
def exam3R1 : SoftSet (Fin 3) Bool := exam1F1
/-- Definitional unfolding of `exam3R1`. -/
lemma exam3R1_def : exam3R1 = exam1F1 := rfl

/-- The soft set `{(false, {0, 1}), (true, Set.univ)}` over `Fin 3` and `Bool` coinciding with
`exam1F2`. -/
def exam3R2 : SoftSet (Fin 3) Bool := exam1F2
/-- Definitional unfolding of `exam3R2`. -/
lemma exam3R2_def : exam3R2 = exam1F2 := rfl

/-- The soft set `{(false, Set.univ), (true, {2})}` over `Fin 3` and `Bool`. -/
def exam3R3 : SoftSet (Fin 3) Bool := softBoolPair Set.univ {2}
/-- Definitional unfolding of `exam3R3`. -/
lemma exam3R3_def : exam3R3 = softBoolPair Set.univ {2} := rfl

/-- The soft set `{(false, {0, 1}), (true, {2})}` over `Fin 3` and `Bool`. -/
def exam3R4 : SoftSet (Fin 3) Bool := softBoolPair {0, 1} {2}
/-- Definitional unfolding of `exam3R4`. -/
lemma exam3R4_def : exam3R4 = softBoolPair {0, 1} {2} := rfl

private lemma exam3R1_sub_R4 : exam3R1 ⊆ exam3R4 := by
  apply soft_fin3_bool_subset <;> simp [exam3R1, exam1F1, exam3R4]
private lemma exam3R4_sub_R2 : exam3R4 ⊆ exam3R2 := by
  apply soft_fin3_bool_subset <;> simp [exam3R4, exam3R2, exam1F2]
private lemma exam3R4_sub_R3 : exam3R4 ⊆ exam3R3 := by
  apply soft_fin3_bool_subset <;> simp [exam3R4, exam3R3]
private lemma exam3R1_sub_R2 : exam3R1 ⊆ exam3R2 :=
  SoftSet.subset_trans exam3R1_sub_R4 exam3R4_sub_R2
private lemma exam3R1_sub_R3 : exam3R1 ⊆ exam3R3 :=
  SoftSet.subset_trans exam3R1_sub_R4 exam3R4_sub_R3
private lemma exam3R2_inter_R3 : exam3R2 ∩ exam3R3 = exam3R4 := by
  apply soft_fin3_bool_eq <;> simp [exam3R2, exam1F2, exam3R3, exam3R4]
private lemma exam3R2_union_R3 : exam3R2 ∪ exam3R3 = SoftSet.univ := by
  apply soft_fin3_bool_eq <;> simp [exam3R2, exam1F2, exam3R3, SoftSet.univ_apply]

private lemma exam3_union_closed {F G : SoftSet (Fin 3) Bool}
    (hF : F = ∅ ∨ F = exam3R1 ∨ F = exam3R2 ∨ F = exam3R3 ∨ F = exam3R4 ∨ F = SoftSet.univ)
    (hG : G = ∅ ∨ G = exam3R1 ∨ G = exam3R2 ∨ G = exam3R3 ∨ G = exam3R4 ∨ G = SoftSet.univ) :
    F ∪ G = ∅ ∨ F ∪ G = exam3R1 ∨ F ∪ G = exam3R2 ∨ F ∪ G = exam3R3 ∨
      F ∪ G = exam3R4 ∨ F ∪ G = SoftSet.univ := by
  rcases split_6 hF with rfl | rfl | hF'
  · rw [soft_union_eq_right (fun _ ↦ Set.empty_subset _)]; exact hG
  · rw [soft_union_eq_left (fun _ ↦ Set.subset_univ _)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases split_6 hG with rfl | rfl | hG'
  · rw [soft_union_eq_left (fun _ ↦ Set.empty_subset _)]; exact hF
  · rw [soft_union_eq_right (fun _ ↦ Set.subset_univ _)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hF' with rfl | rfl | rfl | rfl <;> rcases hG' with rfl | rfl | rfl | rfl
  all_goals first | rw [soft_union_self] | rw [soft_union_eq_right exam3R1_sub_R2] |
    rw [soft_union_eq_left exam3R1_sub_R2] | rw [soft_union_eq_right exam3R1_sub_R3] |
    rw [soft_union_eq_left exam3R1_sub_R3] | rw [soft_union_eq_right exam3R1_sub_R4] |
    rw [soft_union_eq_left exam3R1_sub_R4] | rw [soft_union_eq_left exam3R4_sub_R2] |
    rw [soft_union_eq_right exam3R4_sub_R2] | rw [soft_union_eq_left exam3R4_sub_R3] |
    rw [soft_union_eq_right exam3R4_sub_R3] | rw [exam3R2_union_R3] |
    rw [soft_union_comm exam3R3 exam3R2, exam3R2_union_R3]
  all_goals repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)

/-- The 6-element soft topology `Σ' = {∅, R₁, R₂, R₃, R₄, univ}` on `Fin 3` over `Bool` generated
by `exam3R1`, `exam3R2`, `exam3R3`, and `exam3R4`. -/
@[instance_reducible]
def exam3Sigma' : SoftTopologicalSpace (Fin 3) Bool where
  IsSoftOpen F :=
    F = ∅ ∨ F = exam3R1 ∨ F = exam3R2 ∨ F = exam3R3 ∨ F = exam3R4 ∨ F = SoftSet.univ
  isSoftOpen_empty := Or.inl rfl
  isSoftOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  isSoftOpen_inter F G hF hG := by
    rcases split_6 hF with rfl | rfl | hF'
    · rw [SoftSet.empty_inter]; exact Or.inl rfl
    · rw [SoftSet.univ_inter]; exact hG
    rcases split_6 hG with rfl | rfl | hG'
    · rw [SoftSet.inter_empty]; exact Or.inl rfl
    · rw [SoftSet.inter_univ]; exact hF
    rcases hF' with rfl | rfl | rfl | rfl <;> rcases hG' with rfl | rfl | rfl | rfl
    all_goals first | rw [soft_inter_self] | rw [soft_inter_eq_left exam3R1_sub_R2] |
      rw [soft_inter_eq_right exam3R1_sub_R2] | rw [soft_inter_eq_left exam3R1_sub_R3] |
      rw [soft_inter_eq_right exam3R1_sub_R3] | rw [soft_inter_eq_left exam3R1_sub_R4] |
      rw [soft_inter_eq_right exam3R1_sub_R4] | rw [soft_inter_eq_right exam3R4_sub_R2] |
      rw [soft_inter_eq_left exam3R4_sub_R2] | rw [soft_inter_eq_right exam3R4_sub_R3] |
      rw [soft_inter_eq_left exam3R4_sub_R3] | rw [exam3R2_inter_R3] |
      rw [SoftSet.inter_comm exam3R3 exam3R2, exam3R2_inter_R3]
    all_goals repeat (first | exact Or.inl rfl | apply Or.inr)
  isSoftOpen_sUnion _ hS := by
    exact soft_sUnion_of_list [∅, exam3R1, exam3R2, exam3R3, exam3R4, SoftSet.univ]
      (fun F ↦ F = ∅ ∨ F = exam3R1 ∨ F = exam3R2 ∨ F = exam3R3 ∨ F = exam3R4 ∨ F = SoftSet.univ)
      (Or.inl rfl) (fun _ _ hA hB ↦ exam3_union_closed hA hB)
      (fun F hF ↦ by rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;> simp) hS

/-- Characterization of soft openness in `exam3Sigma'`. -/
lemma isSoftOpen_exam3Sigma'_iff {F : SoftSet (Fin 3) Bool} :
    exam3Sigma'.IsSoftOpen F ↔
      F = ∅ ∨ F = exam3R1 ∨ F = exam3R2 ∨ F = exam3R3 ∨ F = exam3R4 ∨ F = SoftSet.univ :=
  Iff.rfl

private lemma exam1F4_sub_exam3R4 : exam1F4 ⊆ exam3R4 := by
  apply soft_fin3_bool_subset <;> simp [exam1F4, exam3R4]
private lemma exam1F3_sub_exam3R4 : exam1F3 ⊆ exam3R4 :=
  SoftSet.subset_trans exam1F3_sub_F4 exam1F4_sub_exam3R4
private lemma exam1F3_sub_exam3R3 : exam1F3 ⊆ exam3R3 :=
  SoftSet.subset_trans exam1F3_sub_exam3R4 exam3R4_sub_R3
private lemma exam1F4_sub_exam3R3 : exam1F4 ⊆ exam3R3 :=
  SoftSet.subset_trans exam1F4_sub_exam3R4 exam3R4_sub_R3

private lemma exam1_inter_exam3_cross {F G : SoftSet (Fin 3) Bool}
    (hF : exam1Sigma.IsSoftOpen F) (hG : exam3Sigma'.IsSoftOpen G) :
    exam1Sigma.IsSoftOpen (F ∩ G) ∨ exam3Sigma'.IsSoftOpen (F ∩ G) := by
  rcases isSoftOpen_exam1Sigma_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [SoftSet.empty_inter]; exact exam1Sigma.isSoftOpen_empty)
  · exact Or.inr (exam3Sigma'.isSoftOpen_inter _ _ (Or.inr (Or.inl rfl)) hG)
  · exact Or.inr (exam3Sigma'.isSoftOpen_inter _ _ (Or.inr (Or.inr (Or.inl rfl))) hG)
  · rcases isSoftOpen_exam3Sigma'_iff.mp hG with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by rw [SoftSet.inter_empty]; exact exam1Sigma.isSoftOpen_empty) |
        exact Or.inl (exam1Sigma.isSoftOpen_inter _ _ hF (Or.inr (Or.inl rfl))) |
        exact Or.inl (exam1Sigma.isSoftOpen_inter _ _ hF (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inl (by rw [soft_inter_eq_left exam1F3_sub_exam3R3]; exact hF) |
        exact Or.inl (by rw [soft_inter_eq_left exam1F3_sub_exam3R4]; exact hF) |
        exact Or.inl (by rw [SoftSet.inter_univ]; exact hF)
  · rcases isSoftOpen_exam3Sigma'_iff.mp hG with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by rw [SoftSet.inter_empty]; exact exam1Sigma.isSoftOpen_empty) |
        exact Or.inl (exam1Sigma.isSoftOpen_inter _ _ hF (Or.inr (Or.inl rfl))) |
        exact Or.inl (exam1Sigma.isSoftOpen_inter _ _ hF (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inl (by rw [soft_inter_eq_left exam1F4_sub_exam3R3]; exact hF) |
        exact Or.inl (by rw [soft_inter_eq_left exam1F4_sub_exam3R4]; exact hF) |
        exact Or.inl (by rw [SoftSet.inter_univ]; exact hF)
  · exact Or.inr (by rw [SoftSet.univ_inter]; exact hG)

private lemma exam1_union_exam3_cross {F G : SoftSet (Fin 3) Bool}
    (hF : exam1Sigma.IsSoftOpen F) (hG : exam3Sigma'.IsSoftOpen G) :
    exam1Sigma.IsSoftOpen (F ∪ G) ∨ exam3Sigma'.IsSoftOpen (F ∪ G) := by
  rcases isSoftOpen_exam1Sigma_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (by rw [soft_union_eq_right (fun _ ↦ Set.empty_subset _)]; exact hG)
  · exact Or.inr (exam3Sigma'.isSoftOpen_union (Or.inr (Or.inl rfl)) hG)
  · exact Or.inr (exam3Sigma'.isSoftOpen_union (Or.inr (Or.inr (Or.inl rfl))) hG)
  · rcases isSoftOpen_exam3Sigma'_iff.mp hG with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by rw [soft_union_eq_left (fun _ ↦ Set.empty_subset _)]; exact hF) |
        exact Or.inl (exam1Sigma.isSoftOpen_union hF (Or.inr (Or.inl rfl))) |
        exact Or.inl (exam1Sigma.isSoftOpen_union hF (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inr (by rw [soft_union_eq_right exam1F3_sub_exam3R3]; exact hG) |
        exact Or.inr (by rw [soft_union_eq_right exam1F3_sub_exam3R4]; exact hG) |
        exact Or.inl (by
          rw [soft_union_eq_right (fun _ ↦ Set.subset_univ _)]; exact exam1Sigma.isSoftOpen_univ)
  · rcases isSoftOpen_exam3Sigma'_iff.mp hG with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by rw [soft_union_eq_left (fun _ ↦ Set.empty_subset _)]; exact hF) |
        exact Or.inl (exam1Sigma.isSoftOpen_union hF (Or.inr (Or.inl rfl))) |
        exact Or.inl (exam1Sigma.isSoftOpen_union hF (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inr (by rw [soft_union_eq_right exam1F4_sub_exam3R3]; exact hG) |
        exact Or.inr (by rw [soft_union_eq_right exam1F4_sub_exam3R4]; exact hG) |
        exact Or.inl (by
          rw [soft_union_eq_right (fun _ ↦ Set.subset_univ _)]; exact exam1Sigma.isSoftOpen_univ)
  · exact Or.inl
      (by rw [soft_union_eq_left (fun _ ↦ Set.subset_univ _)]; exact exam1Sigma.isSoftOpen_univ)

/-- The union soft topology `exam1Sigma ∪ exam3Sigma'` on `Fin 3` over `Bool`, verified directly
to satisfy the soft topology axioms. -/
@[instance_reducible]
def exam3SigmaHat : SoftTopologicalSpace (Fin 3) Bool where
  IsSoftOpen F := exam1Sigma.IsSoftOpen F ∨ exam3Sigma'.IsSoftOpen F
  isSoftOpen_empty := Or.inl exam1Sigma.isSoftOpen_empty
  isSoftOpen_univ := Or.inl exam1Sigma.isSoftOpen_univ
  isSoftOpen_inter F G hF hG := by
    rcases hF with hF | hF <;> rcases hG with hG | hG
    · exact Or.inl (exam1Sigma.isSoftOpen_inter F G hF hG)
    · exact exam1_inter_exam3_cross hF hG
    · rw [SoftSet.inter_comm]
      exact exam1_inter_exam3_cross hG hF
    · exact Or.inr (exam3Sigma'.isSoftOpen_inter F G hF hG)
  isSoftOpen_sUnion _ hS := by
    exact soft_sUnion_of_list
      [∅, exam1F1, exam1F2, exam1F3, exam1F4, exam3R3, exam3R4, SoftSet.univ]
      (fun F ↦ exam1Sigma.IsSoftOpen F ∨ exam3Sigma'.IsSoftOpen F)
      (Or.inl exam1Sigma.isSoftOpen_empty)
      (fun A B hA hB ↦ by
        rcases hA with hA | hA <;> rcases hB with hB | hB
        · exact Or.inl (exam1Sigma.isSoftOpen_union hA hB)
        · exact exam1_union_exam3_cross hA hB
        · rw [soft_union_comm]
          exact exam1_union_exam3_cross hB hA
        · exact Or.inr (exam3Sigma'.isSoftOpen_union hA hB))
      (fun F hF ↦ by
        rcases hF with h | h
        · rcases isSoftOpen_exam1Sigma_iff.mp h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · rcases isSoftOpen_exam3Sigma'_iff.mp h with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [exam3R1, exam3R2])
      hS

/-- Characterization of soft openness in `exam3SigmaHat`. -/
lemma isSoftOpen_exam3SigmaHat_iff {F : SoftSet (Fin 3) Bool} :
    exam3SigmaHat.IsSoftOpen F ↔ exam1Sigma.IsSoftOpen F ∨ exam3Sigma'.IsSoftOpen F :=
  Iff.rfl

private lemma exam1F3_not_isSoftOpen_exam3 : ¬ exam3Sigma'.IsSoftOpen exam1F3 := by
  intro h
  have hmem : (0 : Fin 3) ∈ exam1F3 false ∨ (2 : Fin 3) ∉ exam1F3 true := by
    rcases isSoftOpen_exam3Sigma'_iff.mp h with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
      simp [exam3R1, exam1F1, exam3R2, exam1F2, exam3R3, exam3R4, SoftSet.empty_apply,
        SoftSet.univ_apply]
  rcases hmem with h0 | h2
  · simp [exam1F3] at h0
  · exact h2 (by simp [exam1F3])

private lemma exam3R3_not_isSoftOpen_exam1 : ¬ exam1Sigma.IsSoftOpen exam3R3 := by
  intro h
  have himp : (1 : Fin 3) ∈ exam3R3 false → (1 : Fin 3) ∈ exam3R3 true := by
    rcases isSoftOpen_exam1Sigma_iff.mp h with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
      simp [exam1F1, exam1F2, exam1F3, exam1F4, SoftSet.empty_apply, SoftSet.univ_apply]
  have h1 : (1 : Fin 3) ∈ exam3R3 true := himp (by simp [exam3R3])
  simp [exam3R3] at h1

/-- The soft topologies `exam1Sigma` and `exam3Sigma'` are incomparable. -/
theorem exam3_incomparable :
    ¬ (exam1Sigma ⊆ exam3Sigma') ∧ ¬ (exam3Sigma' ⊆ exam1Sigma) :=
  ⟨fun hsub ↦ exam1F3_not_isSoftOpen_exam3 (hsub exam1F3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
   fun hsub ↦ exam3R3_not_isSoftOpen_exam1 (hsub exam3R3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩

/-- The union soft topology `exam3SigmaHat` is strictly finer than both `exam1Sigma` and
`exam3Sigma'`. -/
theorem exam3_hat_finer :
    exam1Sigma ⊆ exam3SigmaHat ∧ exam3Sigma' ⊆ exam3SigmaHat ∧
      exam1Sigma ≠ exam3SigmaHat ∧ exam3Sigma' ≠ exam3SigmaHat := by
  refine ⟨fun _ h ↦ Or.inl h, fun _ h ↦ Or.inr h, ?_, ?_⟩
  · intro heq; apply exam3R3_not_isSoftOpen_exam1; rw [heq]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · intro heq; apply exam1F3_not_isSoftOpen_exam3; rw [heq]
    exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private lemma exam3_crispTopology_false (U : Set (Fin 3)) :
    IsOpen[exam3Sigma'.crispTopology false] U ↔
      U = ∅ ∨ U = {0} ∨ U = {0, 1} ∨ U = Set.univ := by
  rw [isOpen_crispTopology_iff]; constructor
  · rintro ⟨F, hF, rfl⟩
    rcases isSoftOpen_exam3Sigma'_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨∅, exam3Sigma'.isSoftOpen_empty, rfl⟩, ⟨exam3R1, Or.inr (Or.inl rfl), rfl⟩,
      ⟨exam3R2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩,
      ⟨SoftSet.univ, exam3Sigma'.isSoftOpen_univ, rfl⟩]

private lemma exam3_crispTopology_true (U : Set (Fin 3)) :
    IsOpen[exam3Sigma'.crispTopology true] U ↔ U = ∅ ∨ U = {2} ∨ U = Set.univ := by
  rw [isOpen_crispTopology_iff]; constructor
  · rintro ⟨F, hF, rfl⟩
    rcases isSoftOpen_exam3Sigma'_iff.mp hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
      repeat (first | exact Or.inl rfl | exact Or.inr rfl | apply Or.inr)
  · rintro (rfl | rfl | rfl)
    exacts [⟨∅, exam3Sigma'.isSoftOpen_empty, rfl⟩,
      ⟨exam3R3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩,
      ⟨SoftSet.univ, exam3Sigma'.isSoftOpen_univ, rfl⟩]

/-- Non-uniqueness of parameterized crisp topologies: `exam3Sigma'` and `exam3SigmaHat` induce the
exact same parameterized crisp topologies as `exam1Sigma`. -/
theorem exam3_same_crisp :
    (∀ e : Bool, exam3Sigma'.crispTopology e = exam1Sigma.crispTopology e) ∧
      (∀ e : Bool, exam3SigmaHat.crispTopology e = exam1Sigma.crispTopology e) := by
  have hprime : ∀ e : Bool, exam3Sigma'.crispTopology e = exam1Sigma.crispTopology e :=
    fun e ↦ by
      ext U; cases e
      · exact (exam3_crispTopology_false U).trans (exam1_crispTopology_false U).symm
      · exact (exam3_crispTopology_true U).trans (exam1_crispTopology_true U).symm
  refine ⟨hprime, fun e ↦ ?_⟩
  ext U
  rw [isOpen_crispTopology_iff]
  constructor
  · rintro ⟨F, hF, rfl⟩
    rcases isSoftOpen_exam3SigmaHat_iff.mp hF with h1 | h3
    · exact (isOpen_crispTopology_iff exam1Sigma e (F e)).mpr ⟨F, h1, rfl⟩
    · rw [← hprime e]; exact (isOpen_crispTopology_iff exam3Sigma' e (F e)).mpr ⟨F, h3, rfl⟩
  · intro hU
    obtain ⟨F, hF, rfl⟩ := (isOpen_crispTopology_iff exam1Sigma e U).mp hU
    exact ⟨F, Or.inl hF, rfl⟩

/-- Non-uniqueness of the associated soft topology: `exam1Sigma`, `exam3Sigma'`, and
`exam3SigmaHat` all generate the same associated soft topology. -/
theorem exam3_same_associated :
    associated exam3Sigma' = associated exam1Sigma ∧
      associated exam3SigmaHat = associated exam1Sigma := by
  rw [associated_def, associated_def, associated_def]
  exact ⟨congrArg formula1 (funext exam3_same_crisp.1),
    congrArg formula1 (funext exam3_same_crisp.2)⟩

/-- The union soft topology `exam3SigmaHat` coincides with the soft topology generated by
`exam1Sigma ∪ exam3Sigma'`. -/
theorem exam3_hat_eq_generateFrom_union :
    exam3SigmaHat =
      generateFrom ({F | exam1Sigma.IsSoftOpen F} ∪ {F | exam3Sigma'.IsSoftOpen F}) := by
  refine SoftTopologicalSpace.subset_antisymm ?_ ?_
  · rintro F (h1 | h3)
    · exact isSoftOpen_generateFrom_of_mem (Or.inl h1)
    · exact isSoftOpen_generateFrom_of_mem (Or.inr h3)
  · rw [generateFrom_subset_iff]
    rintro F (h1 | h3)
    · exact Or.inl h1
    · exact Or.inr h3

end Example3

end Papers.arxiv_2302_05691

end
