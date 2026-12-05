module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.Defs

/-!
# Generalized Cayley Subsets, Graphs, and Cayley Sum Graphs

This module formalizes generalized Cayley subsets `IsGenCayleySet α S`, generalized Cayley graphs
`genCayleyGraph α S` (`GC(G, S, α)`), their specialization to `mulCayley` when `α = 1`, their
odd-cardinality parity obstruction in `genCayleyBigOmega`, their regularity degree, and Cayley sum
graphs `cayleySumGraph S` (`Cay⁺(G, S)`) under `invAut G`.

## Main declarations

* `Papers.«arxiv-2310.19370».IsGenCayleySet`,
  `Papers.«arxiv-2310.19370».isGenCayleySet_iff_disjoint_and_image_inv`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.inter_genCayleyBigOmega_nonempty_of_odd`,
  `Papers.«arxiv-2310.19370».not_exists_isGenCayleySet_odd_of_genCayleyBigOmega_eq_empty`.
* `Papers.«arxiv-2310.19370».genCayleyGraph`,
  `Papers.«arxiv-2310.19370».genCayleyGraph_one`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.genCayleyGraph_adj`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.degree_genCayleyGraph`,
  `Papers.«arxiv-2310.19370».IsGenCayleySet.isRegularOfDegree_iff`.
* `Papers.«arxiv-2310.19370».cayleySumGraph`,
  `Papers.«arxiv-2310.19370».cayleySumGraph_eq_genCayleyGraph_invAut`,
  `Papers.«arxiv-2310.19370».isGenCayleySet_invAut_iff`,
  `Papers.«arxiv-2310.19370».IsSquareFreeSet.cayleySumGraph_adj`,
  `Papers.«arxiv-2310.19370».IsSquareFreeSet.isRegularOfDegree_cayleySumGraph_iff`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 1:

* Section 1, Definition 1.1 (`\label{def1.1}`) and subsequent remarks:
  `IsGenCayleySet`, `isGenCayleySet_iff_disjoint_and_image_inv`,
  `IsGenCayleySet.apply_inv_mem_of_mem_mho`,
  `IsGenCayleySet.exists_mem_genCayleyBigOmega_of_odd`,
  `IsGenCayleySet.inter_genCayleyBigOmega_nonempty_of_odd`,
  `not_exists_isGenCayleySet_odd_of_genCayleyBigOmega_eq_empty`,
  `genCayleyGraph`, `genCayleyGraph_one`, `IsGenCayleySet.genCayleyGraph_adj`,
  `IsGenCayleySet.degree_genCayleyGraph`, `IsGenCayleySet.isRegularOfDegree_iff`.
* Section 1, Cayley sum graphs $Cay^+(G, S)$:
  `cayleySumGraph`, `cayleySumGraph_eq_genCayleyGraph_invAut`,
  `isGenCayleySet_invAut_iff`, `IsSquareFreeSet.isGenCayleySet_invAut`,
  `IsSquareFreeSet.cayleySumGraph_adj`,
  `IsSquareFreeSet.degree_cayleySumGraph`,
  `IsSquareFreeSet.isRegularOfDegree_cayleySumGraph_iff`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Pointwise

/-! ### 1. Generalized Cayley Subsets and Generalized Cayley Graphs -/

section PrivateHelpers

private lemma even_card_of_involutive_no_fixed {α : Type*} (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S = ∅
    · subst hS
      simp [← hn]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hfx : f x ∈ S := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      have hfx_erase : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      set S' : Finset α := (S.erase x).erase (f x)
      have hcard_erase1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
      have hcard_erase2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_erase
      have hlt : S'.card < n := by omega
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hy1 : y ≠ f x ∧ y ∈ S.erase x := Finset.mem_erase.mp hy
        have hy2 : y ≠ x ∧ y ∈ S := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro hfy
          apply hy2.1
          calc y = f (f y) := (hinv y hy2.2).symm
            _ = f (f x) := by rw [hfy]
            _ = x := hinv x hx
        · intro hfy
          apply hy1.1
          calc y = f (f y) := (hinv y hy2.2).symm
            _ = f x := by rw [hfy]
      have hsub : ∀ y ∈ S', y ∈ S := fun y hy ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      have heven' : Even S'.card :=
        ih S'.card hlt S' (fun y hy ↦ hmem' y hy) (fun y hy ↦ hinv y (hsub y hy))
          (fun y hy ↦ hne y (hsub y hy)) rfl
      have hn_eq : n = S'.card + 2 := by omega
      rw [hn_eq]
      exact heven'.add ⟨1, rfl⟩

end PrivateHelpers

section GenCayley

variable {G : Type*} [Group G]

/-- `IsGenCayleySet α S` states that `S ⊆ G` is a generalized Cayley subset of `G` induced by
`α : MulAut G`:
1. `α * α = 1`,
2. `∀ g : G, α g⁻¹ * g ∉ S`, and
3. `∀ g h : G, α h⁻¹ * g ∈ S → α g⁻¹ * h ∈ S`. -/
@[expose] def IsGenCayleySet (α : MulAut G) (S : Set G) : Prop :=
  α * α = 1 ∧ (∀ g : G, α g⁻¹ * g ∉ S) ∧ (∀ g h : G, α h⁻¹ * g ∈ S → α g⁻¹ * h ∈ S)

/-- Definitional equality for `IsGenCayleySet`. -/
theorem isGenCayleySet_def (α : MulAut G) (S : Set G) :
    IsGenCayleySet α S =
      (α * α = 1 ∧ (∀ g : G, α g⁻¹ * g ∉ S) ∧ (∀ g h : G, α h⁻¹ * g ∈ S → α g⁻¹ * h ∈ S)) := rfl

/-- If `IsGenCayleySet α S`, then `α * α = 1`. -/
theorem IsGenCayleySet.mul_self {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    α * α = 1 := hS.1

/-- If `IsGenCayleySet α S`, then `α (α g) = g` for all `g : G`. -/
theorem IsGenCayleySet.apply_apply {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) (g : G) :
    α (α g) = g := by
  simpa using DFunLike.congr_fun hS.mul_self g

/-- If `IsGenCayleySet α S`, then `α g⁻¹ * g ∉ S` for all `g : G`. -/
theorem IsGenCayleySet.notMem_omega {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) (g : G) :
    α g⁻¹ * g ∉ S := hS.2.1 g

/-- Symmetry condition for a generalized Cayley subset: `α h⁻¹ * g ∈ S → α g⁻¹ * h ∈ S`. -/
theorem IsGenCayleySet.symm_mem {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) {g h : G}
    (hgh : α h⁻¹ * g ∈ S) : α g⁻¹ * h ∈ S := hS.2.2 g h hgh

/-- The identity element `1` never lies in a generalized Cayley subset `S`. -/
theorem IsGenCayleySet.one_notMem {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    (1 : G) ∉ S := by
  simpa using hS.notMem_omega 1

/-- For any `α : MulAut G` satisfying `α * α = 1`, `∅` is a generalized Cayley subset. -/
theorem isGenCayleySet_empty {α : MulAut G} (hα : α * α = 1) : IsGenCayleySet α (∅ : Set G) :=
  ⟨hα, fun _ ↦ Set.notMem_empty _, fun _ _ h ↦ h⟩

/-- Under `α * α = 1`, `IsGenCayleySet α S` holds if and only if `S` is disjoint from
`genCayleyOmega α` and `α '' S⁻¹ = S`. -/
theorem isGenCayleySet_iff_disjoint_and_image_inv {α : MulAut G} {S : Set G} (hα : α * α = 1) :
    IsGenCayleySet α S ↔ Disjoint S (genCayleyOmega α) ∧ α '' S⁻¹ = S := by
  have hα2 : ∀ x : G, α (α x) = x := fun x ↦ by simpa using DFunLike.congr_fun hα x
  rw [isGenCayleySet_def]
  refine ⟨fun ⟨_, hnot, hsymm⟩ ↦ ⟨?_, ?_⟩, fun ⟨hdisj, himg⟩ ↦ ⟨hα, ?_, ?_⟩⟩
  · refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨g, rfl⟩
    exact hnot g hx
  · ext x
    simp only [Set.mem_image, Set.mem_inv]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : α (1 : G)⁻¹ * y⁻¹ ∈ S := by simpa using hy
      have h2 := hsymm y⁻¹ 1 h1
      simpa using h2
    · intro hx
      refine ⟨(α x⁻¹)⁻¹, ?_, by simp [hα2]⟩
      have h1 : α (1 : G)⁻¹ * x ∈ S := by simpa using hx
      have h2 := hsymm x 1 h1
      simpa using h2
  · intro g hg
    exact Set.disjoint_left.mp hdisj hg ⟨g, rfl⟩
  · intro g h hgh
    have hmem : α (α h⁻¹ * g)⁻¹ ∈ α '' S⁻¹ :=
      ⟨(α h⁻¹ * g)⁻¹, Set.inv_mem_inv.mpr hgh, rfl⟩
    rw [himg] at hmem
    simpa [mul_inv_rev, map_mul, hα2] using hmem

/-- Every generalized Cayley subset `S` induced by `α` is disjoint from `genCayleyOmega α`. -/
theorem IsGenCayleySet.disjoint_genCayleyOmega {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) : Disjoint S (genCayleyOmega α) :=
  ((isGenCayleySet_iff_disjoint_and_image_inv hS.mul_self).mp hS).1

/-- Every generalized Cayley subset `S` induced by `α` satisfies `α '' S⁻¹ = S`. -/
theorem IsGenCayleySet.image_inv_eq {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    α '' S⁻¹ = S :=
  ((isGenCayleySet_iff_disjoint_and_image_inv hS.mul_self).mp hS).2

/-- If `IsGenCayleySet α S` and `s ∈ S`, then `α s⁻¹ ∈ S`. -/
theorem IsGenCayleySet.apply_inv_mem {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S)
    {s : G} (hs : s ∈ S) : α s⁻¹ ∈ S :=
  hS.image_inv_eq ▸ ⟨s⁻¹, Set.inv_mem_inv.mpr hs, rfl⟩

/-- Every generalized Cayley subset `S` induced by `α` satisfies `α '' S = S⁻¹`. -/
theorem IsGenCayleySet.image_eq_inv {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S) :
    α '' S = S⁻¹ := by
  ext x
  simp only [Set.mem_image, Set.mem_inv]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa [map_inv] using hS.apply_inv_mem hs
  · intro hx
    exact ⟨α x, by simpa using hS.apply_inv_mem hx, hS.apply_apply x⟩

/-- If `IsGenCayleySet α S` and `s ∈ S ∩ genCayleyMho α`, then `α s⁻¹` is a second element of
`S` distinct from `s`. -/
theorem IsGenCayleySet.apply_inv_mem_of_mem_mho {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {s : G} (hs : s ∈ S ∩ genCayleyMho α) :
    α s⁻¹ ∈ S ∧ α s⁻¹ ≠ s := by
  refine ⟨hS.apply_inv_mem hs.1, fun heq ↦ hs.2 ?_⟩
  calc α s = α (α s⁻¹) := by rw [heq]
    _ = s⁻¹ := hS.apply_apply s⁻¹

/-- Finset parity lemma: if `S : Finset G` is a generalized Cayley subset of odd cardinality, then
`S` contains at least one element of `genCayleyBigOmega α`. -/
theorem IsGenCayleySet.exists_mem_genCayleyBigOmega_of_odd {α : MulAut G} {S : Finset G}
    (hS : IsGenCayleySet α (S : Set G)) (hOdd : Odd S.card) :
    ∃ s ∈ S, s ∈ genCayleyBigOmega α := by
  classical
  by_contra! hnone
  have hmho : ∀ s ∈ S, s ∈ (S : Set G) ∩ genCayleyMho α := by
    intro s hs
    have hnotOm : s ∉ genCayleyOmega α :=
      Set.disjoint_left.mp hS.disjoint_genCayleyOmega hs
    have hnotBig : s ∉ genCayleyBigOmega α := hnone s hs
    refine ⟨hs, ?_⟩
    rw [mem_genCayleyMho]
    exact fun hinv ↦ hnotBig ⟨hnotOm, hinv⟩
  have heven : Even S.card :=
    even_card_of_involutive_no_fixed S (fun x ↦ α x⁻¹)
      (fun s hs ↦ Finset.mem_coe.mp (hS.apply_inv_mem hs))
      (fun s _ ↦ by simp [hS.apply_apply])
      (fun s hs ↦ (hS.apply_inv_mem_of_mem_mho (hmho s hs)).2)
  exact (Nat.not_even_iff_odd.mpr hOdd) heven

/-- On a finite group `G`, any generalized Cayley subset `S` of odd cardinality intersects
`genCayleyBigOmega α` nontrivially. -/
theorem IsGenCayleySet.inter_genCayleyBigOmega_nonempty_of_odd [Finite G] {α : MulAut G}
    {S : Set G} (hS : IsGenCayleySet α S) (hOdd : Odd S.ncard) :
    (S ∩ genCayleyBigOmega α).Nonempty := by
  have hSfin : S.Finite := Set.toFinite S
  let T : Finset G := hSfin.toFinset
  have hTcoe : (T : Set G) = S := hSfin.coe_toFinset
  have hTcard : T.card = S.ncard := (Set.ncard_eq_toFinset_card S hSfin).symm
  obtain ⟨s, hsT, hsBig⟩ :=
    (hTcoe.symm ▸ hS).exists_mem_genCayleyBigOmega_of_odd (hTcard.symm ▸ hOdd)
  exact ⟨s, hTcoe ▸ Finset.mem_coe.mpr hsT, hsBig⟩

/-- On a finite group `G`, if `genCayleyBigOmega α = ∅`, then `G` admits no generalized Cayley
subset of odd cardinality induced by `α`. -/
theorem not_exists_isGenCayleySet_odd_of_genCayleyBigOmega_eq_empty [Finite G] {α : MulAut G}
    (hΩ : genCayleyBigOmega α = ∅) :
    ¬ ∃ S : Set G, IsGenCayleySet α S ∧ Odd S.ncard := by
  rintro ⟨S, hS, hOdd⟩
  obtain ⟨s, _, hs⟩ := hS.inter_genCayleyBigOmega_nonempty_of_odd hOdd
  simp [hΩ] at hs

/-- Finset version of `not_exists_isGenCayleySet_odd_of_genCayleyBigOmega_eq_empty` (valid over any
group `G`): if `genCayleyBigOmega α = ∅`, no finite subset of odd cardinality is a generalized
Cayley subset induced by `α`. -/
theorem not_exists_isGenCayleySet_coe_odd_of_genCayleyBigOmega_eq_empty {α : MulAut G}
    (hΩ : genCayleyBigOmega α = ∅) :
    ¬ ∃ S : Finset G, IsGenCayleySet α (S : Set G) ∧ Odd S.card := by
  rintro ⟨S, hS, hOdd⟩
  obtain ⟨s, _, hs⟩ := hS.exists_mem_genCayleyBigOmega_of_odd hOdd
  simp [hΩ] at hs

/-- The generalized Cayley graph `GC(G, S, α)` on vertex type `G`, constructed via
`SimpleGraph.fromRel` from the relation `α g⁻¹ * h ∈ S`. When `IsGenCayleySet α S` holds, this
relation is already irreflexive and symmetric, so adjacency coincides with `α g⁻¹ * h ∈ S`. -/
@[expose] def genCayleyGraph (α : MulAut G) (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun g h ↦ α g⁻¹ * h ∈ S)

/-- Definitional equality for `genCayleyGraph`. -/
theorem genCayleyGraph_def (α : MulAut G) (S : Set G) :
    genCayleyGraph α S = SimpleGraph.fromRel (fun g h ↦ α g⁻¹ * h ∈ S) := rfl

/-- Unconditional adjacency characterization in `genCayleyGraph α S`. -/
theorem genCayleyGraph_adj' (α : MulAut G) (S : Set G) (g h : G) :
    (genCayleyGraph α S).Adj g h ↔ g ≠ h ∧ (α g⁻¹ * h ∈ S ∨ α h⁻¹ * g ∈ S) := Iff.rfl

/-- Adjacency in `genCayleyGraph α S` is decidable when equality on `G` and membership in `S` are
decidable. -/
instance instDecidableRelGenCayleyGraphAdj [DecidableEq G] (α : MulAut G) (S : Set G)
    [DecidablePred (· ∈ S)] : DecidableRel (genCayleyGraph α S).Adj :=
  fun g h ↦ decidable_of_iff (g ≠ h ∧ (α g⁻¹ * h ∈ S ∨ α h⁻¹ * g ∈ S))
    (genCayleyGraph_adj' α S g h).symm

/-- Scoped `LocallyFinite` instance for `genCayleyGraph α S` on finite decidable groups. -/
scoped instance instLocallyFiniteGenCayleyGraph [Fintype G] [DecidableEq G] (α : MulAut G)
    (S : Set G) [DecidablePred (· ∈ S)] : (genCayleyGraph α S).LocallyFinite :=
  fun _ ↦ Subtype.fintype _

/-- At the identity automorphism `1 : MulAut G`, `genCayleyGraph 1 S` is the standard Cayley graph
`SimpleGraph.mulCayley S`. -/
@[simp]
theorem genCayleyGraph_one (S : Set G) :
    genCayleyGraph (1 : MulAut G) S = SimpleGraph.mulCayley S := by
  ext g h
  simp [genCayleyGraph_adj', SimpleGraph.mulCayley_adj]

/-- For a generalized Cayley subset `S` induced by `α`, two vertices `g, h : G` are adjacent in
`genCayleyGraph α S` if and only if `α g⁻¹ * h ∈ S`. -/
theorem IsGenCayleySet.genCayleyGraph_adj {α : MulAut G} {S : Set G} (hS : IsGenCayleySet α S)
    {g h : G} : (genCayleyGraph α S).Adj g h ↔ α g⁻¹ * h ∈ S := by
  rw [genCayleyGraph_adj']
  refine ⟨?_, fun hmem ↦ ⟨?_, Or.inl hmem⟩⟩
  · rintro ⟨_, hmem | hmem⟩
    · exact hmem
    · exact hS.symm_mem hmem
  · rintro rfl
    exact hS.notMem_omega g hmem

/-- Existential adjacency characterization: when `IsGenCayleySet α S`, `g` and `h` are adjacent in
`genCayleyGraph α S` if and only if `h = α g * s` for some `s ∈ S`. -/
theorem IsGenCayleySet.genCayleyGraph_adj_iff_exists {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) {g h : G} :
    (genCayleyGraph α S).Adj g h ↔ ∃ s ∈ S, h = α g * s := by
  rw [hS.genCayleyGraph_adj]
  constructor
  · intro hmem
    exact ⟨α g⁻¹ * h, hmem, by simp [map_inv]⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [map_inv] using hs

/-- The neighbor set of any vertex `g : G` in `genCayleyGraph α S` is `(α g * ·) '' S`. -/
theorem IsGenCayleySet.neighborSet_genCayleyGraph {α : MulAut G} {S : Set G}
    (hS : IsGenCayleySet α S) (g : G) :
    (genCayleyGraph α S).neighborSet g = (α g * ·) '' S := by
  ext h
  simp only [mem_neighborSet, hS.genCayleyGraph_adj_iff_exists, Set.mem_image]
  exact ⟨fun ⟨s, hs, hEq⟩ ↦ ⟨s, hs, hEq.symm⟩, fun ⟨s, hs, hEq⟩ ↦ ⟨s, hs, hEq.symm⟩⟩

/-- Every vertex of `genCayleyGraph α S` on a finite group `G` has degree `S.ncard`. -/
theorem IsGenCayleySet.degree_genCayleyGraph [Fintype G] [DecidableEq G] {α : MulAut G}
    {S : Set G} [DecidablePred (· ∈ S)] (hS : IsGenCayleySet α S) (g : G) :
    (genCayleyGraph α S).degree g = S.ncard := by
  rw [← ncard_neighborSet, hS.neighborSet_genCayleyGraph g,
    Set.ncard_image_of_injective S (mul_right_injective (α g))]

/-- Finset version of `IsGenCayleySet.degree_genCayleyGraph`. -/
theorem IsGenCayleySet.degree_genCayleyGraph_coe [Fintype G] [DecidableEq G] {α : MulAut G}
    {S : Finset G} (hS : IsGenCayleySet α (S : Set G)) (g : G) :
    (genCayleyGraph α (S : Set G)).degree g = S.card := by
  rw [hS.degree_genCayleyGraph g, Set.ncard_coe_finset]

/-- On a finite group `G`, `genCayleyGraph α S` is regular of degree `S.ncard`. -/
theorem IsGenCayleySet.isRegularOfDegree_genCayleyGraph [Fintype G] [DecidableEq G] {α : MulAut G}
    {S : Set G} [DecidablePred (· ∈ S)] (hS : IsGenCayleySet α S) :
    (genCayleyGraph α S).IsRegularOfDegree S.ncard :=
  fun g ↦ hS.degree_genCayleyGraph g

/-- Finset version of `IsGenCayleySet.isRegularOfDegree_genCayleyGraph`. -/
theorem IsGenCayleySet.isRegularOfDegree_genCayleyGraph_coe [Fintype G] [DecidableEq G]
    {α : MulAut G} {S : Finset G} (hS : IsGenCayleySet α (S : Set G)) :
    (genCayleyGraph α (S : Set G)).IsRegularOfDegree S.card :=
  fun g ↦ hS.degree_genCayleyGraph_coe g

/-- On a finite group `G`, `genCayleyGraph α S` is `k`-regular if and only if `S.ncard = k`. -/
theorem IsGenCayleySet.isRegularOfDegree_iff [Fintype G] [DecidableEq G] {α : MulAut G}
    {S : Set G} [DecidablePred (· ∈ S)] (hS : IsGenCayleySet α S) {k : ℕ} :
    (genCayleyGraph α S).IsRegularOfDegree k ↔ S.ncard = k := by
  refine ⟨fun hreg ↦ ?_, fun hk ↦ hk ▸ hS.isRegularOfDegree_genCayleyGraph⟩
  rw [← hS.degree_genCayleyGraph 1]
  exact hreg 1

/-- Finset version of `IsGenCayleySet.isRegularOfDegree_iff`. -/
theorem IsGenCayleySet.isRegularOfDegree_coe_iff [Fintype G] [DecidableEq G] {α : MulAut G}
    {S : Finset G} (hS : IsGenCayleySet α (S : Set G)) {k : ℕ} :
    (genCayleyGraph α (S : Set G)).IsRegularOfDegree k ↔ S.card = k := by
  rw [hS.isRegularOfDegree_iff, Set.ncard_coe_finset]

end GenCayley

/-! ### 2. Cayley Sum Graphs on Commutative Groups -/

section CayleySum

variable {G : Type*} [CommGroup G]

/-- The Cayley sum graph `Cay⁺(G, S)` on a commutative group `G` (written multiplicatively),
constructed via `SimpleGraph.fromRel` from `g * h ∈ S`. -/
@[expose] def cayleySumGraph (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun g h ↦ g * h ∈ S)

/-- Definitional equality for `cayleySumGraph`. -/
theorem cayleySumGraph_def (S : Set G) :
    cayleySumGraph S = SimpleGraph.fromRel (fun g h ↦ g * h ∈ S) := rfl

/-- Unconditional adjacency characterization in `cayleySumGraph S`. -/
theorem cayleySumGraph_adj' (S : Set G) (g h : G) :
    (cayleySumGraph S).Adj g h ↔ g ≠ h ∧ g * h ∈ S := by
  simp [cayleySumGraph_def, mul_comm h g]

/-- Adjacency in `cayleySumGraph S` is decidable when equality on `G` and membership in `S` are
decidable. -/
instance instDecidableRelCayleySumGraphAdj [DecidableEq G] (S : Set G)
    [DecidablePred (· ∈ S)] : DecidableRel (cayleySumGraph S).Adj :=
  fun g h ↦ decidable_of_iff (g ≠ h ∧ g * h ∈ S) (cayleySumGraph_adj' S g h).symm

/-- On any commutative group `G`, `cayleySumGraph S` coincides with
`genCayleyGraph (invAut G) S`. -/
theorem cayleySumGraph_eq_genCayleyGraph_invAut (S : Set G) :
    cayleySumGraph S = genCayleyGraph (invAut G) S := by
  ext g h
  simp [cayleySumGraph_adj', genCayleyGraph_adj', mul_comm h g]

/-- On a commutative group `G`, `S` is a generalized Cayley subset induced by `invAut G` if and
only if `S` is square-free (`IsSquareFreeSet S`). -/
@[simp]
theorem isGenCayleySet_invAut_iff {S : Set G} :
    IsGenCayleySet (invAut G) S ↔ IsSquareFreeSet S := by
  rw [isGenCayleySet_def, isSquareFreeSet_iff]
  simp only [invAut_mul_self, invAut_apply, inv_inv, true_and]
  refine ⟨?_, fun hsq ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hnot, _⟩ _ hx ⟨g, rfl⟩
    exact hnot g hx
  · intro g hg
    exact hsq (g * g) hg ⟨g, rfl⟩
  · intro g h hgh
    rwa [mul_comm]

/-- Every square-free subset `S` of a commutative group `G` is a generalized Cayley subset induced
by `invAut G`. -/
theorem IsSquareFreeSet.isGenCayleySet_invAut {S : Set G} (hS : IsSquareFreeSet S) :
    IsGenCayleySet (invAut G) S :=
  isGenCayleySet_invAut_iff.mpr hS

/-- For a square-free subset `S` of a commutative group `G`, `g` and `h` are adjacent in
`cayleySumGraph S` if and only if `g * h ∈ S`. -/
theorem IsSquareFreeSet.cayleySumGraph_adj {S : Set G} (hS : IsSquareFreeSet S) {g h : G} :
    (cayleySumGraph S).Adj g h ↔ g * h ∈ S := by
  rw [cayleySumGraph_eq_genCayleyGraph_invAut, hS.isGenCayleySet_invAut.genCayleyGraph_adj]
  simp

/-- For a square-free subset `S` of a finite commutative group `G`, every vertex of
`cayleySumGraph S` has degree `S.ncard`. -/
theorem IsSquareFreeSet.degree_cayleySumGraph [Fintype G] [DecidableEq G] {S : Set G}
    [DecidablePred (· ∈ S)] (hS : IsSquareFreeSet S) (g : G) :
    (cayleySumGraph S).degree g = S.ncard := by
  rw [← ncard_neighborSet, cayleySumGraph_eq_genCayleyGraph_invAut, ncard_neighborSet]
  exact hS.isGenCayleySet_invAut.degree_genCayleyGraph g

/-- For a square-free subset `S` of a finite commutative group `G`, `cayleySumGraph S` is
`k`-regular if and only if `S.ncard = k`. -/
theorem IsSquareFreeSet.isRegularOfDegree_cayleySumGraph_iff [Fintype G] [DecidableEq G]
    {S : Set G} [DecidablePred (· ∈ S)] (hS : IsSquareFreeSet S) {k : ℕ} :
    (cayleySumGraph S).IsRegularOfDegree k ↔ S.ncard = k := by
  refine ⟨fun hreg ↦ ?_, fun hk g ↦ hk ▸ hS.degree_cayleySumGraph g⟩
  rw [← hS.degree_cayleySumGraph 1]
  exact hreg 1

/-- Finset version of `IsSquareFreeSet.isRegularOfDegree_cayleySumGraph_iff`. -/
theorem IsSquareFreeSet.isRegularOfDegree_cayleySumGraph_coe_iff [Fintype G] [DecidableEq G]
    {S : Finset G} (hS : IsSquareFreeSet (S : Set G)) {k : ℕ} :
    (cayleySumGraph (S : Set G)).IsRegularOfDegree k ↔ S.card = k := by
  rw [hS.isRegularOfDegree_cayleySumGraph_iff, Set.ncard_coe_finset]

end CayleySum

end Papers.arxiv_2310_19370
