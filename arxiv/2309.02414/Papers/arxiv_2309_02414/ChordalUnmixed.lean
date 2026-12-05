module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wei, "Cohen-Macaulay weighted chordal
   graphs", arXiv:2309.02414, https://arxiv.org/abs/2309.02414. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02414.Defs
public import Papers.arxiv_2309_02414.WeightedCovers
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift

/-!
# Unmixed Weighted Chordal Graphs and Forbidden Rooted Spanning Forests

This module formalizes the combinatorial characterizations of unmixed chordal graphs and unmixed
weighted chordal graphs from Section 3 of Shuai Wei, *Cohen-Macaulay Weighted Chordal Graphs*
(`arXiv:2309.02414`):

- `freeFacetsPartition_of_isChordal_of_isUnmixedGraph` (Herzog–Hibi–Zheng, Thm. 2.1): in any finite
  unmixed chordal simple graph `G`, the vertex set is partitioned by the free-vertex facets of `G`.
- `freeFacetsPartition_of_isChordal_of_isUnmixed` (Theorem 3.1 `(c) ⇒ (d)`): if a finite weighted
  chordal graph is unmixed, its free-vertex facets partition the vertex set.
- `isUnmixed_of_freeFacetsPartition_of_satisfiesNoForbiddenForest` (Theorem 3.1 `(d) ⇒ (c)`): if
  the free-vertex facets partition `V` and no free-vertex facet admits a forbidden rooted spanning
  forest, then the weighted graph is unmixed.
- `not_isUnmixed_of_hasForbiddenForest`, `satisfiesNoForbiddenForest_of_isUnmixed`,
  `satisfiesNoForbiddenForest_of_isCohenMacaulayOver`, and
  `satisfiesNoForbiddenForest_of_isCohenMacaulay` (Theorem 3.3): existence of a forbidden rooted
  spanning forest on a free-vertex facet obstructs unmixedness (and hence Cohen–Macaulayness).
-/

namespace Papers.arxiv_2309_02414

public section

/-! ### 1. Herzog–Hibi–Zheng theorem for unmixed chordal graphs -/

section ChordalUnmixedGraph

private def IsIndepFinset {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

private lemma isIndepFinset_iff_isVertexCover_compl {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} :
    IsIndepFinset G I ↔ G.IsVertexCover ((Iᶜ : Finset V) : Set V) := by
  refine ⟨fun hI u v huv ↦ ?_, fun hC u hu v hv huv ↦ ?_⟩
  · by_cases hu : u ∈ I
    · exact Or.inr (Finset.mem_compl.mpr fun hv ↦ hI u hu v hv huv)
    · exact Or.inl (Finset.mem_compl.mpr hu)
  · rcases hC huv with hu' | hv'
    · exact (Finset.mem_compl.mp hu') hu
    · exact (Finset.mem_compl.mp hv') hv

private lemma maximal_isIndepFinset_iff_minimal_isVertexCover_compl {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {I : Finset V} :
    Maximal (IsIndepFinset G) I ↔
      Minimal (fun C : Finset V ↦ G.IsVertexCover (C : Set V)) Iᶜ := by
  constructor
  · rintro ⟨hI, hmax⟩
    refine ⟨isIndepFinset_iff_isVertexCover_compl.mp hI, fun C hC hCI x hx ↦ ?_⟩
    have hle : Cᶜ ⊆ I := hmax (by rw [isIndepFinset_iff_isVertexCover_compl, compl_compl]; exact hC)
      fun y hy ↦ Finset.mem_compl.mpr fun hyC ↦ Finset.mem_compl.mp (hCI hyC) hy
    by_contra hxC
    exact Finset.mem_compl.mp hx (hle (Finset.mem_compl.mpr hxC))
  · rintro ⟨hC, hmin⟩
    refine ⟨isIndepFinset_iff_isVertexCover_compl.mpr hC, fun J hJ hIJ x hx ↦ ?_⟩
    have hle : Iᶜ ⊆ Jᶜ :=
      hmin (isIndepFinset_iff_isVertexCover_compl.mp hJ) (Finset.compl_subset_compl.mpr hIJ)
    by_contra hxI
    exact Finset.mem_compl.mp (hle (Finset.mem_compl.mpr hxI)) hx

private lemma card_eq_of_isUnmixedGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hunm : IsUnmixedGraph G) {I₁ I₂ : Finset V}
    (hI₁ : Maximal (IsIndepFinset G) I₁) (hI₂ : Maximal (IsIndepFinset G) I₂) :
    I₁.card = I₂.card := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hceq := (isUnmixedGraph_def G).mp hunm I₁ᶜ I₂ᶜ
    (maximal_isIndepFinset_iff_minimal_isVertexCover_compl.mp hI₁)
    (maximal_isIndepFinset_iff_minimal_isVertexCover_compl.mp hI₂)
  have := Finset.card_compl_add_card I₁
  have := Finset.card_compl_add_card I₂
  omega

private lemma exists_maximal_isIndepFinset_superset {V : Type*} [Finite V]
    {G : SimpleGraph V} {I₀ : Finset V} (hI₀ : IsIndepFinset G I₀) :
    ∃ I : Finset V, I₀ ⊆ I ∧ Maximal (IsIndepFinset G) I := by
  let P : Set (Finset V) := {T : Finset V | I₀ ⊆ T ∧ IsIndepFinset G T}
  obtain ⟨I, ⟨hsub, hI⟩, hmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite P) ⟨I₀, Finset.Subset.refl I₀, hI₀⟩
  exact ⟨I, hsub, hI, fun J hJ hIJ ↦ hmax ⟨hsub.trans hIJ, hJ⟩ hIJ⟩

private lemma maximal_isIndepFinset_iff {V : Type*} {G : SimpleGraph V} {I : Finset V} :
    Maximal (IsIndepFinset G) I ↔
      IsIndepFinset G I ∧ ∀ v : V, v ∉ I → ∃ u ∈ I, G.Adj v u := by
  classical
  constructor
  · rintro ⟨hI, hmax⟩
    refine ⟨hI, fun v hv ↦ by_contra fun hno ↦ ?_⟩
    push Not at hno
    have hins : IsIndepFinset G (insert v I) := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hab.ne rfl
      · exact hno b hb hab
      · exact hno a ha hab.symm
      · exact hI a ha b hb hab
    exact hv (hmax hins (Finset.subset_insert v I) (Finset.mem_insert_self v I))
  · rintro ⟨hI, hdom⟩
    refine ⟨hI, fun J hJ hIJ v hvJ ↦ by_contra fun hvI ↦ ?_⟩
    obtain ⟨u, huI, huv⟩ := hdom v hvI
    exact hJ v hvJ u (hIJ huI) huv

private lemma not_chordless_four_cycle {V : Type*} {G : SimpleGraph V}
    (hch : G.IsChordal) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · simp [w, hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]
    · simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  have hcl : w.IsChordless := by
    rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
    intro x y hx hy hxy
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    have hstep : ∀ {p q : V}, (p = a ∨ p = b ∨ p = c ∨ p = d) →
        (q = a ∨ q = b ∨ q = c ∨ q = d) → G.Adj p q →
        s(p, q) ∈ [s(a, b), s(b, c), s(c, d), s(d, a)] := by
      intro p q hp hq hpq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        first | exact (hpq.ne rfl).elim | exact (hnac hpq).elim | exact (hnac hpq.symm).elim |
          exact (hnbd hpq).elim | exact (hnbd hpq.symm).elim | simp [Sym2.eq_swap]
    exact by simpa [w] using hstep (by tauto) (by tauto) hxy
  exact hch hcyc (by simp [w]) hcl

private lemma disjoint_of_isFreeFacet_of_isUnmixedGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hunm : IsUnmixedGraph G) {F₁ F₂ : Finset V}
    (hF₁ : IsFreeFacet G F₁) (hF₂ : IsFreeFacet G F₂) (hne : F₁ ≠ F₂) :
    Disjoint F₁ F₂ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨hF₁max, u₁, hu₁F₁, hu₁free⟩ := (isFreeFacet_def G F₁).mp hF₁
  obtain ⟨hF₂max, u₂, hu₂F₂, hu₂free⟩ := (isFreeFacet_def G F₂).mp hF₂
  have hF₁eq := eq_closedNbhd_of_isFreeVertex hF₁max hu₁F₁ hu₁free
  have hF₂eq := eq_closedNbhd_of_isFreeVertex hF₂max hu₂F₂ hu₂free
  have hu₁not₂ : u₁ ∉ F₂ := fun h ↦
    hne (hF₁eq.trans (eq_closedNbhd_of_isFreeVertex hF₂max h hu₁free).symm)
  have hu₂not₁ : u₂ ∉ F₁ := fun h ↦
    hne ((eq_closedNbhd_of_isFreeVertex hF₁max h hu₂free).trans hF₂eq.symm)
  have hnadj_u : ¬ G.Adj u₁ u₂ := fun h ↦
    hu₂not₁ (adj_mem_of_isFreeVertex hF₁max hu₁F₁ hu₁free h)
  have hw_ind : IsIndepFinset G ({w} : Finset V) := fun a ha b hb hab ↦ by
    rw [Finset.mem_singleton] at ha hb; exact hab.ne (ha.trans hb.symm)
  obtain ⟨J, hsubJ, hJmax⟩ := exists_maximal_isIndepFinset_superset hw_ind
  have hwJ : w ∈ J := hsubJ (Finset.mem_singleton_self w)
  have hJind : IsIndepFinset G J := hJmax.1
  have hu₁notJ : u₁ ∉ J := fun h ↦ hJind u₁ h w hwJ (hF₁max.1 hu₁F₁ hw₁ (fun e ↦ hu₁not₂ (e ▸ hw₂)))
  have hu₂notJ : u₂ ∉ J := fun h ↦ hJind u₂ h w hwJ (hF₂max.1 hu₂F₂ hw₂ (fun e ↦ hu₂not₁ (e ▸ hw₁)))
  have hJ'_ind : IsIndepFinset G (insert u₁ (insert u₂ (J.erase w))) := by
    intro a ha b hb hab
    have hnot₁ : ∀ x ∈ J.erase w, ¬ G.Adj u₁ x := fun x hx hadj ↦
      hJind w hwJ x (Finset.mem_of_mem_erase hx)
        (hF₁max.1 hw₁ (adj_mem_of_isFreeVertex hF₁max hu₁F₁ hu₁free hadj)
          (Finset.ne_of_mem_erase hx).symm)
    have hnot₂ : ∀ x ∈ J.erase w, ¬ G.Adj u₂ x := fun x hx hadj ↦
      hJind w hwJ x (Finset.mem_of_mem_erase hx)
        (hF₂max.1 hw₂ (adj_mem_of_isFreeVertex hF₂max hu₂F₂ hu₂free hadj)
          (Finset.ne_of_mem_erase hx).symm)
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
    · exact hab.ne rfl
    · exact hnadj_u hab
    · exact hnot₁ b hb hab
    · exact hnadj_u hab.symm
    · exact hab.ne rfl
    · exact hnot₂ b hb hab
    · exact hnot₁ a ha hab.symm
    · exact hnot₂ a ha hab.symm
    · exact hJind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
  obtain ⟨J'', hsubJ'', hJ''max⟩ := exists_maximal_isIndepFinset_superset hJ'_ind
  have hu₁_not : u₁ ∉ insert u₂ (J.erase w) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨fun e ↦ hu₁not₂ (e ▸ hu₂F₂), fun _ h ↦ hu₁notJ h⟩
  have hu₂_not : u₂ ∉ J.erase w := fun h ↦ hu₂notJ (Finset.mem_of_mem_erase h)
  have hcard_J' : (insert u₁ (insert u₂ (J.erase w))).card = J.card + 1 := by
    rw [Finset.card_insert_of_notMem hu₁_not, Finset.card_insert_of_notMem hu₂_not,
      Finset.card_erase_of_mem hwJ]
    have := Finset.card_pos.mpr ⟨w, hwJ⟩; omega
  have := hcard_J' ▸ Finset.card_le_card hsubJ''
  have := card_eq_of_isUnmixedGraph hunm hJmax hJ''max
  omega

private lemma isFreeFacet_closedNbhd_of_isFreeVertex {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : V} (hs : IsFreeVertex G s) : IsFreeFacet G (closedNbhd G s) := by
  obtain ⟨F₀, ⟨hF₀max, hsF₀⟩, _⟩ := (isFreeVertex_def G s).mp hs
  have hEq : F₀ = closedNbhd G s := eq_closedNbhd_of_isFreeVertex hF₀max hsF₀ hs
  exact (isFreeFacet_def G _).mpr ⟨hEq ▸ hF₀max, s, (mem_closedNbhd_iff).mpr (Or.inl rfl), hs⟩

private lemma exists_isFreeFacet_mem_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsChordal → IsUnmixedGraph G →
      ∀ v : V, ∃ F : Finset V, IsFreeFacet G F ∧ v ∈ F := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hn hch hunm v
    classical
    have : Nonempty V := ⟨v⟩
    obtain ⟨s, hs_simp⟩ := hch.exists_isSimplicial
    have hs_free : IsFreeVertex G s := isFreeVertex_iff_isSimplicial.mpr hs_simp
    let F : Finset V := closedNbhd G s
    have hF : IsFreeFacet G F := isFreeFacet_closedNbhd_of_isFreeVertex hs_free
    have hFmax : Maximal G.IsClique (F : Set V) := ((isFreeFacet_def G F).mp hF).1
    by_cases hvF : v ∈ F
    · exact ⟨F, hF, hvF⟩
    · let S : Set V := (F : Set V)ᶜ
      let G' : SimpleGraph ↥S := G.induce S
      have hcard_lt : Fintype.card ↥S < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥S → V) Subtype.coe_injective
          (b := s) (by rw [Subtype.range_coe]; intro h; exact h (by simp [F]))
      have hch' : G'.IsChordal := hch.induce S
      let liftJ : Finset ↥S → Finset V := fun J ↦ insert s (J.image Subtype.val)
      have hlift_card : ∀ J : Finset ↥S, (liftJ J).card = J.card + 1 := by
        intro J
        have hsnot : s ∉ J.image Subtype.val := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro x _ hxs
          exact x.2 (hxs ▸ (by simp [F]))
        rw [Finset.card_insert_of_notMem hsnot,
          Finset.card_image_of_injective J Subtype.coe_injective]
      have hlift_max : ∀ {J : Finset ↥S},
          Maximal (IsIndepFinset G') J → Maximal (IsIndepFinset G) (liftJ J) := by
        intro J hJmax
        rw [maximal_isIndepFinset_iff] at hJmax ⊢
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          simp only [liftJ, Finset.mem_insert, Finset.mem_image] at ha hb
          rcases ha with rfl | ⟨x, hxJ, rfl⟩ <;> rcases hb with rfl | ⟨y, hyJ, rfl⟩
          · exact hab.ne rfl
          · exact y.2 (adj_mem_of_isFreeVertex hFmax (by simp [F]) hs_free hab)
          · exact x.2 (adj_mem_of_isFreeVertex hFmax (by simp [F]) hs_free hab.symm)
          · exact hJmax.1 x hxJ y hyJ hab
        · intro z hz
          by_cases hzF : z ∈ F
          · have hzs : z ≠ s := fun h ↦ hz (h ▸ Finset.mem_insert_self s _)
            exact ⟨s, Finset.mem_insert_self s _,
              ((mem_closedNbhd_iff.mp hzF).resolve_left hzs).symm⟩
          · have hzJ : (⟨z, hzF⟩ : ↥S) ∉ J := fun h ↦
              hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨z, hzF⟩, h, rfl⟩))
            obtain ⟨x, hxJ, hzx⟩ := hJmax.2 ⟨z, hzF⟩ hzJ
            exact ⟨x.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxJ), hzx⟩
      have hunm' : IsUnmixedGraph G' := by
        rw [isUnmixedGraph_def]
        intro C₁ C₂ hC₁ hC₂
        have hI₁ : Maximal (IsIndepFinset G') C₁ᶜ := by
          rw [maximal_isIndepFinset_iff_minimal_isVertexCover_compl, compl_compl]
          exact hC₁
        have hI₂ : Maximal (IsIndepFinset G') C₂ᶜ := by
          rw [maximal_isIndepFinset_iff_minimal_isVertexCover_compl, compl_compl]
          exact hC₂
        have heq := card_eq_of_isUnmixedGraph hunm (hlift_max hI₁) (hlift_max hI₂)
        rw [hlift_card, hlift_card] at heq
        have hc1 := Finset.card_compl_add_card C₁
        have hc2 := Finset.card_compl_add_card C₂
        omega
      have hcov' : ∀ x : ↥S, ∃ K : Finset ↥S, IsFreeFacet G' K ∧ x ∈ K :=
        ih (Fintype.card ↥S) hcard_lt G' rfl hch' hunm'
      have hdisj' : ∀ K₁ K₂ : Finset ↥S, IsFreeFacet G' K₁ → IsFreeFacet G' K₂ →
          K₁ ≠ K₂ → Disjoint K₁ K₂ :=
        fun _ _ h₁ h₂ hne ↦ disjoint_of_isFreeFacet_of_isUnmixedGraph hunm' h₁ h₂ hne
      let ℱ' : Finset (Finset ↥S) := Finset.univ.filter (IsFreeFacet G')
      have hmem_ℱ' : ∀ K : Finset ↥S, K ∈ ℱ' ↔ IsFreeFacet G' K := by
        intro K; simp [ℱ']
      let rep : Finset ↥S → ↥S := fun K ↦
        if h : IsFreeFacet G' K then ((isFreeFacet_def G' K).mp h).2.choose else ⟨v, hvF⟩
      have hrep_mem : ∀ K ∈ ℱ', rep K ∈ K := fun K hK ↦ by
        have hK' := (hmem_ℱ' K).mp hK
        simp only [rep, dite_eq_left hK']
        exact ((isFreeFacet_def G' K).mp hK').2.choose_spec.1
      have hrep_free : ∀ K ∈ ℱ', IsFreeVertex G' (rep K) := fun K hK ↦ by
        have hK' := (hmem_ℱ' K).mp hK
        simp only [rep, dite_eq_left hK']
        exact ((isFreeFacet_def G' K).mp hK').2.choose_spec.2
      have hrep_inj : Set.InjOn rep (ℱ' : Set (Finset ↥S)) := by
        intro K₁ hK₁ K₂ hK₂ heq
        by_contra hne
        have hdisj := hdisj' K₁ K₂ ((hmem_ℱ' K₁).mp hK₁) ((hmem_ℱ' K₂).mp hK₂) hne
        exact Finset.disjoint_left.mp hdisj (hrep_mem K₁ hK₁) (heq ▸ hrep_mem K₂ hK₂)
      let I₀' : Finset ↥S := ℱ'.image rep
      have hI₀'_max : Maximal (IsIndepFinset G') I₀' := by
        rw [maximal_isIndepFinset_iff]
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp hb
          by_cases hEq : K₁ = K₂
          · subst hEq; exact hab.ne rfl
          · have hK₁max := ((isFreeFacet_def G' K₁).mp ((hmem_ℱ' K₁).mp hK₁)).1
            have hmem : rep K₂ ∈ K₁ :=
              adj_mem_of_isFreeVertex hK₁max (hrep_mem K₁ hK₁) (hrep_free K₁ hK₁) hab
            exact Finset.disjoint_left.mp
              (hdisj' K₁ K₂ ((hmem_ℱ' K₁).mp hK₁) ((hmem_ℱ' K₂).mp hK₂) hEq)
              hmem (hrep_mem K₂ hK₂)
        · intro x hx
          obtain ⟨K, hK, hxK⟩ := hcov' x
          have hKℱ : K ∈ ℱ' := (hmem_ℱ' K).mpr hK
          have hne : x ≠ rep K := fun h ↦ hx (h ▸ Finset.mem_image_of_mem rep hKℱ)
          exact ⟨rep K, Finset.mem_image_of_mem rep hKℱ,
            ((isFreeFacet_def G' K).mp hK).1.1 hxK (hrep_mem K hKℱ) hne⟩
      have hcard_max : ∀ {I : Finset V}, Maximal (IsIndepFinset G) I → I.card = ℱ'.card + 1 := by
        intro I hI
        have hEq := card_eq_of_isUnmixedGraph hunm hI (hlift_max hI₀'_max)
        rw [hlift_card, Finset.card_image_of_injOn hrep_inj] at hEq
        exact hEq
      have hcard_le_of_disj : ∀ {I : Finset V} {K : Finset ↥S},
          IsIndepFinset G I → K ∈ ℱ' → Disjoint I (K.image Subtype.val) → I.card ≤ ℱ'.card := by
        intro I K hI hK hdisjK
        have hsub : I ⊆ (I ∩ F) ∪ (ℱ'.erase K).biUnion (fun K' ↦ I ∩ K'.image Subtype.val) := by
          intro x hxI
          rw [Finset.mem_union]
          by_cases hxF : x ∈ F
          · exact Or.inl (Finset.mem_inter.mpr ⟨hxI, hxF⟩)
          · right
            obtain ⟨K', hK', hxK'⟩ := hcov' ⟨x, hxF⟩
            have hK'ℱ : K' ∈ ℱ' := (hmem_ℱ' K').mpr hK'
            have hK'ne : K' ≠ K := fun hEq ↦ by
              subst hEq
              exact Finset.disjoint_left.mp hdisjK hxI (Finset.mem_image_of_mem Subtype.val hxK')
            exact Finset.mem_biUnion.mpr ⟨K', Finset.mem_erase.mpr ⟨hK'ne, hK'ℱ⟩,
              Finset.mem_inter.mpr ⟨hxI, Finset.mem_image_of_mem Subtype.val hxK'⟩⟩
        have hcard_cl : ∀ {C : Finset V}, G.IsClique (C : Set V) → (I ∩ C).card ≤ 1 := by
          intro C hCcl
          refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
          by_contra hne
          exact hI a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
            (hCcl (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hne)
        have h1 : (I ∩ F).card ≤ 1 := hcard_cl hFmax.1
        have h2 : ((ℱ'.erase K).biUnion (fun K' ↦ I ∩ K'.image Subtype.val)).card ≤
            (ℱ'.erase K).card := by
          refine (Finset.card_biUnion_le).trans ?_
          have hle : ∑ K' ∈ ℱ'.erase K, (I ∩ K'.image Subtype.val).card ≤
              ∑ _K' ∈ ℱ'.erase K, 1 := by
            refine Finset.sum_le_sum fun K' hK' ↦ hcard_cl ?_
            intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_image] at ha hb
            obtain ⟨x, hx, rfl⟩ := ha
            obtain ⟨y, hy, rfl⟩ := hb
            have hK'max := ((isFreeFacet_def G' K').mp
              ((hmem_ℱ' K').mp (Finset.mem_of_mem_erase hK'))).1
            exact hK'max.1 hx hy (fun h ↦ hab (congrArg Subtype.val h))
          simpa using hle
        have h3 : I.card ≤ (I ∩ F).card +
            ((ℱ'.erase K).biUnion (fun K' ↦ I ∩ K'.image Subtype.val)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h4 : (ℱ'.erase K).card + 1 = ℱ'.card := by
          rw [Finset.card_erase_of_mem hK]
          have hpos : 1 ≤ ℱ'.card := Finset.card_pos.mpr ⟨K, hK⟩
          omega
        omega
      obtain ⟨K, hK, hvK⟩ := hcov' ⟨v, hvF⟩
      have hKmax : Maximal G'.IsClique (K : Set ↥S) := ((isFreeFacet_def G' K).mp hK).1
      have hKℱ : K ∈ ℱ' := (hmem_ℱ' K).mpr hK
      have hex_no_nbhd : ∃ x ∈ K, IsFreeVertex G' x ∧ ∀ u ∈ F, ¬ G.Adj u x.1 := by
        by_contra hno
        push Not at hno
        let L : Finset ↥S := K.filter (IsFreeVertex G')
        have hLne : L.Nonempty := by
          obtain ⟨x, hxK, hxfree⟩ := ((isFreeFacet_def G' K).mp hK).2
          exact ⟨x, Finset.mem_filter.mpr ⟨hxK, hxfree⟩⟩
        let NF : ↥S → Finset V := fun x ↦ F.filter (G.Adj x.1)
        have htot : ∀ x₁ ∈ L, ∀ x₂ ∈ L, NF x₁ ⊆ NF x₂ ∨ NF x₂ ⊆ NF x₁ := by
          intro x₁ hx₁ x₂ hx₂
          by_contra hnot
          push Not at hnot
          obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hnot.1
          obtain ⟨b, hb₂, hb₁⟩ := Finset.not_subset.mp hnot.2
          have haF : a ∈ F := (Finset.mem_filter.mp ha₁).1
          have hbF : b ∈ F := (Finset.mem_filter.mp hb₂).1
          have hax₁ : G.Adj x₁.1 a := (Finset.mem_filter.mp ha₁).2
          have hbx₂ : G.Adj x₂.1 b := (Finset.mem_filter.mp hb₂).2
          have hnax₂ : ¬ G.Adj x₂.1 a := fun h ↦ ha₂ (Finset.mem_filter.mpr ⟨haF, h⟩)
          have hnbx₁ : ¬ G.Adj x₁.1 b := fun h ↦ hb₁ (Finset.mem_filter.mpr ⟨hbF, h⟩)
          have hab_ne : a ≠ b := fun h ↦ hnbx₁ (h ▸ hax₁)
          have hx_ne : x₁ ≠ x₂ := fun h ↦ hnax₂ (h ▸ hax₁)
          have hab : G.Adj a b := hFmax.1 haF hbF hab_ne
          have hx₁x₂ : G.Adj x₁.1 x₂.1 :=
            hKmax.1 (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 hx_ne
          exact not_chordless_four_cycle hch hax₁ hab hbx₂.symm hx₁x₂.symm
            (fun h ↦ x₁.2 (h ▸ hbF)) (fun h ↦ x₂.2 (h ▸ haF)) hnbx₁ (fun h ↦ hnax₂ h.symm)
        obtain ⟨x₀, hx₀L, hx₀min⟩ := Finset.exists_min_image L (fun x ↦ (NF x).card) hLne
        have hx₀sub : ∀ x ∈ L, NF x₀ ⊆ NF x := fun x hx ↦ by
          rcases htot x₀ hx₀L x hx with hsub | hsub
          · exact hsub
          · have hEq : NF x = NF x₀ := Finset.eq_of_subset_of_card_le hsub (hx₀min x hx)
            rw [hEq]
        obtain ⟨w, hwF, hwx₀⟩ :=
          hno x₀ (Finset.mem_filter.mp hx₀L).1 (Finset.mem_filter.mp hx₀L).2
        have hwNF₀ : w ∈ NF x₀ := Finset.mem_filter.mpr ⟨hwF, hwx₀.symm⟩
        have hwL : ∀ x ∈ L, G.Adj w x.1 := fun x hx ↦
          ((Finset.mem_filter.mp (hx₀sub x hx hwNF₀)).2).symm
        let U : Finset ↥S := K.filter (fun x ↦ ¬ G.Adj w x.1)
        have hUdom : ∀ x ∈ U, ∃ y ∈ Kᶜ, G'.Adj x y := by
          intro x hxU
          have hxK : x ∈ K := (Finset.mem_filter.mp hxU).1
          have hnw : ¬ G.Adj w x.1 := (Finset.mem_filter.mp hxU).2
          have hxnotL : x ∉ L := fun h ↦ hnw (hwL x h)
          have hxnotfree : ¬ IsFreeVertex G' x := fun h ↦
            hxnotL (Finset.mem_filter.mpr ⟨hxK, h⟩)
          have hxnotsimp : ¬ G'.IsSimplicial x := fun h ↦
            hxnotfree (isFreeVertex_iff_isSimplicial.mpr h)
          by_contra hall
          push Not at hall
          apply hxnotsimp
          intro a ha b hb hab
          have haK : a ∈ K := by
            by_contra h
            exact hall a (Finset.mem_compl.mpr h) ha
          have hbK : b ∈ K := by
            by_contra h
            exact hall b (Finset.mem_compl.mpr h) hb
          exact hKmax.1 haK hbK hab
        let domSets : Finset (Finset ↥S) :=
          Kᶜ.powerset.filter (fun Y ↦ ∀ x ∈ U, ∃ y ∈ Y, G'.Adj x y)
        have hdom_ne : domSets.Nonempty :=
          ⟨Kᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, hUdom⟩⟩
        obtain ⟨Y, hYdom, hYmin⟩ := Finset.exists_min_image domSets Finset.card hdom_ne
        have hYsub : Y ⊆ Kᶜ := Finset.mem_powerset.mp (Finset.mem_filter.mp hYdom).1
        have hYcov : ∀ x ∈ U, ∃ y ∈ Y, G'.Adj x y := (Finset.mem_filter.mp hYdom).2
        have hYpriv : ∀ y ∈ Y, ∃ x ∈ U, G'.Adj x y ∧ ∀ y' ∈ Y, y' ≠ y → ¬ G'.Adj x y' := by
          intro y hyY
          by_contra hno_p
          push Not at hno_p
          have herase_dom : Y.erase y ∈ domSets := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.erase_subset y Y).trans hYsub), fun x hxU ↦ ?_⟩
            obtain ⟨y₁, hy₁Y, hxy₁⟩ := hYcov x hxU
            by_cases hEq : y₁ = y
            · subst hEq
              obtain ⟨y', hy'Y, hy'ne, hxy'⟩ := hno_p x hxU hxy₁
              exact ⟨y', Finset.mem_erase.mpr ⟨hy'ne, hy'Y⟩, hxy'⟩
            · exact ⟨y₁, Finset.mem_erase.mpr ⟨hEq, hy₁Y⟩, hxy₁⟩
          have hle := hYmin (Y.erase y) herase_dom
          have hlt := Finset.card_erase_lt_of_mem hyY
          omega
        have hY_ind : IsIndepFinset G (Y.image Subtype.val) := by
          intro a ha b hb hab
          obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb
          have hy_ne : y₁ ≠ y₂ := fun h ↦ hab.ne (congrArg Subtype.val h)
          obtain ⟨x₁, hx₁U, hx₁y₁, hx₁priv⟩ := hYpriv y₁ hy₁
          obtain ⟨x₂, hx₂U, hx₂y₂, hx₂priv⟩ := hYpriv y₂ hy₂
          have hnx₁y₂ : ¬ G.Adj x₁.1 y₂.1 := hx₁priv y₂ hy₂ hy_ne.symm
          have hnx₂y₁ : ¬ G.Adj x₂.1 y₁.1 := hx₂priv y₁ hy₁ hy_ne
          have hx_ne : x₁ ≠ x₂ := fun h ↦ hnx₂y₁ (h ▸ hx₁y₁)
          have hx₁K : x₁ ∈ K := (Finset.mem_filter.mp hx₁U).1
          have hx₂K : x₂ ∈ K := (Finset.mem_filter.mp hx₂U).1
          have hx₁x₂ : G.Adj x₁.1 x₂.1 := hKmax.1 hx₁K hx₂K hx_ne
          have hy₁nK : y₁ ∉ K := Finset.mem_compl.mp (hYsub hy₁)
          have hy₂nK : y₂ ∉ K := Finset.mem_compl.mp (hYsub hy₂)
          exact not_chordless_four_cycle hch hx₁y₁ hab hx₂y₂.symm hx₁x₂.symm
            (fun h ↦ hy₂nK (Subtype.ext h ▸ hx₁K)) (fun h ↦ hy₁nK (Subtype.ext h ▸ hx₂K))
            hnx₁y₂ (fun h ↦ hnx₂y₁ h.symm)
        have hw_not_adj_Y : ∀ y ∈ Y, ¬ G.Adj w y.1 := by
          intro y hyY hwy
          obtain ⟨x, hxU, hxy, _⟩ := hYpriv y hyY
          have hxK : x ∈ K := (Finset.mem_filter.mp hxU).1
          have hnwx : ¬ G.Adj w x.1 := (Finset.mem_filter.mp hxU).2
          have hx₀K : x₀ ∈ K := (Finset.mem_filter.mp hx₀L).1
          have hx₀free : IsFreeVertex G' x₀ := (Finset.mem_filter.mp hx₀L).2
          have hx₀ne : x₀ ≠ x := fun h ↦ hnwx (h ▸ hwx₀)
          have hx₀x : G.Adj x₀.1 x.1 := hKmax.1 hx₀K hxK hx₀ne
          have hynK : y ∉ K := Finset.mem_compl.mp (hYsub hyY)
          have hnx₀y : ¬ G.Adj x₀.1 y.1 := fun h ↦
            hynK (adj_mem_of_isFreeVertex hKmax hx₀K hx₀free h)
          exact not_chordless_four_cycle hch hwx₀ hx₀x hxy hwy.symm
            (fun h ↦ x.2 (h ▸ hwF)) (fun h ↦ hynK (Subtype.ext h ▸ hx₀K))
            hnwx hnx₀y
        have hIbase : IsIndepFinset G (insert w (Y.image Subtype.val)) := by
          intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_image] at ha hb
          rcases ha with rfl | ⟨y₁, hy₁, rfl⟩ <;> rcases hb with rfl | ⟨y₂, hy₂, rfl⟩
          · exact hab.ne rfl
          · exact hw_not_adj_Y y₂ hy₂ hab
          · exact hw_not_adj_Y y₁ hy₁ hab.symm
          · exact hY_ind y₁.1 (Finset.mem_image_of_mem _ hy₁) y₂.1 (Finset.mem_image_of_mem _ hy₂)
              hab
        obtain ⟨I, hsubI, hImax⟩ := exists_maximal_isIndepFinset_superset hIbase
        have hdisjIK : Disjoint I (K.image Subtype.val) := by
          rw [Finset.disjoint_left]
          intro z hzI hzK
          obtain ⟨x, hxK, rfl⟩ := Finset.mem_image.mp hzK
          by_cases hwx : G.Adj w x.1
          · exact hImax.1 w (hsubI (Finset.mem_insert_self w _)) x.1 hzI hwx
          · have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hxK, hwx⟩
            obtain ⟨y, hyY, hxy⟩ := hYcov x hxU
            exact hImax.1 x.1 hzI y.1
              (hsubI (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hyY))) hxy
        have hle := hcard_le_of_disj hImax.1 hKℱ hdisjIK
        have heq := hcard_max hImax
        omega
      obtain ⟨x, hxK, hxfree', hxnF⟩ := hex_no_nbhd
      let Fj : Finset V := K.image Subtype.val
      have hnb_sub : ∀ y : V, G.Adj x.1 y → y ∈ Fj := by
        intro y hxy
        have hyF : y ∉ F := fun hy ↦ hxnF y hy hxy.symm
        have hyK : (⟨y, hyF⟩ : ↥S) ∈ K := adj_mem_of_isFreeVertex hKmax hxK hxfree' hxy
        exact Finset.mem_image_of_mem Subtype.val hyK
      have hFj_cl : G.IsClique (Fj : Set V) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨y₁, hy₁, rfl⟩ := ha
        obtain ⟨y₂, hy₂, rfl⟩ := hb
        exact hKmax.1 hy₁ hy₂ (fun h ↦ hab (congrArg Subtype.val h))
      have hx_simp : G.IsSimplicial x.1 := fun a ha b hb hab ↦
        hFj_cl (hnb_sub a ha) (hnb_sub b hb) hab
      have hx_free : IsFreeVertex G x.1 := isFreeVertex_iff_isSimplicial.mpr hx_simp
      have hFj_eq : Fj = closedNbhd G x.1 := by
        ext y
        rw [mem_closedNbhd_iff]
        constructor
        · intro hy
          by_cases hEq : y = x.1
          · exact Or.inl hEq
          · exact Or.inr (hFj_cl (Finset.mem_image_of_mem Subtype.val hxK) hy (Ne.symm hEq))
        · rintro (rfl | hxy)
          · exact Finset.mem_image_of_mem Subtype.val hxK
          · exact hnb_sub y hxy
      refine ⟨Fj, hFj_eq ▸ isFreeFacet_closedNbhd_of_isFreeVertex hx_free,
        Finset.mem_image_of_mem Subtype.val hvK⟩

/-- **Herzog–Hibi–Zheng [MR2231097, Thm. 2.1]**: if a finite simple graph `G` is chordal and
unmixed, then its vertex set is partitioned by its free-vertex facets. -/
theorem freeFacetsPartition_of_isChordal_of_isUnmixedGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hch : G.IsChordal) (hunm : IsUnmixedGraph G) :
    FreeFacetsPartition G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [freeFacetsPartition_def]
  exact ⟨fun _ _ h₁ h₂ hne ↦ disjoint_of_isFreeFacet_of_isUnmixedGraph hunm h₁ h₂ hne,
    exists_isFreeFacet_mem_aux (Fintype.card V) G rfl hch hunm⟩

/-- **Theorem 3.1 `(c) ⇒ (d)`**: if a finite weighted chordal graph `G` is unmixed, then the
free-vertex facets of `G.graph` partition the vertex set. -/
theorem freeFacetsPartition_of_isChordal_of_isUnmixed {V : Type*} [Finite V]
    {G : WeightedGraph V} (hch : G.IsChordal) (hunm : G.IsUnmixed) :
    FreeFacetsPartition G.graph :=
  freeFacetsPartition_of_isChordal_of_isUnmixedGraph
    ((WeightedGraph.isChordal_def G).mp hch) (isUnmixedGraph_of_isUnmixed hunm)

end ChordalUnmixedGraph

/-! ### 2. Partition counting helpers -/

section PartitionHelpers

private lemma card_eq_sum_inter_of_freeFacetsPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidablePred (IsFreeFacet G)]
    (hpart : FreeFacetsPartition G) (S : Finset V) :
    S.card = ∑ F ∈ Finset.univ.filter (IsFreeFacet G), (S ∩ F).card := by
  obtain ⟨hdisj_part, hcov_part⟩ := (freeFacetsPartition_def G).mp hpart
  let ℱ := Finset.univ.filter (IsFreeFacet G)
  have hdisj : (ℱ : Set (Finset V)).PairwiseDisjoint (fun F ↦ S ∩ F) := by
    intro F₁ hF₁ F₂ hF₂ hne
    have h1 : IsFreeFacet G F₁ := (Finset.mem_filter.mp hF₁).2
    have h2 : IsFreeFacet G F₂ := (Finset.mem_filter.mp hF₂).2
    exact (hdisj_part F₁ F₂ h1 h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have heq : S = ℱ.biUnion (fun F ↦ S ∩ F) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter, ℱ, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hv
      obtain ⟨F, hF, hvF⟩ := hcov_part v
      exact ⟨F, hF, hv, hvF⟩
    · rintro ⟨_, _, hv, _⟩
      exact hv
  conv_lhs => rw [heq]
  exact Finset.card_biUnion hdisj

private lemma card_sub_one_le_card_inter_of_isVertexCover {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {F S : Finset V} (hF : G.IsClique (F : Set V))
    (hS : G.IsVertexCover (S : Set V)) :
    F.card - 1 ≤ (S ∩ F).card := by
  have hdiff : (F \ S).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hne
    have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    rcases hS (hF ha'.1 hb'.1 hne) with haS | hbS
    · exact ha'.2 haS
    · exact hb'.2 hbS
  have hsum : (S ∩ F).card + (F \ S).card = F.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  omega

private lemma card_inter_eq_sub_one_of_not_subset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {F S : Finset V} (hF : G.IsClique (F : Set V))
    (hS : G.IsVertexCover (S : Set V)) (hnsub : ¬ F ⊆ S) :
    (S ∩ F).card = F.card - 1 := by
  have hge := card_sub_one_le_card_inter_of_isVertexCover hF hS
  have hlt : (S ∩ F).card < F.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
    intro heq
    apply hnsub
    intro x hx
    exact (Finset.mem_inter.mp (heq.symm ▸ hx)).1
  omega

end PartitionHelpers

/-! ### 3. Theorem 3.1 `(d) ⇒ (c)`: no forbidden forest implies unmixed -/

section NoForbiddenForestImpliesUnmixed

private lemma exists_upward_witness {V : Type*} {G : WeightedGraph V}
    {c : WeightedVertexCover G} (hc : c.IsMinimal) {v : V} (hv : v ∈ c.verts) :
    ∃ w : V, G.graph.Adj v w ∧ c.delta v ≤ G.weight v w ∧
      (w ∈ c.verts → G.weight v w < c.delta w) := by
  classical
  by_contra hall
  push Not at hall
  let c' : WeightedVertexCover G :=
    { verts := c.verts.erase v
      delta := c.delta
      delta_pos := fun x hx ↦ c.delta_pos x (Finset.mem_of_mem_erase hx)
      covers := fun x y hxy ↦ by
        by_cases hxv : x = v
        · subst hxv
          have hyne : y ≠ x := hxy.ne.symm
          by_cases hle : c.delta x ≤ G.weight x y
          · obtain ⟨hyc, hyd⟩ := hall y hxy hle
            exact Or.inr ⟨Finset.mem_erase.mpr ⟨hyne, hyc⟩, hyd⟩
          · rcases c.covers hxy with ⟨_, hdx⟩ | ⟨hyc, hyd⟩
            · exact (hle hdx).elim
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hyne, hyc⟩, hyd⟩
        · by_cases hyv : y = v
          · subst hyv
            have hxne : x ≠ y := hxy.ne
            by_cases hle : c.delta y ≤ G.weight y x
            · obtain ⟨hxc, hxd⟩ := hall x hxy.symm hle
              exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxne, hxc⟩, G.weight_symm y x ▸ hxd⟩
            · rcases c.covers hxy with ⟨hxc, hxd⟩ | ⟨_, hdy⟩
              · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxne, hxc⟩, hxd⟩
              · exact (hle (G.weight_symm x y ▸ hdy)).elim
          · rcases c.covers hxy with ⟨hx, hdx⟩ | ⟨hy, hdy⟩
            · exact Or.inl ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hdx⟩
            · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hdy⟩ }
  have hle : c'.Le c :=
    (WeightedVertexCover.le_def _ _).mpr ⟨Finset.erase_subset v c.verts, fun _ _ ↦ Nat.le_refl _⟩
  have hveq : c'.verts = c.verts :=
    ((WeightedVertexCover.equiv_def _ _).mp ((WeightedVertexCover.isMinimal_def c).mp hc c' hle)).1
  have hv_in : v ∈ c.verts.erase v := by
    change v ∈ c'.verts
    rw [hveq]
    exact hv
  exact Finset.notMem_erase v c.verts hv_in

private lemma hasForbiddenForest_of_subset_minimal_cover {V : Type*} [Finite V] [DecidableEq V]
    {G : WeightedGraph V} (hpart : FreeFacetsPartition G.graph)
    {F : Finset V} (hF : IsFreeFacet G.graph F)
    {c : WeightedVertexCover G} (hc : c.IsMinimal) (hFc : F ⊆ c.verts) :
    HasForbiddenForest G F := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hdisj_part, hcov_part⟩ := (freeFacetsPartition_def G.graph).mp hpart
  have hFmax : Maximal G.graph.IsClique (F : Set V) := ((isFreeFacet_def G.graph F).mp hF).1
  have hex : ∀ v : F, ∃ w : V, G.graph.Adj v.1 w ∧ c.delta v.1 ≤ G.weight v.1 w ∧
      (w ∈ c.verts → G.weight v.1 w < c.delta w) :=
    fun v ↦ exists_upward_witness hc (hFc v.2)
  let next : F → V := fun v ↦ (hex v).choose
  have hnext_adj : ∀ v : F, G.graph.Adj v.1 (next v) := fun v ↦ (hex v).choose_spec.1
  have hnext_le : ∀ v : F, c.delta v.1 ≤ G.weight v.1 (next v) := fun v ↦ (hex v).choose_spec.2.1
  have hnext_lt : ∀ v : F, next v ∈ c.verts → G.weight v.1 (next v) < c.delta (next v) :=
    fun v ↦ (hex v).choose_spec.2.2
  have hdelta_lt : ∀ u v : F, next u = v.1 → c.delta u.1 < c.delta v.1 := by
    intro u v huv
    have h1 := hnext_le u
    have h2 := hnext_lt u (huv ▸ hFc v.2)
    rw [huv] at h1 h2
    omega
  let forest : SimpleGraph F :=
    { Adj := fun u v ↦ next u = v.1 ∨ next v = u.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h | h <;> exact (hnext_adj u).ne h.symm⟩ }
  have hle_ind : forest ≤ G.graph.induce (F : Set V) := by
    intro u v huv
    rcases huv with h | h
    · change G.graph.Adj u.1 v.1
      rw [← h]
      exact hnext_adj u
    · change G.graph.Adj u.1 v.1
      rw [← h]
      exact (hnext_adj v).symm
  have hacyc : forest.IsAcyclic := by
    intro u w hw
    have hne : w.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr w.start_mem_support⟩
    obtain ⟨x, hxS, hxmin⟩ :=
      Finset.exists_min_image w.support.toFinset (fun z : F ↦ c.delta z.1) hne
    have hxsupp : x ∈ w.support := List.mem_toFinset.mp hxS
    let w' : forest.Walk x x := w.rotate x hxsupp
    have hw' : w'.IsCycle := hw.rotate hxsupp
    have hlen3 : 3 ≤ w'.length := hw'.three_le_length
    let y₁ : F := w'.getVert 1
    let y₂ : F := w'.getVert (w'.length - 1)
    have hadj₁ : forest.Adj x y₁ := by
      simpa [y₁] using w'.adj_getVert_succ (i := 0) (by omega)
    have hadj₂ : forest.Adj y₂ x := by
      have hstep := w'.adj_getVert_succ (i := w'.length - 1) (by omega)
      have hlast : w'.getVert (w'.length - 1 + 1) = x := by
        rw [show w'.length - 1 + 1 = w'.length by omega, w'.getVert_length]
      rwa [hlast] at hstep
    have hy₁_mem : y₁ ∈ w.support.toFinset :=
      List.mem_toFinset.mpr ((w.mem_support_rotate_iff x hxsupp).mp (w'.getVert_mem_support 1))
    have hy₂_mem : y₂ ∈ w.support.toFinset :=
      List.mem_toFinset.mpr
        ((w.mem_support_rotate_iff x hxsupp).mp (w'.getVert_mem_support (w'.length - 1)))
    have hnext₁ : next x = y₁.1 := by
      rcases hadj₁ with h | h
      · exact h
      · have hlt := hdelta_lt y₁ x h
        have hle := hxmin y₁ hy₁_mem
        omega
    have hnext₂ : next x = y₂.1 := by
      rcases hadj₂.symm with h | h
      · exact h
      · have hlt := hdelta_lt y₂ x h
        have hle := hxmin y₂ hy₂_mem
        omega
    have hy_eq : y₁ = y₂ := Subtype.ext (hnext₁.symm.trans hnext₂)
    have hi_eq : (1 : ℕ) = w'.length - 1 :=
      hw'.getVert_injOn' (by simp; omega) (by simp) hy_eq
    omega
  let roots : Finset F := Finset.univ.filter (fun r : F ↦ next r ∉ F)
  have hpath_dir : ∀ {a b : F} (p : forest.Walk a b), p.IsPath → a ∈ roots →
      ∀ k : ℕ, k < p.length → next (p.getVert (k + 1)) = (p.getVert k).1 := by
    intro a b p hp ha k hk
    induction k with
    | zero =>
      have hadj : forest.Adj a (p.getVert 1) := by
        simpa using p.adj_getVert_succ (i := 0) hk
      rcases hadj with h | h
      · exact ((Finset.mem_filter.mp ha).2 (h.symm ▸ (p.getVert 1).2)).elim
      · simpa using h
    | succ k ih =>
      have ih' : next (p.getVert (k + 1)) = (p.getVert k).1 := ih (by omega)
      have hadj : forest.Adj (p.getVert (k + 1)) (p.getVert (k + 2)) :=
        p.adj_getVert_succ (i := k + 1) hk
      rcases hadj with h | h
      · have heq : p.getVert k = p.getVert (k + 2) := Subtype.ext (ih'.symm.trans h)
        have hidx : k = k + 2 := hp.getVert_injOn (by simp; omega) (by simp; omega) heq
        omega
      · exact h
  have hex_root : ∀ x : F, ∃ r ∈ roots, forest.Reachable r x := by
    let M : ℕ := F.sup c.delta
    have hleM : ∀ x : F, c.delta x.1 ≤ M := fun x ↦ Finset.le_sup (f := c.delta) x.2
    have haux : ∀ d : ℕ, ∀ x : F, M - c.delta x.1 ≤ d → ∃ r ∈ roots, forest.Reachable r x := by
      intro d
      induction d with
      | zero =>
        intro x hd
        by_cases hx : next x ∈ F
        · have hlt := hdelta_lt x ⟨next x, hx⟩ rfl
          have hM := hleM ⟨next x, hx⟩
          omega
        · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, SimpleGraph.Reachable.refl x⟩
      | succ d ih =>
        intro x hd
        by_cases hx : next x ∈ F
        · let p : F := ⟨next x, hx⟩
          have hlt := hdelta_lt x p rfl
          have hM := hleM p
          obtain ⟨r, hr, hreach⟩ := ih p (by omega)
          have hadj : forest.Adj p x := Or.inr rfl
          exact ⟨r, hr, hreach.trans hadj.reachable⟩
        · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, SimpleGraph.Reachable.refl x⟩
    exact fun x ↦ haux (M - c.delta x.1) x (Nat.le_refl _)
  have huniq_root : ∀ x : F, ∃! r : F, r ∈ roots ∧ forest.Reachable r x := by
    intro x
    obtain ⟨r, hr, hreach⟩ := hex_root x
    refine ⟨r, ⟨hr, hreach⟩, fun r' ⟨hr', hreach'⟩ ↦ ?_⟩
    by_contra hne
    let p := (hreach'.trans hreach.symm).some.toPath
    have hp_len : 0 < p.1.length := by
      cases h : p.1 with
      | nil => exact (hne rfl).elim
      | cons _ _ => simp
    have hlast := hpath_dir p.1 p.2 hr' (p.1.length - 1) (by omega)
    rw [show p.1.length - 1 + 1 = p.1.length by omega, p.1.getVert_length] at hlast
    exact (Finset.mem_filter.mp hr).2 (hlast.symm ▸ (p.1.getVert (p.1.length - 1)).2)
  let ℱ : RootedSpanningForest G.graph F :=
    { forest := forest
      le_induce := hle_ind
      isAcyclic := hacyc
      roots := roots
      existsUnique_root := huniq_root }
  have hpar_iff : ∀ u v : F, ℱ.IsParentOf u v ↔ next v = u.1 := by
    have hpar_imp : ∀ {u v : F}, ℱ.IsParentOf u v → next v = u.1 := by
      intro u v huv
      have hv_not : v ∉ ℱ.roots := fun h ↦ ℱ.not_isParentOf_of_mem_roots h u huv
      have hne_root : ℱ.rootOf v ≠ v := fun h ↦ hv_not (h ▸ ℱ.rootOf_mem_roots v)
      let pv := (ℱ.pathFromRoot v).1
      have hpv_ne : ¬ pv.Nil := fun hnil ↦ hne_root (SimpleGraph.Walk.Nil.eq hnil)
      have hpv_len : 0 < pv.length :=
        Nat.pos_of_ne_zero (fun h ↦ hpv_ne (SimpleGraph.Walk.length_eq_zero_iff.mp h))
      let u₁ : F := pv.getVert (pv.length - 1)
      have hu₁_adj : ℱ.forest.Adj u₁ v := by
        have hstep := pv.adj_getVert_succ (i := pv.length - 1) (by omega)
        have hlast : pv.getVert (pv.length - 1 + 1) = v := by
          rw [show pv.length - 1 + 1 = pv.length by omega, pv.getVert_length]
        rwa [hlast] at hstep
      have hroot_u₁ : ℱ.rootOf u₁ = ℱ.rootOf v := ℱ.rootOf_eq_of_adj hu₁_adj
      have hdist_u₁ : ℱ.forest.dist (ℱ.rootOf v) u₁ ≤ pv.length - 1 := by
        have hle := SimpleGraph.dist_le (pv.take (pv.length - 1))
        simpa [u₁, SimpleGraph.Walk.take_length, Nat.min_eq_left (Nat.sub_le _ _)] using hle
      have hlen_v : pv.length = ℱ.forest.dist (ℱ.rootOf v) v := ℱ.pathFromRoot_length_eq_dist v
      have hpar_u₁ : ℱ.IsParentOf u₁ v := by
        rw [ℱ.isParentOf_def]
        refine ⟨hu₁_adj, ?_⟩
        rw [hroot_u₁]
        rcases ℱ.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable (ℱ.rootOf v) hu₁_adj
            (hroot_u₁ ▸ ℱ.rootOf_reachable u₁) with hd | hd <;> omega
      obtain ⟨u₀, _, hu₀uniq⟩ := ℱ.existsUnique_parent_of_not_mem_roots hv_not
      have hu_eq : u = u₁ := (hu₀uniq u huv).trans (hu₀uniq u₁ hpar_u₁).symm
      have hlast := hpath_dir pv (ℱ.pathFromRoot v).2 (ℱ.rootOf_mem_roots v) (pv.length - 1)
        (by omega)
      rw [show pv.length - 1 + 1 = pv.length by omega, pv.getVert_length] at hlast
      exact hu_eq ▸ hlast
    intro u v
    constructor
    · exact hpar_imp
    · intro hnext
      have hadj : ℱ.forest.Adj u v := Or.inr hnext
      rcases ℱ.isParentOf_or_isParentOf_of_adj hadj with h | h
      · exact h
      · have h1 := hdelta_lt v u hnext
        have h2 := hdelta_lt u v (hpar_imp h)
        omega
  have hmaxChild_lt : ∀ u : F, maxChildWeight ℱ u < c.delta u.1 := by
    intro u
    rw [maxChildWeight_def, Finset.sup_lt_iff (c.delta_pos u.1 (hFc u.2))]
    intro w hw
    have hnw : next w = u.1 := (hpar_iff u w).mp (ℱ.mem_children_iff.mp hw)
    have hlt := hnext_lt w (hnw ▸ hFc u.2)
    rw [hnw, G.weight_symm] at hlt
    exact hlt
  have hmaxExt_lt : ∀ z : V, z ∈ c.verts → maxExtRootWeight ℱ next z < c.delta z := by
    intro z hz
    rw [maxExtRootWeight_def, Finset.sup_lt_iff (c.delta_pos z hz)]
    intro r hr
    have hnr : next r = z := (Finset.mem_filter.mp hr).2
    have hlt := hnext_lt r (hnr ▸ hz)
    rw [hnr, G.weight_symm] at hlt
    exact hlt
  rw [hasForbiddenForest_def]
  refine ⟨ℱ, next, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hnr : next r ∉ F := (Finset.mem_filter.mp hr).2
    refine ⟨?_, hnr, ?_, (hnext_adj r).symm⟩
    · intro hfree
      exact hnr (adj_mem_of_isFreeVertex hFmax r.2 hfree (hnext_adj r))
    · intro hfree
      obtain ⟨F', hF', hmem'⟩ := hcov_part (next r)
      have hne : F ≠ F' := fun h ↦ hnr (h ▸ hmem')
      have hF'max : Maximal G.graph.IsClique (F' : Set V) := ((isFreeFacet_def G.graph F').mp hF').1
      have hrF' : r.1 ∈ F' := adj_mem_of_isFreeVertex hF'max hmem' hfree (hnext_adj r).symm
      exact Finset.disjoint_left.mp (hdisj_part F F' hF hF' hne) r.2 hrF'
  · intro r _ w hrw
    have hnw : next w = r.1 := (hpar_iff r w).mp hrw
    have h1 := hnext_lt w (hnw ▸ hFc r.2)
    have h2 := hnext_le r
    rw [hnw, G.weight_symm] at h1
    rw [G.weight_symm (next r) r.1]
    omega
  · intro u v w huv hvw
    have hnv : next v = u.1 := (hpar_iff u v).mp huv
    have hnw : next w = v.1 := (hpar_iff v w).mp hvw
    have h1 := hnext_lt w (hnw ▸ hFc v.2)
    have h2 := hnext_le v
    rw [hnw, G.weight_symm] at h1
    rw [hnv, G.weight_symm] at h2
    omega
  · intro u v _ _ huv
    have hadj : G.graph.Adj u.1 v.1 := hFmax.1 u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
    rcases c.covers hadj with ⟨_, hdu⟩ | ⟨_, hdv⟩
    · exact lt_of_le_of_lt (min_le_left _ _) ((hmaxChild_lt u).trans_le hdu)
    · exact lt_of_le_of_lt (min_le_right _ _) ((hmaxChild_lt v).trans_le hdv)
  · intro u r _ _ hadj
    rcases c.covers hadj with ⟨_, hdu⟩ | ⟨hrv, hdr⟩
    · exact lt_of_le_of_lt (min_le_left _ _) ((hmaxChild_lt u).trans_le hdu)
    · exact lt_of_le_of_lt (min_le_right _ _) ((hmaxExt_lt (next r) hrv).trans_le hdr)
  · intro r _ s _ hadj
    rcases c.covers hadj with ⟨hrv, hdr⟩ | ⟨hsv, hds⟩
    · exact lt_of_le_of_lt (min_le_left _ _) ((hmaxExt_lt (next r) hrv).trans_le hdr)
    · exact lt_of_le_of_lt (min_le_right _ _) ((hmaxExt_lt (next s) hsv).trans_le hds)

/-- **Theorem 3.1 `(d) ⇒ (c)`**: if the free-vertex facets of `G.graph` partition the vertex set
and no free-vertex facet admits a forbidden rooted spanning forest, then `G` is unmixed. -/
theorem isUnmixed_of_freeFacetsPartition_of_satisfiesNoForbiddenForest
    {V : Type*} [Finite V] [DecidableEq V] (G : WeightedGraph V)
    (hpart : FreeFacetsPartition G.graph) (hnof : SatisfiesNoForbiddenForest G) :
    G.IsUnmixed := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : ∀ c : WeightedVertexCover G, c.IsMinimal →
      c.verts.card = ∑ F ∈ Finset.univ.filter (IsFreeFacet G.graph), (F.card - 1) := by
    intro c hc
    rw [card_eq_sum_inter_of_freeFacetsPartition hpart c.verts]
    refine Finset.sum_congr rfl fun F hFmem ↦ ?_
    have hF : IsFreeFacet G.graph F := (Finset.mem_filter.mp hFmem).2
    have hFmax : Maximal G.graph.IsClique (F : Set V) := ((isFreeFacet_def G.graph F).mp hF).1
    have hnsub : ¬ F ⊆ c.verts := fun hsub ↦
      (satisfiesNoForbiddenForest_def G).mp hnof F hF
        (hasForbiddenForest_of_subset_minimal_cover hpart hF hc hsub)
    exact card_inter_eq_sub_one_of_not_subset hFmax.1 c.isVertexCover_verts hnsub
  rw [WeightedGraph.isUnmixed_def]
  intro c₁ c₂ hc₁ hc₂
  rw [hcard c₁ hc₁, hcard c₂ hc₂]

end NoForbiddenForestImpliesUnmixed

/-! ### 4. Theorem 3.3: a forbidden rooted spanning forest obstructs unmixedness -/

section ForbiddenForestNotUnmixed

/-- **Theorem 3.3**: if the free-vertex facets of `G.graph` partition the vertex set and some
free-vertex facet `F` admits a forbidden rooted spanning forest, then `G` is not unmixed. -/
theorem not_isUnmixed_of_hasForbiddenForest {V : Type*} [Finite V] [DecidableEq V]
    {G : WeightedGraph V} (hpart : FreeFacetsPartition G.graph)
    {F : Finset V} (hF : IsFreeFacet G.graph F) (hforb : HasForbiddenForest G F) :
    ¬ G.IsUnmixed := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hdisj_part, _⟩ := (freeFacetsPartition_def G.graph).mp hpart
  obtain ⟨ℱ, ext, hroots, _, _, hC2, hC3, hC4⟩ := (hasForbiddenForest_def G F).mp hforb
  let ℱ_all : Finset (Finset V) := Finset.univ.filter (IsFreeFacet G.graph)
  have hF_all : F ∈ ℱ_all := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hF⟩
  obtain ⟨v₀, hv₀F, _⟩ := ((isFreeFacet_def G.graph F).mp hF).2
  let freeRep : Finset V → V := fun F' ↦
    if h : IsFreeFacet G.graph F' then ((isFreeFacet_def G.graph F').mp h).2.choose else v₀
  have hfreeRep_mem : ∀ F' ∈ ℱ_all, freeRep F' ∈ F' := fun F' hF' ↦ by
    have h' : IsFreeFacet G.graph F' := (Finset.mem_filter.mp hF').2
    simp only [freeRep, dite_eq_left h']
    exact ((isFreeFacet_def G.graph F').mp h').2.choose_spec.1
  have hfreeRep_free : ∀ F' ∈ ℱ_all, IsFreeVertex G.graph (freeRep F') := fun F' hF' ↦ by
    have h' : IsFreeFacet G.graph F' := (Finset.mem_filter.mp hF').2
    simp only [freeRep, dite_eq_left h']
    exact ((isFreeFacet_def G.graph F').mp h').2.choose_spec.2
  let S_ext : Finset V := ℱ.roots.image ext
  let dropFacets : Finset (Finset V) := (ℱ_all.erase F).filter (fun F' ↦ Disjoint F' S_ext)
  let D : Finset V := dropFacets.image freeRep
  let V₀ : Finset V := Finset.univ \ D
  let δ : V → ℕ := fun v ↦
    if hv : v ∈ F then
      if ℱ.IsInner ⟨v, hv⟩ then 1 + maxChildWeight ℱ ⟨v, hv⟩ else 1
    else if v ∈ S_ext then
      1 + maxExtRootWeight ℱ ext v
    else
      1
  have hδ_pos : ∀ v : V, 0 < δ v := by
    intro v
    simp only [δ]
    split_ifs <;> omega
  have hdrop_nbhd : ∀ {u v : V}, u ∈ D → G.graph.Adj u v →
      v ∈ V₀ ∧ v ∉ F ∧ v ∉ S_ext := by
    intro u v huD huv
    obtain ⟨F', hF'drop, rfl⟩ := Finset.mem_image.mp huD
    have hF'erase : F' ∈ ℱ_all.erase F := (Finset.mem_filter.mp hF'drop).1
    have hF'disjS : Disjoint F' S_ext := (Finset.mem_filter.mp hF'drop).2
    have hF'ne : F' ≠ F := (Finset.mem_erase.mp hF'erase).1
    have hF'all : F' ∈ ℱ_all := (Finset.mem_erase.mp hF'erase).2
    have hF'is : IsFreeFacet G.graph F' := (Finset.mem_filter.mp hF'all).2
    have hF'max : Maximal G.graph.IsClique (F' : Set V) := ((isFreeFacet_def G.graph F').mp hF'is).1
    have hvF' : v ∈ F' :=
      adj_mem_of_isFreeVertex hF'max (hfreeRep_mem F' hF'all) (hfreeRep_free F' hF'all) huv
    have hv_notD : v ∉ D := by
      intro hvD
      obtain ⟨F'', hF''drop, hveq⟩ := Finset.mem_image.mp hvD
      have hF''all : F'' ∈ ℱ_all := (Finset.mem_erase.mp (Finset.mem_filter.mp hF''drop).1).2
      have hF''is : IsFreeFacet G.graph F'' := (Finset.mem_filter.mp hF''all).2
      by_cases hEq : F'' = F'
      · subst hEq
        exact huv.ne hveq
      · exact Finset.disjoint_left.mp (hdisj_part F'' F' hF''is hF'is hEq)
          (hveq ▸ hfreeRep_mem F'' hF''all) hvF'
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_notD⟩, ?_, ?_⟩
    · exact Finset.disjoint_left.mp (hdisj_part F' F hF'is hF hF'ne) hvF'
    · exact Finset.disjoint_left.mp hF'disjS hvF'
  have hδ_cases : ∀ x : V, δ x = 1 ∨
      (∃ hx : x ∈ F, ℱ.IsInner ⟨x, hx⟩ ∧ δ x = 1 + maxChildWeight ℱ ⟨x, hx⟩) ∨
      (∃ r ∈ ℱ.roots, ext r = x ∧ δ x = 1 + maxExtRootWeight ℱ ext x) := by
    intro x
    by_cases hxF : x ∈ F
    · by_cases hxI : ℱ.IsInner ⟨x, hxF⟩
      · exact Or.inr (Or.inl ⟨hxF, hxI, by simp [δ, hxF, hxI]⟩)
      · exact Or.inl (by simp [δ, hxF, hxI])
    · by_cases hxS : x ∈ S_ext
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxS
        exact Or.inr (Or.inr ⟨r, hr, rfl, by simp [δ, hxF, hxS]⟩)
      · exact Or.inl (by simp [δ, hxF, hxS])
  let c₀ : WeightedVertexCover G :=
    { verts := V₀
      delta := δ
      delta_pos := fun v _ ↦ hδ_pos v
      covers := fun u v huv ↦ by
        by_cases huD : u ∈ D
        · obtain ⟨hvV₀, hvF, hvS⟩ := hdrop_nbhd huD huv
          exact Or.inr ⟨hvV₀, (by simp [δ, hvF, hvS] : δ v = 1) ▸ G.weight_pos huv⟩
        · by_cases hvD : v ∈ D
          · obtain ⟨huV₀, huF, huS⟩ := hdrop_nbhd hvD huv.symm
            exact Or.inl ⟨huV₀, (by simp [δ, huF, huS] : δ u = 1) ▸ G.weight_pos huv⟩
          · have huV₀ : u ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huD⟩
            have hvV₀ : v ∈ V₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvD⟩
            rcases hδ_cases u with hδu | ⟨huF, huI, hδu⟩ | ⟨r, hr, rfl, hδu⟩
            · exact Or.inl ⟨huV₀, hδu ▸ G.weight_pos huv⟩
            · rcases hδ_cases v with hδv | ⟨hvF, hvI, hδv⟩ | ⟨s, hs, rfl, hδv⟩
              · exact Or.inr ⟨hvV₀, hδv ▸ G.weight_pos huv⟩
              · have hlt := hC2 ⟨u, huF⟩ ⟨v, hvF⟩ huI hvI (fun h ↦ huv.ne (congrArg Subtype.val h))
                dsimp only at hlt
                rcases min_lt_iff.mp hlt with h | h
                · exact Or.inl ⟨huV₀, by omega⟩
                · exact Or.inr ⟨hvV₀, by omega⟩
              · have hlt := hC3 ⟨u, huF⟩ s hs huI huv
                dsimp only at hlt
                rcases min_lt_iff.mp hlt with h | h
                · exact Or.inl ⟨huV₀, by omega⟩
                · exact Or.inr ⟨hvV₀, by omega⟩
            · rcases hδ_cases v with hδv | ⟨hvF, hvI, hδv⟩ | ⟨s, hs, rfl, hδv⟩
              · exact Or.inr ⟨hvV₀, hδv ▸ G.weight_pos huv⟩
              · have hlt := hC3 ⟨v, hvF⟩ r hr hvI huv.symm
                dsimp only at hlt
                rw [G.weight_symm v (ext r)] at hlt
                rcases min_lt_iff.mp hlt with h | h
                · exact Or.inr ⟨hvV₀, by omega⟩
                · exact Or.inl ⟨huV₀, by omega⟩
              · have hlt := hC4 r hr s hs huv
                rcases min_lt_iff.mp hlt with h | h
                · exact Or.inl ⟨huV₀, by omega⟩
                · exact Or.inr ⟨hvV₀, by omega⟩ }
  obtain ⟨c₁, hc₁min, hc₁le⟩ := exists_minimal_weightedVertexCover_le c₀
  have hFsub : F ⊆ c₁.verts := by
    have haux : ∀ d : ℕ, ∀ x : F, ℱ.forest.dist (ℱ.rootOf x) x = d → x.1 ∈ c₁.verts := by
      intro d
      induction d with
      | zero =>
        intro x hd
        have hxroot : x ∈ ℱ.roots := by
          have heq : ℱ.rootOf x = x :=
            (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right
              (not_not.mpr (ℱ.rootOf_reachable x))
          exact heq ▸ ℱ.rootOf_mem_roots x
        have hadj : G.graph.Adj (ext x) x.1 := (hroots x hxroot).2.2.2
        rcases c₁.covers hadj with ⟨hext_mem, hext_d⟩ | ⟨hx_mem, _⟩
        · have hge : δ (ext x) ≤ c₁.delta (ext x) :=
            ((WeightedVertexCover.le_def _ _).mp hc₁le).2 (ext x) hext_mem
          have hnotF : ext x ∉ F := (hroots x hxroot).2.1
          have hmemS : ext x ∈ S_ext := Finset.mem_image_of_mem ext hxroot
          have hδext : δ (ext x) = 1 + maxExtRootWeight ℱ ext (ext x) := by
            simp [δ, hnotF, hmemS]
          have hle_max : G.weight (ext x) x.1 ≤ maxExtRootWeight ℱ ext (ext x) := by
            rw [maxExtRootWeight_def]
            exact Finset.le_sup (f := fun r : F ↦ G.weight (ext x) r.1)
              (Finset.mem_filter.mpr ⟨hxroot, rfl⟩)
          omega
        · exact hx_mem
      | succ d ih =>
        intro x hd
        have hxnot : x ∉ ℱ.roots := by
          intro h
          rw [ℱ.rootOf_of_mem_roots h, SimpleGraph.dist_self] at hd
          omega
        obtain ⟨p, hp, _⟩ := ℱ.existsUnique_parent_of_not_mem_roots hxnot
        have hp' := (ℱ.isParentOf_def p x).mp hp
        have hp_dist : ℱ.forest.dist (ℱ.rootOf p) p = d := by
          have := hp'.2
          omega
        have hp_mem : p.1 ∈ c₁.verts := ih p hp_dist
        have hadj : G.graph.Adj p.1 x.1 := ℱ.le_induce hp'.1
        rcases c₁.covers hadj with ⟨_, hp_d⟩ | ⟨hx_mem, _⟩
        · have hge : δ p.1 ≤ c₁.delta p.1 :=
            ((WeightedVertexCover.le_def _ _).mp hc₁le).2 p.1 hp_mem
          have hpInn : ℱ.IsInner p := (ℱ.isInner_def p).mpr ⟨x, hp⟩
          have hδp : δ p.1 = 1 + maxChildWeight ℱ p := by
            simp [δ, p.2, hpInn]
          have hle_max : G.weight p.1 x.1 ≤ maxChildWeight ℱ p := by
            rw [maxChildWeight_def]
            exact Finset.le_sup (f := fun w : F ↦ G.weight p.1 w.1) (ℱ.mem_children_iff.mpr hp)
          omega
        · exact hx_mem
    intro x hxF
    exact haux _ ⟨x, hxF⟩ rfl
  have hc₁_card : (∑ F' ∈ ℱ_all, (F'.card - 1)) + 1 ≤ c₁.verts.card := by
    rw [card_eq_sum_inter_of_freeFacetsPartition hpart c₁.verts]
    have hsplit₁ := (Finset.add_sum_erase ℱ_all (fun F' ↦ (c₁.verts ∩ F').card) hF_all).symm
    have hsplit₂ := (Finset.add_sum_erase ℱ_all (fun F' ↦ F'.card - 1) hF_all).symm
    rw [hsplit₁, hsplit₂]
    have hF_eq : (c₁.verts ∩ F).card = F.card := by
      rw [Finset.inter_eq_right.mpr hFsub]
    have hF_pos : 1 ≤ F.card := Finset.card_pos.mpr ⟨v₀, hv₀F⟩
    have hrest : ∑ F' ∈ ℱ_all.erase F, (F'.card - 1) ≤
        ∑ F' ∈ ℱ_all.erase F, (c₁.verts ∩ F').card := by
      refine Finset.sum_le_sum fun F' hF' ↦ ?_
      have hF'is : IsFreeFacet G.graph F' :=
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hF')).2
      have hF'max : Maximal G.graph.IsClique (F' : Set V) :=
        ((isFreeFacet_def G.graph F').mp hF'is).1
      exact card_sub_one_le_card_inter_of_isVertexCover hF'max.1 c₁.isVertexCover_verts
    omega
  let D_all : Finset V := ℱ_all.image freeRep
  let U : Finset V := Finset.univ \ D_all
  let c_small : WeightedVertexCover G :=
    { verts := U
      delta := fun _ ↦ 1
      delta_pos := fun _ _ ↦ Nat.one_pos
      covers := fun u v huv ↦ by
        by_cases hu : u ∈ D_all
        · obtain ⟨F', hF'all, rfl⟩ := Finset.mem_image.mp hu
          have hF'is : IsFreeFacet G.graph F' := (Finset.mem_filter.mp hF'all).2
          have hF'max : Maximal G.graph.IsClique (F' : Set V) :=
            ((isFreeFacet_def G.graph F').mp hF'is).1
          have hvF' : v ∈ F' :=
            adj_mem_of_isFreeVertex hF'max (hfreeRep_mem F' hF'all)
              (hfreeRep_free F' hF'all) huv
          have hv_not : v ∉ D_all := by
            intro hvD
            obtain ⟨F'', hF''all, hveq⟩ := Finset.mem_image.mp hvD
            have hF''is : IsFreeFacet G.graph F'' := (Finset.mem_filter.mp hF''all).2
            by_cases hEq : F'' = F'
            · subst hEq
              exact huv.ne hveq
            · exact Finset.disjoint_left.mp (hdisj_part F'' F' hF''is hF'is hEq)
                (hveq ▸ hfreeRep_mem F'' hF''all) hvF'
          exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not⟩, G.weight_pos huv⟩
        · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, G.weight_pos huv⟩ }
  obtain ⟨c₂, hc₂min, hc₂le⟩ := exists_minimal_weightedVertexCover_le c_small
  have hU_card : U.card = ∑ F' ∈ ℱ_all, (F'.card - 1) := by
    rw [card_eq_sum_inter_of_freeFacetsPartition hpart U]
    refine Finset.sum_congr rfl fun F' hF'all ↦ ?_
    have hF'is : IsFreeFacet G.graph F' := (Finset.mem_filter.mp hF'all).2
    have hF'max : Maximal G.graph.IsClique (F' : Set V) :=
      ((isFreeFacet_def G.graph F').mp hF'is).1
    have hnsub : ¬ F' ⊆ U := fun hsub ↦
      (Finset.mem_sdiff.mp (hsub (hfreeRep_mem F' hF'all))).2
        (Finset.mem_image_of_mem freeRep hF'all)
    exact card_inter_eq_sub_one_of_not_subset hF'max.1 c_small.isVertexCover_verts hnsub
  have hc₂_card : c₂.verts.card ≤ ∑ F' ∈ ℱ_all, (F'.card - 1) :=
    hU_card ▸ Finset.card_le_card ((WeightedVertexCover.le_def _ _).mp hc₂le).1
  intro hunm
  have heq : c₁.verts.card = c₂.verts.card :=
    (WeightedGraph.isUnmixed_def G).mp hunm c₁ c₂ hc₁min hc₂min
  omega

/-- Contrapositive of Theorem 3.3: if the free-vertex facets of `G.graph` partition the vertex set
and `G` is unmixed, then no free-vertex facet admits a forbidden rooted spanning forest. -/
theorem satisfiesNoForbiddenForest_of_isUnmixed {V : Type*} [Finite V] [DecidableEq V]
    {G : WeightedGraph V} (hpart : FreeFacetsPartition G.graph) (hunm : G.IsUnmixed) :
    SatisfiesNoForbiddenForest G := by
  rw [satisfiesNoForbiddenForest_def]
  exact fun _ hF hforb ↦ not_isUnmixed_of_hasForbiddenForest hpart hF hforb hunm

/-- **Theorem 3.3 (Cohen–Macaulay over a field `K`)**: if the free-vertex facets of `G.graph`
partition the vertex set and `G` is Cohen–Macaulay over `K`, then no free-vertex facet admits a
forbidden rooted spanning forest. -/
theorem satisfiesNoForbiddenForest_of_isCohenMacaulayOver {V : Type*} [Finite V]
    [DecidableEq V] {G : WeightedGraph V} (hpart : FreeFacetsPartition G.graph)
    {K : Type*} [Field K] (hcm : G.IsCohenMacaulayOver K) :
    SatisfiesNoForbiddenForest G :=
  satisfiesNoForbiddenForest_of_isUnmixed hpart (isUnmixed_of_isCohenMacaulayOver K hcm)

/-- **Theorem 3.3 (Cohen–Macaulay over all fields)**: if the free-vertex facets of `G.graph`
partition the vertex set and `G` is Cohen–Macaulay, then no free-vertex facet admits a forbidden
rooted spanning forest. -/
theorem satisfiesNoForbiddenForest_of_isCohenMacaulay.{u, v} {V : Type v} [Finite V]
    [DecidableEq V] {G : WeightedGraph V} (hpart : FreeFacetsPartition G.graph)
    (hcm : G.IsCohenMacaulay.{u}) :
    SatisfiesNoForbiddenForest G :=
  satisfiesNoForbiddenForest_of_isCohenMacaulayOver hpart
    ((WeightedGraph.isCohenMacaulay_def G).mp hcm (ULift.{u} ℚ))

end ForbiddenForestNotUnmixed

end

end Papers.arxiv_2309_02414
