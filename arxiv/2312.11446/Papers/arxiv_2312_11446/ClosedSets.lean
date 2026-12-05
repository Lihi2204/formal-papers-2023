module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wallace Peaslee, Attila Sali, Jun Yan, "An
   intermediate case of exponential multivalued forbidden matrix configuration",
   arXiv:2312.11446, https://arxiv.org/abs/2312.11446. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2312_11446.TwoRecursiveTCM

import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Closed Sets and Maximal Closed Set Partitions in TCMs

This module formalizes Section 4.1 (`\subsection{Closed sets}`) and Figure 3 (`ExampleClosedSets`)
of Peaslee, Sali, and Yan, `arXiv:2312.11446v1`, under standard Lean axioms.

## Main declarations

- `TCM.IsClosedSet`: closed subsets of vertices in a triangular choice multigraph.
- `TCM.isClosedSet_pair_iff`, `TCM.isClosedSet_triple_iff`: edge-multiplicity characterizations of
  2-element and 3-element closed sets.
- `TCM.edgeMult_eq_restrict_add_of_isClosedSet`, `TCM.edgeMult_cross_le_of_isClosedSet`,
  `TCM.edgeMult_cross_le_of_disjoint_isClosedSet`: internal and cross-set multiplicity identities
  and bounds for closed sets.
- `TCM.closedSet_subset_or_subset` (Lemma 4.2): intersecting closed sets are nested.
- `TCM.IsMaximalClosedSet`, `TCM.existsUnique_isMaximalClosedSet`,
  `TCM.maximalClosedSetPartition` (Lemma 4.2): maximal proper closed sets partition `V` when
  `2 ≤ Fintype.card V`.
- `TCM.exampleTCM5_isClosedSet_iff`, `TCM.exampleClosedSets5_maximal_parts`: complete closed-set
  classification and maximal closed set partition for Figure 3 (`ExampleClosedSets.tex`).

## Source correspondence

- Definition 4.1 (`mainr_3.tex:576`): `TCM.IsClosedSet`, `TCM.IsMaximalClosedSet`.
- Examples after Definition 4.1 (`mainr_3.tex:580`): `TCM.isClosedSet_empty`,
  `TCM.isClosedSet_singleton`, `TCM.isClosedSet_univ`, `TCM.isClosedSet_pair_iff`,
  `TCM.isClosedSet_triple_iff`.
- Lemma 4.2 (`mainr_3.tex:584`): `TCM.closedSet_subset_or_subset`,
  `TCM.existsUnique_isMaximalClosedSet`, `TCM.maximalClosedSetPartition`.
- Figure 3 (`ExampleClosedSets.tex`): `TCM.exampleTCM5_isClosedSet_iff`,
  `TCM.exampleClosedSets5_maximal_parts`.
-/

public section

open Set Finset

namespace Papers.arxiv_2312_11446

namespace TCM

section ClosedSet

variable {V W : Type*}

private lemma card_triple_insert [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : ({x, y, z} : Finset V).card = 3 :=
  Finset.card_eq_three.mpr ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩

private lemma choice_eq_of_eq (G : TCM V) {T₁ T₂ : Finset V}
    (h₁ : T₁.card = 3) (h₂ : T₂.card = 3) (heq : T₁ = T₂) :
    G.choice T₁ h₁ = G.choice T₂ h₂ := by
  subst heq; rfl

private lemma choice_triple_cases [DecidableEq V] (G : TCM V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hT : ({x, y, z} : Finset V).card = 3) :
    G.choice {x, y, z} hT = s(x, y) ∨ G.choice {x, y, z} hT = s(x, z) ∨
      G.choice {x, y, z} hT = s(y, z) := by
  have hmem := G.choice_mem {x, y, z} hT
  have hnd := G.not_isDiag {x, y, z} hT
  generalize G.choice {x, y, z} hT = e at hmem hnd
  induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
    have ha := hmem a (Sym2.mem_mk_left a b)
    have hb := hmem b (Sym2.mem_mk_right a b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hab
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact absurd rfl hab

/-- Definition 4.1 (first part): a subset `S ⊆ V` is closed in a TCM `G` if for every triple `T`
with two distinct vertices `x, y ∈ S` and one vertex `z ∉ S`, `G` chooses the pair `s(x, y)`. -/
@[expose] def IsClosedSet (G : TCM V) (S : Set V) : Prop :=
  ∀ (T : Finset V) (hT : T.card = 3) (x y z : V),
    x ∈ T → y ∈ T → z ∈ T → x ∈ S → y ∈ S → z ∉ S → x ≠ y → G.choice T hT = s(x, y)

theorem isClosedSet_def (G : TCM V) (S : Set V) :
    G.IsClosedSet S ↔ ∀ (T : Finset V) (hT : T.card = 3) (x y z : V),
      x ∈ T → y ∈ T → z ∈ T → x ∈ S → y ∈ S → z ∉ S → x ≠ y → G.choice T hT = s(x, y) :=
  Iff.rfl

theorem IsClosedSet.choice_triple [DecidableEq V] {G : TCM V} {S : Set V}
    (hS : G.IsClosedSet S) {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) (hxy : x ≠ y)
    (hT : ({x, y, z} : Finset V).card = 3) :
    G.choice {x, y, z} hT = s(x, y) :=
  hS {x, y, z} hT x y z (by simp) (by simp) (by simp) hx hy hz hxy

theorem isClosedSet_iff_choice_pair [DecidableEq V] (G : TCM V) (S : Set V) :
    G.IsClosedSet S ↔
      ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∉ S → x ≠ y →
        ∀ (hT : ({x, y, z} : Finset V).card = 3), G.choice {x, y, z} hT = s(x, y) := by
  refine ⟨fun hS x y z hx hy hz hxy hT ↦ hS.choice_triple hx hy hz hxy hT, fun h T hT x y z
    hxT hyT hzT hx hy hz hxy ↦ ?_⟩
  have hxz : x ≠ z := fun h' ↦ hz (h' ▸ hx)
  have hyz : y ≠ z := fun h' ↦ hz (h' ▸ hy)
  have hTeq := eq_triple_of_mem hT hxT hyT hzT hxy hxz hyz
  subst hTeq
  exact h hx hy hz hxy hT

theorem isClosedSet_coe_iff_forall_triples [Fintype V] (G : TCM V) (A : Finset V) :
    G.IsClosedSet (A : Set V) ↔
      ∀ T ∈ (Finset.univ : Finset V).powersetCard 3,
        ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ∈ A → y ∈ A → z ∉ A → x ≠ y →
          if hT : T.card = 3 then G.choice T hT = s(x, y) else True := by
  rw [isClosedSet_def]
  constructor
  · intro h T _ x hxT y hyT z hzT hxA hyA hzA hxy
    by_cases hT : T.card = 3
    · simpa [hT] using h T hT x y z hxT hyT hzT hxA hyA hzA hxy
    · simp [hT]
  · intro h T hT x y z hxT hyT hzT hxA hyA hzA hxy
    have hmem : T ∈ (Finset.univ : Finset V).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    have hres := h T hmem x hxT y hyT z hzT hxA hyA hzA hxy
    simpa [hT] using hres

@[simp]
theorem isClosedSet_empty (G : TCM V) : G.IsClosedSet ∅ := by
  intro _ _ _ _ _ _ _ _ hx; exact False.elim hx

@[simp]
theorem isClosedSet_singleton (G : TCM V) (a : V) : G.IsClosedSet {a} := by
  intro _ _ x y _ _ _ _ hx hy _ hxy
  exact absurd (hx.trans hy.symm) hxy

@[simp]
theorem isClosedSet_univ (G : TCM V) : G.IsClosedSet Set.univ := by
  intro _ _ _ _ z _ _ _ _ _ hz
  exact absurd (Set.mem_univ z) hz

theorem isClosedSet_of_subsingleton (G : TCM V) {S : Set V} (hS : S.Subsingleton) :
    G.IsClosedSet S := by
  intro _ _ x y _ _ _ _ hx hy _ hxy
  exact absurd (hS hx hy) hxy

theorem isClosedSet_comap_equiv (e : W ≃ V) (G : TCM V) (S : Set V) :
    (G.comap e.toEmbedding).IsClosedSet (e ⁻¹' S) ↔ G.IsClosedSet S := by
  constructor
  · intro h T hT x y z hxT hyT hzT hx hy hz hxy
    let T' : Finset W := T.map e.symm.toEmbedding
    have hm : T'.map e.toEmbedding = T := by simp [T', Finset.map_map]
    have hT' : T'.card = 3 := by rw [← Finset.card_map e.toEmbedding, hm]; exact hT
    have hch := h T' hT' (e.symm x) (e.symm y) (e.symm z)
      (by simp [T', hxT]) (by simp [T', hyT]) (by simp [T', hzT])
      (by simp [hx]) (by simp [hy]) (by simp [hz]) (e.symm.injective.ne hxy)
    rw [comap_choice_eq_iff] at hch
    rw [G.choice_eq_of_eq hT ((Finset.card_map e.toEmbedding).trans hT') hm.symm]
    simpa using hch
  · intro h T hT x y z hxT hyT hzT hx hy hz hxy
    rw [comap_choice_eq_iff]
    exact h _ ((Finset.card_map e.toEmbedding).trans hT) (e x) (e y) (e z)
      (Finset.mem_map_of_mem _ hxT) (Finset.mem_map_of_mem _ hyT) (Finset.mem_map_of_mem _ hzT)
      hx hy hz (e.injective.ne hxy)

theorem IsClosedSet.restrict {G : TCM V} {C : Set V} (hC : G.IsClosedSet C) (S : Set V) :
    (G.restrict S).IsClosedSet (Subtype.val ⁻¹' C) := by
  intro T hT x y z hxT hyT hzT hx hy hz hxy
  rw [restrict_choice_eq_iff]
  exact hC _ ((Finset.card_map _).trans hT) x.1 y.1 z.1
    (Finset.mem_map_of_mem _ hxT) (Finset.mem_map_of_mem _ hyT) (Finset.mem_map_of_mem _ hzT)
    hx hy hz (Subtype.coe_ne_coe.mpr hxy)

private lemma map_triple_subtype [DecidableEq V] (S : Set V)
    {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ({⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩} : Finset S).map (Function.Embedding.subtype (· ∈ S)) =
      {x, y, z} := by
  ext w; simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨a, _, hm, rfl⟩
    rcases hm with hm | hm | hm
    · exact Or.inl (congrArg Subtype.val hm)
    · exact Or.inr (Or.inl (congrArg Subtype.val hm))
    · exact Or.inr (Or.inr (congrArg Subtype.val hm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨w, hx, Or.inl rfl, rfl⟩
    · exact ⟨w, hy, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨w, hz, Or.inr (Or.inr rfl), rfl⟩

theorem isClosedSet_image_subtype_iff {G : TCM V} {S : Set V} (hS : G.IsClosedSet S)
    (C : Set S) :
    G.IsClosedSet (Subtype.val '' C) ↔ (G.restrict S).IsClosedSet C := by
  constructor
  · intro h
    have hpre : Subtype.val ⁻¹' (Subtype.val '' C) = C :=
      Set.preimage_image_eq C Subtype.val_injective
    exact hpre ▸ h.restrict S
  · intro hC T hT x y z hxT hyT hzT hx hy hz hxy
    obtain ⟨x', hx'C, rfl⟩ := hx
    obtain ⟨y', hy'C, rfl⟩ := hy
    by_cases hzS : z ∈ S
    · classical
      let z' : S := ⟨z, hzS⟩
      have hz'C : z' ∉ C := fun hm ↦ hz ⟨z', hm, rfl⟩
      have hx'y' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
      have hx'z' : x' ≠ z' := fun h ↦ hz'C (h ▸ hx'C)
      have hy'z' : y' ≠ z' := fun h ↦ hz'C (h ▸ hy'C)
      let T₁ : Finset S := {x', y', z'}
      have hT₁ : T₁.card = 3 := card_triple_insert hx'y' hx'z'.symm hy'z'.symm
      have hch := hC T₁ hT₁ x' y' z' (by simp [T₁]) (by simp [T₁]) (by simp [T₁])
        hx'C hy'C hz'C hx'y'
      rw [restrict_choice_eq_iff] at hch
      have hmap : T₁.map (Function.Embedding.subtype (· ∈ S)) = T := by
        have hTeq := eq_triple_of_mem hT hxT hyT hzT hxy
          (Subtype.coe_ne_coe.mpr hx'z') (Subtype.coe_ne_coe.mpr hy'z')
        rw [hTeq]
        exact map_triple_subtype S x'.2 y'.2 hzS
      rw [G.choice_eq_of_eq hT _ hmap.symm]
      exact hch
    · exact hS T hT x'.1 y'.1 z hxT hyT hzT x'.2 y'.2 hzS hxy

/-! ### Characterizations of 2-element and 3-element closed sets -/

/-- A 2-element set `{x, y}` (`x ≠ y`) is closed iff `m_{xy} = |V| - 2`. -/
theorem isClosedSet_pair_iff [Fintype V] (G : TCM V) {x y : V} (hxy : x ≠ y) :
    G.IsClosedSet ({x, y} : Set V) ↔ G.edgeMult x y = Fintype.card V - 2 := by
  classical
  rw [G.edgeMult_eq_card_third hxy]
  have hcard : (Finset.univ \ {x, y} : Finset V).card = Fintype.card V - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hxy]
  rw [← hcard, Finset.card_filter_eq_iff, isClosedSet_iff_choice_pair]
  constructor
  · intro h z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hz
    have h3 := card_triple_insert hxy hz.1 hz.2
    simp only [h3, ↓reduceDIte]
    exact h (by simp) (by simp) (by simp [hz.1, hz.2]) hxy h3
  · intro h u v z hu hv hz huv hT
    have hzx : z ≠ x := fun h' ↦ hz (by simp [h'])
    have hzy : z ≠ y := fun h' ↦ hz (by simp [h'])
    have hz_mem : z ∈ Finset.univ \ ({x, y} : Finset V) := by simp [hzx, hzy]
    have h3 := card_triple_insert hxy hzx hzy
    have hch := h z hz_mem
    simp only [h3, ↓reduceDIte] at hch
    have hpair : ({u, v} : Finset V) = {x, y} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact ⟨fun hw ↦ hw.symm, fun hw ↦ hw.symm⟩
      · exact absurd rfl huv
    have hTeq : ({u, v, z} : Finset V) = {x, y, z} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      have hw := congrArg (w ∈ ·) hpair
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      tauto
    have hsym : s(u, v) = s(x, y) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl huv
    rw [G.choice_eq_of_eq hT h3 hTeq, hch, hsym]

private lemma edgeMult_eq_indicator_add_outside [Fintype V] [DecidableEq V] (G : TCM V)
    {u v w₀ : V} (huv : u ≠ v) (huw : u ≠ w₀) (hvw : v ≠ w₀)
    (h3 : ({u, v, w₀} : Finset V).card = 3) :
    G.edgeMult u v =
      (if G.choice {u, v, w₀} h3 = s(u, v) then 1 else 0) +
        ((Finset.univ \ {u, v, w₀}).filter fun w ↦
          if h : ({u, v, w} : Finset V).card = 3 then
            G.choice {u, v, w} h = s(u, v) else False).card := by
  have hins : (Finset.univ \ {u, v} : Finset V) = insert w₀ (Finset.univ \ {u, v, w₀}) := by
    ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    by_cases hw : w = w₀
    · subst hw; simp [huw.symm, hvw.symm]
    · simp [hw]
  have hnotMem : w₀ ∉ Finset.univ \ ({u, v, w₀} : Finset V) := by simp
  rw [G.edgeMult_eq_card_third huv, hins, Finset.filter_insert]
  by_cases hc : G.choice {u, v, w₀} h3 = s(u, v)
  · simp only [h3, ↓reduceDIte, hc, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun hm ↦ hnotMem (Finset.mem_filter.mp hm).1)]
    omega
  · simp only [h3, ↓reduceDIte, hc, ↓reduceIte, zero_add]

/-- A 3-element set `{x, y, z}` of pairwise distinct vertices is closed iff two of
`m_{xy}, m_{xz}, m_{yz}` equal `|V| - 3` and the third equals `|V| - 2`. -/
theorem isClosedSet_triple_iff [Fintype V] (G : TCM V) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.IsClosedSet ({x, y, z} : Set V) ↔
      (G.edgeMult x y = Fintype.card V - 2 ∧
        G.edgeMult x z = Fintype.card V - 3 ∧
        G.edgeMult y z = Fintype.card V - 3) ∨
      (G.edgeMult x z = Fintype.card V - 2 ∧
        G.edgeMult x y = Fintype.card V - 3 ∧
        G.edgeMult y z = Fintype.card V - 3) ∨
      (G.edgeMult y z = Fintype.card V - 2 ∧
        G.edgeMult x y = Fintype.card V - 3 ∧
        G.edgeMult x z = Fintype.card V - 3) := by
  classical
  let m := Fintype.card V
  have h3xyz : ({x, y, z} : Finset V).card = 3 := card_triple_insert hxy hxz.symm hyz.symm
  have hm3 : 3 ≤ m := by
    have hle := Finset.card_le_univ ({x, y, z} : Finset V)
    omega
  let R : Finset V := Finset.univ \ {x, y, z}
  have hRcard : R.card = m - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3xyz]
  have h3xzy : ({x, z, y} : Finset V).card = 3 := card_triple_insert hxz hxy.symm hyz
  have h3yzx : ({y, z, x} : Finset V).card = 3 := card_triple_insert hyz hxy hxz
  have heq_xzy : ({x, z, y} : Finset V) = {x, y, z} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have heq_yzx : ({y, z, x} : Finset V) = {x, y, z} := by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  let Pxy : V → Prop := fun w ↦
    if h : ({x, y, w} : Finset V).card = 3 then G.choice {x, y, w} h = s(x, y) else False
  let Pxz : V → Prop := fun w ↦
    if h : ({x, z, w} : Finset V).card = 3 then G.choice {x, z, w} h = s(x, z) else False
  let Pyz : V → Prop := fun w ↦
    if h : ({y, z, w} : Finset V).card = 3 then G.choice {y, z, w} h = s(y, z) else False
  have hm_xy : G.edgeMult x y =
      (if G.choice {x, y, z} h3xyz = s(x, y) then 1 else 0) + (R.filter Pxy).card :=
    G.edgeMult_eq_indicator_add_outside hxy hxz hyz h3xyz
  have hm_xz : G.edgeMult x z =
      (if G.choice {x, y, z} h3xyz = s(x, z) then 1 else 0) + (R.filter Pxz).card := by
    have h := G.edgeMult_eq_indicator_add_outside hxz hxy hyz.symm h3xzy
    rw [G.choice_eq_of_eq h3xzy h3xyz heq_xzy, heq_xzy] at h
    exact h
  have hm_yz : G.edgeMult y z =
      (if G.choice {x, y, z} h3xyz = s(y, z) then 1 else 0) + (R.filter Pyz).card := by
    have h := G.edgeMult_eq_indicator_add_outside hyz hxy.symm hxz.symm h3yzx
    rw [G.choice_eq_of_eq h3yzx h3xyz heq_yzx, heq_yzx] at h
    exact h
  have hle_xy : (R.filter Pxy).card ≤ m - 3 := hRcard ▸ Finset.card_filter_le R Pxy
  have hle_xz : (R.filter Pxz).card ≤ m - 3 := hRcard ▸ Finset.card_filter_le R Pxz
  have hle_yz : (R.filter Pyz).card ≤ m - 3 := hRcard ▸ Finset.card_filter_le R Pyz
  have hne_xy_xz : s(x, y) ≠ s(x, z) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hyz h2
    · exact hxy h2.symm
  have hne_xy_yz : s(x, y) ≠ s(y, z) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hxz h1
  have hne_xz_yz : s(x, z) ≠ s(y, z) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy h1
    · exact hxz h1
  have hcases := G.choice_triple_cases hxy hxz hyz h3xyz
  constructor
  · intro hS
    have hc_xy : (R.filter Pxy).card = m - 3 := by
      rw [← hRcard, Finset.card_filter_eq_iff]; intro w hw
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hw
      have h3 := card_triple_insert hxy hw.1 hw.2.1
      simp only [Pxy, h3, ↓reduceDIte]
      exact hS.choice_triple (by simp) (by simp) (by simp [hw.1, hw.2.1, hw.2.2]) hxy h3
    have hc_xz : (R.filter Pxz).card = m - 3 := by
      rw [← hRcard, Finset.card_filter_eq_iff]; intro w hw
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hw
      have h3 := card_triple_insert hxz hw.1 hw.2.2
      simp only [Pxz, h3, ↓reduceDIte]
      exact hS.choice_triple (by simp) (by simp) (by simp [hw.1, hw.2.1, hw.2.2]) hxz h3
    have hc_yz : (R.filter Pyz).card = m - 3 := by
      rw [← hRcard, Finset.card_filter_eq_iff]; intro w hw
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        not_or, true_and] at hw
      have h3 := card_triple_insert hyz hw.2.1 hw.2.2
      simp only [Pyz, h3, ↓reduceDIte]
      exact hS.choice_triple (by simp) (by simp) (by simp [hw.1, hw.2.1, hw.2.2]) hyz h3
    rw [hm_xy, hm_xz, hm_yz, hc_xy, hc_xz, hc_yz]
    rcases hcases with hc | hc | hc
    · left; simp only [hc, ↓reduceIte, hne_xy_xz, hne_xy_yz]; omega
    · right; left; simp only [hc, ↓reduceIte, hne_xy_xz.symm, hne_xz_yz]; omega
    · right; right; simp only [hc, ↓reduceIte, hne_xy_yz.symm, hne_xz_yz.symm]; omega
  · intro hdisj
    have hsum : G.edgeMult x y + G.edgeMult x z + G.edgeMult y z = 1 + 3 * (m - 3) := by
      rcases hdisj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega
    have hind_sum : (if G.choice {x, y, z} h3xyz = s(x, y) then 1 else 0) +
        (if G.choice {x, y, z} h3xyz = s(x, z) then 1 else 0) +
        (if G.choice {x, y, z} h3xyz = s(y, z) then 1 else 0) = 1 := by
      rcases hcases with hc | hc | hc
      · simp [hc, hne_xy_xz, hne_xy_yz]
      · simp [hc, hne_xy_xz.symm, hne_xz_yz]
      · simp [hc, hne_xy_yz.symm, hne_xz_yz.symm]
    rw [hm_xy, hm_xz, hm_yz] at hsum
    have hc_xy : (R.filter Pxy).card = R.card := by omega
    have hc_xz : (R.filter Pxz).card = R.card := by omega
    have hc_yz : (R.filter Pyz).card = R.card := by omega
    rw [Finset.card_filter_eq_iff] at hc_xy hc_xz hc_yz
    rw [isClosedSet_iff_choice_pair]
    intro u v w hu hv hw huv hT
    have hwR : w ∈ R := by
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw
    have hp_xy := hc_xy w hwR
    have hp_xz := hc_xz w hwR
    have hp_yz := hc_yz w hwR
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hwR
    have h3xy := card_triple_insert hxy hwR.1 hwR.2.1
    have h3xz := card_triple_insert hxz hwR.1 hwR.2.2
    have h3yz := card_triple_insert hyz hwR.2.1 hwR.2.2
    simp only [Pxy, h3xy, ↓reduceDIte] at hp_xy
    simp only [Pxz, h3xz, ↓reduceDIte] at hp_xz
    simp only [Pyz, h3yz, ↓reduceDIte] at hp_yz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu | hu | hu <;> subst hu <;> rcases hv with hv | hv | hv <;> subst hv
    · exact absurd rfl huv
    · exact hp_xy
    · exact hp_xz
    · rw [G.choice_eq_of_eq hT h3xy (Finset.insert_comm _ _ _), hp_xy, Sym2.eq_swap]
    · exact absurd rfl huv
    · exact hp_yz
    · rw [G.choice_eq_of_eq hT h3xz (Finset.insert_comm _ _ _), hp_xz, Sym2.eq_swap]
    · rw [G.choice_eq_of_eq hT h3yz (Finset.insert_comm _ _ _), hp_yz, Sym2.eq_swap]
    · exact absurd rfl huv

/-! ### Edge multiplicities and weights relative to closed sets -/

/-- Inside a closed set `S`, the multiplicity of an edge `xy` (`x, y ∈ S`, `x ≠ y`) in `G` equals
its multiplicity in `G.restrict S` plus `|V| - |S|`. -/
theorem edgeMult_eq_restrict_add_of_isClosedSet [Fintype V] {G : TCM V} {S : Set V}
    (hS : G.IsClosedSet S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    G.edgeMult x y =
      (G.restrict S).edgeMult ⟨x, hx⟩ ⟨y, hy⟩ + (Fintype.card V - S.ncard) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hcompl_card : Sᶜ.toFinset.card = Fintype.card V - S.ncard := by
    have hnc : S.ncard = S.toFinset.card := Set.ncard_eq_toFinset_card' S
    rw [hnc, Set.toFinset_compl, Finset.card_compl]
  rw [← hcompl_card, G.edgeMult_eq_card_third hxy]
  let A := (Finset.univ \ {x, y}).filter fun z ↦
    if h : ({x, y, z} : Finset V).card = 3 then G.choice {x, y, z} h = s(x, y) else False
  have hsplit : A.card = (A.filter (· ∈ S)).card + (A.filter (· ∉ S)).card :=
    (Finset.card_filter_add_card_filter_not (· ∈ S)).symm
  change A.card = _; rw [hsplit]; congr 1
  · have hx' : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := by simp [hxy]
    rw [(G.restrict S).edgeMult_eq_card_third hx']; symm
    refine Finset.card_bij (fun (z : S) _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, not_or, true_and] at hz
      have h3sub := card_triple_insert hx' (Subtype.coe_ne_coe.mp hz.1.1)
        (Subtype.coe_ne_coe.mp hz.1.2)
      have hch := hz.2; simp only [h3sub, ↓reduceDIte] at hch
      rw [restrict_choice_eq_iff] at hch
      have h3 := card_triple_insert hxy hz.1.1 hz.1.2
      have hchG : G.choice {x, y, z.1} h3 = s(x, y) := by
        simpa [map_triple_subtype S hx hy z.2] using hch
      simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, hz.1.1, hz.1.2, not_false_eq_true, and_self, h3,
        ↓reduceDIte, hchG, z.2]
    · intro z hz
      simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hz
      rcases hz with ⟨⟨⟨hzx, hzy⟩, hch⟩, hzS⟩
      have h3 := card_triple_insert hxy hzx hzy; simp only [h3, ↓reduceDIte] at hch
      have h3sub := card_triple_insert hx' (by simp [hzx] : (⟨z, hzS⟩ : S) ≠ ⟨x, hx⟩)
        (by simp [hzy] : (⟨z, hzS⟩ : S) ≠ ⟨y, hy⟩)
      have hch1 : (G.restrict S).choice {⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hzS⟩} h3sub =
          s(⟨x, hx⟩, ⟨y, hy⟩) := by
        rw [restrict_choice_eq_iff]
        simpa [map_triple_subtype S hx hy hzS] using hch
      refine ⟨⟨z, hzS⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, not_or, hzx, hzy, not_false_eq_true,
        and_self, h3sub, ↓reduceDIte, hch1]
  · congr 1; ext z
    simp only [Finset.mem_filter, A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and, Set.mem_toFinset, Set.mem_compl_iff]
    refine ⟨fun h ↦ h.2, fun hzS ↦ ?_⟩
    have hzx : z ≠ x := fun h ↦ hzS (h ▸ hx)
    have hzy : z ≠ y := fun h ↦ hzS (h ▸ hy)
    have h3 := card_triple_insert hxy hzx hzy
    exact ⟨⟨⟨hzx, hzy⟩, by simp only [h3, ↓reduceDIte]; exact hS.choice_triple hx hy hzS hxy h3⟩,
      hzS⟩

/-- If `S` is closed, `x ∈ S`, and `z ∉ S`, then `m_{xz} ≤ |V| - |S| - 1`. -/
theorem edgeMult_cross_le_of_isClosedSet [Fintype V] {G : TCM V} {S : Set V}
    (hS : G.IsClosedSet S) {x z : V} (hx : x ∈ S) (hz : z ∉ S) :
    G.edgeMult x z ≤ Fintype.card V - S.ncard - 1 := by
  classical
  have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
  rw [G.edgeMult_eq_card_third hxz]
  have hsub : ((Finset.univ \ {x, z}).filter fun w ↦
      if h : ({x, z, w} : Finset V).card = 3 then G.choice {x, z, w} h = s(x, z) else False) ⊆
      Finset.univ \ insert z S.toFinset := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, not_or, true_and, Set.mem_toFinset] at hw ⊢
    rcases hw with ⟨⟨hwx, hwz⟩, hch⟩
    have hwx' : w ≠ x := hwx
    have hwz' : w ≠ z := hwz
    have h3 := card_triple_insert hxz hwx' hwz'
    simp only [h3, ↓reduceDIte] at hch
    refine ⟨hwz', fun hwS ↦ ?_⟩
    have h3' := card_triple_insert hwx'.symm hxz.symm hwz'.symm
    have hclosed : G.choice {x, w, z} h3' = s(x, w) :=
      hS.choice_triple hx hwS hz hwx'.symm h3'
    have heqT : ({x, z, w} : Finset V) = {x, w, z} := congrArg (insert x) (Finset.pair_comm z w)
    rw [G.choice_eq_of_eq h3 h3' heqT, hclosed] at hch
    rcases Sym2.eq_iff.mp hch with ⟨_, hwz''⟩ | ⟨hxz', _⟩
    · exact hwz' hwz''
    · exact hxz hxz'
  calc _ ≤ (Finset.univ \ insert z S.toFinset).card := Finset.card_le_card hsub
    _ = Fintype.card V - S.ncard - 1 := by
      have hz' : z ∉ S.toFinset := by simpa using hz
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_insert_of_notMem hz', ← Set.ncard_eq_toFinset_card' S]
      omega

/-- If `S₁` and `S₂` are disjoint closed sets, `x ∈ S₁`, and `z ∈ S₂`, then
`m_{xz} ≤ |V| - |S₁| - |S₂|`. -/
theorem edgeMult_cross_le_of_disjoint_isClosedSet [Fintype V] {G : TCM V} {S₁ S₂ : Set V}
    (hS₁ : G.IsClosedSet S₁) (hS₂ : G.IsClosedSet S₂) (hdisj : Disjoint S₁ S₂)
    {x z : V} (hx : x ∈ S₁) (hz : z ∈ S₂) :
    G.edgeMult x z ≤ Fintype.card V - S₁.ncard - S₂.ncard := by
  classical
  have hxz : x ≠ z := fun h ↦ hdisj.notMem_of_mem_left (h ▸ hx) hz
  rw [G.edgeMult_eq_card_third hxz]
  have hsub : ((Finset.univ \ {x, z}).filter fun w ↦
      if h : ({x, z, w} : Finset V).card = 3 then G.choice {x, z, w} h = s(x, z) else False) ⊆
      Finset.univ \ (S₁.toFinset ∪ S₂.toFinset) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union, not_or, true_and, Set.mem_toFinset] at hw ⊢
    rcases hw with ⟨⟨hwx, hwz⟩, hch⟩
    have hwx' : w ≠ x := hwx
    have hwz' : w ≠ z := hwz
    have h3 := card_triple_insert hxz hwx' hwz'
    simp only [h3, ↓reduceDIte] at hch
    refine ⟨fun hw1 ↦ ?_, fun hw2 ↦ ?_⟩
    · have hz1 : z ∉ S₁ := hdisj.notMem_of_mem_right hz
      have h3' := card_triple_insert hwx'.symm hxz.symm hwz'.symm
      have hc1 : G.choice {x, w, z} h3' = s(x, w) := hS₁.choice_triple hx hw1 hz1 hwx'.symm h3'
      have heqT : ({x, z, w} : Finset V) = {x, w, z} := congrArg (insert x) (Finset.pair_comm z w)
      rw [G.choice_eq_of_eq h3 h3' heqT, hc1] at hch
      rcases Sym2.eq_iff.mp hch with ⟨_, hwz''⟩ | ⟨hxz', _⟩
      · exact hwz' hwz''
      · exact hxz hxz'
    · have hx2 : x ∉ S₂ := hdisj.notMem_of_mem_left hx
      have h3' := card_triple_insert hwz'.symm hxz hwx'.symm
      have hc2 : G.choice {z, w, x} h3' = s(z, w) := hS₂.choice_triple hz hw2 hx2 hwz'.symm h3'
      have heqT : ({x, z, w} : Finset V) = {z, w, x} := by
        rw [Finset.insert_comm x z, Finset.pair_comm x w]
      rw [G.choice_eq_of_eq h3 h3' heqT, hc2] at hch
      rcases Sym2.eq_iff.mp hch with ⟨hzx', _⟩ | ⟨_, hwx''⟩
      · exact hxz hzx'.symm
      · exact hwx' hwx''
  have hdisj_fin : Disjoint S₁.toFinset S₂.toFinset := by
    simpa [Finset.disjoint_coe] using hdisj
  calc _ ≤ (Finset.univ \ (S₁.toFinset ∪ S₂.toFinset)).card := Finset.card_le_card hsub
    _ = Fintype.card V - S₁.ncard - S₂.ncard := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj_fin, ← Set.ncard_eq_toFinset_card' S₁,
        ← Set.ncard_eq_toFinset_card' S₂]
      omega

/-- Sum of exponential edge weights over ordered distinct pairs inside a closed set `S`. -/
theorem sum_pow_edgeMult_of_isClosedSet [Fintype V] [DecidableEq V] {G : TCM V} {S : Set V}
    [Fintype S] (hS : G.IsClosedSet S) (α : ℝ) :
    (∑ x ∈ S.toFinset, ∑ y ∈ S.toFinset, if x ≠ y then α ^ G.edgeMult x y else 0) =
      2 * (G.restrict S).tcmWeight α * α ^ (Fintype.card V - S.ncard) := by
  rw [(G.restrict S).tcmWeight_eq_half_sum_ne α, Finset.sum_mul,
    Finset.sum_subtype S.toFinset (p := (· ∈ S)) (by simp)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_subtype S.toFinset (p := (· ∈ S)) (by simp)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hne : (x : V) ≠ (y : V)
  · have hne' : x ≠ y := fun h ↦ hne (congrArg Subtype.val h)
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, hne']
    rw [edgeMult_eq_restrict_add_of_isClosedSet hS x.2 y.2 hne, pow_add]
  · have hne' : ¬ (x ≠ y) := fun h ↦ hne (Subtype.coe_ne_coe.mpr h)
    simp only [hne, ↓reduceIte, hne', zero_mul]

/-! ### Lemma 4.2: Nestedness of closed sets and maximal closed set partition -/

/-- Lemma 4.2 (first part, `mainr_3.tex:584`): if two closed sets intersect, one is contained in
the other. -/
theorem closedSet_subset_or_subset {G : TCM V} {S₁ S₂ : Set V}
    (h₁ : G.IsClosedSet S₁) (h₂ : G.IsClosedSet S₂) (hne : (S₁ ∩ S₂).Nonempty) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  classical
  obtain ⟨x, hx₁, hx₂⟩ := hne
  by_contra h
  push Not at h
  obtain ⟨⟨y, hy₁, hy₂⟩, ⟨z, hz₂, hz₁⟩⟩ := Set.not_subset.mp h.1, Set.not_subset.mp h.2
  have hxy : x ≠ y := fun h' ↦ hy₂ (h' ▸ hx₂)
  have hxz : x ≠ z := fun h' ↦ hz₁ (h' ▸ hx₁)
  have hyz : y ≠ z := fun h' ↦ hz₁ (h' ▸ hy₁)
  have h3 := card_triple_insert hxy hxz.symm hyz.symm
  have hc₁ := h₁.choice_triple hx₁ hy₁ hz₁ hxy h3
  have hc₂ := h₂ {x, y, z} h3 x z y (by simp) (by simp) (by simp) hx₂ hz₂ hy₂ hxz
  rcases Sym2.eq_iff.mp (hc₁.symm.trans hc₂) with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hyz rfl
  · exact hxz rfl

theorem disjoint_or_subset_or_subset_of_isClosedSet {G : TCM V} {S₁ S₂ : Set V}
    (h₁ : G.IsClosedSet S₁) (h₂ : G.IsClosedSet S₂) :
    Disjoint S₁ S₂ ∨ S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  rw [Set.disjoint_iff_inter_eq_empty]
  rcases (S₁ ∩ S₂).eq_empty_or_nonempty with hempty | hne
  · exact Or.inl hempty
  · exact Or.inr (closedSet_subset_or_subset h₁ h₂ hne)

/-- Definition 4.1 (second part): a closed set `S` is maximal if it is a proper closed subset of
`V` and no strictly larger proper closed subset contains `S`. -/
@[expose] def IsMaximalClosedSet (G : TCM V) (S : Set V) : Prop :=
  G.IsClosedSet S ∧ S ≠ Set.univ ∧ ∀ S', G.IsClosedSet S' → S' ≠ Set.univ → S ⊆ S' → S' = S

theorem isMaximalClosedSet_def (G : TCM V) (S : Set V) :
    G.IsMaximalClosedSet S ↔
      G.IsClosedSet S ∧ S ≠ Set.univ ∧
        ∀ S', G.IsClosedSet S' → S' ≠ Set.univ → S ⊆ S' → S' = S :=
  Iff.rfl

private lemma singleton_ne_univ_of_two_le_card [Fintype V] (hV : 2 ≤ Fintype.card V) (x : V) :
    ({x} : Set V) ≠ Set.univ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨y, hy⟩ := exists_ne x
  intro h
  exact hy (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ y))

theorem IsMaximalClosedSet.nonempty [Fintype V] {G : TCM V} {S : Set V}
    (hV : 2 ≤ Fintype.card V) (hS : G.IsMaximalClosedSet S) : S.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := this
  have h1 := hS.2.2 {x} (G.isClosedSet_singleton x) (singleton_ne_univ_of_two_le_card hV x)
    (hempty ▸ Set.empty_subset _)
  exact Set.singleton_ne_empty x (h1.trans hempty)

theorem IsMaximalClosedSet.eq_of_inter_nonempty {G : TCM V} {S₁ S₂ : Set V}
    (h₁ : G.IsMaximalClosedSet S₁) (h₂ : G.IsMaximalClosedSet S₂)
    (hne : (S₁ ∩ S₂).Nonempty) : S₁ = S₂ := by
  rcases closedSet_subset_or_subset h₁.1 h₂.1 hne with hsub | hsub
  · exact (h₁.2.2 S₂ h₂.1 h₂.2.1 hsub).symm
  · exact h₂.2.2 S₁ h₁.1 h₁.2.1 hsub

theorem IsMaximalClosedSet.disjoint_of_ne {G : TCM V} {S₁ S₂ : Set V}
    (h₁ : G.IsMaximalClosedSet S₁) (h₂ : G.IsMaximalClosedSet S₂) (hne : S₁ ≠ S₂) :
    Disjoint S₁ S₂ := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra h
  exact hne (h₁.eq_of_inter_nonempty h₂ (Set.nonempty_iff_ne_empty.mpr h))

theorem exists_isMaximalClosedSet_superset [Finite V] (G : TCM V) {S₀ : Set V}
    (hS₀ : G.IsClosedSet S₀) (hproper : S₀ ≠ Set.univ) :
    ∃ S : Set V, G.IsMaximalClosedSet S ∧ S₀ ⊆ S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter fun A ↦
    G.IsClosedSet (A : Set V) ∧ (A : Set V) ≠ Set.univ ∧ S₀ ⊆ (A : Set V)
  have hne : F.Nonempty := ⟨S₀.toFinset, by simp [F, hS₀, hproper]⟩
  obtain ⟨M, hMF, hmax⟩ := F.exists_max_image Finset.card hne
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hMF
  refine ⟨(M : Set V), ⟨hMF.1, hMF.2.1, fun S' hS' hprop' hsub' ↦ ?_⟩, hMF.2.2⟩
  have hS'F : S'.toFinset ∈ F := by
    simp [F, hS', hprop', hMF.2.2.trans hsub']
  have hle : S'.toFinset.card ≤ M.card := hmax S'.toFinset hS'F
  have hsub_fin : M ⊆ S'.toFinset := fun v hv ↦ Set.mem_toFinset.mpr (hsub' hv)
  have heq_fin : M = S'.toFinset := Finset.eq_of_subset_of_card_le hsub_fin hle
  simpa using (congrArg (fun A : Finset V ↦ (A : Set V)) heq_fin).symm

/-- Lemma 4.2 (second part, vertex form): when `2 ≤ |V|`, every vertex lies in a unique maximal
closed set. -/
theorem existsUnique_isMaximalClosedSet [Fintype V] (G : TCM V) (hV : 2 ≤ Fintype.card V)
    (x : V) : ∃! S : Set V, G.IsMaximalClosedSet S ∧ x ∈ S := by
  obtain ⟨S, hS, hxS⟩ := G.exists_isMaximalClosedSet_superset (G.isClosedSet_singleton x)
    (singleton_ne_univ_of_two_le_card hV x)
  refine ⟨S, ⟨hS, hxS rfl⟩, fun S' ⟨hS', hxS'⟩ ↦ ?_⟩
  exact hS'.eq_of_inter_nonempty hS ⟨x, hxS', hxS rfl⟩

/-- Lemma 4.2 (`Finpartition` form, `mainr_3.tex:585`): when `2 ≤ |V|`, the maximal closed sets of
`G` form a `Finpartition` of `Finset.univ`. -/
noncomputable def maximalClosedSetPartition [Fintype V] [DecidableEq V] (G : TCM V)
    (hV : 2 ≤ Fintype.card V) : Finpartition (Finset.univ : Finset V) := by
  classical
  let parts : Finset (Finset V) :=
    (Finset.univ : Finset (Finset V)).filter fun A ↦ G.IsMaximalClosedSet (A : Set V)
  refine
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hne ↦ by
        simp only [Finset.mem_coe, parts, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
        exact Finset.disjoint_coe.mp
          (hA.disjoint_of_ne hB (fun h ↦ hne (Finset.coe_inj.mp h)))
      sup_parts := by
        ext x
        simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true, parts, Finset.mem_filter,
          true_and]
        obtain ⟨S, ⟨hS, hxS⟩, _⟩ := G.existsUnique_isMaximalClosedSet hV x
        exact ⟨S.toFinset, by simpa using hS, by simpa using hxS⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, parts, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hemp
        obtain ⟨x, hx⟩ := hemp.nonempty hV
        simp at hx }

@[simp]
theorem mem_maximalClosedSetPartition_iff [Fintype V] [DecidableEq V] (G : TCM V)
    (hV : 2 ≤ Fintype.card V) {A : Finset V} :
    A ∈ (G.maximalClosedSetPartition hV).parts ↔ G.IsMaximalClosedSet (A : Set V) := by
  classical
  change A ∈ (Finset.univ.filter fun B : Finset V ↦ G.IsMaximalClosedSet (B : Set V)) ↔ _
  simp

theorem isMaximalClosedSet_coe_iff [Fintype V] (G : TCM V) (A : Finset V) :
    G.IsMaximalClosedSet (A : Set V) ↔
      G.IsClosedSet (A : Set V) ∧ A ≠ Finset.univ ∧
        ∀ B : Finset V, G.IsClosedSet (B : Set V) → B ≠ Finset.univ → A ⊆ B → B = A := by
  rw [isMaximalClosedSet_def]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · simp [Finset.coe_eq_univ]
  · constructor
    · intro h B hB hBu hAB
      exact Finset.coe_inj.mp (h (B : Set V) hB (by simpa [Finset.coe_eq_univ] using hBu)
        (Finset.coe_subset.mpr hAB))
    · intro h S' hS' hSu hAS'
      classical
      have hB := h S'.toFinset (by simpa using hS')
        (fun hu ↦ hSu (by simpa using congrArg (fun C : Finset V ↦ (C : Set V)) hu))
        (fun x hx ↦ Set.mem_toFinset.mpr (hAS' hx))
      simpa using congrArg (fun C : Finset V ↦ (C : Set V)) hB

theorem sum_card_maximalClosedSetPartition [Fintype V] [DecidableEq V] (G : TCM V)
    (hV : 2 ≤ Fintype.card V) :
    ∑ A ∈ (G.maximalClosedSetPartition hV).parts, A.card = Fintype.card V := by
  let P := G.maximalClosedSetPartition hV
  have hbi : P.parts.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion]
    exact P.sup_parts
  have hdisj : (P.parts : Set (Finset V)).PairwiseDisjoint id :=
    Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep
  calc ∑ A ∈ P.parts, A.card = (P.parts.biUnion id).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset V).card := congrArg Finset.card hbi
    _ = Fintype.card V := Finset.card_univ

end ClosedSet

/-! ### Figure 3 (`ExampleClosedSets.tex`): closed sets of `exampleTCM5` -/

section ExampleClosedSets

/-- Complete classification of the closed subsets of `exampleTCM5` from Figure 3
(`ExampleClosedSets.tex`): the empty set, singletons, `{0, 1}`, `{3, 4}`, `{0, 1, 2}`, and
`Finset.univ`. -/
theorem exampleTCM5_isClosedSet_iff (A : Finset (Fin 5)) :
    exampleTCM5.IsClosedSet (A : Set (Fin 5)) ↔
      A.card ≤ 1 ∨ A = {0, 1} ∨ A = {3, 4} ∨ A = {0, 1, 2} ∨ A = Finset.univ := by
  rw [isClosedSet_coe_iff_forall_triples]
  revert A; decide

theorem exampleTCM5_isMaximalClosedSet_iff (A : Finset (Fin 5)) :
    exampleTCM5.IsMaximalClosedSet (A : Set (Fin 5)) ↔ A = {0, 1, 2} ∨ A = {3, 4} := by
  rw [isMaximalClosedSet_coe_iff, exampleTCM5_isClosedSet_iff]
  simp_rw [exampleTCM5_isClosedSet_iff]
  revert A; decide

theorem exampleTCM5_isClosedSet_01 :
    exampleTCM5.IsClosedSet ({0, 1} : Set (Fin 5)) := by
  simpa using (exampleTCM5_isClosedSet_iff {0, 1}).mpr (Or.inr (Or.inl rfl))

theorem exampleTCM5_not_isMaximalClosedSet_01 :
    ¬ exampleTCM5.IsMaximalClosedSet ({0, 1} : Set (Fin 5)) := by
  have h := exampleTCM5_isMaximalClosedSet_iff {0, 1}
  have hne : ¬ (({0, 1} : Finset (Fin 5)) = {0, 1, 2} ∨ ({0, 1} : Finset (Fin 5)) = {3, 4}) := by
    decide
  simpa using mt h.mp hne

theorem exampleTCM5_isMaximalClosedSet_012 :
    exampleTCM5.IsMaximalClosedSet ({0, 1, 2} : Set (Fin 5)) := by
  simpa using (exampleTCM5_isMaximalClosedSet_iff {0, 1, 2}).mpr (Or.inl rfl)

theorem exampleTCM5_isMaximalClosedSet_34 :
    exampleTCM5.IsMaximalClosedSet ({3, 4} : Set (Fin 5)) := by
  simpa using (exampleTCM5_isMaximalClosedSet_iff {3, 4}).mpr (Or.inr rfl)

/-- Figure 3 (`ExampleClosedSets.tex`): the maximal closed set partition of `exampleTCM5` consists
of `{0, 1, 2}` and `{3, 4}`. -/
theorem exampleClosedSets5_maximal_parts :
    (exampleTCM5.maximalClosedSetPartition (by decide)).parts = {{0, 1, 2}, {3, 4}} := by
  ext A
  rw [mem_maximalClosedSetPartition_iff, exampleTCM5_isMaximalClosedSet_iff]
  simp

end ExampleClosedSets

end TCM

end Papers.arxiv_2312_11446
