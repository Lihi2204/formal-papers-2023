module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00235.Cofiltrations

/-!
# Greedy Cofiltrations of Spanning Trees for Arbitrary Simplicial Complexes

This module formalizes the general (possibly infinite complex) version of Theorem 1.2
(`\label{thm:intro-main}`, lines 128–131) of Fritz Grimpen and Anastasios Stefanou,
*Cofiltrations of spanning trees in multiparameter persistent homology* (`arXiv:2312.00235v1`,
<https://arxiv.org/abs/2312.00235v1>).

## Main declarations

- `Papers.arxiv_2312_00235.greedyOrderMinimalSpanningTree`: Kruskal-type greedy order-minimal
  spanning tree of an arbitrary (possibly infinite) simplicial complex `X`.
- `Papers.arxiv_2312_00235.isHomologicalSpanningTree_greedyOrderMinimalSpanningTree`: proof
  that `greedyOrderMinimalSpanningTree` is a homological spanning tree over any integral domain `k`.
- `Papers.arxiv_2312_00235.greedyOrderMinimalSpanningTree_diff_subset`: subcomplex complement
  inclusion `A \ T_A ⊆ X \ T_X` for greedy order-minimal spanning trees.
- `Papers.arxiv_2312_00235.exists_cofiltrationOfSpanningTrees_general`: existence of a
  cofiltration of spanning trees for any `Q`-indexed filtration of arbitrary simplicial complexes.

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Section 1.5, lines 128–131):
  - Theorem 1.2 (`\label{thm:intro-main}`, lines 128–131, cofiltration repair without finiteness):
    `exists_cofiltrationOfSpanningTrees_general`.

## Formalization Notes

* **Filtration vs. cofiltration and omitted finiteness hypothesis in Theorem 1.2
  (`\label{thm:intro-main}`, lines 128–131 of `stp.tex`, `arXiv:2312.00235v1`)**: See
  `Papers/arxiv_2312_00235/Cofiltrations.lean` and `README.md#formalization-notes`. While the
  literal filtration assertion is refuted by
  `not_exists_filtration_and_cofiltration_counterexample3x3`, replacing `filtration` by
  `cofiltration` makes Theorem 1.2 true even without the finiteness condition stated in
  Section 1.5 / Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section GreedyArbitraryCofiltration

variable {V : Type u}

/-- The `1`-dimensional subcomplex of `X` consisting of all `0`-simplices together with all
`1`-simplices strictly preceding `e` in the linear order `ord`. -/
@[expose] def subcomplexBelowEdge (X : PreAbstractSimplicialComplex V)
    (ord : LinearOrder (Finset V)) (e : Finset V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ ∈ X ∧ (σ.card = 1 ∨ (σ.card = 2 ∧ @LT.lt (Finset V) ord.toLT σ e))}
  isRelLowerSet_faces := by
    intro σ ⟨hσX, hσc⟩
    refine ⟨(X.isRelLowerSet_faces hσX).1, fun τ hτσ hτne ↦ ⟨X.isRelLowerSet_faces.mem_of_le
      hσX hτσ hτne, ?_⟩⟩
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτne
    rcases hσc with hc1 | ⟨hc2, hlt⟩
    · left
      have hle := Finset.card_le_card hτσ
      omega
    · by_cases hτ2 : τ.card = 2
      · right
        have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
        exact ⟨hτ2, heq ▸ hlt⟩
      · left
        have hle := Finset.card_le_card hτσ
        omega

private lemma mem_subcomplexBelowEdge_iff {X : PreAbstractSimplicialComplex V}
    {ord : LinearOrder (Finset V)} {e σ : Finset V} :
    σ ∈ subcomplexBelowEdge X ord e ↔
      σ ∈ X ∧ (σ.card = 1 ∨ (σ.card = 2 ∧ @LT.lt (Finset V) ord.toLT σ e)) :=
  Iff.rfl

private lemma subcomplexBelowEdge_mono {A X : PreAbstractSimplicialComplex V} (hAX : A ≤ X)
    (ord : LinearOrder (Finset V)) (e : Finset V) :
    subcomplexBelowEdge A ord e ≤ subcomplexBelowEdge X ord e :=
  fun _ ⟨hσA, hc⟩ ↦ ⟨hAX hσA, hc⟩

private lemma treeAdj_subcomplexBelowEdge_mono {A X : PreAbstractSimplicialComplex V}
    (hAX : A ≤ X) (ord : LinearOrder (Finset V)) (e : Finset V) [LinearOrder V] {u v : V}
    (h : TreeAdj (subcomplexBelowEdge A ord e) u v) :
    TreeAdj (subcomplexBelowEdge X ord e) u v :=
  ⟨h.1, subcomplexBelowEdge_mono hAX ord e h.2⟩

private lemma treeConnected_subcomplexBelowEdge_mono {A X : PreAbstractSimplicialComplex V}
    (hAX : A ≤ X) (ord : LinearOrder (Finset V)) (e : Finset V) [LinearOrder V] {u v : V}
    (h : TreeConnected (subcomplexBelowEdge A ord e) u v) :
    TreeConnected (subcomplexBelowEdge X ord e) u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    exact ih.trans (Relation.ReflTransGen.single (treeAdj_subcomplexBelowEdge_mono hAX ord e hadj))

/-- Kruskal's greedy order-minimal spanning tree `greedyOrderMinimalSpanningTree ord X` of an
arbitrary (possibly infinite) simplicial complex `X`, retaining every `0`-simplex of `X` and
precisely those `1`-simplices `σ ∈ X` whose endpoints are not already path-connected by
`1`-simplices of `X` strictly preceding `σ` under `ord`. -/
@[expose] def greedyOrderMinimalSpanningTree (ord : LinearOrder (Finset V))
    (X : PreAbstractSimplicialComplex V) [LinearOrder V] : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ ∈ X ∧ (σ.card = 1 ∨ ∃ u v : V,
    u < v ∧ σ = {u, v} ∧ ¬ TreeConnected (subcomplexBelowEdge X ord σ) u v)}
  isRelLowerSet_faces := by
    intro σ ⟨hσX, hσc⟩
    refine ⟨(X.isRelLowerSet_faces hσX).1, fun τ hτσ hτne ↦
      ⟨X.isRelLowerSet_faces.mem_of_le hσX hτσ hτne, ?_⟩⟩
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτne
    rcases hσc with hc1 | ⟨u, v, huv, rfl, hnot⟩
    · left
      have hle := Finset.card_le_card hτσ
      omega
    · have hle2 : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (Finset.card_pair huv.ne).le
      by_cases hτ2 : τ.card = 2
      · right
        have heq : τ = {u, v} := Finset.eq_of_subset_of_card_le hτσ
          (by rw [Finset.card_pair huv.ne, hτ2])
        subst heq
        exact ⟨u, v, huv, rfl, hnot⟩
      · left
        omega

private lemma mem_greedy_iff_of_pair (ord : LinearOrder (Finset V))
    (X : PreAbstractSimplicialComplex V) [LinearOrder V] {u v : V} (huv : u < v) :
    ({u, v} : Finset V) ∈ greedyOrderMinimalSpanningTree ord X ↔
      ({u, v} : Finset V) ∈ X ∧ ¬ TreeConnected (subcomplexBelowEdge X ord {u, v}) u v := by
  constructor
  · rintro ⟨hmem, hc1 | ⟨x, y, hxy, heq, hnot⟩⟩
    · simp [Finset.card_pair huv.ne] at hc1
    · have hux : u ∈ ({x, y} : Finset V) := heq ▸ Finset.mem_insert_self u {v}
      have hvx : v ∈ ({x, y} : Finset V) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hux hvx
      rcases hux with rfl | rfl <;> rcases hvx with rfl | rfl
      · exact (huv.ne rfl).elim
      · exact ⟨hmem, heq ▸ hnot⟩
      · exact (lt_asymm huv hxy).elim
      · exact (huv.ne rfl).elim
  · exact fun ⟨hmem, hnot⟩ ↦ ⟨hmem, Or.inr ⟨u, v, huv, rfl, hnot⟩⟩

private lemma treeConnected_symm {T : PreAbstractSimplicialComplex V} [LinearOrder V]
    {x y : V} (h : TreeConnected T x y) : TreeConnected T y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact (Relation.ReflTransGen.single hadj.symm).trans ih

private lemma treeConnected_greedy_of_subcomplexBelowEdge {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : PreAbstractSimplicialComplex V) [LinearOrder V] :
    ∀ (σ : Finset V) {u v : V},
      TreeConnected (subcomplexBelowEdge X ord σ) u v →
        TreeConnected (greedyOrderMinimalSpanningTree ord X) u v := by
  intro σ
  refine hwo.wf.induction
    (C := fun s ↦ ∀ {u v : V},
      TreeConnected (subcomplexBelowEdge X ord s) u v →
        TreeConnected (greedyOrderMinimalSpanningTree ord X) u v)
    σ fun e ih u v huv ↦ ?_
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hab hbc ih_ab =>
    refine ih_ab.trans ?_
    have hbc_mem : ({a, b} : Finset V) ∈ subcomplexBelowEdge X ord e := hbc.2
    obtain ⟨habX, hc⟩ := mem_subcomplexBelowEdge_iff.mp hbc_mem
    have hlt_e : @LT.lt (Finset V) ord.toLT {a, b} e := by
      rcases hc with hc1 | ⟨_, hlt⟩
      · simp [Finset.card_pair hbc.1] at hc1
      · exact hlt
    rcases lt_trichotomy a b with hab_v | rfl | hba_v
    · by_cases hconn : TreeConnected (subcomplexBelowEdge X ord {a, b}) a b
      · exact ih {a, b} hlt_e hconn
      · exact Relation.ReflTransGen.single
          ⟨hbc.1, (mem_greedy_iff_of_pair ord X hab_v).mpr ⟨habX, hconn⟩⟩
    · exact (hbc.1 rfl).elim
    · have hbaX : ({b, a} : Finset V) ∈ X := by simpa [Finset.pair_comm] using habX
      have hlt_ba : @LT.lt (Finset V) ord.toLT {b, a} e := by
        simpa [Finset.pair_comm] using hlt_e
      by_cases hconn : TreeConnected (subcomplexBelowEdge X ord {b, a}) b a
      · exact treeConnected_symm (ih {b, a} hlt_ba hconn)
      · exact Relation.ReflTransGen.single
          ⟨hbc.1, by simpa [Finset.pair_comm] using
            (mem_greedy_iff_of_pair ord X hba_v).mpr ⟨hbaX, hconn⟩⟩

/-- Over any integral domain `k` and simplicial well-order `ord`, the greedy order-minimal
spanning tree `greedyOrderMinimalSpanningTree ord X` is a homological spanning tree of `X`
(without any finiteness assumption on `X`). -/
theorem isHomologicalSpanningTree_greedyOrderMinimalSpanningTree
    {ord : LinearOrder (Finset V)} (hwo : IsSimplicialWellOrder V ord)
    (X : PreAbstractSimplicialComplex V) [LinearOrder V] (k : Type v) [Ring k] [IsDomain k] :
    IsHomologicalSpanningTree X k (greedyOrderMinimalSpanningTree ord X) := by
  let T := greedyOrderMinimalSpanningTree ord X
  have hTX : T ≤ X := fun _ hσ ↦ hσ.1
  have hT0 : ∀ v : V, ({v} : Finset V) ∈ T ↔ ({v} : Finset V) ∈ X := fun v ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl (Finset.card_singleton v)⟩⟩
  have hinjT : Function.Injective (simplicialBoundary T k 0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    by_contra hz_ne
    let _ : DecidableEq (T.Simplex 1) := Classical.decEq _
    let faces : Finset (Finset V) := z.support.image Subtype.val
    have hfaces_ne : faces.Nonempty := (Finsupp.support_nonempty_iff.mpr hz_ne).image _
    let σ₀ : Finset V := @Finset.max' (Finset V) ord faces hfaces_ne
    have hσ₀_mem : σ₀ ∈ faces := @Finset.max'_mem (Finset V) ord faces hfaces_ne
    obtain ⟨e₀, he₀_supp, he₀_val⟩ := Finset.mem_image.mp hσ₀_mem
    have he₀_max : ∀ e ∈ z.support, @LE.le (Finset V) ord.toLE e.1 e₀.1 := fun e he ↦
      he₀_val ▸ @Finset.le_max' (Finset V) ord faces e.1 (Finset.mem_image_of_mem _ he)
    let u₀ := Simplex.vertexEmbedding e₀ 0
    let v₀ := Simplex.vertexEmbedding e₀ 1
    have huv₀ : u₀ < v₀ := (Simplex.vertexEmbedding e₀).strictMono (by decide)
    have he₀_pair : e₀.1 = {u₀, v₀} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hnot1 : u₀ ≠ x := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h.symm))
        have hnot2 : v₀ ≠ x := fun h ↦ hnot (Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr h.symm)))
        have hsub3 : ({u₀, v₀, x} : Finset V) ⊆ e₀.1 := fun y hy ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Simplex.vertexEmbedding_mem e₀ 0
          · exact Simplex.vertexEmbedding_mem e₀ 1
          · exact hx
        have hc3 : ({u₀, v₀, x} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.mem_singleton.not.mpr hnot2
          · simp [huv₀.ne, hnot1]
        have := (Finset.card_le_card hsub3).trans e₀.2.2.le
        omega
      · rw [e₀.2.2, Finset.card_pair huv₀.ne]
    let zRest : SimplicialChain T k 1 := z - single e₀ (z e₀)
    have hzRest_lt : ∀ e ∈ zRest.support, @LT.lt (Finset V) ord.toLT e.1 e₀.1 := by
      intro e he
      have he_ne : e ≠ e₀ := fun h ↦ by
        subst h
        simp [zRest] at he
      have he_supp : e ∈ z.support := by
        rw [Finsupp.mem_support_iff] at he ⊢
        simpa [zRest, single_apply, he_ne.symm] using he
      have hne_val : e.1 ≠ e₀.1 := fun h ↦ he_ne (Subtype.ext h)
      exact @lt_of_le_of_ne (Finset V) ord.toPartialOrder _ _ (he₀_max e he_supp) hne_val
    let B := subcomplexBelowEdge X ord e₀.1
    have hTB : ∀ e ∈ zRest.support, e.1 ∈ B := fun e he ↦
      ⟨(e.2.1).1, Or.inr ⟨e.2.2, hzRest_lt e he⟩⟩
    classical
    let zB : SimplicialChain B k 1 := Finsupp.ofSupportFinite
      (fun e : B.Simplex 1 ↦ if h : e.1 ∈ T then zRest ⟨e.1, ⟨h, e.2.2⟩⟩ else 0)
      (((zRest.support.image Subtype.val).finite_toSet.preimage
        Subtype.val_injective.injOn).subset fun e he ↦ by
        simp only [Function.mem_support, ne_eq, dite_eq_right_iff, not_forall] at he
        obtain ⟨hT, hne⟩ := he
        simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
        exact ⟨⟨e.1, ⟨hT, e.2.2⟩⟩, hne, rfl⟩)
    have hBX : B ≤ X := fun _ h ↦ h.1
    have hincl_eq : subcomplexChainIncl hBX k 1 zB = subcomplexChainIncl hTX k 1 zRest := by
      ext e
      by_cases heB : e.1 ∈ B
      · have h1 := subcomplexChainIncl_apply_of_mem hBX k zB ⟨e.1, ⟨heB, e.2.2⟩⟩
        have heq1 : Simplex.mapOfLE hBX ⟨e.1, ⟨heB, e.2.2⟩⟩ = e := Subtype.ext rfl
        rw [heq1] at h1
        rw [h1]
        by_cases heT : e.1 ∈ T
        · have h2 := subcomplexChainIncl_apply_of_mem hTX k zRest ⟨e.1, ⟨heT, e.2.2⟩⟩
          have heq2 : Simplex.mapOfLE hTX ⟨e.1, ⟨heT, e.2.2⟩⟩ = e := Subtype.ext rfl
          rw [heq2] at h2
          rw [h2]
          simp [zB, heT]
        · rw [subcomplexChainIncl_apply_of_notMem hTX k zRest heT]
          simp [zB, heT]
      · rw [subcomplexChainIncl_apply_of_notMem hBX k zB heB]
        by_cases heT : e.1 ∈ T
        · have h2 := subcomplexChainIncl_apply_of_mem hTX k zRest ⟨e.1, ⟨heT, e.2.2⟩⟩
          have heq2 : Simplex.mapOfLE hTX ⟨e.1, ⟨heT, e.2.2⟩⟩ = e := Subtype.ext rfl
          rw [heq2] at h2
          rw [h2]
          by_contra hne
          exact heB (hTB ⟨e.1, ⟨heT, e.2.2⟩⟩ (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
        · rw [subcomplexChainIncl_apply_of_notMem hTX k zRest heT]
    have hu₀X : ({u₀} : Finset V) ∈ X :=
      X.singleton_mem_of_mem (hTX e₀.2.1) (Simplex.vertexEmbedding_mem e₀ 0)
    have hv₀X : ({v₀} : Finset V) ∈ X :=
      X.singleton_mem_of_mem (hTX e₀.2.1) (Simplex.vertexEmbedding_mem e₀ 1)
    have hu₀B : ({u₀} : Finset V) ∈ B := ⟨hu₀X, Or.inl (Finset.card_singleton u₀)⟩
    have hv₀B : ({v₀} : Finset V) ∈ B := ⟨hv₀X, Or.inl (Finset.card_singleton v₀)⟩
    have hbd_zB : simplicialBoundary B k 0 zB =
        (-(z e₀)) • (single ⟨{v₀}, ⟨hv₀B, Finset.card_singleton v₀⟩⟩ 1 -
          single ⟨{u₀}, ⟨hu₀B, Finset.card_singleton u₀⟩⟩ 1) := by
      apply subcomplexChainIncl_injective hBX k 0
      have hcommB := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hBX k 0)) zB
      have hcommT := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hTX k 0)) z
      have hz_split : z = single e₀ (z e₀) + zRest := (add_sub_cancel _ _).symm
      have hbdz : simplicialBoundary X k 0 (subcomplexChainIncl hTX k 1 z) = 0 := by
        simp only [LinearMap.comp_apply] at hcommT
        rw [hcommT, hz, map_zero]
      rw [hz_split, map_add, map_add, add_eq_zero_iff_eq_neg] at hbdz
      have hbd_rest : simplicialBoundary X k 0 (subcomplexChainIncl hTX k 1 zRest) =
          -(simplicialBoundary X k 0 (subcomplexChainIncl hTX k 1 (single e₀ (z e₀)))) := by
        rw [hbdz, neg_neg]
      simp only [LinearMap.comp_apply] at hcommB
      rw [← hcommB, hincl_eq, hbd_rest]
      have he0_single : single e₀ (z e₀) = (z e₀) • single e₀ (1 : k) := by
        rw [smul_single, smul_eq_mul, mul_one]
      rw [he0_single, map_smul, map_smul, subcomplexChainIncl_single,
        simplicialBoundary_zero_single, map_smul, map_sub, subcomplexChainIncl_single,
        subcomplexChainIncl_single, neg_smul]
      have hemb_eq : ∀ j : Fin 2,
          Simplex.vertexEmbedding (Simplex.mapOfLE hTX e₀) j = Simplex.vertexEmbedding e₀ j := by
        intro j
        have huniq := Finset.orderEmbOfFin_unique (Simplex.mapOfLE hTX e₀).2.2
          (fun i ↦ Simplex.vertexEmbedding_mem e₀ i) (Simplex.vertexEmbedding e₀).strictMono
        exact (congrFun huniq j).symm
      have hf0 : Simplex.face (Simplex.mapOfLE hTX e₀) 0 =
          Simplex.mapOfLE hBX ⟨{v₀}, ⟨hv₀B, Finset.card_singleton v₀⟩⟩ :=
        Subtype.ext (by rw [Simplex.face_zero_one_val, hemb_eq 1]; rfl)
      have hf1 : Simplex.face (Simplex.mapOfLE hTX e₀) 1 =
          Simplex.mapOfLE hBX ⟨{u₀}, ⟨hu₀B, Finset.card_singleton u₀⟩⟩ :=
        Subtype.ext (by rw [Simplex.face_one_one_val, hemb_eq 0]; rfl)
      rw [hf0, hf1]
    have hze₀_ne : z e₀ ≠ 0 := Finsupp.mem_support_iff.mp he₀_supp
    have hconn : TreeConnected B u₀ v₀ :=
      treeConnected_of_boundary_zero_eq_smul_sub (neg_ne_zero.mpr hze₀_ne) hu₀B hv₀B hbd_zB
    have he₀T : ({u₀, v₀} : Finset V) ∈ T := he₀_pair ▸ e₀.2.1
    exact ((mem_greedy_iff_of_pair ord X huv₀).mp he₀T).2 (he₀_pair ▸ hconn)
  have hB0 : Submodule.map (subcomplexChainIncl hTX k 0) (boundarySubmodule T k 0) =
      boundarySubmodule X k 0 := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨subcomplexChainIncl hTX k 1 d,
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hTX k 0)) d⟩
    · rintro _ ⟨c, rfl⟩
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c₁ c₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | single e a =>
        have hsingle : single e a = a • single e (1 : k) := by
          rw [smul_single, smul_eq_mul, mul_one]
        rw [hsingle, map_smul]
        refine Submodule.smul_mem _ a ?_
        let u₀ := Simplex.vertexEmbedding e 0
        let v₀ := Simplex.vertexEmbedding e 1
        have huv₀ : u₀ < v₀ := (Simplex.vertexEmbedding e).strictMono (by decide)
        have he_pair : e.1 = {u₀, v₀} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hnot
            have hnot1 : u₀ ≠ x := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h.symm))
            have hnot2 : v₀ ≠ x := fun h ↦ hnot (Finset.mem_insert.mpr
              (Or.inr (Finset.mem_singleton.mpr h.symm)))
            have hsub3 : ({u₀, v₀, x} : Finset V) ⊆ e.1 := fun y hy ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl
              · exact Simplex.vertexEmbedding_mem e 0
              · exact Simplex.vertexEmbedding_mem e 1
              · exact hx
            have hc3 : ({u₀, v₀, x} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · exact Finset.mem_singleton.not.mpr hnot2
              · simp [huv₀.ne, hnot1]
            have := (Finset.card_le_card hsub3).trans e.2.2.le
            omega
          · rw [e.2.2, Finset.card_pair huv₀.ne]
        have hu₀X : ({u₀} : Finset V) ∈ X :=
          X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 0)
        have hv₀X : ({v₀} : Finset V) ∈ X :=
          X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 1)
        have hu₀T : ({u₀} : Finset V) ∈ T := (hT0 u₀).mpr hu₀X
        have hv₀T : ({v₀} : Finset V) ∈ T := (hT0 v₀).mpr hv₀X
        have hconnT : TreeConnected T u₀ v₀ := by
          by_cases heT : ({u₀, v₀} : Finset V) ∈ T
          · exact Relation.ReflTransGen.single ⟨huv₀.ne, heT⟩
          · have hconnB := not_not.mp fun hn ↦ heT ((mem_greedy_iff_of_pair ord X huv₀).mpr
              ⟨he_pair ▸ e.2.1, hn⟩)
            exact treeConnected_greedy_of_subcomplexBelowEdge hwo X {u₀, v₀} hconnB
        obtain ⟨p, hp_bd, _⟩ := exists_simple_path_chain k hconnT
        refine ⟨simplicialBoundary T k 0 p, ⟨p, rfl⟩, ?_⟩
        rw [hp_bd hv₀T hu₀T, map_sub, subcomplexChainIncl_single,
          subcomplexChainIncl_single, simplicialBoundary_zero_single]
        congr 2
        · exact Subtype.ext (Simplex.face_zero_one_val e).symm
        · exact Subtype.ext (Simplex.face_one_one_val e).symm
  exact ⟨hTX, hT0, hinjT, hB0⟩

/-- Subcomplex inclusion `A ≤ X` induces the complement inclusion
`A \ T_A ⊆ X \ T_X` for Kruskal's greedy order-minimal spanning trees. -/
theorem greedyOrderMinimalSpanningTree_diff_subset
    {ord : LinearOrder (Finset V)} {A X : PreAbstractSimplicialComplex V} (hAX : A ≤ X)
    [LinearOrder V] :
    A.faces \ (greedyOrderMinimalSpanningTree ord A).faces ⊆
      X.faces \ (greedyOrderMinimalSpanningTree ord X).faces := by
  intro σ ⟨hσA, hσ_not_TA⟩
  refine ⟨hAX hσA, ?_⟩
  have hpos : 1 ≤ σ.card := Finset.card_pos.mpr (A.isRelLowerSet_faces hσA).1
  by_cases hc1 : σ.card = 1
  · exact fun _ ↦ hσ_not_TA ⟨hσA, Or.inl hc1⟩
  · by_cases hc2 : σ.card = 2
    · obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.mp hc2
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hconnA : TreeConnected (subcomplexBelowEdge A ord {u, v}) u v :=
          not_not.mp fun hn ↦ hσ_not_TA
            ((mem_greedy_iff_of_pair ord A huv).mpr ⟨hσA, hn⟩)
        intro hmemX
        exact ((mem_greedy_iff_of_pair ord X huv).mp hmemX).2
          (treeConnected_subcomplexBelowEdge_mono hAX ord {u, v} hconnA)
      · exact (hne rfl).elim
      · have heq_pair : ({v, u} : Finset V) ∈ A := by
          change ({v, u} : Finset V) ∈ A.faces
          simpa [Finset.pair_comm] using hσA
        have hnot_TA' : ({v, u} : Finset V) ∉ greedyOrderMinimalSpanningTree ord A := by
          change ({v, u} : Finset V) ∉ (greedyOrderMinimalSpanningTree ord A).faces
          simpa [Finset.pair_comm] using hσ_not_TA
        have hconnA : TreeConnected (subcomplexBelowEdge A ord {v, u}) v u :=
          not_not.mp fun hn ↦ hnot_TA'
            ((mem_greedy_iff_of_pair ord A hvu).mpr ⟨heq_pair, hn⟩)
        intro hmemX
        have hmemX' : ({v, u} : Finset V) ∈ greedyOrderMinimalSpanningTree ord X := by
          change ({v, u} : Finset V) ∈ (greedyOrderMinimalSpanningTree ord X).faces
          simpa [Finset.pair_comm] using hmemX
        exact ((mem_greedy_iff_of_pair ord X hvu).mp hmemX').2
          (treeConnected_subcomplexBelowEdge_mono hAX ord {v, u} hconnA)
    · intro hmemTX
      rcases hmemTX.2 with hc1' | ⟨u, v, huv, rfl, _⟩
      · exact hc1 hc1'
      · exact hc2 (Finset.card_pair huv.ne)

/-- Repaired Theorem 1.2 for arbitrary (possibly infinite) simplicial
complexes: every `Q`-indexed filtration `X` of simplicial complexes over any preorder `Q`, any
fixed vertex linear order `[LinearOrder V]`, and any integral domain `k` admits a cofiltration
of homological spanning trees `T = (T^q)_{q ∈ Q}` satisfying `X^q \ T^q ⊆ X^{q'} \ T^{q'}`. -/
theorem exists_cofiltrationOfSpanningTrees_general {Q : Type u} [Preorder Q] [LinearOrder V]
    (X : SimplicialFiltration Q V) (k : Type u) [Ring k] [IsDomain k] :
    ∃ T : Q → PreAbstractSimplicialComplex V, IsCofiltrationOfSpanningTrees X k T := by
  obtain ⟨ord, hwo⟩ := exists_graded_colex_wellOrder V
  refine ⟨fun q ↦ greedyOrderMinimalSpanningTree ord (X q), ?_⟩
  refine ⟨fun q ↦ isHomologicalSpanningTree_greedyOrderMinimalSpanningTree hwo (X q) k, ?_⟩
  intro q q' hqq'
  exact greedyOrderMinimalSpanningTree_diff_subset (X.monotone hqq')

end GreedyArbitraryCofiltration

end Papers.arxiv_2312_00235
