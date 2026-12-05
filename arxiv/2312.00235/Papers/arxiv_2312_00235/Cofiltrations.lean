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

public import Papers.arxiv_2312_00235.OrderMinimalTrees

import Mathlib.Combinatorics.Colex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Compactness.Compact

/-!
# Filtrations and Cofiltrations of Spanning Trees

This module formalizes Sections 4.1–4.2 (`\label{sect:cofil-st}`, lines 582–815) and Theorem 1.2
(lines 128–131) of Fritz Grimpen and Anastasios Stefanou, *Cofiltrations of spanning trees in
multiparameter persistent homology* (`arXiv:2312.00235v1`,
<https://arxiv.org/abs/2312.00235v1>). (Section 4.3 is formalized in
`Papers.arxiv_2312_00235.SpanningTreeFunctoriality`.)

## Main declarations

- **Filtrations of spanning trees (`Section 4.1`, `Lemma 4.1` / `\label{lem:rel-hom-wf}`,
  `Proposition 4.2` / `\label{prop:pers-filt}`, `Remark 4.3`,
  `Example 4.4` / `\label{ex:no-subfil}`)**:
  - `Papers.arxiv_2312_00235.IsFiltrationOfSpanningTrees`: predicate that a subfiltration `T` of
    `X` consists degreewise of homological spanning trees.
  - `Papers.arxiv_2312_00235.relativeChainMap`,
    `Papers.arxiv_2312_00235.relativeChainMap_injective`,
    `Papers.arxiv_2312_00235.relativeChainPersistenceModule`: well-definedness and
    monomorphicity of structure maps of `C_1(X, T)`.
  - `Papers.arxiv_2312_00235.filtrationSpanningTreeIso`: natural isomorphism of persistence
    modules `Z_1(X; k) ≅ C_1(X, T; k)`.
  - `Papers.arxiv_2312_00235.exists_homologicalSpanningTree_extend`,
    `Papers.arxiv_2312_00235.exists_filtrationOfSpanningTrees_of_linearOrder`: every filtration
    of finite simplicial complexes indexed by a totally ordered set `Q` admits a subfiltration of
    homological spanning trees (`Remark 4.3`).
  - `Papers.arxiv_2312_00235.counterexampleFiltration3x3`,
    `Papers.arxiv_2312_00235.not_exists_filtrationOfSpanningTrees_counterexample3x3`,
    `Papers.arxiv_2312_00235.not_exists_filtration_and_cofiltration_counterexample3x3`:
    `3 × 3` filtration on `Fin 3 × Fin 3` (`Example 4.4` / `Figure 3`) admitting no subfiltration
    of spanning trees (hence refuting the literal filtration statement of `Theorem 1.2`).
- **Cofiltrations of spanning trees (`Section 4.2`, `Definition 4.5` / `\label{dfn:cofst}`,
  `Lemma 4.7` / `\label{lem:classic-comp-incl}`, `Theorem 4.8` / `\label{thm:main}`,
  `Theorem 1.2`)**:
  - `Papers.arxiv_2312_00235.IsCofiltrationOfSpanningTrees`: family `(T^q)_{q ∈ Q}` of spanning
    trees with `X^q \ T^q ⊆ X^{q'} \ T^{q'}` for `q ≤ q'`.
  - `Papers.arxiv_2312_00235.exists_graded_colex_wellOrder`: every vertex type `V` admits a
    face-monotone well-founded linear order on `Finset V`.
  - `Papers.arxiv_2312_00235.orderMinimalSpanningTree_diff_subset`: `A \ T_A ⊆ X \ T_X` for
    subcomplex `A ≤ X`.
  - `Papers.arxiv_2312_00235.orderMinimalSpanningTreeCofiltration`,
    `Papers.arxiv_2312_00235.isCofiltrationOfSpanningTrees_orderMinimal`,
    `Papers.arxiv_2312_00235.exists_cofiltrationOfSpanningTrees`,
    `Papers.arxiv_2312_00235.exists_cofiltrationOfSpanningTrees_of_finite`: existence of a
    cofiltration of spanning trees for every filtration of finite simplicial complexes
    (extended to arbitrary complexes by `greedyOrderMinimalSpanningTree` and
    `exists_cofiltrationOfSpanningTrees_general` in
    `Papers.arxiv_2312_00235.GreedyCofiltrations`).

## Source correspondence

* `arXiv:2312.00235v1` (`stp.tex`, Sections 1.5 & 4.1–4.2):
  - Theorem 1.2 (`\label{thm:intro-main}`, lines 128–131):
    `not_exists_filtration_and_cofiltration_counterexample3x3` (refutes literal filtration claim),
    `exists_cofiltrationOfSpanningTrees_general` (arbitrary complexes),
    `exists_cofiltrationOfSpanningTrees_of_finite` (finite complexes).
  - Lemma 4.1 (`\label{lem:rel-hom-wf}`, lines 595–612): `relativeChainMap`,
    `relativeChainMap_injective`.
  - Proposition 4.2 (`\label{prop:pers-filt}`, lines 617–637): `filtrationSpanningTreeIso`.
  - Remark 4.3 (lines 639–641): `exists_homologicalSpanningTree_extend`,
    `exists_filtrationOfSpanningTrees_of_linearOrder`.
  - Example 4.4 & Figure 3 (`\label{ex:no-subfil}`, lines 643–768):
    `counterexampleFiltration3x3`, `not_exists_filtrationOfSpanningTrees_counterexample3x3`.
  - Definition 4.5 (`\label{dfn:cofst}`, lines 772–776): `IsCofiltrationOfSpanningTrees`.
  - Lemma 4.7 (`\label{lem:classic-comp-incl}`, lines 785–798):
    `orderMinimalSpanningTree_diff_subset`.
  - Theorem 4.8 (`\label{thm:main}`, lines 802–814): `isCofiltrationOfSpanningTrees_orderMinimal`,
    `exists_cofiltrationOfSpanningTrees`, `exists_cofiltrationOfSpanningTrees_of_finite`.

## Formalization Notes

* **Filtration vs. cofiltration and omitted finiteness hypothesis in Theorem 1.2
  (`\label{thm:intro-main}`, lines 128–131 of `stp.tex`, `arXiv:2312.00235v1`)**: Theorem 1.2
  literally asserts a `Q`-indexed *filtration* `T = (T^q)_q` of spanning trees satisfying
  `X^q \ T^q ⊆ X^{q'} \ T^{q'}` and states no finiteness assumption on `X^q`. Requiring `T` to be
  a filtration fails on `counterexampleFiltration3x3`
  (`not_exists_filtration_and_cofiltration_counterexample3x3`), whereas `stp.tex` lines 126 and 800
  intend a *cofiltration* (`IsCofiltrationOfSpanningTrees`), which holds unconditionally for
  arbitrary complexes (`exists_cofiltrationOfSpanningTrees_general` in `GreedyCofiltrations.lean`)
  and canonically via order-minimal spanning trees for finite complexes
  (`exists_cofiltrationOfSpanningTrees_of_finite`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section FiltrationOfSpanningTrees

variable {Q : Type u} [Preorder Q] {V : Type u} [LinearOrder V]

/-- A subfiltration `T` of `X` is a filtration of spanning trees of `X` over `k` if `T q` is a
homological spanning tree of `X q` for every `q : Q`. -/
@[expose] def IsFiltrationOfSpanningTrees (X : SimplicialFiltration Q V) (k : Type u) [Ring k]
    (T : SimplicialFiltration Q V) : Prop :=
  ∀ q : Q, IsHomologicalSpanningTree (X q) k (T q)

/-- Lemma 4.1: Well-defined `k`-linear structure map
`C_1(X^q, T^q; k) →ₗ[k] C_1(X^{q'}, T^{q'}; k)` for `q ≤ q'`. -/
@[expose] def relativeChainMap {X T : SimplicialFiltration Q V} {k : Type u} [Ring k]
    (hT : IsFiltrationOfSpanningTrees X k T) {q q' : Q} (hqq' : q ≤ q') :
    (SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1) →ₗ[k]
      (SimplicialChain (X q') k 1 ⧸ subcomplexChainSubmodule (hT q').le k 1) :=
  Submodule.mapQ _ _ (subcomplexChainIncl (X.monotone hqq') k 1) fun c hc ↦ by
    rw [Submodule.mem_comap]
    rw [mem_subcomplexChainSubmodule_iff] at hc ⊢
    intro σ hσ
    by_cases hσX : σ.1 ∈ X q
    · let σq : (X q).Simplex 1 := ⟨σ.1, ⟨hσX, σ.2.2⟩⟩
      have hσ_eq : Simplex.mapOfLE (X.monotone hqq') σq = σ := Subtype.ext rfl
      rw [← hσ_eq, subcomplexChainIncl_apply_of_mem] at hσ
      exact T.monotone hqq' (hc σq hσ)
    · exfalso
      exact hσ (subcomplexChainIncl_apply_of_notMem (X.monotone hqq') k c hσX)

/-- Lemma 4.1: Each structure map of `C_1(X, T)` has trivial kernel
and is therefore injective. -/
theorem relativeChainMap_injective {X T : SimplicialFiltration Q V} {k : Type u} [Ring k]
    (hT : IsFiltrationOfSpanningTrees X k T) {q q' : Q} (hqq' : q ≤ q') :
    Function.Injective (relativeChainMap hT hqq') := by
  by_cases hk : Nontrivial k
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (subcomplexChainIncl (X.monotone hqq') k 1 c) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, mem_subcomplexChainSubmodule_iff] at hx
      rw [Submodule.Quotient.mk_eq_zero, mem_subcomplexChainSubmodule_iff]
      intro σ hσ
      by_contra hσ_not_Tq
      have hσ_Tq' : σ.1 ∈ T q' := by
        have h1 := hx (Simplex.mapOfLE (X.monotone hqq') σ)
        rw [subcomplexChainIncl_apply_of_mem] at h1
        exact h1 hσ
      obtain ⟨c', hz, _⟩ := (hT q).existsUnique_treeChain_sub_mem_cycles (single σ 1)
      rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
      let zq' : SimplicialChain (T q') k 1 :=
        subcomplexChainIncl (T.monotone hqq') k 1 c' -
          single ⟨σ.1, ⟨hσ_Tq', σ.2.2⟩⟩ 1
      have hzq'_ker : simplicialBoundary (T q') k 0 zq' = 0 := by
        apply subcomplexChainIncl_injective (hT q').le k 0
        have hcomm1 :
            simplicialBoundary (X q') k 0 (subcomplexChainIncl (hT q').le k 1 zq') =
              subcomplexChainIncl (hT q').le k 0 (simplicialBoundary (T q') k 0 zq') :=
          congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl (hT q').le k 0)) zq'
        have hcomm3 :
            simplicialBoundary (X q') k 0
                (subcomplexChainIncl (X.monotone hqq') k 1 (single σ (1 : k))) =
              subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (single σ (1 : k))) :=
          congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl (X.monotone hqq') k 0))
            (single σ (1 : k))
        have hcomm4 :
            simplicialBoundary (X q') k 0
                (subcomplexChainIncl (X.monotone hqq') k 1
                  (subcomplexChainIncl (hT q).le k 1 c')) =
              subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (subcomplexChainIncl (hT q).le k 1 c')) :=
          congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl (X.monotone hqq') k 0))
            (subcomplexChainIncl (hT q).le k 1 c')
        have hcomp :
            subcomplexChainIncl (hT q').le k 1 (subcomplexChainIncl (T.monotone hqq') k 1 c') =
              subcomplexChainIncl ((T.monotone hqq').trans (hT q').le) k 1 c' :=
          congrFun (congrArg DFunLike.coe
            (subcomplexChainIncl_trans (T.monotone hqq') (hT q').le k 1)) c'
        have hcomp2 :
            subcomplexChainIncl (X.monotone hqq') k 1 (subcomplexChainIncl (hT q).le k 1 c') =
              subcomplexChainIncl ((hT q).le.trans (X.monotone hqq')) k 1 c' :=
          congrFun (congrArg DFunLike.coe
            (subcomplexChainIncl_trans (hT q).le (X.monotone hqq') k 1)) c'
        have hincl : subcomplexChainIncl (hT q').le k 1 zq' =
            subcomplexChainIncl (X.monotone hqq') k 1
              (subcomplexChainIncl (hT q).le k 1 c' - single σ 1) := by
          calc subcomplexChainIncl (hT q').le k 1 zq'
              = subcomplexChainIncl (hT q').le k 1
                    (subcomplexChainIncl (T.monotone hqq') k 1 c') -
                  single (Simplex.mapOfLE (hT q').le ⟨σ.1, ⟨hσ_Tq', σ.2.2⟩⟩) 1 := by
                simp only [zq', map_sub, subcomplexChainIncl_single]
            _ = subcomplexChainIncl ((T.monotone hqq').trans (hT q').le) k 1 c' -
                  single (Simplex.mapOfLE (hT q').le ⟨σ.1, ⟨hσ_Tq', σ.2.2⟩⟩) 1 := by
                rw [hcomp]
            _ = subcomplexChainIncl ((hT q).le.trans (X.monotone hqq')) k 1 c' -
                  single (Simplex.mapOfLE (X.monotone hqq') σ) 1 := rfl
            _ = subcomplexChainIncl (X.monotone hqq') k 1
                    (subcomplexChainIncl (hT q).le k 1 c') -
                  subcomplexChainIncl (X.monotone hqq') k 1 (single σ 1) := by
                rw [← hcomp2, subcomplexChainIncl_single]
            _ = subcomplexChainIncl (X.monotone hqq') k 1
                  (subcomplexChainIncl (hT q).le k 1 c' - single σ 1) := by
                rw [map_sub]
        calc subcomplexChainIncl (hT q').le k 0 (simplicialBoundary (T q') k 0 zq')
            = simplicialBoundary (X q') k 0 (subcomplexChainIncl (hT q').le k 1 zq') :=
              hcomm1.symm
          _ = simplicialBoundary (X q') k 0
                (subcomplexChainIncl (X.monotone hqq') k 1
                  (subcomplexChainIncl (hT q).le k 1 c' - single σ 1)) := by
              rw [hincl]
          _ = simplicialBoundary (X q') k 0
                (subcomplexChainIncl (X.monotone hqq') k 1
                  (subcomplexChainIncl (hT q).le k 1 c')) -
              simplicialBoundary (X q') k 0
                (subcomplexChainIncl (X.monotone hqq') k 1 (single σ 1)) := by
              rw [map_sub, map_sub]
          _ = subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (subcomplexChainIncl (hT q).le k 1 c')) -
              subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (single σ 1)) := by
              rw [hcomm4, hcomm3]
          _ = subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (single σ 1)) -
              subcomplexChainIncl (X.monotone hqq') k 0
                (simplicialBoundary (X q) k 0 (single σ 1)) := by
              rw [hz]
          _ = subcomplexChainIncl (hT q').le k 0 0 := by
              rw [sub_self, map_zero]
      have hzq'0 : zq' = 0 := (hT q').boundary_one_injective (hzq'_ker.trans (map_zero _).symm)
      have hcoeff := congrFun (congrArg DFunLike.coe hzq'0) ⟨σ.1, ⟨hσ_Tq', σ.2.2⟩⟩
      rw [Finsupp.sub_apply, Finsupp.zero_apply, sub_eq_zero] at hcoeff
      have hnot_coeff : subcomplexChainIncl (T.monotone hqq') k 1 c'
          ⟨σ.1, ⟨hσ_Tq', σ.2.2⟩⟩ = 0 :=
        subcomplexChainIncl_apply_of_notMem (T.monotone hqq') k c' hσ_not_Tq
      rw [hnot_coeff, single_eq_same] at hcoeff
      exact zero_ne_one hcoeff
  · have : Subsingleton k := not_nontrivial_iff_subsingleton.mp hk
    intro x y _
    exact Subsingleton.elim x y

/-- The relative `1`-chain persistence module `C_1(X, T) : Q ⥤ ModuleCat.{u} k` associated to a
filtration of spanning trees `T` of `X`. -/
@[expose] def relativeChainPersistenceModule {X T : SimplicialFiltration Q V}
    {k : Type u} [Ring k] (hT : IsFiltrationOfSpanningTrees X k T) :
    Q ⥤ ModuleCat.{u} k where
  obj q := ModuleCat.of k
    (SimplicialChain (X q) k 1 ⧸ subcomplexChainSubmodule (hT q).le k 1)
  map {_ q'} f := ModuleCat.ofHom (relativeChainMap hT (leOfHom f))
  map_id q := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H c => simp [relativeChainMap]
  map_comp {_ q' q''} f g := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H c =>
      change Submodule.Quotient.mk (subcomplexChainIncl (X.monotone (leOfHom (f ≫ g))) k 1 c) =
        Submodule.Quotient.mk (subcomplexChainIncl (X.monotone (leOfHom g)) k 1
          (subcomplexChainIncl (X.monotone (leOfHom f)) k 1 c))
      have hcomp :
          subcomplexChainIncl (X.monotone (leOfHom g)) k 1
            (subcomplexChainIncl (X.monotone (leOfHom f)) k 1 c) =
          subcomplexChainIncl (X.monotone (leOfHom (f ≫ g))) k 1 c :=
        congrFun (congrArg DFunLike.coe
          (subcomplexChainIncl_trans (X.monotone (leOfHom f))
            (X.monotone (leOfHom g)) k 1)) c
      exact congrArg Submodule.Quotient.mk hcomp.symm

/-- Every structure map of `relativeChainPersistenceModule hT` is a monomorphism. -/
theorem mono_relativeChainPersistenceModule_map {X T : SimplicialFiltration Q V}
    {k : Type u} [Ring k] (hT : IsFiltrationOfSpanningTrees X k T) {q q' : Q} (f : q ⟶ q') :
    Mono ((relativeChainPersistenceModule hT).map f) :=
  (ModuleCat.mono_iff_injective _).mpr (relativeChainMap_injective hT (leOfHom f))

/-- Proposition 4.2: When `T` is a filtration of spanning trees of `X`,
the degreewise isomorphisms `j^q : Z_1(X^q; k) ≃ₗ[k] C_1(X^q, T^q; k)` assemble into a natural
isomorphism of persistence modules `Z_1(X; k) ≅ C_1(X, T; k)`. -/
def filtrationSpanningTreeIso {X T : SimplicialFiltration Q V} {k : Type u} [Ring k]
    (hT : IsFiltrationOfSpanningTrees X k T) :
    cyclePersistenceModule X k 1 ≅ relativeChainPersistenceModule hT :=
  NatIso.ofComponents (fun q ↦ (spanningTreeCycleIso (hT q)).toModuleIso) fun {q q'} f ↦ by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z ↦ ?_
    rfl

end FiltrationOfSpanningTrees

section TotalOrderSpanningTreeFiltration

private lemma bdry_eq_of_tree_maximal {W : Type u} [LinearOrder W]
    {X T : PreAbstractSimplicialComplex W} {k : Type v} [Ring k] [IsDomain k]
    (hTX : T ≤ X)
    (h0 : ∀ v : W, ({v} : Finset W) ∈ T ↔ ({v} : Finset W) ∈ X)
    (hinjT : Function.Injective (simplicialBoundary T k 0))
    (hmax : ∀ (σ : Finset W), σ ∈ X → σ.card = 2 → σ ∉ T →
      ∃ T' : PreAbstractSimplicialComplex W,
        T ≤ T' ∧ T' ≤ X ∧ (∀ τ ∈ T', τ ∈ T ∨ τ = σ) ∧
        ¬ Function.Injective (simplicialBoundary T' k 0)) :
    Submodule.map (subcomplexChainIncl hTX k 0) (boundarySubmodule T k 0) =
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
      have hu₀X : ({u₀} : Finset W) ∈ X :=
        X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 0)
      have hv₀X : ({v₀} : Finset W) ∈ X :=
        X.singleton_mem_of_mem e.2.1 (Simplex.vertexEmbedding_mem e 1)
      have hu₀T : ({u₀} : Finset W) ∈ T := (h0 u₀).mpr hu₀X
      have hv₀T : ({v₀} : Finset W) ∈ T := (h0 v₀).mpr hv₀X
      by_cases heT : e.1 ∈ T
      · let eT : T.Simplex 1 := ⟨e.1, ⟨heT, e.2.2⟩⟩
        refine ⟨simplicialBoundary T k 0 (single eT 1), ⟨single eT 1, rfl⟩, ?_⟩
        have hcomm := congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hTX k 0)) (single eT 1)
        simp only [LinearMap.comp_apply, subcomplexChainIncl_single] at hcomm
        exact hcomm.symm
      · obtain ⟨T', hTT', hT'X, hT'mem, hnot_inj⟩ := hmax e.1 e.2.1 e.2.2 heT
        have heT' : e.1 ∈ T' := by
          by_contra he_not_T'
          apply hnot_inj
          have hT'_eq : T' = T := le_antisymm
            (fun τ hτ ↦ (hT'mem τ hτ).resolve_right fun h ↦ he_not_T' (h ▸ hτ)) hTT'
          subst hT'_eq
          exact hinjT
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, not_forall] at hnot_inj
        obtain ⟨z, hz⟩ := hnot_inj
        push Not at hz
        obtain ⟨hz_ker, hz_ne⟩ := hz
        rw [LinearMap.mem_ker] at hz_ker
        let e' : T'.Simplex 1 := ⟨e.1, ⟨heT', e.2.2⟩⟩
        let μ : k := z e'
        let zRest : SimplicialChain T' k 1 := z - single e' μ
        classical
        let zT : SimplicialChain T k 1 :=
          Finsupp.ofSupportFinite (fun f : T.Simplex 1 ↦ zRest (Simplex.mapOfLE hTT' f))
            ((zRest.support.finite_toSet.preimage
              (Simplex.mapOfLE_injective hTT').injOn).subset fun f hf ↦ by
              simp only [Function.mem_support, ne_eq] at hf
              exact Finsupp.mem_support_iff.mpr hf)
        have hT'_of_not_T : ∀ f : T'.Simplex 1, f.1 ∉ T → f = e' := fun f hfT ↦
          Subtype.ext ((hT'mem f.1 f.2.1).resolve_left hfT)
        have hμ_ne : μ ≠ 0 := by
          intro hμ0
          have hzT_eq : subcomplexChainIncl hTT' k 1 zT = z := by
            ext f
            by_cases hfT : f.1 ∈ T
            · let fT : T.Simplex 1 := ⟨f.1, ⟨hfT, f.2.2⟩⟩
              have hf_eq : Simplex.mapOfLE hTT' fT = f := Subtype.ext rfl
              rw [← hf_eq, subcomplexChainIncl_apply_of_mem]
              change zRest (Simplex.mapOfLE hTT' fT) = _
              rw [hf_eq]
              simp [zRest, hμ0]
            · have hf_eq : f = e' := hT'_of_not_T f hfT
              subst hf_eq
              rw [subcomplexChainIncl_apply_of_notMem hTT' k zT heT]
              exact hμ0.symm
          have hzT_ker : simplicialBoundary T k 0 zT = 0 := by
            apply subcomplexChainIncl_injective hTT' k 0
            have hcomm := congrFun (congrArg DFunLike.coe
              (simplicialBoundary_comp_subcomplexChainIncl hTT' k 0)) zT
            simp only [LinearMap.comp_apply] at hcomm
            rw [← hcomm, hzT_eq, hz_ker, map_zero]
          have hzT0 : zT = 0 := hinjT (hzT_ker.trans (map_zero _).symm)
          exact hz_ne (by rw [← hzT_eq, hzT0, map_zero])
        have hincl_zT : subcomplexChainIncl hTT' k 1 zT = zRest := by
          ext f
          by_cases hfT : f.1 ∈ T
          · let fT : T.Simplex 1 := ⟨f.1, ⟨hfT, f.2.2⟩⟩
            have hf_eq : Simplex.mapOfLE hTT' fT = f := Subtype.ext rfl
            rw [← hf_eq, subcomplexChainIncl_apply_of_mem]
            change zRest (Simplex.mapOfLE hTT' fT) = _
            rw [hf_eq]
          · have hf_eq : f = e' := hT'_of_not_T f hfT
            subst hf_eq
            rw [subcomplexChainIncl_apply_of_notMem hTT' k zT heT]
            simp [zRest, μ]
        have hbd_zT : simplicialBoundary T k 0 zT =
            (-μ) • (single ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ 1 -
              single ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ 1) := by
          apply subcomplexChainIncl_injective hTT' k 0
          have hcomm := congrFun (congrArg DFunLike.coe
            (simplicialBoundary_comp_subcomplexChainIncl hTT' k 0)) zT
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm, hincl_zT]
          have hz_split : z = single e' μ + zRest := (add_sub_cancel _ _).symm
          have hbd_split : simplicialBoundary T' k 0 zRest =
              -simplicialBoundary T' k 0 (single e' μ) :=
            eq_neg_of_add_eq_zero_right (by rw [← map_add, ← hz_split, hz_ker])
          have he'_single : single e' μ = μ • single e' (1 : k) := by
            rw [smul_single, smul_eq_mul, mul_one]
          rw [hbd_split, he'_single, map_smul, simplicialBoundary_zero_single,
            map_smul, map_sub, subcomplexChainIncl_single, subcomplexChainIncl_single, neg_smul]
          have hf0 : Simplex.face e' 0 =
              Simplex.mapOfLE hTT' ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ := by
            apply Subtype.ext
            change e'.1.erase (Simplex.vertexEmbedding e' 0) = {v₀}
            exact Simplex.face_zero_one_val e
          have hf1 : Simplex.face e' 1 =
              Simplex.mapOfLE hTT' ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ := by
            apply Subtype.ext
            change e'.1.erase (Simplex.vertexEmbedding e' 1) = {u₀}
            exact Simplex.face_one_one_val e
          rw [hf0, hf1]
        have hconn : TreeConnected T u₀ v₀ :=
          treeConnected_of_boundary_zero_eq_smul_sub (neg_ne_zero.mpr hμ_ne) hu₀T hv₀T hbd_zT
        obtain ⟨p, hp_bd, _⟩ := exists_simple_path_chain k hconn
        refine ⟨simplicialBoundary T k 0 p, ⟨p, rfl⟩, ?_⟩
        have hpb := hp_bd hv₀T hu₀T
        rw [hpb, map_sub, subcomplexChainIncl_single,
          subcomplexChainIncl_single, simplicialBoundary_zero_single]
        congr 2
        · apply Subtype.ext; rw [Simplex.face_zero_one_val]; rfl
        · apply Subtype.ext; rw [Simplex.face_one_one_val]; rfl

/-- Any homological spanning tree `TA` of a subcomplex `A ≤ X` extends to a homological spanning
tree `TX` of a finite complex `X` over an integral domain `k`. -/
theorem exists_homologicalSpanningTree_extend {W : Type u} [LinearOrder W]
    {A X : PreAbstractSimplicialComplex W} (hAX : A ≤ X) (hXfin : X.faces.Finite)
    {TA : PreAbstractSimplicialComplex W} {k : Type v} [Ring k] [IsDomain k]
    (hTA : IsHomologicalSpanningTree A k TA) :
    ∃ TX : PreAbstractSimplicialComplex W,
      IsHomologicalSpanningTree X k TX ∧ TA ≤ TX := by
  classical
  let Xfin : Finset (Finset W) := hXfin.toFinset
  have hXfin_iff : ∀ {σ : Finset W}, σ ∈ Xfin ↔ σ ∈ X := fun {_} ↦ hXfin.mem_toFinset
  let Good : Finset (Finset W) → Prop := fun S ↦
    S ⊆ Xfin ∧
    (∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S) ∧
    (∀ v : W, ({v} : Finset W) ∈ S ↔ ({v} : Finset W) ∈ X) ∧
    (∀ σ ∈ TA, σ ∈ S) ∧
    ∀ (hdown : ∀ σ ∈ S, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S),
      Function.Injective (simplicialBoundary (finsetToComplex S hdown) k 0)
  let cand : Finset (Finset (Finset W)) := Xfin.powerset.filter Good
  let S0 : Finset (Finset W) :=
    (Xfin.filter fun σ ↦ σ.card = 1) ∪ (hXfin.subset (hTA.le.trans hAX)).toFinset
  have hTAfin_iff : ∀ {σ : Finset W},
      σ ∈ (hXfin.subset (hTA.le.trans hAX)).toFinset ↔ σ ∈ TA :=
    fun {_} ↦ (hXfin.subset (hTA.le.trans hAX)).mem_toFinset
  have hS0_sub : S0 ⊆ Xfin := Finset.union_subset (Finset.filter_subset _ _) fun σ hσ ↦
    hXfin_iff.mpr (hAX (hTA.le (hTAfin_iff.mp hσ)))
  have hS0_down : ∀ σ ∈ S0, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S0 := by
    intro σ hσ
    rcases Finset.mem_union.mp hσ with h1 | hTA_mem
    · simp only [Finset.mem_filter, hXfin_iff] at h1
      refine ⟨Finset.card_pos.mp (by omega), fun τ hτσ hτ ↦ Finset.mem_union.mpr (Or.inl ?_)⟩
      have h1' := Finset.card_le_card hτσ
      have h2' := Finset.card_pos.mpr hτ
      simp only [Finset.mem_filter, hXfin_iff]
      exact ⟨X.isRelLowerSet_faces.mem_of_le h1.1 hτσ hτ, by omega⟩
    · have hσTA : σ ∈ TA := hTAfin_iff.mp hTA_mem
      exact ⟨(TA.isRelLowerSet_faces hσTA).1, fun τ hτσ hτ ↦ Finset.mem_union.mpr
        (Or.inr (hTAfin_iff.mpr
          (TA.isRelLowerSet_faces.mem_of_le hσTA hτσ hτ)))⟩
  have hS0_0 : ∀ v : W, ({v} : Finset W) ∈ S0 ↔ ({v} : Finset W) ∈ X := fun v ↦ by
    rw [Finset.mem_union, Finset.mem_filter, hXfin_iff, hTAfin_iff]
    exact ⟨by rintro (⟨h, _⟩ | h); exacts [h, hAX (hTA.le h)],
      fun hvX ↦ Or.inl ⟨hvX, Finset.card_singleton v⟩⟩
  have hS0_inj : ∀ (hdown : ∀ σ ∈ S0, σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ S0),
      Function.Injective (simplicialBoundary (finsetToComplex S0 hdown) k 0) := by
    intro hdown
    let T0 := finsetToComplex S0 hdown
    have hTA_T0 : TA ≤ T0 := fun σ hσ ↦
      Finset.mem_coe.mpr (Finset.mem_union.mpr (Or.inr (hTAfin_iff.mpr hσ)))
    have hT0_edge : ∀ e : T0.Simplex 1, e.1 ∈ TA := fun e ↦ by
      have hm := Finset.mem_coe.mp e.2.1
      rcases Finset.mem_union.mp hm with h1 | hTA_mem
      · have := (Finset.mem_filter.mp h1).2
        have hc := e.2.2
        omega
      · exact hTAfin_iff.mp hTA_mem
    have hbij1 : Function.Bijective (subcomplexChainIncl hTA_T0 k 1) :=
      ⟨subcomplexChainIncl_injective hTA_T0 k 1, fun c ↦
        (mem_subcomplexChainSubmodule_iff hTA_T0).mpr fun σ _ ↦ hT0_edge σ⟩
    have hcomm := simplicialBoundary_comp_subcomplexChainIncl hTA_T0 k 0
    rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨cA, rfl⟩ := hbij1.2 c
    have hcomm_cA := congrFun (congrArg DFunLike.coe hcomm) cA
    rw [LinearMap.comp_apply, hc] at hcomm_cA
    have hbdA : simplicialBoundary TA k 0 cA = 0 :=
      subcomplexChainIncl_injective hTA_T0 k 0 (hcomm_cA.symm.trans (map_zero _).symm)
    rw [hTA.boundary_one_injective (hbdA.trans (map_zero _).symm), map_zero]
  have hS0_good : Good S0 :=
    ⟨hS0_sub, hS0_down, hS0_0,
      fun σ hσ ↦ Finset.mem_union.mpr (Or.inr (hTAfin_iff.mpr hσ)), hS0_inj⟩
  have hcand_ne : cand.Nonempty :=
    ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS0_sub, hS0_good⟩⟩
  obtain ⟨S, hS_cand, hS_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  obtain ⟨hS_sub, hS_down, hS_0, hS_TA, hS_inj⟩ := (Finset.mem_filter.mp hS_cand).2
  let TX : PreAbstractSimplicialComplex W := finsetToComplex S hS_down
  have hTX : TX ≤ X := fun σ hσ ↦ hXfin_iff.mp (hS_sub (Finset.mem_coe.mp hσ))
  have hTA_TX : TA ≤ TX := fun σ hσ ↦ Finset.mem_coe.mpr (hS_TA σ hσ)
  have hT0 : ∀ v : W, ({v} : Finset W) ∈ TX ↔ ({v} : Finset W) ∈ X := fun v ↦ by
    change ({v} : Finset W) ∈ (↑S : Set (Finset W)) ↔ _; rw [Finset.mem_coe]; exact hS_0 v
  have hinjT : Function.Injective (simplicialBoundary TX k 0) := hS_inj hS_down
  refine ⟨TX, ⟨hTX, hT0, hinjT, bdry_eq_of_tree_maximal hTX hT0 hinjT fun σ hσX hσ2 hσT ↦ ?_⟩,
    hTA_TX⟩
  let S' : Finset (Finset W) := insert σ S
  have hS'_sub : S' ⊆ Xfin := Finset.insert_subset (hXfin_iff.mpr hσX) hS_sub
  have hS'_down : ∀ τ ∈ S', τ.Nonempty ∧ ∀ η, η ⊆ τ → η.Nonempty → η ∈ S' := by
    intro τ hτ
    rcases Finset.mem_insert.mp hτ with rfl | hτS
    · refine ⟨(X.isRelLowerSet_faces hσX).1, fun η hησ hη_ne ↦ ?_⟩
      have hle2 : η.card ≤ 2 := (Finset.card_le_card hησ).trans hσ2.le
      have hpos : 1 ≤ η.card := Finset.card_pos.mpr hη_ne
      by_cases hc2 : η.card = 2
      · exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le hησ (by omega)))
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : η.card = 1)
        exact Finset.mem_insert.mpr
          (Or.inr ((hS_0 w).mpr (X.isRelLowerSet_faces.mem_of_le hσX hησ hη_ne)))
    · obtain ⟨hne, hsub⟩ := hS_down τ hτS
      exact ⟨hne, fun η hητ hη_ne ↦ Finset.mem_insert_of_mem (hsub η hητ hη_ne)⟩
  let T' := finsetToComplex S' hS'_down
  refine ⟨T', fun τ hτ ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hτ)),
    fun τ hτ ↦ hXfin_iff.mp (hS'_sub (Finset.mem_coe.mp hτ)),
    fun τ hτ ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hτ)).elim Or.inr
      fun h ↦ Or.inl (Finset.mem_coe.mpr h),
    fun hinj' ↦ ?_⟩
  have hS'_good : Good S' := ⟨hS'_sub, hS'_down,
    fun v ↦ by
      rw [Finset.mem_insert, hS_0 v]
      exact ⟨fun h ↦ h.elim
        (fun heq ↦ by have hc := congrArg Finset.card heq; simp at hc; omega) id, Or.inr⟩,
    fun τ hτ ↦ Finset.mem_insert_of_mem (hS_TA τ hτ), fun _ ↦ hinj'⟩
  have hle_card := hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'_sub, hS'_good⟩)
  have hnotS : σ ∉ S := fun h ↦ hσT (Finset.mem_coe.mpr h)
  rw [Finset.card_insert_of_notMem hnotS] at hle_card
  omega

/-- Remark 4.3 (lines 639–641): When the indexing poset `Q` is totally ordered (`[LinearOrder Q]`),
every filtration `X` of finite simplicial complexes admits a subfiltration `T` of homological
spanning trees over an integral domain `k`. -/
theorem exists_filtrationOfSpanningTrees_of_linearOrder {Q : Type u} [LinearOrder Q]
    {V : Type u} [LinearOrder V] (X : SimplicialFiltration Q V)
    (hXfin : ∀ q : Q, (X q).faces.Finite) (k : Type u) [Ring k] [IsDomain k] :
    ∃ T : SimplicialFiltration Q V, IsFiltrationOfSpanningTrees X k T := by
  classical
  have hfin : ∀ F : Finset Q, ∃ T : F → PreAbstractSimplicialComplex V,
      (∀ q : F, IsHomologicalSpanningTree (X q.1) k (T q)) ∧
      (∀ q₁ q₂ : F, q₁.1 ≤ q₂.1 → T q₁ ≤ T q₂) := by
    intro F
    induction hcard : F.card generalizing F with
    | zero =>
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      exact ⟨fun q ↦ (Finset.notMem_empty q.1 q.2).elim,
        fun q ↦ (Finset.notMem_empty q.1 q.2).elim,
        fun q ↦ (Finset.notMem_empty q.1 q.2).elim⟩
    | succ n ih =>
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      let q_max : Q := F.max' hFne
      have hq_max_mem : q_max ∈ F := Finset.max'_mem F hFne
      let F' : Finset Q := F.erase q_max
      obtain ⟨T', hT'st, hT'mono⟩ :=
        ih F' (by rw [Finset.card_erase_of_mem hq_max_mem, hcard]; simp)
      by_cases hF'ne : F'.Nonempty
      · let q_prev : Q := F'.max' hF'ne
        have hq_prev_mem : q_prev ∈ F' := Finset.max'_mem F' hF'ne
        have hprev_lt : q_prev < q_max :=
          lt_of_le_of_ne (Finset.le_max' F q_prev (Finset.erase_subset _ _ hq_prev_mem))
            (Finset.mem_erase.mp hq_prev_mem).1
        obtain ⟨T_max, hT_max_st, hprev_le_max⟩ :=
          exists_homologicalSpanningTree_extend (X.monotone hprev_lt.le) (hXfin q_max)
            (hT'st ⟨q_prev, hq_prev_mem⟩)
        refine ⟨fun q ↦ if hq : q.1 = q_max then T_max
            else T' ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩, ?_, ?_⟩
        · intro q
          by_cases hq : q.1 = q_max
          · simp only [hq, ↓reduceDIte]
            exact hT_max_st
          · simp only [hq, ↓reduceDIte]
            exact hT'st ⟨q.1, Finset.mem_erase.mpr ⟨hq, q.2⟩⟩
        · intro q₁ q₂ hq₁₂
          by_cases h1 : q₁.1 = q_max
          · have h2 : q₂.1 = q_max := le_antisymm (Finset.le_max' F q₂.1 q₂.2) (h1 ▸ hq₁₂)
            simp only [h1, h2, ↓reduceDIte, le_refl]
          · by_cases h2 : q₂.1 = q_max
            · simp only [h1, h2, ↓reduceDIte]
              have hq1_F' : q₁.1 ∈ F' := Finset.mem_erase.mpr ⟨h1, q₁.2⟩
              exact (hT'mono ⟨q₁.1, hq1_F'⟩ ⟨q_prev, hq_prev_mem⟩
                (Finset.le_max' F' q₁.1 hq1_F')).trans hprev_le_max
            · simp only [h1, h2, ↓reduceDIte]
              exact hT'mono _ _ hq₁₂
      · have hF'_empty : F' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF'ne
        obtain ⟨T_max, hT_max_st⟩ := exists_homologicalSpanningTree_of_finite (hXfin q_max) k
        have hF_singleton : ∀ q : F, q.1 = q_max := fun q ↦ by
          by_contra hne
          have hmem : q.1 ∈ F' := Finset.mem_erase.mpr ⟨hne, q.2⟩
          rw [hF'_empty] at hmem
          exact Finset.notMem_empty _ hmem
        refine ⟨fun _ ↦ T_max, fun q ↦ ?_, fun _ _ _ ↦ le_refl _⟩
        rw [hF_singleton q]
        exact hT_max_st
  let TreeAt (q : Q) : Type u :=
    {T : PreAbstractSimplicialComplex V // IsHomologicalSpanningTree (X q) k T}
  let _ (q : Q) : TopologicalSpace (TreeAt q) := ⊥
  let _ (q : Q) : DiscreteTopology (TreeAt q) := ⟨rfl⟩
  have hfin_tree : ∀ q : Q, Finite (TreeAt q) := fun q ↦ by
    have hinj : Function.Injective (fun T : TreeAt q ↦ (T.1.faces : Set (Finset V))) :=
      fun _ _ h ↦ Subtype.ext (PreAbstractSimplicialComplex.ext h)
    have hpow : Finite ↥(Set.powerset (X q).faces) := (hXfin q).powerset.to_subtype
    exact Finite.of_injective
      (fun T : TreeAt q ↦ (⟨T.1.faces, T.2.le⟩ : ↥(Set.powerset (X q).faces)))
      fun _ _ h ↦ hinj (congrArg Subtype.val h)
  have hcompact_prod : IsCompact (Set.univ : Set (∀ q : Q, TreeAt q)) := by
    have huniv : (Set.univ : Set (∀ q : Q, TreeAt q)) = Set.univ.pi fun _ ↦ Set.univ := by
      ext; simp
    rw [huniv]
    exact isCompact_univ_pi fun q ↦
      have _ := hfin_tree q
      Set.finite_univ.isCompact
  let C (F : Finset Q) : Set (∀ q : Q, TreeAt q) :=
    {t | ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₁ ≤ q₂ → (t q₁).1 ≤ (t q₂).1}
  have hC_compact : ∀ F : Finset Q, IsCompact (C F) := fun F ↦ by
    have hC_closed : IsClosed (C F) := by
      have hsub : C F = ⋂ q₁ ∈ F, ⋂ q₂ ∈ F,
          {t : ∀ q : Q, TreeAt q | q₁ ≤ q₂ → (t q₁).1 ≤ (t q₂).1} := by
        ext t; simp [C]
      rw [hsub]
      refine isClosed_biInter fun q₁ _ ↦ isClosed_biInter fun q₂ _ ↦ ?_
      by_cases hle : q₁ ≤ q₂
      · simp only [hle, true_implies]
        have hcont : Continuous (fun t : ∀ q : Q, TreeAt q ↦ (t q₁, t q₂)) :=
          (continuous_apply q₁).prodMk (continuous_apply q₂)
        exact (isClosed_discrete {p : TreeAt q₁ × TreeAt q₂ | p.1.1 ≤ p.2.1}).preimage hcont
      · simp [hle]
    exact hcompact_prod.of_isClosed_subset hC_closed (Set.subset_univ _)
  have hC_closed : ∀ F : Finset Q, IsClosed (C F) := fun F ↦
    (hC_compact F).isClosed
  have hC_ne : ∀ F : Finset Q, (C F).Nonempty := fun F ↦ by
    obtain ⟨TF, hTFst, hTFmono⟩ := hfin F
    have htree0 : ∀ q : Q, TreeAt q := fun q ↦
      ⟨_, (exists_homologicalSpanningTree_of_finite (hXfin q) k).choose_spec⟩
    refine ⟨fun q ↦ if hq : q ∈ F then ⟨TF ⟨q, hq⟩, hTFst ⟨q, hq⟩⟩ else htree0 q, ?_⟩
    intro q₁ hq₁ q₂ hq₂ hq₁₂
    simp only [hq₁, hq₂, ↓reduceDIte]
    exact hTFmono ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hq₁₂
  let _ : Nonempty (Finset Q) := ⟨∅⟩
  have hC_dir : Directed (fun s₁ s₂ : Set (∀ q : Q, TreeAt q) ↦ s₁ ⊇ s₂) C := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · intro t ht q₁ hq₁ q₂ hq₂ hle
      exact ht q₁ (Finset.mem_union_left _ hq₁) q₂ (Finset.mem_union_left _ hq₂) hle
    · intro t ht q₁ hq₁ q₂ hq₂ hle
      exact ht q₁ (Finset.mem_union_right _ hq₁) q₂ (Finset.mem_union_right _ hq₂) hle
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hC_dir hC_ne hC_compact hC_closed
  rw [Set.mem_iInter] at ht
  refine ⟨{ toFun := fun q ↦ (t q).1, monotone' := fun q₁ q₂ hle ↦ ?_ }, fun q ↦ (t q).2⟩
  exact ht {q₁, q₂} q₁ (by simp) q₂ (by simp) hle

end TotalOrderSpanningTreeFiltration

private lemma vertexEmbedding_pair_mem {W : Type*} [LinearOrder W]
    {X : PreAbstractSimplicialComplex W} (e : X.Simplex 1) {a b : W}
    (hab : a < b) (ha : a ∈ e.1) (hb : b ∈ e.1) :
    Simplex.vertexEmbedding e 0 = a ∧ Simplex.vertexEmbedding e 1 = b := by
  have hlt := (Simplex.vertexEmbedding e).strictMono (by decide : (0 : Fin 2) < 1)
  have heq : e.1 = {a, b} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by simp [e.2.2, Finset.card_pair hab.ne])).symm
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hm0 := Simplex.vertexEmbedding_mem e 0
  have hm1 := Simplex.vertexEmbedding_mem e 1
  rw [heq] at hm0 hm1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
    simp_all [lt_asymm hab]

section Counterexample3x3

private def grid3x3Faces (p : Fin 3 × Fin 3) : Set (Finset (Fin 4)) :=
  {σ : Finset (Fin 4) |
    (∃ v : Fin 4, σ = {v}) ∨
    (1 ≤ p.1.val ∧ (σ = {0, 1} ∨ σ = {1, 3})) ∨
    (1 ≤ p.2.val ∧ (σ = {0, 2} ∨ σ = {2, 3})) ∨
    ((2 ≤ p.1.val ∨ 2 ≤ p.2.val) ∧ σ = {0, 3})}

private def grid3x3Complex (p : Fin 3 × Fin 3) : PreAbstractSimplicialComplex (Fin 4) where
  faces := grid3x3Faces p
  isRelLowerSet_faces := by
    intro σ hσ
    rcases hσ with ⟨v, rfl⟩ | ⟨hi, hσ⟩ | ⟨hj, hσ⟩ | ⟨hij, rfl⟩
    · refine ⟨Finset.singleton_nonempty v, fun τ hτσ hτ ↦ ?_⟩
      rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl
      · exact (Finset.not_nonempty_empty hτ).elim
      · exact Or.inl ⟨v, rfl⟩
    · refine ⟨by rcases hσ with rfl | rfl <;> exact Finset.insert_nonempty _ _, fun τ hτσ hτ ↦ ?_⟩
      have hle2 : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by
        rcases hσ with rfl | rfl <;> decide)
      have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
      by_cases hc2 : τ.card = 2
      · refine Or.inr (Or.inl ⟨hi, ?_⟩)
        rcases hσ with rfl | rfl
        · left; exact Finset.eq_of_subset_of_card_le hτσ (by simp [hc2])
        · right; exact Finset.eq_of_subset_of_card_le hτσ (by simp [hc2])
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
        exact Or.inl ⟨w, rfl⟩
    · refine ⟨by rcases hσ with rfl | rfl <;> exact Finset.insert_nonempty _ _, fun τ hτσ hτ ↦ ?_⟩
      have hle2 : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by
        rcases hσ with rfl | rfl <;> decide)
      have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
      by_cases hc2 : τ.card = 2
      · refine Or.inr (Or.inr (Or.inl ⟨hj, ?_⟩))
        rcases hσ with rfl | rfl
        · left; exact Finset.eq_of_subset_of_card_le hτσ (by simp [hc2])
        · right; exact Finset.eq_of_subset_of_card_le hτσ (by simp [hc2])
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
        exact Or.inl ⟨w, rfl⟩
    · refine ⟨Finset.insert_nonempty _ _, fun τ hτσ hτ ↦ ?_⟩
      have hle2 : τ.card ≤ 2 := (Finset.card_le_card hτσ).trans (by decide)
      have hpos : 1 ≤ τ.card := Finset.card_pos.mpr hτ
      by_cases hc2 : τ.card = 2
      · exact Or.inr (Or.inr (Or.inr ⟨hij, Finset.eq_of_subset_of_card_le hτσ (by simp [hc2])⟩))
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
        exact Or.inl ⟨w, rfl⟩

/-- Example 4.4 / Figure 3: The `3 × 3`
bifiltration on `Fin 3 × Fin 3` over `Fin 4` vertices. -/
def counterexampleFiltration3x3 : SimplicialFiltration (Fin 3 × Fin 3) (Fin 4) where
  toFun := grid3x3Complex
  monotone' p q hpq σ hσ := by
    have hi : p.1.val ≤ q.1.val := hpq.1
    have hj : p.2.val ≤ q.2.val := hpq.2
    rcases hσ with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1.trans hi, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1.trans hj, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1.imp (fun h ↦ h.trans hi) (fun h ↦ h.trans hj), h2⟩))

/-- Example 4.4: Over any nontrivial ring `k`, the `3 × 3` bifiltration
`counterexampleFiltration3x3` admits no subfiltration of homological spanning trees. -/
theorem not_exists_filtrationOfSpanningTrees_counterexample3x3 (k : Type) [Ring k] [Nontrivial k] :
    ¬ ∃ T : SimplicialFiltration (Fin 3 × Fin 3) (Fin 4),
      IsFiltrationOfSpanningTrees counterexampleFiltration3x3 k T := by
  rintro ⟨T, hT⟩
  have hedge_10 : ∀ σ : Finset (Fin 4), σ = {0, 1} ∨ σ = {1, 3} → σ ∈ T (1, 0) := by
    intro σ hσ
    have hσX : σ ∈ counterexampleFiltration3x3 (1, 0) :=
      Or.inr (Or.inl ⟨by decide, hσ⟩)
    let eX : (counterexampleFiltration3x3 (1, 0)).Simplex 1 :=
      ⟨σ, ⟨hσX, by rcases hσ with rfl | rfl <;> decide⟩⟩
    obtain ⟨c, hz, _⟩ := (hT (1, 0)).existsUnique_treeChain_sub_mem_cycles (single eX 1)
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
    have hcomm :
        simplicialBoundary (counterexampleFiltration3x3 (1, 0)) k 0
          (subcomplexChainIncl (hT (1, 0)).le k 1 c) =
        subcomplexChainIncl (hT (1, 0)).le k 0
          (simplicialBoundary (T (1, 0)) k 0 c) :=
      congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl (hT (1, 0)).le k 0)) c
    rw [hcomm] at hz
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero, map_zero] at hz
      have hbd := congrFun (congrArg DFunLike.coe hz) (Simplex.face eX 0)
      rw [Finsupp.zero_apply, simplicialBoundary_zero_single, Finsupp.sub_apply,
        single_eq_same, single_apply] at hbd
      have hne : Simplex.face eX 1 ≠ Simplex.face eX 0 := fun h ↦
        (by decide : (1 : Fin 2) ≠ 0) (Simplex.face_injective eX h)
      simp only [hne, ↓reduceIte, sub_zero] at hbd
      exact one_ne_zero hbd
    obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
    have hτX : τ.1 ∈ counterexampleFiltration3x3 (1, 0) := (hT (1, 0)).le τ.2.1
    have hτ_cases : τ.1 = {0, 1} ∨ τ.1 = {1, 3} := by
      rcases hτX with ⟨v, hv⟩ | ⟨_, h2⟩ | ⟨hj, _⟩ | ⟨hij, _⟩
      · have hc := congrArg Finset.card hv; simp [τ.2.2] at hc
      · exact h2
      · simp at hj
      · simp at hij
    by_contra hσ_not
    have hτ_ne_σ : τ.1 ≠ σ := fun h ↦ hσ_not (h ▸ τ.2.1)
    have hall_other : ∀ e : (T (1, 0)).Simplex 1, e ∈ c.support → e.1 ≠ σ := fun e he heq ↦
      hσ_not (heq ▸ e.2.1)
    have hall_eq_τ : ∀ e ∈ c.support, e = τ := by
      intro e he
      apply Subtype.ext
      have heX : e.1 ∈ counterexampleFiltration3x3 (1, 0) := (hT (1, 0)).le e.2.1
      have he_cases : e.1 = {0, 1} ∨ e.1 = {1, 3} := by
        rcases heX with ⟨v, hv⟩ | ⟨_, h2⟩ | ⟨hj, _⟩ | ⟨hij, _⟩
        · have hc := congrArg Finset.card hv; simp [e.2.2] at hc
        · exact h2
        · simp at hj
        · simp at hij
      have he_ne_σ := hall_other e he
      rcases hσ with rfl | rfl <;> rcases hτ_cases with hτ1 | hτ1 <;>
        rcases he_cases with he1 | he1 <;> simp_all
    have hc_single : c = single τ (c τ) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum, Finset.sum_eq_single τ]
      · intro e he hne; exact (hne (hall_eq_τ e he)).elim
      · intro h; exact (h hτ).elim
    have hc_smul : single τ (c τ) = c τ • single τ (1 : k) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hc_single, hc_smul, map_smul, map_smul] at hz
    rcases hσ with rfl | rfl
    · have hτ13 : τ.1 = {1, 3} := hτ_cases.resolve_left hτ_ne_σ
      obtain ⟨hτ_v0, hτ_v1⟩ := vertexEmbedding_pair_mem τ (by decide : (1 : Fin 4) < 3)
        (by rw [hτ13]; simp) (by rw [hτ13]; simp)
      obtain ⟨he_v0, he_v1⟩ := vertexEmbedding_pair_mem eX (by decide : (0 : Fin 4) < 1)
        (by simp [eX]) (by simp [eX])
      have hv0_mem : ({0} : Finset (Fin 4)) ∈ counterexampleFiltration3x3 (1, 0) := Or.inl ⟨0, rfl⟩
      have h0 := congrFun (congrArg DFunLike.coe hz) ⟨{0}, ⟨hv0_mem, by decide⟩⟩
      simp only [Finsupp.smul_apply, map_sub, subcomplexChainIncl_single,
        simplicialBoundary_zero_single, Finsupp.sub_apply, single_apply, smul_eq_mul] at h0
      have h1 : Simplex.mapOfLE (hT (1, 0)).le (Simplex.face τ 0) ≠
          ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 0).1 = {0} := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, hτ_v1] at hv; revert hv; decide
      have h2 : Simplex.mapOfLE (hT (1, 0)).le (Simplex.face τ 1) ≠
          ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 1).1 = {0} := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, hτ_v0] at hv; revert hv; decide
      have h3 : Simplex.face eX 0 ≠ ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, he_v1] at hv; revert hv; decide
      have h4 : Simplex.face eX 1 = ⟨{0}, ⟨hv0_mem, by decide⟩⟩ :=
        Subtype.ext (by simp only [Simplex.face_one_one_val, he_v0])
      simp only [h1, h2, h3, h4, ↓reduceIte, sub_zero, zero_sub, mul_zero] at h0
      exact neg_ne_zero.mpr one_ne_zero h0
    · have hτ01 : τ.1 = {0, 1} := hτ_cases.resolve_right hτ_ne_σ
      obtain ⟨hτ_v0, hτ_v1⟩ := vertexEmbedding_pair_mem τ (by decide : (0 : Fin 4) < 1)
        (by rw [hτ01]; simp) (by rw [hτ01]; simp)
      obtain ⟨he_v0, he_v1⟩ := vertexEmbedding_pair_mem eX (by decide : (1 : Fin 4) < 3)
        (by simp [eX]) (by simp [eX])
      have hv3_mem : ({3} : Finset (Fin 4)) ∈ counterexampleFiltration3x3 (1, 0) := Or.inl ⟨3, rfl⟩
      have h0 := congrFun (congrArg DFunLike.coe hz) ⟨{3}, ⟨hv3_mem, by decide⟩⟩
      simp only [Finsupp.smul_apply, map_sub, subcomplexChainIncl_single,
        simplicialBoundary_zero_single, Finsupp.sub_apply, single_apply, smul_eq_mul] at h0
      have h1 : Simplex.mapOfLE (hT (1, 0)).le (Simplex.face τ 0) ≠
          ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 0).1 = {3} := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, hτ_v1] at hv; revert hv; decide
      have h2 : Simplex.mapOfLE (hT (1, 0)).le (Simplex.face τ 1) ≠
          ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 1).1 = {3} := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, hτ_v0] at hv; revert hv; decide
      have h3 : Simplex.face eX 0 = ⟨{3}, ⟨hv3_mem, by decide⟩⟩ :=
        Subtype.ext (by simp only [Simplex.face_zero_one_val, he_v1])
      have h4 : Simplex.face eX 1 ≠ ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, he_v0] at hv; revert hv; decide
      simp only [h1, h2, h3, h4, ↓reduceIte, sub_zero, mul_zero] at h0
      exact one_ne_zero h0
  have hedge_01 : ∀ σ : Finset (Fin 4), σ = {0, 2} ∨ σ = {2, 3} → σ ∈ T (0, 1) := by
    intro σ hσ
    have hσX : σ ∈ counterexampleFiltration3x3 (0, 1) :=
      Or.inr (Or.inr (Or.inl ⟨by decide, hσ⟩))
    let eX : (counterexampleFiltration3x3 (0, 1)).Simplex 1 :=
      ⟨σ, ⟨hσX, by rcases hσ with rfl | rfl <;> decide⟩⟩
    obtain ⟨c, hz, _⟩ := (hT (0, 1)).existsUnique_treeChain_sub_mem_cycles (single eX 1)
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
    have hcomm :
        simplicialBoundary (counterexampleFiltration3x3 (0, 1)) k 0
          (subcomplexChainIncl (hT (0, 1)).le k 1 c) =
        subcomplexChainIncl (hT (0, 1)).le k 0
          (simplicialBoundary (T (0, 1)) k 0 c) :=
      congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl (hT (0, 1)).le k 0)) c
    rw [hcomm] at hz
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero, map_zero] at hz
      have hbd := congrFun (congrArg DFunLike.coe hz) (Simplex.face eX 0)
      rw [Finsupp.zero_apply, simplicialBoundary_zero_single, Finsupp.sub_apply,
        single_eq_same, single_apply] at hbd
      have hne : Simplex.face eX 1 ≠ Simplex.face eX 0 := fun h ↦
        (by decide : (1 : Fin 2) ≠ 0) (Simplex.face_injective eX h)
      simp only [hne, ↓reduceIte, sub_zero] at hbd
      exact one_ne_zero hbd
    obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
    have hτX : τ.1 ∈ counterexampleFiltration3x3 (0, 1) := (hT (0, 1)).le τ.2.1
    have hτ_cases : τ.1 = {0, 2} ∨ τ.1 = {2, 3} := by
      rcases hτX with ⟨v, hv⟩ | ⟨hi, _⟩ | ⟨_, h2⟩ | ⟨hij, _⟩
      · have hc := congrArg Finset.card hv; simp [τ.2.2] at hc
      · simp at hi
      · exact h2
      · simp at hij
    by_contra hσ_not
    have hτ_ne_σ : τ.1 ≠ σ := fun h ↦ hσ_not (h ▸ τ.2.1)
    have hall_eq_τ : ∀ e ∈ c.support, e = τ := by
      intro e he
      apply Subtype.ext
      have heX : e.1 ∈ counterexampleFiltration3x3 (0, 1) := (hT (0, 1)).le e.2.1
      have he_cases : e.1 = {0, 2} ∨ e.1 = {2, 3} := by
        rcases heX with ⟨v, hv⟩ | ⟨hi, _⟩ | ⟨_, h2⟩ | ⟨hij, _⟩
        · have hc := congrArg Finset.card hv; simp [e.2.2] at hc
        · simp at hi
        · exact h2
        · simp at hij
      have he_ne_σ : e.1 ≠ σ := fun heq ↦ hσ_not (heq ▸ e.2.1)
      rcases hσ with rfl | rfl <;> rcases hτ_cases with hτ1 | hτ1 <;>
        rcases he_cases with he1 | he1 <;> simp_all
    have hc_single : c = single τ (c τ) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      rw [Finsupp.sum, Finset.sum_eq_single τ]
      · intro e he hne; exact (hne (hall_eq_τ e he)).elim
      · intro h; exact (h hτ).elim
    have hc_smul : single τ (c τ) = c τ • single τ (1 : k) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hc_single, hc_smul, map_smul, map_smul] at hz
    rcases hσ with rfl | rfl
    · have hτ23 : τ.1 = {2, 3} := hτ_cases.resolve_left hτ_ne_σ
      obtain ⟨hτ_v0, hτ_v1⟩ := vertexEmbedding_pair_mem τ (by decide : (2 : Fin 4) < 3)
        (by rw [hτ23]; simp) (by rw [hτ23]; simp)
      obtain ⟨he_v0, he_v1⟩ := vertexEmbedding_pair_mem eX (by decide : (0 : Fin 4) < 2)
        (by simp [eX]) (by simp [eX])
      have hv0_mem : ({0} : Finset (Fin 4)) ∈ counterexampleFiltration3x3 (0, 1) := Or.inl ⟨0, rfl⟩
      have h0 := congrFun (congrArg DFunLike.coe hz) ⟨{0}, ⟨hv0_mem, by decide⟩⟩
      simp only [Finsupp.smul_apply, map_sub, subcomplexChainIncl_single,
        simplicialBoundary_zero_single, Finsupp.sub_apply, single_apply, smul_eq_mul] at h0
      have h1 : Simplex.mapOfLE (hT (0, 1)).le (Simplex.face τ 0) ≠
          ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 0).1 = {0} := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, hτ_v1] at hv; revert hv; decide
      have h2 : Simplex.mapOfLE (hT (0, 1)).le (Simplex.face τ 1) ≠
          ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 1).1 = {0} := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, hτ_v0] at hv; revert hv; decide
      have h3 : Simplex.face eX 0 ≠ ⟨{0}, ⟨hv0_mem, by decide⟩⟩ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, he_v1] at hv; revert hv; decide
      have h4 : Simplex.face eX 1 = ⟨{0}, ⟨hv0_mem, by decide⟩⟩ :=
        Subtype.ext (by simp only [Simplex.face_one_one_val, he_v0])
      simp only [h1, h2, h3, h4, ↓reduceIte, sub_zero, zero_sub, mul_zero] at h0
      exact neg_ne_zero.mpr one_ne_zero h0
    · have hτ02 : τ.1 = {0, 2} := hτ_cases.resolve_right hτ_ne_σ
      obtain ⟨hτ_v0, hτ_v1⟩ := vertexEmbedding_pair_mem τ (by decide : (0 : Fin 4) < 2)
        (by rw [hτ02]; simp) (by rw [hτ02]; simp)
      obtain ⟨he_v0, he_v1⟩ := vertexEmbedding_pair_mem eX (by decide : (2 : Fin 4) < 3)
        (by simp [eX]) (by simp [eX])
      have hv3_mem : ({3} : Finset (Fin 4)) ∈ counterexampleFiltration3x3 (0, 1) := Or.inl ⟨3, rfl⟩
      have h0 := congrFun (congrArg DFunLike.coe hz) ⟨{3}, ⟨hv3_mem, by decide⟩⟩
      simp only [Finsupp.smul_apply, map_sub, subcomplexChainIncl_single,
        simplicialBoundary_zero_single, Finsupp.sub_apply, single_apply, smul_eq_mul] at h0
      have h1 : Simplex.mapOfLE (hT (0, 1)).le (Simplex.face τ 0) ≠
          ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 0).1 = {3} := congrArg Subtype.val h
        simp only [Simplex.face_zero_one_val, hτ_v1] at hv; revert hv; decide
      have h2 : Simplex.mapOfLE (hT (0, 1)).le (Simplex.face τ 1) ≠
          ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv : (Simplex.face τ 1).1 = {3} := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, hτ_v0] at hv; revert hv; decide
      have h3 : Simplex.face eX 0 = ⟨{3}, ⟨hv3_mem, by decide⟩⟩ :=
        Subtype.ext (by simp only [Simplex.face_zero_one_val, he_v1])
      have h4 : Simplex.face eX 1 ≠ ⟨{3}, ⟨hv3_mem, by decide⟩⟩ := fun h ↦ by
        have hv := congrArg Subtype.val h
        simp only [Simplex.face_one_one_val, he_v0] at hv; revert hv; decide
      simp only [h1, h2, h3, h4, ↓reduceIte, sub_zero, mul_zero] at h0
      exact one_ne_zero h0
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ T (1, 1) :=
    T.monotone (by decide : ((1, 0) : Fin 3 × Fin 3) ≤ (1, 1)) (hedge_10 {0, 1} (Or.inl rfl))
  have h13 : ({1, 3} : Finset (Fin 4)) ∈ T (1, 1) :=
    T.monotone (by decide : ((1, 0) : Fin 3 × Fin 3) ≤ (1, 1)) (hedge_10 {1, 3} (Or.inr rfl))
  have h02 : ({0, 2} : Finset (Fin 4)) ∈ T (1, 1) :=
    T.monotone (by decide : ((0, 1) : Fin 3 × Fin 3) ≤ (1, 1)) (hedge_01 {0, 2} (Or.inl rfl))
  have h23 : ({2, 3} : Finset (Fin 4)) ∈ T (1, 1) :=
    T.monotone (by decide : ((0, 1) : Fin 3 × Fin 3) ≤ (1, 1)) (hedge_01 {2, 3} (Or.inr rfl))
  let e01 : (T (1, 1)).Simplex 1 := ⟨{0, 1}, ⟨h01, by decide⟩⟩
  let e13 : (T (1, 1)).Simplex 1 := ⟨{1, 3}, ⟨h13, by decide⟩⟩
  let e02 : (T (1, 1)).Simplex 1 := ⟨{0, 2}, ⟨h02, by decide⟩⟩
  let e23 : (T (1, 1)).Simplex 1 := ⟨{2, 3}, ⟨h23, by decide⟩⟩
  let cyc : SimplicialChain (T (1, 1)) k 1 :=
    single e01 1 + single e13 1 - single e23 1 - single e02 1
  have hcyc_bd : simplicialBoundary (T (1, 1)) k 0 cyc = 0 := by
    simp only [cyc, map_sub, map_add, simplicialBoundary_zero_single]
    obtain ⟨h01_0, h01_1⟩ := vertexEmbedding_pair_mem e01 (by decide : (0 : Fin 4) < 1)
      (by simp [e01]) (by simp [e01])
    obtain ⟨h13_0, h13_1⟩ := vertexEmbedding_pair_mem e13 (by decide : (1 : Fin 4) < 3)
      (by simp [e13]) (by simp [e13])
    obtain ⟨h02_0, h02_1⟩ := vertexEmbedding_pair_mem e02 (by decide : (0 : Fin 4) < 2)
      (by simp [e02]) (by simp [e02])
    obtain ⟨h23_0, h23_1⟩ := vertexEmbedding_pair_mem e23 (by decide : (2 : Fin 4) < 3)
      (by simp [e23]) (by simp [e23])
    have hf1 : Simplex.face e01 0 = Simplex.face e13 1 :=
      Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_one_one_val, h01_1, h13_0])
    have hf2 : Simplex.face e13 0 = Simplex.face e23 0 :=
      Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_zero_one_val, h13_1, h23_1])
    have hf3 : Simplex.face e23 1 = Simplex.face e02 0 :=
      Subtype.ext (by rw [Simplex.face_one_one_val, Simplex.face_zero_one_val, h23_0, h02_1])
    have hf4 : Simplex.face e01 1 = Simplex.face e02 1 :=
      Subtype.ext (by rw [Simplex.face_one_one_val, Simplex.face_one_one_val, h01_0, h02_0])
    rw [hf1, hf2, hf3, hf4]
    abel
  have hcyc_zero : cyc = 0 := (hT (1, 1)).boundary_one_injective (hcyc_bd.trans (map_zero _).symm)
  have hcoeff01 := congrFun (congrArg DFunLike.coe hcyc_zero) e01
  simp only [cyc, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.zero_apply,
    single_apply] at hcoeff01
  have hne1 : e13 ≠ e01 := fun h ↦ by
    have hv : ({1, 3} : Finset (Fin 4)) = {0, 1} := congrArg Subtype.val h
    revert hv; decide
  have hne2 : e23 ≠ e01 := fun h ↦ by
    have hv : ({2, 3} : Finset (Fin 4)) = {0, 1} := congrArg Subtype.val h
    revert hv; decide
  have hne3 : e02 ≠ e01 := fun h ↦ by
    have hv : ({0, 2} : Finset (Fin 4)) = {0, 1} := congrArg Subtype.val h
    revert hv; decide
  simp [hne1, hne2, hne3] at hcoeff01

end Counterexample3x3

section GradedColexWellOrder

private theorem colex_wf {V : Type u} [LinearOrder V] (hwf : WellFounded (α := V) (· < ·)) :
    WellFounded (fun a b : Finset V ↦ toColex a < toColex b) := by
  let R : Finset V → Finset V → Prop := fun a b ↦ toColex a < toColex b
  have hlt_lt : ∀ (m : V), (∀ y < m, ∀ s : Finset V, (∀ z ∈ s, z ≤ y) → Acc R s) →
      ∀ s : Finset V, (∀ z ∈ s, z < m) → Acc R s := by
    intro m ihm s hs_lt
    refine Acc.intro s fun t hts ↦ ?_
    change toColex t < toColex s at hts
    rw [Finset.Colex.lt_iff_exists_forall_lt] at hts
    simp only [ofColex_toColex] at hts
    obtain ⟨a, has, _, hmax⟩ := hts
    have ht_le_a : ∀ z ∈ t, z ≤ a ∨ z ∈ s := fun z hzt ↦ by
      by_cases hzs : z ∈ s
      · exact Or.inr hzs
      · exact Or.inl (le_of_lt (hmax z hzt hzs))
    by_cases hs_ne : s.Nonempty
    · have ht_le : ∀ z ∈ t, z ≤ s.max' hs_ne := fun z hzt ↦ by
        rcases ht_le_a z hzt with hza | hzs
        · exact hza.trans (Finset.le_max' s a has)
        · exact Finset.le_max' s z hzs
      exact ihm (s.max' hs_ne) (hs_lt _ (Finset.max'_mem s hs_ne)) t ht_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      exact (Finset.notMem_empty a has).elim
  have hstep : ∀ (m : V), (∀ y < m, ∀ s : Finset V, (∀ z ∈ s, z ≤ y) → Acc R s) →
      ∀ s : Finset V, (∀ z ∈ s, z ≤ m) → Acc R s := by
    intro m ihm s hs_le
    by_cases hm : m ∈ s
    · have hsub_lt : ∀ z ∈ s.erase m, z < m := fun z hz ↦
        lt_of_le_of_ne (hs_le z (Finset.erase_subset _ _ hz)) (Finset.mem_erase.mp hz).1
      have hacc_sub : Acc R (s.erase m) := hlt_lt m ihm (s.erase m) hsub_lt
      suffices ∀ r, Acc R r → ∀ s₀ : Finset V, m ∈ s₀ → (∀ z ∈ s₀, z ≤ m) →
          s₀.erase m = r → Acc R s₀ by
        exact this (s.erase m) hacc_sub s hm hs_le rfl
      intro r hr
      induction hr with
      | intro r _ ihr =>
        intro s₀ hm0 hs₀_le hr_eq
        refine Acc.intro s₀ fun t hts₀ ↦ ?_
        have ht_le : ∀ z ∈ t, z ≤ m := by
          intro z hzt
          by_contra hlt
          rw [not_le] at hlt
          change toColex t < toColex s₀ at hts₀
          rw [Finset.Colex.lt_iff_exists_forall_lt] at hts₀
          simp only [ofColex_toColex] at hts₀
          obtain ⟨a, has₀, _, hmax⟩ := hts₀
          have hzs₀ : z ∉ s₀ := fun hzs₀ ↦ not_lt.mpr (hs₀_le z hzs₀) hlt
          exact not_lt.mpr (hs₀_le a has₀) (lt_trans hlt (hmax z hzt hzs₀))
        by_cases hmt : m ∈ t
        · have htr : R (t.erase m) r := by
            rw [← hr_eq]
            change toColex (t.erase m) < toColex (s₀.erase m)
            change toColex t < toColex s₀ at hts₀
            rw [Finset.Colex.lt_iff_exists_forall_lt] at hts₀ ⊢
            simp only [ofColex_toColex] at hts₀ ⊢
            obtain ⟨a, has₀, hat, hmax⟩ := hts₀
            have ham : a ≠ m := fun h ↦ hat (h ▸ hmt)
            refine ⟨a, Finset.mem_erase.mpr ⟨ham, has₀⟩,
              fun h ↦ hat (Finset.erase_subset _ _ h), fun b hbt hbs₀ ↦ ?_⟩
            have hbm : b ≠ m := (Finset.mem_erase.mp hbt).1
            exact hmax b (Finset.erase_subset _ _ hbt) fun hb ↦
              hbs₀ (Finset.mem_erase.mpr ⟨hbm, hb⟩)
          exact ihr (t.erase m) htr t hmt ht_le rfl
        · exact hlt_lt m ihm t (fun z hz ↦
            lt_of_le_of_ne (ht_le z hz) fun hzm ↦ hmt (hzm ▸ hz))
    · exact hlt_lt m ihm s (fun z hz ↦ lt_of_le_of_ne (hs_le z hz) fun hzm ↦ hm (hzm ▸ hz))
  have hall : ∀ (m : V) (s : Finset V), (∀ z ∈ s, z ≤ m) → Acc R s :=
    hwf.fix hstep
  refine ⟨fun s ↦ ?_⟩
  by_cases hs : s.Nonempty
  · exact hall (s.max' hs) s (fun z hz ↦ Finset.le_max' s z hz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    refine Acc.intro ∅ fun t ht ↦ ?_
    change toColex t < toColex (∅ : Finset V) at ht
    rw [Finset.Colex.lt_iff_exists_forall_lt] at ht
    simp only [ofColex_toColex] at ht
    obtain ⟨a, ha, _⟩ := ht
    exact (Finset.notMem_empty a ha).elim

/-- Every type `V : Type u` admits a face-monotone well-founded linear order on `Finset V` (via a
well-ordering on `V` and graded colexicographic comparison `(s.card, toColex s)`). -/
theorem exists_graded_colex_wellOrder (V : Type u) :
    ∃ ord : LinearOrder (Finset V), IsSimplicialWellOrder V ord := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have hwfV : WellFounded (α := V) (· < ·) := WellOrderingRel.isWellOrder.wf
  let ord : LinearOrder (Finset V) :=
    LinearOrder.lift' (fun s : Finset V ↦ toLex (s.card, toColex s))
      (fun _ _ h ↦ toColex_inj.mp (Prod.ext_iff.mp (ofLex_inj.mp h)).2)
  have hmono : IsFaceMonotoneOrder V ord := fun {σ τ} hστ ↦ by
    change toLex (σ.card, toColex σ) ≤ toLex (τ.card, toColex τ)
    by_cases heq : σ = τ
    · subst heq; exact le_rfl
    · exact le_of_lt (Prod.Lex.left _ _
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, heq⟩)))
  have hwf : WellFounded (fun σ τ : Finset V ↦ @LT.lt (Finset V) ord.toLT σ τ) := by
    have hwf_colex : WellFounded (α := Colex (Finset V)) (· < ·) := by
      have h := InvImage.wf (ofColex : Colex (Finset V) → Finset V) (colex_wf hwfV)
      exact Subrelation.wf (fun {x y} (hxy : x < y) ↦ by simpa [InvImage] using hxy) h
    have hwf_lex := WellFounded.prod_lex (wellFounded_lt (α := ℕ)) hwf_colex
    exact InvImage.wf (fun s : Finset V ↦ (s.card, toColex s)) hwf_lex
  exact ⟨ord, ⟨hmono, hwf⟩⟩

end GradedColexWellOrder

section CofiltrationOfSpanningTrees

variable {Q : Type u} [Preorder Q] {V : Type u}

/-- Definition 4.5: A family `T : Q → PreAbstractSimplicialComplex V` is a
cofiltration of spanning trees of `X` over `k` if each `T q` is a homological spanning tree of
`X q` and `(X q).faces \ (T q).faces ⊆ (X q').faces \ (T q').faces` for all `q ≤ q'`. -/
@[expose] def IsCofiltrationOfSpanningTrees [LinearOrder V] (X : SimplicialFiltration Q V)
    (k : Type u) [Ring k] (T : Q → PreAbstractSimplicialComplex V) : Prop :=
  (∀ q : Q, IsHomologicalSpanningTree (X q) k (T q)) ∧
    ∀ ⦃q q' : Q⦄, q ≤ q' → (X q).faces \ (T q).faces ⊆ (X q').faces \ (T q').faces

/-- Lemma 4.7: If `(X, ord)` is an ordered simplicial complex
and `A ≤ X` is a subcomplex with the restricted simplex order, then `A \ T_A ⊆ X \ T_X` for
their order-minimal spanning trees `T_A` and `T_X`. -/
theorem orderMinimalSpanningTree_diff_subset {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) {A X : PreAbstractSimplicialComplex V} (hAX : A ≤ X)
    (hXfin : X.faces.Finite) (k : Type v) [Ring k] [IsDomain k] :
    A.faces \ (orderMinimalSpanningTree hwo A (hXfin.subset hAX) k).faces ⊆
      X.faces \ (orderMinimalSpanningTree hwo X hXfin k).faces := by
  let _ := ord
  let _ := vertexLinearOrderOfSimplexOrder ord
  let TA := orderMinimalSpanningTree hwo A (hXfin.subset hAX) k
  let TX := orderMinimalSpanningTree hwo X hXfin k
  have hTA : IsOrderMinimalSpanningTree ord A k TA :=
    isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo A (hXfin.subset hAX) k
  have hTX : IsOrderMinimalSpanningTree ord X k TX :=
    isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo X hXfin k
  intro e ⟨heA, he_not_TA⟩
  refine ⟨hAX heA, ?_⟩
  have hpos : 1 ≤ e.card := Finset.card_pos.mpr (A.isRelLowerSet_faces heA).1
  by_cases hc1 : e.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
    exact (he_not_TA ((hTA.1.zero_simplices_eq v).mpr heA)).elim
  · by_cases hc2 : e.card = 2
    · let σ : A.Simplex 1 := ⟨e, ⟨heA, hc2⟩⟩
      obtain ⟨c, hz, _⟩ := hTA.1.existsUnique_treeChain_sub_mem_cycles (single σ 1)
      let zA : SimplicialChain A k 1 := single σ 1 - subcomplexChainIncl hTA.1.le k 1 c
      have hzA_ne : zA ≠ 0 := by
        intro hz0
        have hcoeff := congrFun (congrArg DFunLike.coe hz0) σ
        rw [Finsupp.sub_apply, Finsupp.zero_apply, single_eq_same,
          subcomplexChainIncl_apply_of_notMem hTA.1.le k c he_not_TA, sub_zero] at hcoeff
        exact one_ne_zero hcoeff
      have hls_zA : leadingSimplex ord hzA_ne = e := by
        by_contra hne
        have hnot_TA : leadingSimplex ord hzA_ne ∉ TA :=
          leadingSimplex_notMem_of_isOrderMinimalSpanningTree hTA hz hzA_ne
        obtain ⟨τ, hτ_supp, hτ_val⟩ := exists_mem_support_leadingSimplex hzA_ne
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hτ_supp
        by_cases hτσ : τ = σ
        · exact hne (hτ_val.symm.trans (congrArg Subtype.val hτσ))
        · rw [single_apply, ite_eq_right_iff.mpr (fun h ↦ (hτσ h.symm).elim),
            zero_sub, neg_ne_zero] at hτ_supp
          have hτ_TA : τ.1 ∈ TA :=
            (mem_subcomplexChainSubmodule_iff hTA.1.le).mp ⟨c, rfl⟩ τ hτ_supp
          exact hnot_TA (hτ_val ▸ hτ_TA)
      let zX : SimplicialChain X k 1 := subcomplexChainIncl hAX k 1 zA
      have hzX_ne : zX ≠ 0 := fun h ↦ hzA_ne (subcomplexChainIncl_injective hAX k 1
        (h.trans (map_zero _).symm))
      have hzX_cyc : zX ∈ cycleSubmodule X k 1 :=
        (subcomplexCycleIncl hAX k 1 ⟨zA, hz⟩).2
      have hls_eq : leadingSimplex ord hzX_ne = leadingSimplex ord hzA_ne := by
        apply @le_antisymm (Finset V) ord.toPartialOrder
        · obtain ⟨τ, hτ_supp, hτ_val⟩ := exists_mem_support_leadingSimplex hzX_ne
          rw [Finsupp.mem_support_iff] at hτ_supp
          by_cases hτA : τ.1 ∈ A
          · let τA : A.Simplex 1 := ⟨τ.1, ⟨hτA, τ.2.2⟩⟩
            have hτ_map : Simplex.mapOfLE hAX τA = τ := Subtype.ext rfl
            rw [← hτ_map, subcomplexChainIncl_apply_of_mem] at hτ_supp
            rw [← hτ_val]
            exact le_leadingSimplex_of_mem_support hzA_ne (Finsupp.mem_support_iff.mpr hτ_supp)
          · exact (hτ_supp (subcomplexChainIncl_apply_of_notMem hAX k zA hτA)).elim
        · obtain ⟨τA, hτA_supp, hτA_val⟩ := exists_mem_support_leadingSimplex hzA_ne
          rw [Finsupp.mem_support_iff] at hτA_supp
          have hτX_supp : Simplex.mapOfLE hAX τA ∈ zX.support := by
            rw [Finsupp.mem_support_iff, subcomplexChainIncl_apply_of_mem]
            exact hτA_supp
          rw [← hτA_val]
          exact le_leadingSimplex_of_mem_support hzX_ne hτX_supp
      have hnot_TX := leadingSimplex_notMem_of_isOrderMinimalSpanningTree hTX hzX_cyc hzX_ne
      rwa [hls_eq, hls_zA] at hnot_TX
    · intro heTX
      have hle2 :=
        (PreAbstractSimplicialComplex.skeleton_eq_self_iff.mp hTX.1.skeleton_one_eq) e heTX
      omega

/-- The family `T^q = orderMinimalSpanningTree hwo (X q)` associated to a filtration `X` of
finite simplicial complexes. -/
@[expose] def orderMinimalSpanningTreeCofiltration {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : SimplicialFiltration Q V)
    (hXfin : ∀ q : Q, (X q).faces.Finite) (k : Type u) [Ring k] [IsDomain k] :
    Q → PreAbstractSimplicialComplex V :=
  fun q ↦ orderMinimalSpanningTree hwo (X q) (hXfin q) k

/-- Theorem 4.8: For any filtration `X` of finite simplicial complexes over
an ordered simplicial complex and an integral domain `k`, `orderMinimalSpanningTreeCofiltration`
is a cofiltration of spanning trees of `X`. -/
theorem isCofiltrationOfSpanningTrees_orderMinimal {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : SimplicialFiltration Q V)
    (hXfin : ∀ q : Q, (X q).faces.Finite) (k : Type u) [Ring k] [IsDomain k] :
    let _ := vertexLinearOrderOfSimplexOrder ord
    IsCofiltrationOfSpanningTrees X k (orderMinimalSpanningTreeCofiltration hwo X hXfin k) := by
  let _ := vertexLinearOrderOfSimplexOrder ord
  refine ⟨fun q ↦ isHomologicalSpanningTree_orderMinimalSpanningTree hwo (X q) (hXfin q) k, ?_⟩
  intro q q' hqq'
  exact orderMinimalSpanningTree_diff_subset hwo (X.monotone hqq') (hXfin q') k

/-- Theorem 4.8: Existence of a cofiltration of spanning trees given an
explicit simplex well-order `hwo`. -/
theorem exists_cofiltrationOfSpanningTrees {ord : LinearOrder (Finset V)}
    (hwo : IsSimplicialWellOrder V ord) (X : SimplicialFiltration Q V)
    (hXfin : ∀ q : Q, (X q).faces.Finite) (k : Type u) [Ring k] [IsDomain k] :
    let _ := vertexLinearOrderOfSimplexOrder ord
    ∃ T : Q → PreAbstractSimplicialComplex V, IsCofiltrationOfSpanningTrees X k T :=
  ⟨orderMinimalSpanningTreeCofiltration hwo X hXfin k,
    isCofiltrationOfSpanningTrees_orderMinimal hwo X hXfin k⟩

/-- Theorem 1.2 / Theorem 4.8: Every `Q`-indexed
filtration `X` of finite simplicial complexes admits a cofiltration of spanning trees with respect
to any fixed vertex linear order `[LinearOrder V]` over any integral domain `k`. -/
theorem exists_cofiltrationOfSpanningTrees_of_finite [linV : LinearOrder V]
    (X : SimplicialFiltration Q V) (hXfin : ∀ q : Q, (X q).faces.Finite)
    (k : Type u) [Ring k] [IsDomain k] :
    ∃ T : Q → PreAbstractSimplicialComplex V, IsCofiltrationOfSpanningTrees X k T := by
  obtain ⟨ord, hwo⟩ := exists_graded_colex_wellOrder V
  let linOrd : LinearOrder V := vertexLinearOrderOfSimplexOrder ord
  have hT_ord := isCofiltrationOfSpanningTrees_orderMinimal hwo X hXfin k
  exact ⟨orderMinimalSpanningTreeCofiltration hwo X hXfin k,
    ⟨fun q ↦ (hT_ord.1 q).of_linearOrder linOrd linV, hT_ord.2⟩⟩

/-- Theorem 1.2 literal refutation: over any nontrivial ring `k`,
`counterexampleFiltration3x3` admits no `Q`-indexed filtration `T` of spanning trees (whether or
not it also satisfies the cofiltration complement inclusion). -/
theorem not_exists_filtration_and_cofiltration_counterexample3x3 (k : Type) [Ring k]
    [Nontrivial k] :
    ¬ ∃ T : SimplicialFiltration (Fin 3 × Fin 3) (Fin 4),
      IsFiltrationOfSpanningTrees counterexampleFiltration3x3 k T ∧
        IsCofiltrationOfSpanningTrees counterexampleFiltration3x3 k T :=
  fun ⟨T, hfil, _⟩ ↦ not_exists_filtrationOfSpanningTrees_counterexample3x3 k ⟨T, hfil⟩

end CofiltrationOfSpanningTrees

end Papers.arxiv_2312_00235
