module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Grimpen, Anastasios Stefanou,
   "Cofiltrations of spanning trees in multiparameter persistent homology", arXiv:2312.00235,
   https://arxiv.org/abs/2312.00235v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00235.SimplicialHomology

/-!
# Homological Spanning Trees, Edge Exchange, and Cycle Isomorphisms

This module formalizes Sections 3.1–3.3 (`\label{sect:span-trees}`, lines 276–399) and
Theorem 1.1 (lines 119–121) of Fritz Grimpen and Anastasios Stefanou, *Cofiltrations of spanning
trees in multiparameter persistent homology* (`arXiv:2312.00235v2`,
<https://arxiv.org/abs/2312.00235v2>).

## Main declarations

- **Homological spanning trees**:
  - `Papers.arxiv_2312_00235.IsHomologicalSpanningTree`: structure characterizing a spanning
    tree `T ≤ X` via `T_0 = X_0`, injectivity of `∂_1 : C_1(T; k) → C_0(T; k)`, and
    `B_0(T; k) = B_0(X; k)`.
  - `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.of_linearOrder`: invariance of
    `IsHomologicalSpanningTree` under changing the vertex `LinearOrder V`.
  - `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.skeleton_one_eq`: every homological
    spanning tree over a nontrivial ring is `1`-dimensional (`T.skeleton 1 = T`).
- **Graph-theoretic path chains and total unimodularity**:
  - `Papers.arxiv_2312_00235.TreeAdj`, `Papers.arxiv_2312_00235.TreeConnected`,
    `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.treeConnected_iff`: vertex adjacency,
    connectivity, and preservation of path components by spanning trees.
  - `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.coeff_mem_zero_one_neg_one_of_boundary_sub`
    : every `1`-chain `c` in a homological spanning tree whose boundary is `[v] - [u]` has all
    coefficients in `{0, 1, -1}`.
- **Edge exchange and homology isomorphism**:
  - `Papers.arxiv_2312_00235.edgeExchangeComplex`,
    `Papers.arxiv_2312_00235.IsEdgeExchangePair`: edge-exchange operation `T + σ - τ` and
    edge-exchange pairs.
  - `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.exists_edgeExchange`,
    `Papers.arxiv_2312_00235.IsHomologicalSpanningTree.edgeExchange`: existence of an
    edge-exchange partner `τ ∈ T_1` for every `σ ∈ X_1 \ T_1`, and admissibility of every edge
    `τ` in the support of the path chain `c` satisfying `∂_1 c = ∂_1 σ` over an integral domain `k`.
  - `Papers.arxiv_2312_00235.spanningTreeCycleIso`: `k`-linear isomorphism
    `Z_1(X; k) ≃ₗ[k] C_1(X; k) / C_1(T; k)`.
  - `Papers.arxiv_2312_00235.spanningTreeHomologyIsoOfDimOne`: `k`-linear isomorphism
    `H_1(X; k) ≃ₗ[k] C_1(X; k) / C_1(T; k)` when `X` is `1`-dimensional.

## Source correspondence

* `arXiv:2312.00235v2` (`stp.tex`, Sections 1 & 3.1–3.3):
  - Theorem 1.1 (lines 119–121): `spanningTreeHomologyIsoOfDimOne`.
  - Definition 3.1 (`\label{def:st}`, lines 291–300): `IsHomologicalSpanningTree`,
    `IsHomologicalSpanningTree.of_linearOrder`, `IsHomologicalSpanningTree.skeleton_one_eq`.
  - Remark 3.2 (lines 305–314): `IsHomologicalSpanningTree.treeConnected_iff`,
    `IsHomologicalSpanningTree.existsUnique_treeChain_sub_mem_cycles`.
  - Lemma 3.3 (`\label{lem:edge-exchange}`, lines 328–364):
    `IsHomologicalSpanningTree.exists_edgeExchange`, `IsHomologicalSpanningTree.edgeExchange`.
  - Definition 3.4 (lines 366–371): `edgeExchangeComplex`, `IsEdgeExchangePair`.
  - Proposition 3.5 (`\label{prop:st-main}`, lines 379–398): `spanningTreeCycleIso`.

## Formalization Notes

None (note: Lemma 3.3's proof on line 357 divides by `μ_0⁻¹` over a PID `k`; the statement holds
over any integral domain `k` via domain cancellation without inverting `μ_0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section SpanningTreeDef

variable {V : Type u} [LinearOrder V]

/-- A subcomplex `T ≤ X` is a homological spanning tree of `X` over `k` if:
1. `T` and `X` have the same `0`-simplices (`{v} ∈ T ↔ {v} ∈ X`);
2. the boundary map `∂_1 : C_1(T; k) → C_0(T; k)` is injective (`Z_1(T; k) = 0`);
3. `B_0(T; k)` and `B_0(X; k)` coincide inside `C_0(X; k)`. -/
structure IsHomologicalSpanningTree (X : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (T : PreAbstractSimplicialComplex V) : Prop where
  /-- `T` is a subcomplex of `X`. -/
  le : T ≤ X
  /-- `T` and `X` share all `0`-simplices. -/
  zero_simplices_eq : ∀ v : V, ({v} : Finset V) ∈ T ↔ ({v} : Finset V) ∈ X
  /-- The `1`-dimensional boundary operator `∂_1 : C_1(T; k) → C_0(T; k)` is injective. -/
  boundary_one_injective : Function.Injective (simplicialBoundary T k 0)
  /-- `B_0(T; k) = B_0(X; k)` inside `C_0(X; k)`. -/
  boundary_zero_range_eq :
    Submodule.map (subcomplexChainIncl le k 0) (boundarySubmodule T k 0) = boundarySubmodule X k 0

omit [LinearOrder V] in
/-- When `T ≤ X` has the same `0`-simplices as `X`, `subcomplexChainIncl hTX k 0` is bijective. -/
theorem subcomplexChainIncl_zero_bijective {T X : PreAbstractSimplicialComplex V}
    (hTX : T ≤ X) (h0 : ∀ v : V, ({v} : Finset V) ∈ T ↔ ({v} : Finset V) ∈ X)
    (k : Type v) [Semiring k] :
    Function.Bijective (subcomplexChainIncl hTX k 0) := by
  refine ⟨subcomplexChainIncl_injective hTX k 0, fun c ↦ ?_⟩
  refine (mem_subcomplexChainSubmodule_iff hTX).mpr fun σ _ ↦ ?_
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp σ.2.2
  have hvX : ({v} : Finset V) ∈ X := hv ▸ σ.2.1
  exact hv ▸ (h0 v).mpr hvX

/-- In a subcomplex `T` with injective `∂_1 : C_1(T; k) → C_0(T; k)` over a nontrivial ring `k`,
no face has cardinality `≥ 3`. -/
theorem card_le_two_of_boundary_one_injective {T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [Nontrivial k]
    (hinj : Function.Injective (simplicialBoundary T k 0))
    {σ : Finset V} (hσ : σ ∈ T) : σ.card ≤ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτσ, hτ3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ σ.card)
  let emb : Fin 3 ↪o V := τ.orderEmbOfFin hτ3
  let v0 : V := emb 0
  let v1 : V := emb 1
  let v2 : V := emb 2
  have hv01 : v0 < v1 := emb.strictMono (by decide)
  have hv12 : v1 < v2 := emb.strictMono (by decide)
  have hv02 : v0 < v2 := hv01.trans hv12
  have hmem : ∀ i : Fin 3, emb i ∈ σ := fun i ↦ hτσ (Finset.orderEmbOfFin_mem τ hτ3 i)
  have he01_mem : ({v0, v1} : Finset V) ∈ T :=
    T.isRelLowerSet_faces.mem_of_le hσ (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hmem _) (Finset.insert_nonempty _ _)
  have he12_mem : ({v1, v2} : Finset V) ∈ T :=
    T.isRelLowerSet_faces.mem_of_le hσ (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hmem _) (Finset.insert_nonempty _ _)
  have he02_mem : ({v0, v2} : Finset V) ∈ T :=
    T.isRelLowerSet_faces.mem_of_le hσ (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hmem _) (Finset.insert_nonempty _ _)
  let e01 : T.Simplex 1 := ⟨{v0, v1}, ⟨he01_mem, Finset.card_pair hv01.ne⟩⟩
  let e12 : T.Simplex 1 := ⟨{v1, v2}, ⟨he12_mem, Finset.card_pair hv12.ne⟩⟩
  let e02 : T.Simplex 1 := ⟨{v0, v2}, ⟨he02_mem, Finset.card_pair hv02.ne⟩⟩
  have hemb_pair : ∀ (a b : V) (hab : a < b) (e : T.Simplex 1), e.1 = {a, b} →
      Simplex.vertexEmbedding e 0 = a ∧ Simplex.vertexEmbedding e 1 = b := by
    intro a b hab e he
    have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
      (Simplex.vertexEmbedding e).strictMono (by decide)
    have h0m : Simplex.vertexEmbedding e 0 ∈ ({a, b} : Finset V) :=
      he ▸ Simplex.vertexEmbedding_mem e 0
    have h1m : Simplex.vertexEmbedding e 1 ∈ ({a, b} : Finset V) :=
      he ▸ Simplex.vertexEmbedding_mem e 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1 <;>
      simp_all [lt_asymm hab]
  obtain ⟨h01_0, h01_1⟩ := hemb_pair v0 v1 hv01 e01 rfl
  obtain ⟨h12_0, h12_1⟩ := hemb_pair v1 v2 hv12 e12 rfl
  obtain ⟨h02_0, h02_1⟩ := hemb_pair v0 v2 hv02 e02 rfl
  let z : SimplicialChain T k 1 := single e01 1 + single e12 1 - single e02 1
  have hz0 : simplicialBoundary T k 0 z = 0 := by
    simp only [z, map_sub, map_add, simplicialBoundary_zero_single]
    have hf01_0 : Simplex.face e01 0 = Simplex.face e12 1 :=
      Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_one_one_val, h01_1, h12_0])
    have hf01_1 : Simplex.face e01 1 = Simplex.face e02 1 :=
      Subtype.ext (by rw [Simplex.face_one_one_val, Simplex.face_one_one_val, h01_0, h02_0])
    have hf12_0 : Simplex.face e12 0 = Simplex.face e02 0 :=
      Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_zero_one_val, h12_1, h02_1])
    rw [hf01_0, hf01_1, hf12_0]
    abel
  have hz_eq : z = 0 := hinj (hz0.trans (map_zero _).symm)
  have hne01_12 : e01 ≠ e12 := fun h ↦ by
    have hv0_in : v0 ∈ ({v1, v2} : Finset V) := by
      have hval : ({v0, v1} : Finset V) = {v1, v2} := congrArg Subtype.val h
      rw [← hval]
      exact Finset.mem_insert_self v0 {v1}
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_in
    rcases hv0_in with hv | hv
    · exact hv01.ne hv
    · exact hv02.ne hv
  have hne01_02 : e01 ≠ e02 := fun h ↦ by
    have hv1_in : v1 ∈ ({v0, v2} : Finset V) := by
      have hval : ({v0, v1} : Finset V) = {v0, v2} := congrArg Subtype.val h
      rw [← hval]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
    rcases hv1_in with hv | hv
    · exact hv01.ne' hv
    · exact hv12.ne hv
  have hcoeff : z e01 = 1 := by
    simp [z, hne01_12.symm, hne01_02.symm]
  rw [hz_eq, Finsupp.zero_apply] at hcoeff
  exact zero_ne_one hcoeff

/-- Every homological spanning tree `T` over a nontrivial ring `k` equals its `1`-skeleton
(`T.skeleton 1 = T`). -/
theorem IsHomologicalSpanningTree.skeleton_one_eq {X T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [Nontrivial k] (hT : IsHomologicalSpanningTree X k T) :
    T.skeleton 1 = T :=
  PreAbstractSimplicialComplex.skeleton_eq_self_iff.mpr fun _ hσ ↦
    card_le_two_of_boundary_one_injective hT.boundary_one_injective hσ

/-- For every `1`-chain `c ∈ C_1(X; k)`, there exists a unique `1`-chain `c' ∈ C_1(T; k)` such
that `c - incl(c') ∈ Z_1(X; k)`. -/
theorem IsHomologicalSpanningTree.existsUnique_treeChain_sub_mem_cycles
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) (c : SimplicialChain X k 1) :
    ∃! c' : SimplicialChain T k 1,
      c - subcomplexChainIncl hT.le k 1 c' ∈ cycleSubmodule X k 1 := by
  have hb : simplicialBoundary X k 0 c ∈
      Submodule.map (subcomplexChainIncl hT.le k 0) (boundarySubmodule T k 0) := by
    rw [hT.boundary_zero_range_eq]
    exact ⟨c, rfl⟩
  obtain ⟨_, ⟨c', rfl⟩, hc'⟩ := hb
  refine ⟨c', ?_, ?_⟩
  · dsimp only
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub]
    have hcomm :
        simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c') =
          subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c') :=
      congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c'
    rw [hcomm, hc', sub_self]
  · intro c'' hc''
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub] at hc''
    have hcomm :
        simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c'') =
          subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c'') :=
      congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c''
    have heq0 : subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c'') =
        subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c') := by
      rw [← hcomm, hc', sub_eq_zero.mp hc'']
    exact hT.boundary_one_injective (subcomplexChainIncl_injective hT.le k 0 heq0)

end SpanningTreeDef

section OrderInvariance

private noncomputable def edgeOrientSwap {V : Type u} (inst₁ inst₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    SimplicialChain K k 1 →ₗ[k] SimplicialChain K k 1 := by
  classical
  exact Finsupp.linearCombination k fun e : K.Simplex 1 ↦
    if @LT.lt V inst₂.toLT (@Simplex.vertexEmbedding V inst₁ K 1 e 0)
        (@Simplex.vertexEmbedding V inst₁ K 1 e 1) then
      single e 1
    else
      -single e 1

private lemma edgeOrientSwap_involutive {V : Type u} (inst₁ inst₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    (edgeOrientSwap inst₁ inst₂ K k).comp (edgeOrientSwap inst₁ inst₂ K k) = LinearMap.id := by
  classical
  refine lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  by_cases hlt : @LT.lt V inst₂.toLT (@Simplex.vertexEmbedding V inst₁ K 1 e 0)
      (@Simplex.vertexEmbedding V inst₁ K 1 e 1) <;>
    simp [edgeOrientSwap, hlt]

private lemma boundary_zero_comp_edgeOrientSwap {V : Type u} (inst₁ inst₂ : LinearOrder V)
    (K : PreAbstractSimplicialComplex V) (k : Type v) [Ring k] :
    (@simplicialBoundary V inst₂ K k _ 0).comp (edgeOrientSwap inst₁ inst₂ K k) =
      @simplicialBoundary V inst₁ K k _ 0 := by
  classical
  refine lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, edgeOrientSwap,
    linearCombination_single, one_smul]
  let a := @Simplex.vertexEmbedding V inst₁ K 1 e 0
  let b := @Simplex.vertexEmbedding V inst₁ K 1 e 1
  have hab_ne : a ≠ b := by
    let _ : LinearOrder V := inst₁
    exact ((Simplex.vertexEmbedding e).strictMono (by decide : (0 : Fin 2) < 1)).ne
  have ha_mem : a ∈ e.1 := @Simplex.vertexEmbedding_mem V inst₁ K 1 e 0
  have hb_mem : b ∈ e.1 := @Simplex.vertexEmbedding_mem V inst₁ K 1 e 1
  have hemb₂ : ∀ {x y : V} (_ : @LT.lt V inst₂.toLT x y), x ∈ e.1 → y ∈ e.1 →
      @Simplex.vertexEmbedding V inst₂ K 1 e 0 = x ∧
        @Simplex.vertexEmbedding V inst₂ K 1 e 1 = y := by
    intro x y hxy hx hy
    let _ : LinearOrder V := inst₂
    have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
      (Simplex.vertexEmbedding e).strictMono (by decide)
    have heq : e.1 = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by simp [e.2.2, Finset.card_pair hxy.ne])).symm
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hm0 : Simplex.vertexEmbedding e 0 ∈ ({x, y} : Finset V) :=
      heq ▸ Simplex.vertexEmbedding_mem e 0
    have hm1 : Simplex.vertexEmbedding e 1 ∈ ({x, y} : Finset V) :=
      heq ▸ Simplex.vertexEmbedding_mem e 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
    rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;>
      simp_all [lt_asymm hxy]
  split_ifs with hab₂
  · obtain ⟨h0, h1⟩ := hemb₂ hab₂ ha_mem hb_mem
    rw [@simplicialBoundary_zero_single V inst₂ K k _ e 1,
      @simplicialBoundary_zero_single V inst₁ K k _ e 1]
    have hf0 : @Simplex.face V inst₂ K 0 e 0 = @Simplex.face V inst₁ K 0 e 0 := by
      apply Subtype.ext
      rw [@Simplex.face_zero_one_val V inst₂ K e, @Simplex.face_zero_one_val V inst₁ K e, h1]
    have hf1 : @Simplex.face V inst₂ K 0 e 1 = @Simplex.face V inst₁ K 0 e 1 := by
      apply Subtype.ext
      rw [@Simplex.face_one_one_val V inst₂ K e, @Simplex.face_one_one_val V inst₁ K e, h0]
    rw [hf0, hf1]
  · have hba₂ : @LT.lt V inst₂.toLT b a := by
      let _ : LinearOrder V := inst₂
      exact lt_of_le_of_ne (not_lt.mp hab₂) hab_ne.symm
    obtain ⟨h0, h1⟩ := hemb₂ hba₂ hb_mem ha_mem
    rw [map_neg, @simplicialBoundary_zero_single V inst₂ K k _ e 1,
      @simplicialBoundary_zero_single V inst₁ K k _ e 1]
    have hf0 : @Simplex.face V inst₂ K 0 e 0 = @Simplex.face V inst₁ K 0 e 1 := by
      apply Subtype.ext
      rw [@Simplex.face_zero_one_val V inst₂ K e, @Simplex.face_one_one_val V inst₁ K e, h1]
    have hf1 : @Simplex.face V inst₂ K 0 e 1 = @Simplex.face V inst₁ K 0 e 0 := by
      apply Subtype.ext
      rw [@Simplex.face_one_one_val V inst₂ K e, @Simplex.face_zero_one_val V inst₁ K e, h0]
    rw [hf0, hf1, neg_sub]

/-- Being a homological spanning tree is independent of the choice of vertex `LinearOrder V`. -/
theorem IsHomologicalSpanningTree.of_linearOrder {V : Type u} (inst₁ inst₂ : LinearOrder V)
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : @IsHomologicalSpanningTree V inst₁ X k _ T) :
    @IsHomologicalSpanningTree V inst₂ X k _ T := by
  obtain ⟨hTX, h0, hinj1, hB0_1⟩ := hT
  have hbijT : Function.Bijective (edgeOrientSwap inst₁ inst₂ T k) :=
    Function.bijective_iff_has_inverse.mpr ⟨edgeOrientSwap inst₁ inst₂ T k,
      fun x ↦ congrFun (congrArg DFunLike.coe (edgeOrientSwap_involutive inst₁ inst₂ T k)) x,
      fun x ↦ congrFun (congrArg DFunLike.coe (edgeOrientSwap_involutive inst₁ inst₂ T k)) x⟩
  have hbijX : Function.Bijective (edgeOrientSwap inst₁ inst₂ X k) :=
    Function.bijective_iff_has_inverse.mpr ⟨edgeOrientSwap inst₁ inst₂ X k,
      fun x ↦ congrFun (congrArg DFunLike.coe (edgeOrientSwap_involutive inst₁ inst₂ X k)) x,
      fun x ↦ congrFun (congrArg DFunLike.coe (edgeOrientSwap_involutive inst₁ inst₂ X k)) x⟩
  have hbdT := boundary_zero_comp_edgeOrientSwap inst₁ inst₂ T k
  have hbdX := boundary_zero_comp_edgeOrientSwap inst₁ inst₂ X k
  have hrange : ∀ (K : PreAbstractSimplicialComplex V),
      Function.Bijective (edgeOrientSwap inst₁ inst₂ K k) →
      (@simplicialBoundary V inst₂ K k _ 0).comp (edgeOrientSwap inst₁ inst₂ K k) =
        @simplicialBoundary V inst₁ K k _ 0 →
      @boundarySubmodule V inst₂ K k _ 0 = @boundarySubmodule V inst₁ K k _ 0 := by
    intro K hbij hbd
    rw [@boundarySubmodule_def V inst₂ K k _ 0, @boundarySubmodule_def V inst₁ K k _ 0]
    ext x
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨c2, rfl⟩
      obtain ⟨c1, rfl⟩ := hbij.2 c2
      have h := congrFun (congrArg DFunLike.coe hbd) c1
      exact ⟨c1, h.symm⟩
    · rintro ⟨c1, rfl⟩
      have h := congrFun (congrArg DFunLike.coe hbd) c1
      exact ⟨edgeOrientSwap inst₁ inst₂ K k c1, h⟩
  let _ : LinearOrder V := inst₂
  refine ⟨hTX, h0, ?_, ?_⟩
  · have hcomp_inj : Function.Injective
        ((@simplicialBoundary V inst₂ T k _ 0).comp (edgeOrientSwap inst₁ inst₂ T k)) := by
      rw [hbdT]
      exact hinj1
    exact Function.Injective.of_comp_right hcomp_inj hbijT.2
  · rw [hrange T hbijT hbdT, hrange X hbijX hbdX]
    exact hB0_1

end OrderInvariance

section PathChains

variable {V : Type u} [LinearOrder V]

/-- Symmetric adjacency relation of vertices in a simplicial complex `T`. -/
@[expose] def TreeAdj (T : PreAbstractSimplicialComplex V) (u v : V) : Prop :=
  u ≠ v ∧ ({u, v} : Finset V) ∈ T

/-- `TreeAdj` is symmetric. -/
lemma TreeAdj.symm {T : PreAbstractSimplicialComplex V} {u v : V} (h : TreeAdj T u v) :
    TreeAdj T v u :=
  ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩

/-- Path connectivity in `T` as the reflexive-transitive closure of `TreeAdj T`. -/
@[expose] def TreeConnected (T : PreAbstractSimplicialComplex V) (u v : V) : Prop :=
  Relation.ReflTransGen (TreeAdj T) u v

private noncomputable def compIndicator (T : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (u₀ : V) : SimplicialChain T k 0 →ₗ[k] k := by
  classical
  exact Finsupp.linearCombination k fun σ : T.Simplex 0 ↦
    if ∃ v ∈ σ.1, TreeConnected T u₀ v then (1 : k) else 0

private lemma compIndicator_comp_boundary (T : PreAbstractSimplicialComplex V)
    (k : Type v) [Ring k] (u₀ : V) :
    (compIndicator T k u₀).comp (simplicialBoundary T k 0) = 0 := by
  classical
  refine lhom_ext' fun e ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    simplicialBoundary_zero_single, map_sub, compIndicator, linearCombination_single,
    smul_eq_mul]
  let a := Simplex.vertexEmbedding e 0
  let b := Simplex.vertexEmbedding e 1
  have hab : a < b := (Simplex.vertexEmbedding e).strictMono (by decide)
  have heab : e.1 = {a, b} := by
    ext x
    rw [← Simplex.image_vertexEmbedding e, Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      fin_cases j <;> simp [a, b]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, Finset.mem_univ _, rfl⟩
      · exact ⟨1, Finset.mem_univ _, rfl⟩
  have hadj : TreeAdj T a b := ⟨hab.ne, heab ▸ e.2.1⟩
  have hiff : TreeConnected T u₀ b ↔ TreeConnected T u₀ a :=
    ⟨fun hb ↦ hb.trans (Relation.ReflTransGen.single hadj.symm),
     fun ha ↦ ha.trans (Relation.ReflTransGen.single hadj)⟩
  have hf0 : (Simplex.face e 0).1 = {b} := by
    rw [Simplex.face_val, heab]
    exact Finset.erase_insert (Finset.mem_singleton.not.mpr hab.ne)
  have hf1 : (Simplex.face e 1).1 = {a} := by
    rw [Simplex.face_val, heab, Finset.pair_comm]
    exact Finset.erase_insert (Finset.mem_singleton.not.mpr hab.ne.symm)
  have hex0 : (∃ v ∈ (Simplex.face e 0).1, TreeConnected T u₀ v) ↔ TreeConnected T u₀ b := by
    rw [hf0]
    simp
  have hex1 : (∃ v ∈ (Simplex.face e 1).1, TreeConnected T u₀ v) ↔ TreeConnected T u₀ a := by
    rw [hf1]
    simp
  simp only [hex0, hex1, hiff, sub_self]

/-- If `∂_0 c = μ • (single {v} 1 - single {u} 1)` with `μ ≠ 0` in `T` over an integral domain `k`,
then `u` and `v` lie in the same connected component of `T`. -/
theorem treeConnected_of_boundary_zero_eq_smul_sub {T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [IsDomain k] {c : SimplicialChain T k 1} {μ : k} (hμ : μ ≠ 0)
    {u₀ v₀ : V} (hu : ({u₀} : Finset V) ∈ T) (hv : ({v₀} : Finset V) ∈ T)
    (hb : simplicialBoundary T k 0 c =
      μ • (single ⟨{v₀}, ⟨hv, Finset.card_singleton v₀⟩⟩ 1 -
        single ⟨{u₀}, ⟨hu, Finset.card_singleton u₀⟩⟩ 1)) :
    TreeConnected T u₀ v₀ := by
  classical
  have h0 : compIndicator T k u₀ (simplicialBoundary T k 0 c) = 0 :=
    congrFun (congrArg DFunLike.coe (compIndicator_comp_boundary T k u₀)) c
  rw [hb, map_smul, map_sub, smul_eq_mul, mul_eq_zero] at h0
  rcases h0 with rfl | hsub
  · exact (hμ rfl).elim
  · have hu_eval : compIndicator T k u₀
        (single ⟨{u₀}, ⟨hu, Finset.card_singleton u₀⟩⟩ 1) = 1 := by
      have hex : ∃ w ∈ ({u₀} : Finset V), TreeConnected T u₀ w :=
        ⟨u₀, Finset.mem_singleton_self u₀, Relation.ReflTransGen.refl⟩
      simp only [compIndicator, linearCombination_single, smul_eq_mul, hex, ↓reduceIte, mul_one]
    rw [hu_eval, sub_eq_zero] at hsub
    simp only [compIndicator, linearCombination_single, smul_eq_mul] at hsub
    split_ifs at hsub with hex
    · obtain ⟨w, hw, hconn⟩ := hex
      rw [Finset.mem_singleton] at hw
      exact hw ▸ hconn
    · simp at hsub

/-- If `∂_0 c = single {v} 1 - single {u} 1` in `T` over a nontrivial ring `k`, then `u` and `v`
lie in the same connected component of `T`. -/
theorem treeConnected_of_boundary_zero_eq_sub {T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [Nontrivial k] {c : SimplicialChain T k 1}
    {u₀ v₀ : V} (hu : ({u₀} : Finset V) ∈ T) (hv : ({v₀} : Finset V) ∈ T)
    (hb : simplicialBoundary T k 0 c =
      single ⟨{v₀}, ⟨hv, Finset.card_singleton v₀⟩⟩ 1 -
        single ⟨{u₀}, ⟨hu, Finset.card_singleton u₀⟩⟩ 1) :
    TreeConnected T u₀ v₀ := by
  classical
  have h0 : compIndicator T k u₀ (simplicialBoundary T k 0 c) = 0 :=
    congrFun (congrArg DFunLike.coe (compIndicator_comp_boundary T k u₀)) c
  rw [hb, map_sub] at h0
  have hu_eval : compIndicator T k u₀
      (single ⟨{u₀}, ⟨hu, Finset.card_singleton u₀⟩⟩ 1) = 1 := by
    have hex : ∃ w ∈ ({u₀} : Finset V), TreeConnected T u₀ w :=
      ⟨u₀, Finset.mem_singleton_self u₀, Relation.ReflTransGen.refl⟩
    simp only [compIndicator, linearCombination_single, smul_eq_mul, hex, ↓reduceIte, mul_one]
  rw [hu_eval, sub_eq_zero] at h0
  simp only [compIndicator, linearCombination_single, smul_eq_mul] at h0
  split_ifs at h0 with hex
  · obtain ⟨w, hw, hconn⟩ := hex
    rw [Finset.mem_singleton] at hw
    exact hw ▸ hconn
  · simp at h0

private def orientedEdgeChain (T : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    {a b : V} (h : TreeAdj T a b) : SimplicialChain T k 1 :=
  let e : T.Simplex 1 := ⟨{a, b}, ⟨h.2, Finset.card_pair h.1⟩⟩
  if a < b then single e 1 else -single e 1

private lemma orientedEdgeChain_coeff {T : PreAbstractSimplicialComplex V} (k : Type v) [Ring k]
    {a b : V} (h : TreeAdj T a b) (τ : T.Simplex 1) :
    orientedEdgeChain T k h τ = 0 ∨ orientedEdgeChain T k h τ = 1 ∨
      orientedEdgeChain T k h τ = -1 := by
  dsimp [orientedEdgeChain]
  split_ifs
  · by_cases he : (⟨{a, b}, ⟨h.2, Finset.card_pair h.1⟩⟩ : T.Simplex 1) = τ <;>
      simp [he]
  · by_cases he : (⟨{a, b}, ⟨h.2, Finset.card_pair h.1⟩⟩ : T.Simplex 1) = τ <;>
      simp [he]

private lemma orientedEdgeChain_support_subset {T : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {a b : V} (h : TreeAdj T a b) (τ : T.Simplex 1)
    (hne : orientedEdgeChain T k h τ ≠ 0) : τ.1 = {a, b} := by
  dsimp [orientedEdgeChain] at hne
  split_ifs at hne with hlt
  · rw [single_apply] at hne
    split_ifs at hne with heq
    · exact congrArg Subtype.val heq.symm
    · exact (hne rfl).elim
  · rw [Finsupp.neg_apply, single_apply] at hne
    split_ifs at hne with heq
    · exact congrArg Subtype.val heq.symm
    · simp at hne

private lemma boundary_orientedEdgeChain {T : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {a b : V} (h : TreeAdj T a b) :
    simplicialBoundary T k 0 (orientedEdgeChain T k h) =
      single ⟨{b}, ⟨T.singleton_mem_of_mem h.2
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Finset.card_singleton b⟩⟩ 1 -
      single ⟨{a}, ⟨T.singleton_mem_of_mem h.2
        (Finset.mem_insert_self a {b}), Finset.card_singleton a⟩⟩ 1 := by
  dsimp [orientedEdgeChain]
  let e : T.Simplex 1 := ⟨{a, b}, ⟨h.2, Finset.card_pair h.1⟩⟩
  have hemb_pair : ∀ (x y : V) (hxy : x < y) (hset : ({a, b} : Finset V) = {x, y}),
      Simplex.vertexEmbedding e 0 = x ∧ Simplex.vertexEmbedding e 1 = y := by
    intro x y hxy hset
    have h01 : Simplex.vertexEmbedding e 0 < Simplex.vertexEmbedding e 1 :=
      (Simplex.vertexEmbedding e).strictMono (by decide)
    have h0m : Simplex.vertexEmbedding e 0 ∈ ({x, y} : Finset V) :=
      hset ▸ Simplex.vertexEmbedding_mem e 0
    have h1m : Simplex.vertexEmbedding e 1 ∈ ({x, y} : Finset V) :=
      hset ▸ Simplex.vertexEmbedding_mem e 1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1
    · rw [h0, h1] at h01
      exact (lt_irrefl _ h01).elim
    · exact ⟨h0, h1⟩
    · rw [h0, h1] at h01
      exact (lt_irrefl _ (h01.trans hxy)).elim
    · rw [h0, h1] at h01
      exact (lt_irrefl _ h01).elim
  split_ifs with hlt
  · rw [simplicialBoundary_zero_single]
    obtain ⟨he0, he1⟩ := hemb_pair a b hlt rfl
    have hf0 : Simplex.face e 0 =
        ⟨{b}, ⟨T.singleton_mem_of_mem h.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Finset.card_singleton b⟩⟩ := by
      apply Subtype.ext
      change ({a, b} : Finset V).erase (Simplex.vertexEmbedding e 0) = {b}
      rw [he0]
      exact Finset.erase_insert (Finset.mem_singleton.not.mpr h.1)
    have hf1 : Simplex.face e 1 =
        ⟨{a}, ⟨T.singleton_mem_of_mem h.2
          (Finset.mem_insert_self a {b}), Finset.card_singleton a⟩⟩ := by
      apply Subtype.ext
      change ({a, b} : Finset V).erase (Simplex.vertexEmbedding e 1) = {a}
      rw [he1, Finset.pair_comm]
      exact Finset.erase_insert (Finset.mem_singleton.not.mpr h.1.symm)
    rw [hf0, hf1]
  · rw [map_neg, simplicialBoundary_zero_single]
    have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) h.1.symm
    obtain ⟨he0, he1⟩ := hemb_pair b a hba (Finset.pair_comm a b)
    have hf0 : Simplex.face e 0 =
        ⟨{a}, ⟨T.singleton_mem_of_mem h.2
          (Finset.mem_insert_self a {b}), Finset.card_singleton a⟩⟩ := by
      apply Subtype.ext
      change ({a, b} : Finset V).erase (Simplex.vertexEmbedding e 0) = {a}
      rw [he0, Finset.pair_comm]
      exact Finset.erase_insert (Finset.mem_singleton.not.mpr h.1.symm)
    have hf1 : Simplex.face e 1 =
        ⟨{b}, ⟨T.singleton_mem_of_mem h.2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Finset.card_singleton b⟩⟩ := by
      apply Subtype.ext
      change ({a, b} : Finset V).erase (Simplex.vertexEmbedding e 1) = {b}
      rw [he1]
      exact Finset.erase_insert (Finset.mem_singleton.not.mpr h.1)
    rw [hf0, hf1, neg_sub]

/-- Every pair of path-connected vertices in `T` is joined by a simple `1`-chain in `T` with all
coefficients in `{0, 1, -1}`. -/
lemma exists_simple_path_chain {T : PreAbstractSimplicialComplex V}
    (k : Type v) [Ring k] {u v : V} (hconn : TreeConnected T u v) :
    ∃ p : SimplicialChain T k 1,
      (∀ hb : ({v} : Finset V) ∈ T, ∀ ha : ({u} : Finset V) ∈ T,
        simplicialBoundary T k 0 p =
          single ⟨{v}, ⟨hb, Finset.card_singleton v⟩⟩ 1 -
            single ⟨{u}, ⟨ha, Finset.card_singleton u⟩⟩ 1) ∧
      ∀ τ : T.Simplex 1, p τ = 0 ∨ p τ = 1 ∨ p τ = -1 := by
  classical
  have hwalk : ∀ (n : ℕ) (L : List V) (a b : V),
      L.length = n → L.head? = some a → L.getLast? = some b → L.IsChain (TreeAdj T) →
      ∃ p : SimplicialChain T k 1,
        (∀ hb : ({b} : Finset V) ∈ T, ∀ ha : ({a} : Finset V) ∈ T,
          simplicialBoundary T k 0 p =
            single ⟨{b}, ⟨hb, Finset.card_singleton b⟩⟩ 1 -
              single ⟨{a}, ⟨ha, Finset.card_singleton a⟩⟩ 1) ∧
        (∀ τ : T.Simplex 1, p τ ≠ 0 → ∀ z ∈ τ.1, z ∈ L) ∧
        ∀ τ : T.Simplex 1, p τ = 0 ∨ p τ = 1 ∨ p τ = -1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro L a b hlen hhead hlast hchain
      cases L with
      | nil => simp at hhead
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases xs with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hlast
          refine ⟨0, fun hb ha ↦ ?_, fun _ hne ↦ (hne rfl).elim, fun _ ↦ Or.inl rfl⟩
          have hsub : (⟨{x}, ⟨hb, Finset.card_singleton x⟩⟩ : T.Simplex 0) =
              ⟨{x}, ⟨ha, Finset.card_singleton x⟩⟩ := rfl
          simp [hsub]
        | cons y ys =>
          let L' := x :: y :: ys
          have hne_nil : L' ≠ [] := List.cons_ne_nil _ _
          have hlast_eq : L'.getLast hne_nil = b := by
            rw [← Option.some_inj, ← List.getLast?_eq_some_getLast hne_nil]
            exact hlast
          let M := L'.dropLast
          have hM_ne : M ≠ [] := by
            intro hM
            have hdecomp := List.dropLast_append_getLast hne_nil
            have hlen_app := congrArg List.length hdecomp
            simp [M, hM, L'] at hlen_app
          have hM_head : M.head? = some x := by
            have hdecomp := List.dropLast_append_getLast hne_nil
            have hhead_app := congrArg List.head? hdecomp
            rw [List.head?_append_of_ne_nil _ hM_ne] at hhead_app
            exact hhead_app.trans (by simp [L'])
          let w := M.getLast hM_ne
          have hM_last : M.getLast? = some w := List.getLast?_eq_some_getLast hM_ne
          have hM_chain : M.IsChain (TreeAdj T) := hchain.prefix (List.dropLast_prefix L')
          have hwb : TreeAdj T w b := by
            have hdecomp : x :: y :: ys = M ++ [b] := by
              rw [← hlast_eq]
              exact (List.dropLast_append_getLast hne_nil).symm
            have hM_decomp := List.dropLast_append_getLast hM_ne
            rw [hdecomp, ← hM_decomp, List.append_assoc] at hchain
            have hpair := hchain.suffix (List.suffix_append_of_suffix List.suffix_rfl)
            exact (List.isChain_cons_cons.mp hpair).1
          have hM_len : M.length < n := by
            have hdecomp : x :: y :: ys = M ++ [b] := by
              rw [← hlast_eq]
              exact (List.dropLast_append_getLast hne_nil).symm
            have hlen' := congrArg List.length hdecomp
            simp at hlen' hlen
            omega
          by_cases hbw : b ∈ M
          · obtain ⟨M₁, M₂, hM_eq⟩ := List.append_of_mem hbw
            let P := M₁ ++ [b]
            have hP_head : P.head? = some x := by
              rw [hM_eq] at hM_head
              cases M₁ with
              | nil =>
                simp only [P, List.nil_append, List.head?_cons] at hM_head ⊢
                exact hM_head
              | cons z zs =>
                simp only [P, List.cons_append, List.head?_cons] at hM_head ⊢
                exact hM_head
            have hP_last : P.getLast? = some b := by simp [P]
            have hP_chain : P.IsChain (TreeAdj T) := by
              rw [hM_eq] at hM_chain
              have hpref : P <+: (M₁ ++ b :: M₂) := by
                simp [P]
              exact hM_chain.prefix hpref
            have hP_len : P.length < n := by
              rw [hM_eq] at hM_len
              simp [P] at hM_len ⊢
              omega
            obtain ⟨p, hp1, hp2, hp3⟩ := ih P.length hP_len P x b rfl hP_head hP_last hP_chain
            refine ⟨p, hp1, fun τ hne z hz ↦ ?_, hp3⟩
            have hzP : z ∈ P := hp2 τ hne z hz
            have hdecomp : x :: y :: ys = (M₁ ++ b :: M₂) ++ [b] := by
              rw [← hM_eq, ← hlast_eq]
              exact (List.dropLast_append_getLast hne_nil).symm
            rw [hdecomp]
            simp only [P, List.mem_append, List.mem_cons] at hzP ⊢
            rcases hzP with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
          · obtain ⟨p₀, hp₀_bd, hp₀_supp, hp₀_coeff⟩ :=
              ih M.length hM_len M x w rfl hM_head hM_last hM_chain
            let e_wb := orientedEdgeChain T k hwb
            refine ⟨p₀ + e_wb, ?_, ?_, ?_⟩
            · intro hb hx
              have hw : ({w} : Finset V) ∈ T :=
                T.singleton_mem_of_mem hwb.2 (Finset.mem_insert_self w {b})
              rw [map_add, hp₀_bd hw hx, boundary_orientedEdgeChain k hwb]
              abel
            · intro τ hne z hz
              have hdecomp : x :: y :: ys = M ++ [b] := by
                rw [← hlast_eq]
                exact (List.dropLast_append_getLast hne_nil).symm
              rw [hdecomp, List.mem_append, List.mem_singleton]
              by_cases hτ_wb : e_wb τ ≠ 0
              · have hτ_eq := orientedEdgeChain_support_subset k hwb τ hτ_wb
                rw [hτ_eq, Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Or.inl (List.getLast_mem hM_ne)
                · exact Or.inr rfl
              · push Not at hτ_wb
                rw [Finsupp.add_apply, hτ_wb, add_zero] at hne
                exact Or.inl (hp₀_supp τ hne z hz)
            · intro τ
              rw [Finsupp.add_apply]
              by_cases hτ_wb : e_wb τ = 0
              · rw [hτ_wb, add_zero]
                exact hp₀_coeff τ
              · have hτ_eq : τ.1 = {w, b} := orientedEdgeChain_support_subset k hwb τ hτ_wb
                have hp₀_zero : p₀ τ = 0 := by
                  by_contra hp₀_ne
                  have hb_in_M : b ∈ M := hp₀_supp τ hp₀_ne b
                    (hτ_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
                  exact hbw hb_in_M
                rw [hp₀_zero, zero_add]
                exact orientedEdgeChain_coeff k hwb τ
  have hex_list : ∃ L : List V, L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain (TreeAdj T) := by
    induction hconn with
    | refl => exact ⟨[u], rfl, rfl, List.isChain_singleton _⟩
    | @tail y z _ hyz ih_list =>
      obtain ⟨L, hhead, hlast, hchain⟩ := ih_list
      have hL_ne : L ≠ [] := by intro h; simp [h] at hhead
      refine ⟨L ++ [z], ?_, by simp, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hL_ne]
        exact hhead
      · refine hchain.append (List.isChain_singleton z) ?_
        intro a ha b hb
        rw [hlast, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        exact hyz
  obtain ⟨L, hhead, hlast, hchain⟩ := hex_list
  obtain ⟨p, hp_bd, _, hp_coeff⟩ := hwalk L.length L u v rfl hhead hlast hchain
  exact ⟨p, hp_bd, hp_coeff⟩

/-- In a homological spanning tree `T`, any `1`-chain `c` whose boundary is `[v] - [u]` has all
coefficients in `{0, 1, -1}`. -/
theorem IsHomologicalSpanningTree.coeff_mem_zero_one_neg_one_of_boundary_sub
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k] [Nontrivial k]
    (hT : IsHomologicalSpanningTree X k T) {c : SimplicialChain T k 1}
    {u₀ v₀ : V} (hu : ({u₀} : Finset V) ∈ T) (hv : ({v₀} : Finset V) ∈ T)
    (hb : simplicialBoundary T k 0 c =
      single ⟨{v₀}, ⟨hv, Finset.card_singleton v₀⟩⟩ 1 -
        single ⟨{u₀}, ⟨hu, Finset.card_singleton u₀⟩⟩ 1)
    (τ : T.Simplex 1) : c τ = 0 ∨ c τ = 1 ∨ c τ = -1 := by
  have hconn := treeConnected_of_boundary_zero_eq_sub hu hv hb
  obtain ⟨p, hp_bd, hp_coeff⟩ := exists_simple_path_chain k hconn
  have hcp : c = p := hT.boundary_one_injective (hb.trans (hp_bd hv hu).symm)
  rw [hcp]
  exact hp_coeff τ

/-- Two vertices `{u₀}, {v₀} ∈ X` lie in the same path component of a homological spanning tree `T`
over a nontrivial ring `k` if and only if they lie in the same path component of `X`. -/
theorem IsHomologicalSpanningTree.treeConnected_iff
    {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k] [Nontrivial k]
    (hT : IsHomologicalSpanningTree X k T) {u₀ v₀ : V}
    (huX : ({u₀} : Finset V) ∈ X) (hvX : ({v₀} : Finset V) ∈ X) :
    TreeConnected T u₀ v₀ ↔ TreeConnected X u₀ v₀ := by
  have hmono : ∀ {a b : V}, TreeConnected T a b → TreeConnected X a b := by
    intro a b hconn
    induction hconn with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact ih.trans (Relation.ReflTransGen.single ⟨hadj.1, hT.le hadj.2⟩)
  constructor
  · exact hmono
  · intro hconnX
    obtain ⟨pX, hpX_bd, _⟩ := exists_simple_path_chain k hconnX
    obtain ⟨cT, hcT, _⟩ := hT.existsUnique_treeChain_sub_mem_cycles pX
    rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hcT
    have hcomm := congrFun (congrArg DFunLike.coe
      (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) cT
    simp only [LinearMap.comp_apply] at hcomm
    have huT : ({u₀} : Finset V) ∈ T := (hT.zero_simplices_eq u₀).mpr huX
    have hvT : ({v₀} : Finset V) ∈ T := (hT.zero_simplices_eq v₀).mpr hvX
    have hbdT : simplicialBoundary T k 0 cT =
        single ⟨{v₀}, ⟨hvT, Finset.card_singleton v₀⟩⟩ 1 -
          single ⟨{u₀}, ⟨huT, Finset.card_singleton u₀⟩⟩ 1 := by
      apply subcomplexChainIncl_injective hT.le k 0
      rw [← hcomm, ← hcT, hpX_bd hvX huX, map_sub, subcomplexChainIncl_single,
        subcomplexChainIncl_single]
      rfl
    exact treeConnected_of_boundary_zero_eq_sub huT hvT hbdT

end PathChains

section EdgeExchangeAndCycleIso

variable {V : Type u} [LinearOrder V]

/-- Downward-closed subcomplex `T + σ - τ` obtained by removing `τ` from `T` and adjoining `σ`.
When `T` is `1`-dimensional and `σ` is an edge whose endpoints lie in `T`, its faces are precisely
`(T.faces \ {τ}) ∪ {σ}`. -/
@[expose] def edgeExchangeComplex (T : PreAbstractSimplicialComplex V) (σ τ : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {η : Finset V | η.Nonempty ∧ ∃ ρ ∈ (T.faces \ {τ}) ∪ {σ}, η ⊆ ρ}
  isRelLowerSet_faces := by
    intro ρ ⟨hρ_ne, ξ, hξ, hρξ⟩
    exact ⟨hρ_ne, fun η hηρ hη_ne ↦ ⟨hη_ne, ξ, hξ, hηρ.trans hρξ⟩⟩

omit [LinearOrder V] in
/-- When `T` is `1`-dimensional (`T.skeleton 1 = T`), `τ.card = 2`, `σ.card = 2`, and the
vertices of `σ` belong to `T`, the faces of `edgeExchangeComplex T σ τ` are exactly
`(T.faces \ {τ}) ∪ {σ}`. -/
theorem mem_edgeExchangeComplex_iff {T : PreAbstractSimplicialComplex V}
    (hT1 : T.skeleton 1 = T) {σ τ : Finset V} (hσ2 : σ.card = 2) (hτ2 : τ.card = 2)
    (hσ0 : ∀ v ∈ σ, ({v} : Finset V) ∈ T) {η : Finset V} :
    η ∈ edgeExchangeComplex T σ τ ↔ (η ∈ T ∧ η ≠ τ) ∨ η = σ := by
  constructor
  · rintro ⟨hη_ne, ξ, hξ, hηξ⟩
    rcases hξ with ⟨hξT, hξ_ne⟩ | (hξσ : ξ = σ)
    · refine Or.inl ⟨T.isRelLowerSet_faces.mem_of_le hξT hηξ hη_ne, fun hητ ↦ ?_⟩
      subst hητ
      have hle2 : ξ.card ≤ 2 := (PreAbstractSimplicialComplex.skeleton_eq_self_iff.mp hT1) ξ hξT
      have heq : η = ξ := Finset.eq_of_subset_of_card_le hηξ (by omega)
      exact hξ_ne heq.symm
    · rw [hξσ] at hηξ
      have hle : η.card ≤ 2 := (Finset.card_le_card hηξ).trans hσ2.le
      have hpos : 1 ≤ η.card := Finset.card_pos.mpr hη_ne
      by_cases hcard2 : η.card = 2
      · exact Or.inr (Finset.eq_of_subset_of_card_le hηξ (by omega))
      · have hcard1 : η.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard1
        rw [hv] at hηξ ⊢
        have hvσ : v ∈ σ := Finset.singleton_subset_iff.mp hηξ
        refine Or.inl ⟨hσ0 v hvσ, fun heq ↦ ?_⟩
        have hc := congrArg Finset.card heq
        simp [hτ2] at hc
  · intro h
    rcases h with ⟨hηT, hη_ne⟩ | rfl
    · exact ⟨(T.isRelLowerSet_faces hηT).1, η, Or.inl ⟨hηT, hη_ne⟩, Finset.Subset.rfl⟩
    · exact ⟨Finset.card_pos.mp (by omega), _, Or.inr rfl, Finset.Subset.rfl⟩

omit [LinearOrder V] in
/-- `edgeExchangeComplex T σ τ ≤ X` whenever `T ≤ X` and `σ ∈ X`. -/
theorem edgeExchangeComplex_le {T X : PreAbstractSimplicialComplex V} (hTX : T ≤ X)
    {σ τ : Finset V} (hσX : σ ∈ X) : edgeExchangeComplex T σ τ ≤ X := by
  intro η ⟨hη_ne, ξ, hξ, hηξ⟩
  rcases hξ with ⟨hξT, _⟩ | rfl
  · exact X.isRelLowerSet_faces.mem_of_le (hTX hξT) hηξ hη_ne
  · exact X.isRelLowerSet_faces.mem_of_le hσX hηξ hη_ne

/-- A pair `(σ, τ)` of edges is an edge-exchange pair of `T` in `X` over `k` if `σ ∈ X_1 \ T_1`,
`τ ∈ T_1`, and `T + σ - τ` is a homological spanning tree of `X`. -/
@[expose] def IsEdgeExchangePair (X : PreAbstractSimplicialComplex V) (k : Type v) [Ring k]
    (T : PreAbstractSimplicialComplex V) (σ τ : Finset V) : Prop :=
  σ ∈ X ∧ σ.card = 2 ∧ σ ∉ T ∧ τ ∈ T ∧ τ.card = 2 ∧
    IsHomologicalSpanningTree X k (edgeExchangeComplex T σ τ)

/-- Let `T` be a homological spanning tree of `X` over an integral domain `k`, `σ : X.Simplex 1`
with `σ.1 ∉ T`, and `c : SimplicialChain T k 1` with `incl(∂_1 c) = ∂_1(single σ 1)`. Then for
every edge `τ ∈ c.support`, `T + σ - τ` is a homological spanning tree of `X` (so `(σ.1, τ.1)` is
an edge-exchange pair). -/
theorem IsHomologicalSpanningTree.edgeExchange {X T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [IsDomain k]
    (hT : IsHomologicalSpanningTree X k T) (σ : X.Simplex 1) (hσT : σ.1 ∉ T)
    (c : SimplicialChain T k 1)
    (hc : subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c) =
      simplicialBoundary X k 0 (single σ 1))
    {τ : T.Simplex 1} (hτ : τ ∈ c.support) :
    IsHomologicalSpanningTree X k (edgeExchangeComplex T σ.1 τ.1) := by
  let u₀ := Simplex.vertexEmbedding σ 0
  let v₀ := Simplex.vertexEmbedding σ 1
  have hu₀X : ({u₀} : Finset V) ∈ X :=
    X.singleton_mem_of_mem σ.2.1 (Simplex.vertexEmbedding_mem σ 0)
  have hv₀X : ({v₀} : Finset V) ∈ X :=
    X.singleton_mem_of_mem σ.2.1 (Simplex.vertexEmbedding_mem σ 1)
  have hu₀T : ({u₀} : Finset V) ∈ T := (hT.zero_simplices_eq u₀).mpr hu₀X
  have hv₀T : ({v₀} : Finset V) ∈ T := (hT.zero_simplices_eq v₀).mpr hv₀X
  have hσ_pair : σ.1 = {u₀, v₀} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hlt : u₀ < v₀ := (Simplex.vertexEmbedding σ).strictMono (by decide)
      by_contra hnot
      push Not at hnot
      have hsub3 : ({u₀, v₀, x} : Finset V) ⊆ σ.1 := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact Simplex.vertexEmbedding_mem σ 0
        · exact Simplex.vertexEmbedding_mem σ 1
        · exact hx
      have hc3 : ({u₀, v₀, x} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hnot.2)]
        simp [hlt.ne, Ne.symm hnot.1]
      have := (Finset.card_le_card hsub3).trans σ.2.2.le
      omega
    · rw [σ.2.2, Finset.card_pair ((Simplex.vertexEmbedding σ).strictMono (by decide)).ne]
  have hbT : simplicialBoundary T k 0 c =
      single ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ 1 -
        single ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ 1 := by
    apply subcomplexChainIncl_injective hT.le k 0
    rw [hc, simplicialBoundary_zero_single, map_sub, subcomplexChainIncl_single,
      subcomplexChainIncl_single]
    have hlt : u₀ < v₀ := (Simplex.vertexEmbedding σ).strictMono (by decide)
    have hf0 : Simplex.mapOfLE hT.le ⟨{v₀}, ⟨hv₀T, Finset.card_singleton v₀⟩⟩ =
        Simplex.face σ 0 := by
      apply Subtype.ext
      change ({v₀} : Finset V) = σ.1.erase u₀
      rw [hσ_pair]
      exact (Finset.erase_insert (Finset.mem_singleton.not.mpr hlt.ne)).symm
    have hf1 : Simplex.mapOfLE hT.le ⟨{u₀}, ⟨hu₀T, Finset.card_singleton u₀⟩⟩ =
        Simplex.face σ 1 := by
      apply Subtype.ext
      change ({u₀} : Finset V) = σ.1.erase v₀
      rw [hσ_pair, Finset.pair_comm]
      exact (Finset.erase_insert (Finset.mem_singleton.not.mpr hlt.ne.symm)).symm
    rw [hf0, hf1]
  have hcoeff_or := hT.coeff_mem_zero_one_neg_one_of_boundary_sub hu₀T hv₀T hbT τ
  have hτ_ne : c τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
  have hε_unit : c τ * c τ = 1 := by
    rcases hcoeff_or with h0 | h1 | hm1
    · exact (hτ_ne h0).elim
    · rw [h1, mul_one]
    · rw [hm1, neg_mul_neg, mul_one]
  let T' := edgeExchangeComplex T σ.1 τ.1
  have hT1 : T.skeleton 1 = T := hT.skeleton_one_eq
  have hσ0 : ∀ v ∈ σ.1, ({v} : Finset V) ∈ T := fun v hv ↦
    (hT.zero_simplices_eq v).mpr (X.singleton_mem_of_mem σ.2.1 hv)
  have hmemT' : ∀ {η : Finset V}, η ∈ T' ↔ (η ∈ T ∧ η ≠ τ.1) ∨ η = σ.1 :=
    fun {_} ↦ mem_edgeExchangeComplex_iff hT1 σ.2.2 τ.2.2 hσ0
  have hT'X : T' ≤ X := edgeExchangeComplex_le hT.le σ.2.1
  have h0T' : ∀ v : V, ({v} : Finset V) ∈ T' ↔ ({v} : Finset V) ∈ X := by
    intro v
    rw [hmemT', hT.zero_simplices_eq v]
    constructor
    · rintro (⟨hvT, _⟩ | hvs)
      · exact hvT
      · have hc := congrArg Finset.card hvs
        simp [σ.2.2] at hc
    · intro hvX
      refine Or.inl ⟨hvX, fun hvt ↦ ?_⟩
      have hc := congrArg Finset.card hvt
      simp [τ.2.2] at hc
  -- Prove injectivity of `∂_1 : C_1(T'; k) → C_0(T'; k)`
  let σ' : T'.Simplex 1 := ⟨σ.1, ⟨hmemT'.mpr (Or.inr rfl), σ.2.2⟩⟩
  have hinjT' : Function.Injective (simplicialBoundary T' k 0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    let μ₀ : k := z σ'
    let zRest : SimplicialChain T' k 1 := z - single σ' μ₀
    have hzRest_supp : ∀ e : T'.Simplex 1, zRest e ≠ 0 → e.1 ∈ T ∧ e.1 ≠ τ.1 := by
      intro e he
      rcases hmemT'.mp e.2.1 with h | heq
      · exact h
      · exfalso
        have : e = σ' := Subtype.ext heq
        subst this
        simp [zRest, μ₀] at he
    classical
    let fT : T.Simplex 1 → k := fun e ↦
      if he : e.1 ∈ T' then zRest ⟨e.1, ⟨he, e.2.2⟩⟩ else 0
    have hsupp_fin : Set.Finite (Function.support fT) := by
      refine ((zRest.support.image Subtype.val).finite_toSet.preimage
        Subtype.val_injective.injOn).subset ?_
      intro e he
      simp only [Function.mem_support, ne_eq, fT, dite_eq_right_iff, not_forall] at he
      obtain ⟨heT', hne⟩ := he
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finsupp.mem_support_iff]
      exact ⟨⟨e.1, ⟨heT', e.2.2⟩⟩, hne, rfl⟩
    let zT : SimplicialChain T k 1 := Finsupp.ofSupportFinite fT hsupp_fin
    have hzT_tau : zT τ = 0 := by
      have hnot : τ.1 ∉ T' := by
        rw [hmemT']
        rintro (⟨_, hne⟩ | heq)
        · exact hne rfl
        · exact hσT (heq ▸ τ.2.1)
      simp [zT, fT, hnot]
    have hincl_zT : subcomplexChainIncl hT.le k 1 zT = subcomplexChainIncl hT'X k 1 zRest := by
      ext e
      by_cases heT' : e.1 ∈ T'
      · have h1 := subcomplexChainIncl_apply_of_mem hT'X k zRest ⟨e.1, ⟨heT', e.2.2⟩⟩
        have heq1 : Simplex.mapOfLE hT'X ⟨e.1, ⟨heT', e.2.2⟩⟩ = e := Subtype.ext rfl
        rw [heq1] at h1
        rw [h1]
        rcases hmemT'.mp heT' with ⟨heT, _⟩ | heq
        · have h2 := subcomplexChainIncl_apply_of_mem hT.le k zT ⟨e.1, ⟨heT, e.2.2⟩⟩
          have heq2 : Simplex.mapOfLE hT.le ⟨e.1, ⟨heT, e.2.2⟩⟩ = e := Subtype.ext rfl
          rw [heq2] at h2
          rw [h2]
          simp [zT, fT, heT']
        · have he_not_T : e.1 ∉ T := heq ▸ hσT
          rw [subcomplexChainIncl_apply_of_notMem hT.le k zT he_not_T]
          have : (⟨e.1, ⟨heT', e.2.2⟩⟩ : T'.Simplex 1) = σ' := Subtype.ext heq
          rw [this]
          simp [zRest, μ₀]
      · rw [subcomplexChainIncl_apply_of_notMem hT'X k zRest heT']
        by_cases heτ : e.1 = τ.1
        · have he_eq : e = Simplex.mapOfLE hT.le τ := Subtype.ext heτ
          rw [he_eq, subcomplexChainIncl_apply_of_mem, hzT_tau]
        · have he_not_T : e.1 ∉ T := fun heT ↦ heT' (hmemT'.mpr (Or.inl ⟨heT, heτ⟩))
          rw [subcomplexChainIncl_apply_of_notMem hT.le k zT he_not_T]
    have hbd_eq : simplicialBoundary T k 0 zT = (-μ₀) • simplicialBoundary T k 0 c := by
      apply subcomplexChainIncl_injective hT.le k 0
      have hcommT :
          simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 zT) =
            subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 zT) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) zT
      have hcommT' :
          simplicialBoundary X k 0 (subcomplexChainIncl hT'X k 1 z) =
            subcomplexChainIncl hT'X k 0 (simplicialBoundary T' k 0 z) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT'X k 0)) z
      rw [← hcommT, hincl_zT]
      have hz_split : z = single σ' μ₀ + zRest := (add_sub_cancel _ _).symm
      have hbdz : simplicialBoundary X k 0 (subcomplexChainIncl hT'X k 1 z) = 0 := by
        rw [hcommT', hz, map_zero]
      rw [hz_split, map_add, map_add, add_eq_zero_iff_eq_neg] at hbdz
      have hσ_eq : subcomplexChainIncl hT'X k 1 (single σ' μ₀) = μ₀ • single σ 1 := by
        rw [subcomplexChainIncl_single, smul_single, smul_eq_mul, mul_one]
        rfl
      have hbdz_rest :
          simplicialBoundary X k 0 (subcomplexChainIncl hT'X k 1 zRest) =
            -(simplicialBoundary X k 0 (subcomplexChainIncl hT'X k 1 (single σ' μ₀))) := by
        rw [hbdz, neg_neg]
      rw [hbdz_rest, hσ_eq, map_smul, neg_smul, ← hc, map_neg, map_smul]
    have hzT_eq_c : zT = (-μ₀) • c :=
      hT.boundary_one_injective (hbd_eq.trans (map_smul _ _ _).symm)
    have hμ₀ : μ₀ = 0 := by
      have hcoeff_tau := congrFun (congrArg DFunLike.coe hzT_eq_c) τ
      rw [hzT_tau, Finsupp.smul_apply, smul_eq_mul, zero_eq_mul, neg_eq_zero] at hcoeff_tau
      exact hcoeff_tau.resolve_right hτ_ne
    have hzT_zero : zT = 0 := by
      rw [hμ₀, neg_zero, zero_smul] at hzT_eq_c
      exact hzT_eq_c
    ext e
    by_cases heσ : e = σ'
    · subst heσ; exact hμ₀
    · have he_ne_σ : e.1 ≠ σ.1 := fun h ↦ heσ (Subtype.ext h)
      have heT : e.1 ∈ T := ((hmemT'.mp e.2.1).resolve_right he_ne_σ).1
      have hze : z e = zRest e := by
        simp [zRest, Ne.symm heσ]
      rw [hze]
      have hzt := congrFun (congrArg DFunLike.coe hzT_zero) ⟨e.1, ⟨heT, e.2.2⟩⟩
      simpa [zT, fT, e.2.1] using hzt
  -- Prove `B_0(T'; k) = B_0(X; k)`
  have hB0 : Submodule.map (subcomplexChainIncl hT'X k 0) (boundarySubmodule T' k 0) =
      boundarySubmodule X k 0 := by
    classical
    apply le_antisymm
    · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      have hcomm := congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hT'X k 0)) d
      exact ⟨subcomplexChainIncl hT'X k 1 d, hcomm⟩
    · rw [← hT.boundary_zero_range_eq]
      rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
      let cRest : SimplicialChain T k 1 := c - single τ (c τ)
      let dRest : SimplicialChain T k 1 := d - single τ (d τ)
      have hcRest_tau : cRest τ = 0 := by simp [cRest]
      have hdRest_tau : dRest τ = 0 := by simp [dRest]
      let liftT : SimplicialChain T k 1 →ₗ[k] SimplicialChain T' k 1 :=
        Finsupp.linearCombination k fun e : T.Simplex 1 ↦
          if he : e.1 ∈ T' then single ⟨e.1, ⟨he, e.2.2⟩⟩ 1 else 0
      have hlift_tau : liftT (single τ (d τ)) = 0 := by
        have hnot : τ.1 ∉ T' := by
          rw [hmemT']
          rintro (⟨_, hne⟩ | heq)
          · exact hne rfl
          · exact hσT (heq ▸ τ.2.1)
        simp only [liftT, linearCombination_single]
        split_ifs
        exact smul_zero _
      have hlift_incl : ∀ w : SimplicialChain T k 1, w τ = 0 →
          subcomplexChainIncl hT'X k 1 (liftT w) = subcomplexChainIncl hT.le k 1 w := by
        intro w hwτ
        have hw_sum : w = ∑ e ∈ w.support, single e (w e) := (Finsupp.sum_single w).symm
        rw [hw_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have he_ne_τ : e ≠ τ := fun h ↦ by
          rw [h] at he
          exact Finsupp.mem_support_iff.mp he hwτ
        have he_ne_val : e.1 ≠ τ.1 := fun h ↦ he_ne_τ (Subtype.ext h)
        have heT' : e.1 ∈ T' := hmemT'.mpr (Or.inl ⟨e.2.1, he_ne_val⟩)
        simp only [liftT, linearCombination_single]
        split_ifs
        simp only [subcomplexChainIncl_single, smul_single, smul_eq_mul, mul_one]
        exact congrArg (fun x ↦ single x (w e)) (Subtype.ext rfl)
      let d' : SimplicialChain T' k 1 :=
        liftT d + (d τ * c τ) • (single σ' 1 - liftT cRest)
      refine ⟨simplicialBoundary T' k 0 d', ⟨d', rfl⟩, ?_⟩
      have hcommT' :
          subcomplexChainIncl hT'X k 0 (simplicialBoundary T' k 0 d') =
            simplicialBoundary X k 0 (subcomplexChainIncl hT'X k 1 d') :=
        (congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT'X k 0)) d').symm
      have hcommT :
          subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 d) =
            simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 d) :=
        (congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) d).symm
      rw [hcommT', hcommT]
      have hd_eq : d = single τ (d τ) + dRest := (add_sub_cancel _ _).symm
      have hlift_d : liftT d = liftT dRest := by
        conv_lhs => rw [hd_eq]
        rw [map_add, hlift_tau, zero_add]
      have hd'_incl : subcomplexChainIncl hT'X k 1 d' =
          subcomplexChainIncl hT.le k 1 dRest +
            (d τ * c τ) • (single σ 1 - subcomplexChainIncl hT.le k 1 cRest) := by
        simp only [d', hlift_d, map_add, map_sub, map_smul, hlift_incl dRest hdRest_tau,
          hlift_incl cRest hcRest_tau, subcomplexChainIncl_single]
        rfl
      have hdRest_eq : dRest = d - single τ (d τ) := rfl
      have hc_sim : simplicialBoundary X k 0 (single σ 1) =
          simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c) :=
        hc.symm.trans (congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c).symm
      simp only [hd'_incl, hdRest_eq, map_add, map_sub, subcomplexChainIncl_single, map_smul,
        hc_sim]
      have hcomm_c :
          simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c) =
            subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c
      have hcomm_cR :
          simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 cRest) =
            subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 cRest) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) cRest
      have hcomm_tau :
          simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 (single τ (d τ))) =
            subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 (single τ (d τ))) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) (single τ (d τ))
      rw [hcomm_c, hcomm_cR, ← map_sub (subcomplexChainIncl hT.le k 0),
        ← map_smul (subcomplexChainIncl hT.le k 0), ← hcommT, ← subcomplexChainIncl_single,
        hcomm_tau, ← map_sub (subcomplexChainIncl hT.le k 0),
        ← map_add (subcomplexChainIncl hT.le k 0)]
      congr 1
      have hc_sub : c - cRest = c τ • single τ 1 := by
        simp [cRest, smul_single, smul_eq_mul, mul_one]
      rw [← map_sub (simplicialBoundary T k 0) c cRest, hc_sub, map_smul, smul_smul, mul_assoc,
        hε_unit, mul_one, ← map_sub, ← map_smul, ← map_add, smul_single, smul_eq_mul, mul_one,
        sub_add_cancel]
  exact ⟨hT'X, h0T', hinjT', hB0⟩

/-- For every `1`-simplex `σ` of `X` outside a homological spanning tree `T` over an integral
domain `k`, there exists a `1`-simplex `τ` of `T` such that `(σ.1, τ.1)` is an edge-exchange pair
(so `T + σ - τ` is again a homological spanning tree of `X`). -/
theorem IsHomologicalSpanningTree.exists_edgeExchange {X T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] [IsDomain k]
    (hT : IsHomologicalSpanningTree X k T) (σ : X.Simplex 1) (hσT : σ.1 ∉ T) :
    ∃ τ : T.Simplex 1, IsEdgeExchangePair X k T σ.1 τ.1 := by
  obtain ⟨c, hz, _⟩ := hT.existsUnique_treeChain_sub_mem_cycles (single σ 1)
  rw [cycleSubmodule_succ, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  have hcomm := congrFun (congrArg DFunLike.coe
    (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c
  simp only [LinearMap.comp_apply] at hcomm
  have hc_bd : subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c) =
      simplicialBoundary X k 0 (single σ 1) := hcomm.symm.trans hz.symm
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, map_zero, map_zero] at hc_bd
    have hval := congrFun (congrArg DFunLike.coe hc_bd.symm) (Simplex.face σ 0)
    rw [simplicialBoundary_zero_single, Finsupp.sub_apply, Finsupp.zero_apply,
      single_eq_same, single_apply] at hval
    have hne : Simplex.face σ 1 ≠ Simplex.face σ 0 := fun h ↦
      (by decide : (1 : Fin 2) ≠ 0) (Simplex.face_injective σ h)
    simp only [hne, ↓reduceIte, sub_zero] at hval
    exact one_ne_zero hval
  obtain ⟨τ, hτ⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  exact ⟨τ, σ.2.1, σ.2.2, hσT, τ.2.1, τ.2.2, hT.edgeExchange σ hσT c hc_bd hτ⟩

/-- For any homological spanning tree `T` of `X` over `k`, the quotient map
`j : Z_1(X; k) →ₗ[k] C_1(X; k) / C_1(T; k)` sending `z ↦ z + C_1(T; k)` is a `k`-linear
isomorphism. -/
@[expose] def spanningTreeCycleIso {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) :
    cycleSubmodule X k 1 ≃ₗ[k]
      (SimplicialChain X k 1 ⧸ subcomplexChainSubmodule hT.le k 1) := by
  let j : cycleSubmodule X k 1 →ₗ[k]
      (SimplicialChain X k 1 ⧸ subcomplexChainSubmodule hT.le k 1) :=
    (Submodule.mkQ _).comp (cycleSubmodule X k 1).subtype
  refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    change Submodule.Quotient.mk z.1 = 0 at hz
    rw [Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨c', hc'⟩ := hz
    have hbd0 : simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c') = 0 := by
      rw [hc']
      exact LinearMap.mem_ker.mp z.2
    have hcomm :
        simplicialBoundary X k 0 (subcomplexChainIncl hT.le k 1 c') =
          subcomplexChainIncl hT.le k 0 (simplicialBoundary T k 0 c') :=
      congrFun (congrArg DFunLike.coe
        (simplicialBoundary_comp_subcomplexChainIncl hT.le k 0)) c'
    rw [hcomm] at hbd0
    have hc'0 : c' = 0 := hT.boundary_one_injective
      (subcomplexChainIncl_injective hT.le k 0 (hbd0.trans (map_zero _).symm))
    apply Subtype.ext
    rw [← hc', hc'0, map_zero]
    rfl
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H c =>
      obtain ⟨c', hz, _⟩ := hT.existsUnique_treeChain_sub_mem_cycles c
      refine ⟨⟨c - subcomplexChainIncl hT.le k 1 c', hz⟩, ?_⟩
      change Submodule.Quotient.mk (c - subcomplexChainIncl hT.le k 1 c') =
        Submodule.Quotient.mk c
      rw [Submodule.Quotient.eq, sub_sub_cancel_left]
      exact Submodule.neg_mem _ ⟨c', rfl⟩

/-- Evaluation of `spanningTreeCycleIso hT` on a `1`-cycle `z`. -/
@[simp]
lemma spanningTreeCycleIso_apply {X T : PreAbstractSimplicialComplex V} {k : Type v} [Ring k]
    (hT : IsHomologicalSpanningTree X k T) (z : cycleSubmodule X k 1) :
    spanningTreeCycleIso hT z = Submodule.Quotient.mk z.1 :=
  rfl

/-- If `X` is a `1`-dimensional simplicial complex (`X.skeleton 1 = X`) and `T` is a homological
spanning tree of `X`, then `H_1(X; k) ≃ₗ[k] C_1(X; k) / C_1(T; k)`. -/
@[expose] def spanningTreeHomologyIsoOfDimOne {X T : PreAbstractSimplicialComplex V}
    {k : Type v} [Ring k] (hX1 : X.skeleton 1 = X) (hT : IsHomologicalSpanningTree X k T) :
    SimplicialHomologyMod X k 1 ≃ₗ[k]
      (SimplicialChain X k 1 ⧸ subcomplexChainSubmodule hT.le k 1) := by
  have hemp2 : IsEmpty (X.Simplex 2) := ⟨fun σ ↦ by
    have hle := (PreAbstractSimplicialComplex.skeleton_eq_self_iff.mp hX1) σ.1 σ.2.1
    have hc := σ.2.2
    omega⟩
  have hB1 : boundarySubmodule X k 1 = ⊥ := by
    refine le_bot_iff.mp ?_
    rintro _ ⟨c, rfl⟩
    have hc0 : c = 0 := Subsingleton.elim _ _
    rw [hc0, map_zero]
    exact Submodule.zero_mem _
  have hcomap : (boundarySubmodule X k 1).comap (cycleSubmodule X k 1).subtype = ⊥ := by
    rw [hB1, Submodule.comap_bot, Submodule.ker_subtype]
  exact (Submodule.quotEquivOfEqBot _ hcomap).trans (spanningTreeCycleIso hT)

end EdgeExchangeAndCycleIso

end Papers.arxiv_2312_00235
