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

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Papers.arxiv_2312_00235.Cofiltrations

import Mathlib.Combinatorics.Colex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Functoriality of Order-Minimal Spanning Trees and the Endofunctor $\tau_1$

This module formalizes Section 4.3 (lines 816–895) of Fritz Grimpen and Anastasios Stefanou,
*Cofiltrations of spanning trees in multiparameter persistent homology* (`arXiv:2312.00235v2`,
<https://arxiv.org/abs/2312.00235v2>).

## Main declarations

- **Simplicial `n`-difference (`Definition 4.9`)**:
  - `Papers.arxiv_2312_00235.simplicialDiff`,
    `Papers.arxiv_2312_00235.simplicialDiff_le`,
    `Papers.arxiv_2312_00235.skeleton_pred_simplicialDiff`: the `n`-difference `X ⊟_n A`,
    subcomplex inclusion into `X`, and preservation of the `(n - 1)`-skeleton for `n ≥ 1`.
- **Functoriality of `X ⊟_1 T_X` (`Theorem 4.10` / `\label{thm:comp-inc-fct}`, `Remark 4.11` /
  `\label{rem:mono-is-dim-preserv}`, `Example 4.12`)**:
  - `Papers.arxiv_2312_00235.IsEdgeInjectiveSimplicialMap`: injectivity of a simplicial map on
    `1`-simplices.
  - `Papers.arxiv_2312_00235.isDimensionPreserving_of_injective`,
    `Papers.arxiv_2312_00235.isEdgeInjective_of_injective`: vertex-injective simplicial maps
    (and hence monomorphisms) are both dimension-preserving and edge-injective.
  - `Papers.arxiv_2312_00235.simplicialMap_simplicialDiff_one_subset`:
    `f(X ⊟_1 T_X) ⊆ Y ⊟_1 T_Y` for order-preserving, dimension-preserving, and edge-injective
    simplicial maps `f : X → Y`.
  - `Papers.arxiv_2312_00235.exists_nonEdgeInjective_simplicialMap_not_simplicialDiff_subset`:
    counterexample on `Fin 4` showing that `f(X ⊟_1 T_X) ⊆ Y ⊟_1 T_Y` can fail without
    edge-injectivity.
  - `Papers.arxiv_2312_00235.wedgeTrianglesMap_dimPreserving_not_injective`: explicit
    order- and dimension-preserving non-injective map from the wedge of two triangles onto one
    triangle (`Example 4.12`).
- **The endofunctor `τ_1` (`Corollary 4.13` / `\label{cor:endo-func}`, `Remark 4.14`)**:
  - `Papers.arxiv_2312_00235.OrderedSimplicialComplex`,
    `Papers.arxiv_2312_00235.OrderedSimplicialHom`,
    `Papers.arxiv_2312_00235.OrderedSimplicialComplex.instCategory`: category of finite ordered
    simplicial complexes with order-preserving, dimension-preserving, and edge-injective maps.
  - `Papers.arxiv_2312_00235.tauOneObj`, `Papers.arxiv_2312_00235.tauOneMap`,
    `Papers.arxiv_2312_00235.tauOneEndofunctor`,
    `Papers.arxiv_2312_00235.faithful_tauOneEndofunctor`,
    `Papers.arxiv_2312_00235.isEmpty_full_tauOneEndofunctor`: the faithful, non-full
    endofunctor `τ_1 : OrderedSimplicialComplex.{u} ⥤ OrderedSimplicialComplex.{u}`.
  - `Papers.arxiv_2312_00235.subcomplexInclOrderedHom`,
    `Papers.arxiv_2312_00235.tauOne_subcomplexIncl_diff_subset`: subcomplex inclusions `A ≤ X`
    define morphisms in `OrderedSimplicialComplex` whose `τ_1`-image gives
    `A_1 \ T_A ⊆ X_1 \ T_X`.

## Source correspondence

* `arXiv:2312.00235v2` (`stp.tex`, Section 4.3, lines 816–895):
  - Definition 4.9 (lines 822–826): `simplicialDiff`, `simplicialDiff_le`,
    `skeleton_pred_simplicialDiff`.
  - Theorem 4.10 (`\label{thm:comp-inc-fct}`, lines 831–859):
    `simplicialMap_simplicialDiff_one_subset` (with counterexample without edge-injectivity
    `exists_nonEdgeInjective_simplicialMap_not_simplicialDiff_subset`).
  - Remark 4.11 (`\label{rem:mono-is-dim-preserv}`, lines 861–865):
    `isDimensionPreserving_of_injective`, `isEdgeInjective_of_injective`.
  - Example 4.12 (lines 867–870): `wedgeTrianglesMap_dimPreserving_not_injective`.
  - Corollary 4.13 (`\label{cor:endo-func}`, lines 872–882): `OrderedSimplicialComplex`,
    `OrderedSimplicialHom`, `tauOneEndofunctor`, `faithful_tauOneEndofunctor`,
    `isEmpty_full_tauOneEndofunctor`.
  - Remark 4.14 (lines 884–894): `subcomplexInclOrderedHom`,
    `tauOne_subcomplexIncl_diff_subset`.

## Formalization Notes

* **Missing edge-injectivity hypothesis in Theorem 4.10 (`\label{thm:comp-inc-fct}`,
  lines 831–859 of `stp.tex`, `arXiv:2312.00235v2`)**: The proof on line 847 assumes that
  `f_\sharp(c) = ∑ λ_i f(\sigma_i)` has no cancellation of the leading term `f(\sigma_m)`. When
  `f` is dimension-preserving (injective on each simplex) but maps two distinct `1`-simplices
  to the same edge, cancellation can occur
  (`exists_nonEdgeInjective_simplicialMap_not_simplicialDiff_subset`). Requiring
  `IsEdgeInjectiveSimplicialMap f` restores Theorem 4.10
  (`simplicialMap_simplicialDiff_one_subset`) and the endofunctor `τ_1` (`tauOneEndofunctor`).
  See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_00235

open CategoryTheory Finsupp PreAbstractSimplicialComplex

universe v u

section EndofunctorTauOne

variable {V : Type u}

/-- Definition 4.9: The `n`-difference `X ⊟_n A` of a simplicial complex `X` and a subcomplex
`A ≤ X`, retaining all faces of dimension `< n` and all `n`-simplices of `X` outside `A`. -/
@[expose] def simplicialDiff (X A : PreAbstractSimplicialComplex V) (n : ℕ) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ ∈ X ∧ (σ.card ≤ n ∨ (σ.card = n + 1 ∧ σ ∉ A))}
  isRelLowerSet_faces := by
    intro σ ⟨hσX, hcard⟩
    refine ⟨(X.isRelLowerSet_faces hσX).1, fun τ hτσ hτ ↦
      ⟨X.isRelLowerSet_faces.mem_of_le hσX hτσ hτ, ?_⟩⟩
    by_cases heq : τ = σ
    · subst heq; exact hcard
    · have hss : τ ⊂ σ := Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩
      have hlt : τ.card < σ.card := Finset.card_lt_card hss
      rcases hcard with hle | ⟨hc1, _⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)

/-- `simplicialDiff X A n` is a subcomplex of `X`. -/
theorem simplicialDiff_le (X A : PreAbstractSimplicialComplex V) (n : ℕ) :
    simplicialDiff X A n ≤ X :=
  fun _ hσ ↦ hσ.1

/-- For `n ≥ 1`, `(simplicialDiff X A n).skeleton (n - 1) = X.skeleton (n - 1)`. -/
theorem skeleton_pred_simplicialDiff (X A : PreAbstractSimplicialComplex V) {n : ℕ} (hn : 1 ≤ n) :
    (simplicialDiff X A n).skeleton (n - 1) = X.skeleton (n - 1) := by
  apply SetLike.ext
  intro σ
  simp only [PreAbstractSimplicialComplex.mem_skeleton]
  have hpred : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hpred]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hX, hc⟩ ↦ ⟨⟨hX, Or.inl hc⟩, hc⟩⟩

/-- Edge-injectivity of a simplicial map `f : X → Y`: `f` is injective on `1`-simplices of `X`.
Every vertex-injective simplicial map (and hence every monomorphism in Remark 4.11) satisfies this
condition automatically. -/
@[expose] def IsEdgeInjectiveSimplicialMap {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) : Prop :=
  Set.InjOn (fun σ : Finset V ↦ σ.image f) {σ : Finset V | σ ∈ X ∧ σ.card = 2}

/-- Remark 4.11: Every injective simplicial map is
dimension-preserving. -/
theorem isDimensionPreserving_of_injective {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hinj : Function.Injective f) :
    IsDimensionPreservingSimplicialMap f :=
  fun σ _ ↦ Finset.card_image_of_injective σ hinj

/-- Remark 4.11: Every vertex-injective simplicial map is
injective on `1`-simplices. -/
theorem isEdgeInjective_of_injective {W : Type*} [DecidableEq W]
    {X : PreAbstractSimplicialComplex V} {Y : PreAbstractSimplicialComplex W}
    (f : SimplicialMap X Y) (hinj : Function.Injective f) :
    IsEdgeInjectiveSimplicialMap f :=
  fun _ _ _ _ h ↦ Finset.image_injective hinj h

/-- Theorem 4.10 (`\label{thm:comp-inc-fct}`, repaired with edge-injectivity): For an order- and
dimension-preserving simplicial map `f : (X, ordV) → (Y, ordW)` between finite ordered simplicial
complexes that is injective on `1`-simplices, `f` maps `X ⊟_1 T_X` into `Y ⊟_1 T_Y`. -/
theorem simplicialMap_simplicialDiff_one_subset {W : Type*} [DecidableEq W]
    {ordV : LinearOrder (Finset V)} (hwoV : IsSimplicialWellOrder V ordV)
    {ordW : LinearOrder (Finset W)} (hwoW : IsSimplicialWellOrder W ordW)
    {X : PreAbstractSimplicialComplex V} (hXfin : X.faces.Finite)
    {Y : PreAbstractSimplicialComplex W} (hYfin : Y.faces.Finite)
    (f : SimplicialMap X Y) (hfdim : IsDimensionPreservingSimplicialMap f)
    (hford : IsOrderPreservingSimplicialMap ordV ordW f)
    (hfedge : IsEdgeInjectiveSimplicialMap f)
    (k : Type v) [Ring k] [IsDomain k]
    {σ : Finset V} (hσ : σ ∈ simplicialDiff X (orderMinimalSpanningTree hwoV X hXfin k) 1) :
    σ.image f ∈ simplicialDiff Y (orderMinimalSpanningTree hwoW Y hYfin k) 1 := by
  let _ := ordV
  let _ := ordW
  let _ := vertexLinearOrderOfSimplexOrder ordV
  let _ := vertexLinearOrderOfSimplexOrder ordW
  let TX := orderMinimalSpanningTree hwoV X hXfin k
  let TY := orderMinimalSpanningTree hwoW Y hYfin k
  have hTX : IsOrderMinimalSpanningTree ordV X k TX :=
    isOrderMinimalSpanningTree_orderMinimalSpanningTree hwoV X hXfin k
  have hTY : IsOrderMinimalSpanningTree ordW Y k TY :=
    isOrderMinimalSpanningTree_orderMinimalSpanningTree hwoW Y hYfin k
  refine ⟨f.map_face hσ.1, ?_⟩
  rcases hσ.2 with hle1 | ⟨hc2, hnot_TX⟩
  · exact Or.inl ((hfdim hσ.1).symm ▸ hle1)
  · refine Or.inr ⟨(hfdim hσ.1).trans hc2, fun himg_TY ↦ ?_⟩
    let σ₁ : X.Simplex 1 := ⟨σ, ⟨hσ.1, hc2⟩⟩
    obtain ⟨c, hz, _⟩ := hTX.1.existsUnique_treeChain_sub_mem_cycles (single σ₁ 1)
    let zX : SimplicialChain X k 1 := single σ₁ 1 - subcomplexChainIncl hTX.1.le k 1 c
    have hzX_σ₁ : zX σ₁ = 1 := by
      rw [Finsupp.sub_apply, single_eq_same,
        subcomplexChainIncl_apply_of_notMem hTX.1.le k c hnot_TX, sub_zero]
    have hzX_ne : zX ≠ 0 := fun hz0 ↦ one_ne_zero (hzX_σ₁.symm.trans
      (congrFun (congrArg DFunLike.coe hz0) σ₁))
    have hls_zX : leadingSimplex ordV hzX_ne = σ := by
      by_contra hne
      have hnot_in_TX := leadingSimplex_notMem_of_isOrderMinimalSpanningTree hTX hz hzX_ne
      obtain ⟨τ, hτ_supp, hτ_val⟩ := exists_mem_support_leadingSimplex hzX_ne
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hτ_supp
      by_cases hτσ : τ = σ₁
      · exact hne (hτ_val.symm.trans (congrArg Subtype.val hτσ))
      · rw [single_apply, ite_eq_right_iff.mpr (fun h ↦ (hτσ h.symm).elim),
          zero_sub, neg_ne_zero] at hτ_supp
        exact hnot_in_TX (hτ_val ▸
          (mem_subcomplexChainSubmodule_iff hTX.1.le).mp ⟨c, rfl⟩ τ hτ_supp)
    let fmap := simplicialChainMapOfOrdered f hfdim k 1
    let zY : SimplicialChain Y k 1 := fmap zX
    have hzY_cyc : zY ∈ cycleSubmodule Y k 1 := by
      rw [cycleSubmodule_succ, LinearMap.mem_ker]
      have hcomm :
          simplicialBoundary Y k 0 (simplicialChainMapOfOrdered f hfdim k 1 zX) =
            simplicialChainMapOfOrdered f hfdim k 0 (simplicialBoundary X k 0 zX) :=
        congrFun (congrArg DFunLike.coe
          (simplicialBoundary_comp_simplicialChainMapOfOrdered ordV ordW f hfdim hford k 0)) zX
      rw [hcomm, LinearMap.mem_ker.mp hz, map_zero]
    let fσ₁ : Y.Simplex 1 := Simplex.mapOfDimPreserving f hfdim σ₁
    have hmap_inj : Function.Injective (Simplex.mapOfDimPreserving f hfdim (n := 1)) := by
      intro τ₁ τ₂ heq
      exact Subtype.ext (hfedge τ₁.2 τ₂.2 (congrArg Subtype.val heq))
    have hzY_fσ₁ : zY fσ₁ = 1 := by
      change Finsupp.mapDomain (Simplex.mapOfDimPreserving f hfdim) zX
        (Simplex.mapOfDimPreserving f hfdim σ₁) = 1
      rw [Finsupp.mapDomain_apply' Set.univ zX (Set.subset_univ _) hmap_inj.injOn
        (Set.mem_univ σ₁), hzX_σ₁]
    have hzY_ne : zY ≠ 0 := fun hz0 ↦ one_ne_zero (hzY_fσ₁.symm.trans
      (congrFun (congrArg DFunLike.coe hz0) fσ₁))
    have hls_zY : leadingSimplex ordW hzY_ne = σ.image f := by
      apply @le_antisymm (Finset W) ordW.toPartialOrder
      · obtain ⟨η, hη_supp, hη_val⟩ := exists_mem_support_leadingSimplex hzY_ne
        rw [Finsupp.mem_support_iff] at hη_supp
        have hη_in : η ∈ (Finsupp.mapDomain (Simplex.mapOfDimPreserving f hfdim) zX).support :=
          Finsupp.mem_support_iff.mpr hη_supp
        obtain ⟨τ, hτ_supp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hη_in)
        have hle := le_leadingSimplex_of_mem_support hzX_ne hτ_supp
        rw [hls_zX] at hle
        rw [← hη_val]
        exact hford τ.2.1 hσ.1 hle
      · have hfσ₁_supp : fσ₁ ∈ zY.support := Finsupp.mem_support_iff.mpr (hzY_fσ₁ ▸ one_ne_zero)
        exact le_leadingSimplex_of_mem_support hzY_ne hfσ₁_supp
    have hnot_TY := leadingSimplex_notMem_of_isOrderMinimalSpanningTree hTY hzY_cyc hzY_ne
    rw [hls_zY] at hnot_TY
    exact hnot_TY himg_TY

private def finsetClosureComplex {W : Type*} (F : Finset (Finset W)) :
    PreAbstractSimplicialComplex W where
  faces := {s : Finset W | s.Nonempty ∧ ∃ t ∈ F, s ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hs_ne, t, ht, hst⟩ ↦
    ⟨hs_ne, fun _ hτs hτ_ne ↦ ⟨hτ_ne, t, ht, hτs.trans hst⟩⟩

@[instance_reducible]
private def finGradedColexOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' (fun s : Finset (Fin n) ↦ toLex (s.card, toColex s))
    (fun _ _ h ↦ toColex_inj.mp (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

private lemma finGradedColexOrder_faceMonotone (n : ℕ) :
    IsFaceMonotoneOrder (Fin n) (finGradedColexOrder n) := by
  intro σ τ hστ
  change toLex (σ.card, toColex σ) ≤ toLex (τ.card, toColex τ)
  by_cases heq : σ = τ
  · subst heq; exact le_rfl
  · exact le_of_lt (Prod.Lex.left _ _
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, heq⟩)))

private lemma finGradedColexOrder_wellOrder (n : ℕ) :
    IsSimplicialWellOrder (Fin n) (finGradedColexOrder n) :=
  isSimplicialWellOrder_of_finite (finGradedColexOrder n) (finGradedColexOrder_faceMonotone n)

private lemma fin_gradedColex_lt_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    @LT.lt (Fin n) (vertexLinearOrderOfSimplexOrder (finGradedColexOrder n)).toLT a b := by
  change toLex (({a} : Finset (Fin n)).card, toColex ({a} : Finset (Fin n))) <
    toLex (({b} : Finset (Fin n)).card, toColex ({b} : Finset (Fin n)))
  simp only [Finset.card_singleton]
  exact Prod.Lex.right _ (Finset.Colex.singleton_lt_singleton.mpr hab)

private lemma vertexEmbedding_pair_mem_aux {W : Type*} [LinearOrder W]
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

private lemma subset_singleton_eq {W : Type*} {s : Finset W} (hs : s.Nonempty)
    {a : W} (hsub : s ⊆ {a}) : s = {a} :=
  Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (by
    obtain ⟨x, hx⟩ := hs
    exact Finset.mem_singleton.mp (hsub hx) ▸ hx))

private lemma subset_pair_cases {W : Type*} [DecidableEq W] {s : Finset W} (hs : s.Nonempty)
    {a b : W} (hsub : s ⊆ {a, b}) : s = {a} ∨ s = {b} ∨ s = {a, b} := by
  have hle : s.card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr hs
  by_cases hc2 : s.card = 2
  · by_cases hab : a = b
    · subst hab
      simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self a)] at hsub hc2
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton a).le
      omega
    · exact Or.inr (Or.inr
        (Finset.eq_of_subset_of_card_le hsub (by simp [Finset.card_pair hab, hc2])))
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
    have hv := Finset.singleton_subset_iff.mp hsub
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma subset_triple_dim_preserving {W : Type*} [DecidableEq W] {s : Finset W}
    {a b c : W} (hsub : s ⊆ {a, b, c}) {f : W → Fin 3}
    (ha : f a = 0) (hb : f b = 1) (hc : f c = 2) : (s.image f).card = s.card := by
  have hfinj : Set.InjOn f ↑({a, b, c} : Finset W) := fun x hx y hy hxy ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · rfl
    · simp [ha, hb] at hxy
    · simp [ha, hc] at hxy
    · simp [ha, hb] at hxy
    · rfl
    · simp [hb, hc] at hxy
    · simp [ha, hc] at hxy
    · simp [hb, hc] at hxy
    · rfl
  exact Finset.card_image_of_injOn (hfinj.mono fun x hx ↦ hsub hx)

private lemma simplicialBoundary_apply_of_subset {W : Type*} [LinearOrder W]
    (X : PreAbstractSimplicialComplex W) (k : Type v) [Ring k] {n : ℕ}
    (c : SimplicialChain X k (n + 1)) {s : Finset (X.Simplex (n + 1))}
    (hs : c.support ⊆ s) :
    simplicialBoundary X k n c = ∑ σ ∈ s, simplicialBoundary X k n (single σ (c σ)) := by
  have hc : c = ∑ σ ∈ s, single σ (c σ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, Finset.sum_subset hs]
    intro σ _ hσ
    simp [Finsupp.notMem_support_iff.mp hσ]
  conv_lhs => rw [hc]
  rw [map_sum]

/-- Counterexample showing that `f(X ⊟_1 T_X) ⊆ Y ⊟_1 T_Y` fails without edge-injectivity even for
an order- and dimension-preserving simplicial map between finite ordered complexes: folding the
`4`-cycle on `Fin 4` onto a single edge `{0, 1}` maps `X ⊟_1 T_X` outside `Y ⊟_1 T_Y`. -/
theorem exists_nonEdgeInjective_simplicialMap_not_simplicialDiff_subset
    (k : Type*) [Ring k] [IsDomain k] :
    ∃ (ord4 : LinearOrder (Finset (Fin 4))) (hwo4 : IsSimplicialWellOrder (Fin 4) ord4)
      (ord2 : LinearOrder (Finset (Fin 2))) (hwo2 : IsSimplicialWellOrder (Fin 2) ord2)
      (X : PreAbstractSimplicialComplex (Fin 4)) (hXfin : X.faces.Finite)
      (Y : PreAbstractSimplicialComplex (Fin 2)) (hYfin : Y.faces.Finite)
      (f : SimplicialMap X Y),
      IsDimensionPreservingSimplicialMap f ∧
      IsOrderPreservingSimplicialMap ord4 ord2 f ∧
      ∃ σ ∈ simplicialDiff X (orderMinimalSpanningTree hwo4 X hXfin k) 1,
        σ.image f ∉ simplicialDiff Y (orderMinimalSpanningTree hwo2 Y hYfin k) 1 := by
  let ord4 : LinearOrder (Finset (Fin 4)) := finGradedColexOrder 4
  let ord2 : LinearOrder (Finset (Fin 2)) := finGradedColexOrder 2
  have hwo4 : IsSimplicialWellOrder (Fin 4) ord4 := finGradedColexOrder_wellOrder 4
  have hwo2 : IsSimplicialWellOrder (Fin 2) ord2 := finGradedColexOrder_wellOrder 2
  let X : PreAbstractSimplicialComplex (Fin 4) :=
    finsetClosureComplex {{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}}
  let Y : PreAbstractSimplicialComplex (Fin 2) :=
    finsetClosureComplex {{0}, {1}, {0, 1}}
  have hXfin : X.faces.Finite := Set.toFinite _
  have hYfin : Y.faces.Finite := Set.toFinite _
  have hX_cases : ∀ {s : Finset (Fin 4)}, s ∈ X →
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨
      s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2} ∨ s = {1, 3} := by
    intro s ⟨hs_ne, t, ht, hst⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | simp [subset_singleton_eq hs_ne hst]
      | rcases subset_pair_cases hs_ne hst with h | h | h <;> simp [h]
  let f : SimplicialMap X Y :=
    { toFun := fun i ↦ if i.1 < 2 then 0 else 1
      map_face' := by
        intro s ⟨hs_ne, t, ht, hst⟩
        refine ⟨Finset.image_nonempty.mpr hs_ne, {0, 1}, by simp,
          (Finset.image_subset_image hst).trans ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
  have hf_dim : IsDimensionPreservingSimplicialMap f := fun s hs ↦ by
    rcases hX_cases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hf_ord : IsOrderPreservingSimplicialMap ord4 ord2 f := fun s t hs ht hst ↦ by
    change toLex (s.card, toColex s) ≤ toLex (t.card, toColex t) at hst
    change toLex ((s.image f).card, toColex (s.image f)) ≤
      toLex ((t.image f).card, toColex (t.image f))
    simp only [f, PreAbstractSimplicialComplex.SimplicialMap.coe_mk]
    rcases hX_cases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hX_cases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (revert hst; decide)
  refine ⟨ord4, hwo4, ord2, hwo2, X, hXfin, Y, hYfin, f, hf_dim, hf_ord, {1, 3}, ?_, ?_⟩
  · have h13 : ({1, 3} : Finset (Fin 4)) ∈ X := ⟨by decide, {1, 3}, by simp, Finset.Subset.rfl⟩
    refine ⟨h13, Or.inr ⟨by decide, fun h13_TX ↦ ?_⟩⟩
    have h02_le13 : @LE.le (Finset (Fin 4)) ord4.toLE {0, 2} {1, 3} := by
      change toLex (({0, 2} : Finset (Fin 4)).card, toColex ({0, 2} : Finset (Fin 4))) ≤
        toLex (({1, 3} : Finset (Fin 4)).card, toColex ({1, 3} : Finset (Fin 4)))
      decide
    have h03_le13 : @LE.le (Finset (Fin 4)) ord4.toLE {0, 3} {1, 3} := by
      change toLex (({0, 3} : Finset (Fin 4)).card, toColex ({0, 3} : Finset (Fin 4))) ≤
        toLex (({1, 3} : Finset (Fin 4)).card, toColex ({1, 3} : Finset (Fin 4)))
      decide
    have h12_le13 : @LE.le (Finset (Fin 4)) ord4.toLE {1, 2} {1, 3} := by
      change toLex (({1, 2} : Finset (Fin 4)).card, toColex ({1, 2} : Finset (Fin 4))) ≤
        toLex (({1, 3} : Finset (Fin 4)).card, toColex ({1, 3} : Finset (Fin 4)))
      decide
    have hTX := isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo4 X hXfin k
    let _ := vertexLinearOrderOfSimplexOrder ord4
    have h02 : ({0, 2} : Finset (Fin 4)) ∈ X := ⟨by decide, {0, 2}, by simp, Finset.Subset.rfl⟩
    have h03 : ({0, 3} : Finset (Fin 4)) ∈ X := ⟨by decide, {0, 3}, by simp, Finset.Subset.rfl⟩
    have h12 : ({1, 2} : Finset (Fin 4)) ∈ X := ⟨by decide, {1, 2}, by simp, Finset.Subset.rfl⟩
    let e02 : X.Simplex 1 := ⟨{0, 2}, ⟨h02, by decide⟩⟩
    let e03 : X.Simplex 1 := ⟨{0, 3}, ⟨h03, by decide⟩⟩
    let e12 : X.Simplex 1 := ⟨{1, 2}, ⟨h12, by decide⟩⟩
    let e13 : X.Simplex 1 := ⟨{1, 3}, ⟨h13, by decide⟩⟩
    have hne1 : e02 ≠ e13 := fun h ↦ by
      have hv : ({0, 2} : Finset (Fin 4)) = {1, 3} := congrArg Subtype.val h; revert hv; decide
    have hne2 : e03 ≠ e13 := fun h ↦ by
      have hv : ({0, 3} : Finset (Fin 4)) = {1, 3} := congrArg Subtype.val h; revert hv; decide
    have hne3 : e12 ≠ e13 := fun h ↦ by
      have hv : ({1, 2} : Finset (Fin 4)) = {1, 3} := congrArg Subtype.val h; revert hv; decide
    let cyc : SimplicialChain X k 1 := single e02 1 - single e03 1 - single e12 1 + single e13 1
    have hcyc_ne : cyc ≠ 0 := by
      intro h0
      have hc := congrFun (congrArg DFunLike.coe h0) e13
      simp [cyc, hne1, hne2, hne3] at hc
    have hcyc_mem : cyc ∈ cycleSubmodule X k 1 := by
      rw [cycleSubmodule_succ, LinearMap.mem_ker]
      simp only [cyc, map_sub, map_add, simplicialBoundary_zero_single]
      obtain ⟨h02_0, h02_1⟩ := vertexEmbedding_pair_mem_aux e02 (a := 0) (b := 2)
        (fin_gradedColex_lt_of_lt (by decide : (0 : Fin 4) < 2)) (by simp [e02]) (by simp [e02])
      obtain ⟨h03_0, h03_1⟩ := vertexEmbedding_pair_mem_aux e03 (a := 0) (b := 3)
        (fin_gradedColex_lt_of_lt (by decide : (0 : Fin 4) < 3)) (by simp [e03]) (by simp [e03])
      obtain ⟨h12_0, h12_1⟩ := vertexEmbedding_pair_mem_aux e12 (a := 1) (b := 2)
        (fin_gradedColex_lt_of_lt (by decide : (1 : Fin 4) < 2)) (by simp [e12]) (by simp [e12])
      obtain ⟨h13_0, h13_1⟩ := vertexEmbedding_pair_mem_aux e13 (a := 1) (b := 3)
        (fin_gradedColex_lt_of_lt (by decide : (1 : Fin 4) < 3)) (by simp [e13]) (by simp [e13])
      have hf1 : Simplex.face e02 0 = Simplex.face e12 0 :=
        Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_zero_one_val, h02_1, h12_1])
      have hf2 : Simplex.face e02 1 = Simplex.face e03 1 :=
        Subtype.ext (by rw [Simplex.face_one_one_val, Simplex.face_one_one_val, h02_0, h03_0])
      have hf3 : Simplex.face e03 0 = Simplex.face e13 0 :=
        Subtype.ext (by rw [Simplex.face_zero_one_val, Simplex.face_zero_one_val, h03_1, h13_1])
      have hf4 : Simplex.face e12 1 = Simplex.face e13 1 :=
        Subtype.ext (by rw [Simplex.face_one_one_val, Simplex.face_one_one_val, h12_0, h13_0])
      rw [hf1, hf2, hf3, hf4]
      abel
    have hls_cyc : leadingSimplex ord4 hcyc_ne = {1, 3} := by
      apply @le_antisymm (Finset (Fin 4)) ord4.toPartialOrder
      · obtain ⟨τ, _, hτ_val⟩ := exists_mem_support_leadingSimplex hcyc_ne
        rw [← hτ_val]
        have hc := τ.2.2
        rcases hX_cases τ.2.1 with h | h | h | h | h | h | h | h
        · rw [h] at hc; simp at hc
        · rw [h] at hc; simp at hc
        · rw [h] at hc; simp at hc
        · rw [h] at hc; simp at hc
        · rw [h]; exact h02_le13
        · rw [h]; exact h03_le13
        · rw [h]; exact h12_le13
        · rw [h]; exact ord4.le_refl _
      · have he13_supp : e13 ∈ cyc.support := by
          rw [Finsupp.mem_support_iff]
          simp [cyc, hne1, hne2, hne3]
        exact le_leadingSimplex_of_mem_support hcyc_ne he13_supp
    have hnot := leadingSimplex_notMem_of_isOrderMinimalSpanningTree hTX hcyc_mem hcyc_ne
    rw [hls_cyc] at hnot
    exact hnot h13_TX
  · intro hdiff
    have himg : ({1, 3} : Finset (Fin 4)).image f = {0, 1} := by decide
    rw [himg] at hdiff
    rcases hdiff.2 with hle1 | ⟨_, hnot_TY⟩
    · revert hle1; decide
    · have hTY := isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo2 Y hYfin k
      have h01Y : ({0, 1} : Finset (Fin 2)) ∈ Y := ⟨by decide, {0, 1}, by simp, Finset.Subset.rfl⟩
      have h0Y : ({0} : Finset (Fin 2)) ∈ Y := ⟨by decide, {0}, by simp, Finset.Subset.rfl⟩
      let _ := vertexLinearOrderOfSimplexOrder ord2
      have hY_edge : ∀ e : Y.Simplex 1, e = ⟨{0, 1}, ⟨h01Y, by decide⟩⟩ := by
        intro e
        obtain ⟨hs_ne, t, ht, hst⟩ := e.2.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        apply Subtype.ext
        rcases ht with rfl | rfl | rfl
        · have hc := e.2.2; rw [subset_singleton_eq hs_ne hst] at hc; simp at hc
        · have hc := e.2.2; rw [subset_singleton_eq hs_ne hst] at hc; simp at hc
        · rcases subset_pair_cases hs_ne hst with h | h | h
          · have hc := e.2.2; rw [h] at hc; simp at hc
          · have hc := e.2.2; rw [h] at hc; simp at hc
          · exact h
      have hY_no_cyc : ∀ z ∈ cycleSubmodule Y k 1, z = 0 := by
        intro z hz
        ext e
        rw [hY_edge e]
        have hbd := congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hz))
          ⟨{0}, ⟨h0Y, by decide⟩⟩
        have hsupp : z.support ⊆ {⟨{0, 1}, ⟨h01Y, by decide⟩⟩} := fun e' _ ↦
          Finset.mem_singleton.mpr (hY_edge e')
        rw [simplicialBoundary_apply_of_subset Y k z hsupp, Finset.sum_singleton,
          simplicialBoundary_zero_single] at hbd
        obtain ⟨hemb0, hemb1⟩ := vertexEmbedding_pair_mem_aux
          (⟨{0, 1}, ⟨h01Y, by decide⟩⟩ : Y.Simplex 1) (a := 0) (b := 1)
          (fin_gradedColex_lt_of_lt (by decide : (0 : Fin 2) < 1)) (by simp) (by simp)
        have hface0 : Simplex.face (⟨{0, 1}, ⟨h01Y, by decide⟩⟩ : Y.Simplex 1) 0 ≠
            ⟨{0}, ⟨h0Y, by decide⟩⟩ := fun h ↦ by
          have hv := congrArg (fun s : Y.Simplex 0 ↦ (1 : Fin 2) ∈ s.1) h
          simp only [Simplex.face_zero_one_val, hemb1, Finset.mem_singleton] at hv
          exact absurd hv.mp (by decide)
        have hface1 : Simplex.face (⟨{0, 1}, ⟨h01Y, by decide⟩⟩ : Y.Simplex 1) 1 =
            ⟨{0}, ⟨h0Y, by decide⟩⟩ :=
          Subtype.ext (by rw [Simplex.face_one_one_val, hemb0])
        simp only [Finsupp.sub_apply, single_apply, Finsupp.zero_apply] at hbd
        simp only [hface0, hface1, ↓reduceIte, zero_sub, neg_eq_zero] at hbd
        exact hbd
      have hY_st : IsHomologicalSpanningTree Y k Y :=
        { le := le_refl Y
          zero_simplices_eq := fun _ ↦ Iff.rfl
          boundary_one_injective := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            exact hY_no_cyc
          boundary_zero_range_eq := by simp }
      have hY_min : IsOrderMinimalSpanningTree ord2 Y k Y :=
        ⟨hY_st, fun T' hT' ↦
          subset_imp_setLexGE (α := Finset (Fin 2)) (A := T'.faces) (B := Y.faces)
            hwo2.wf hT'.le⟩
      have hTY_eq : orderMinimalSpanningTree hwo2 Y hYfin k = Y :=
        hTY.unique hY_min
      rw [hTY_eq] at hnot_TY
      exact hnot_TY h01Y

private def foldWedgeMap : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 2

@[instance_reducible]
private def wedgePullbackOrder : LinearOrder (Finset (Fin 5)) :=
  LinearOrder.lift'
    (fun s : Finset (Fin 5) ↦
      toLex (s.card, toLex (toColex (s.image foldWedgeMap), toColex s)))
    (fun _ _ h ↦
      toColex_inj.mp (Prod.ext_iff.mp (ofLex_inj.mp (Prod.ext_iff.mp (ofLex_inj.mp h)).2)).2)

private lemma wedgePullbackOrder_wellOrder :
    IsSimplicialWellOrder (Fin 5) wedgePullbackOrder := by
  refine isSimplicialWellOrder_of_finite wedgePullbackOrder fun {σ τ} hστ ↦ ?_
  change toLex (σ.card, toLex (toColex (σ.image foldWedgeMap), toColex σ)) ≤
    toLex (τ.card, toLex (toColex (τ.image foldWedgeMap), toColex τ))
  by_cases heq : σ = τ
  · subst heq; exact le_rfl
  · exact le_of_lt (Prod.Lex.left _ _
      (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, heq⟩)))

/-- Example 4.12 (lines 867–870): Folding a wedge of two triangles `{0, 1, 2}` and `{0, 3, 4}`
onto a single triangle `{0, 1, 2}` yields a dimension-preserving (and order-preserving) simplicial
map that is not injective. -/
theorem wedgeTrianglesMap_dimPreserving_not_injective :
    ∃ (ord5 : LinearOrder (Finset (Fin 5))) (_ : IsSimplicialWellOrder (Fin 5) ord5)
      (ord3 : LinearOrder (Finset (Fin 3))) (_ : IsSimplicialWellOrder (Fin 3) ord3)
      (X : PreAbstractSimplicialComplex (Fin 5)) (Y : PreAbstractSimplicialComplex (Fin 3))
      (f : SimplicialMap X Y),
      IsDimensionPreservingSimplicialMap f ∧
      IsOrderPreservingSimplicialMap ord5 ord3 f ∧
      ¬ Function.Injective f := by
  let X : PreAbstractSimplicialComplex (Fin 5) := finsetClosureComplex {{0, 1, 2}, {0, 3, 4}}
  let Y : PreAbstractSimplicialComplex (Fin 3) := finsetClosureComplex {{0, 1, 2}}
  let f : SimplicialMap X Y :=
    { toFun := foldWedgeMap
      map_face' := by
        intro s ⟨hs_ne, t, ht, hst⟩
        refine ⟨Finset.image_nonempty.mpr hs_ne, {0, 1, 2}, Finset.mem_singleton_self _,
          (Finset.image_subset_image hst).trans ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> decide }
  have hf_dim : IsDimensionPreservingSimplicialMap f := by
    intro s ⟨_, t, ht, hst⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact subset_triple_dim_preserving hst rfl rfl rfl
    · exact subset_triple_dim_preserving hst rfl rfl rfl
  have hf_ord : IsOrderPreservingSimplicialMap wedgePullbackOrder (finGradedColexOrder 3) f := by
    intro s t hs ht hst
    have hds : (s.image foldWedgeMap).card = s.card := hf_dim hs
    have hdt : (t.image foldWedgeMap).card = t.card := hf_dim ht
    change toLex (s.card, toLex (toColex (s.image foldWedgeMap), toColex s)) ≤
      toLex (t.card, toLex (toColex (t.image foldWedgeMap), toColex t)) at hst
    change toLex ((s.image foldWedgeMap).card, toColex (s.image foldWedgeMap)) ≤
      toLex ((t.image foldWedgeMap).card, toColex (t.image foldWedgeMap))
    rw [hds, hdt]
    simp only [Prod.Lex.le_iff, ofLex_toLex] at hst ⊢
    rcases hst with hlt | ⟨heq, hrest⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rcases hrest with hlt2 | ⟨heq2, _⟩
      · exact le_of_lt hlt2
      · exact le_of_eq heq2
  refine ⟨wedgePullbackOrder, wedgePullbackOrder_wellOrder,
    finGradedColexOrder 3, finGradedColexOrder_wellOrder 3,
    X, Y, f, hf_dim, hf_ord, fun hinj ↦ ?_⟩
  have h13 : (1 : Fin 5) = 3 := hinj (by decide : f 1 = f 3)
  revert h13; decide

/-- Objects of the subcategory of finite ordered simplicial complexes in universe `u`. -/
structure OrderedSimplicialComplex where
  /-- Vertex type. -/
  Vertex : Type u
  /-- Decidable equality on vertices. -/
  [decEq : DecidableEq Vertex]
  /-- Underlying abstract simplicial complex. -/
  complex : PreAbstractSimplicialComplex Vertex
  /-- Finiteness of faces. -/
  faces_finite : complex.faces.Finite
  /-- Linear order on finite subsets of vertices. -/
  simplexOrder : LinearOrder (Finset Vertex)
  /-- Well-foundedness and face-monotonicity of the simplex order. -/
  wellOrder : IsSimplicialWellOrder Vertex simplexOrder

/-- Morphisms of finite ordered simplicial complexes: order-preserving, dimension-preserving, and
edge-injective simplicial maps. -/
structure OrderedSimplicialHom (X Y : OrderedSimplicialComplex.{u}) where
  /-- Underlying simplicial map. -/
  toSimplicialMap :
    @PreAbstractSimplicialComplex.SimplicialMap X.Vertex Y.Vertex Y.decEq X.complex Y.complex
  /-- Preservation of simplex dimension. -/
  dimPreserving :
    @IsDimensionPreservingSimplicialMap X.Vertex Y.Vertex Y.decEq
      X.complex Y.complex toSimplicialMap
  /-- Preservation of simplex order. -/
  orderPreserving :
    @IsOrderPreservingSimplicialMap X.Vertex Y.Vertex Y.decEq X.simplexOrder Y.simplexOrder
      X.complex Y.complex toSimplicialMap
  /-- Injectivity on `1`-simplices. -/
  edgeInjective :
    Set.InjOn (fun σ : Finset X.Vertex ↦ @Finset.image _ _ Y.decEq toSimplicialMap σ)
      {σ : Finset X.Vertex | σ ∈ X.complex ∧ σ.card = 2}

/-- Extensionality for morphisms of `OrderedSimplicialComplex`. -/
@[ext]
lemma OrderedSimplicialHom.ext {X Y : OrderedSimplicialComplex.{u}}
    {f g : OrderedSimplicialHom X Y} (h : f.toSimplicialMap = g.toSimplicialMap) : f = g := by
  cases f; cases g; congr

/-- Category structure on `OrderedSimplicialComplex.{u}` with order-preserving,
dimension-preserving, and edge-injective simplicial maps as morphisms. -/
instance OrderedSimplicialComplex.instCategory :
    Category.{u, u + 1} OrderedSimplicialComplex.{u} where
  Hom X Y := OrderedSimplicialHom X Y
  id X :=
    let _ := X.decEq
    { toSimplicialMap := PreAbstractSimplicialComplex.SimplicialMap.id X.complex
      dimPreserving := fun _ _ ↦ by simp
      orderPreserving := fun _ _ _ _ h ↦ by simpa using h
      edgeInjective := fun _ _ _ _ h ↦ by simpa using h }
  comp {X Y Z} f g :=
    let _ := Y.decEq
    let _ := Z.decEq
    { toSimplicialMap := g.toSimplicialMap.comp f.toSimplicialMap
      dimPreserving := fun σ hσ ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image]
        exact (g.dimPreserving (f.toSimplicialMap.map_face hσ)).trans (f.dimPreserving hσ)
      orderPreserving := fun σ τ hσ hτ hle ↦ by
        rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image,
          ← Finset.image_image]
        exact g.orderPreserving (f.toSimplicialMap.map_face hσ) (f.toSimplicialMap.map_face hτ)
          (f.orderPreserving hσ hτ hle)
      edgeInjective := fun σ hσ τ hτ heq ↦ by
        simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_comp, ← Finset.image_image] at heq
        have h1 := g.edgeInjective ⟨f.toSimplicialMap.map_face hσ.1,
          (f.dimPreserving hσ.1).trans hσ.2⟩
          ⟨f.toSimplicialMap.map_face hτ.1, (f.dimPreserving hτ.1).trans hτ.2⟩ heq
        exact f.edgeInjective hσ hτ h1 }
  id_comp {X Y} f := OrderedSimplicialHom.ext (by
    let _ := X.decEq
    let _ := Y.decEq
    exact PreAbstractSimplicialComplex.SimplicialMap.comp_id f.toSimplicialMap)
  comp_id {X Y} f := OrderedSimplicialHom.ext (by
    let _ := Y.decEq
    exact PreAbstractSimplicialComplex.SimplicialMap.id_comp f.toSimplicialMap)
  assoc {W X Y Z} f g h := OrderedSimplicialHom.ext (by
    let _ := X.decEq
    let _ := Y.decEq
    let _ := Z.decEq
    exact (PreAbstractSimplicialComplex.SimplicialMap.comp_assoc
      h.toSimplicialMap g.toSimplicialMap f.toSimplicialMap).symm)

private lemma orderedSimplicialHom_id_toSimplicialMap (X : OrderedSimplicialComplex.{u}) :
    let _ := X.decEq
    (𝟙 X : OrderedSimplicialHom X X).toSimplicialMap =
      PreAbstractSimplicialComplex.SimplicialMap.id X.complex :=
  rfl

private lemma orderedSimplicialHom_comp_toSimplicialMap
    {X Y Z : OrderedSimplicialComplex.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let _ := Y.decEq
    let _ := Z.decEq
    (f ≫ g : OrderedSimplicialHom X Z).toSimplicialMap =
      (g : OrderedSimplicialHom Y Z).toSimplicialMap.comp
        (f : OrderedSimplicialHom X Y).toSimplicialMap :=
  rfl

/-- Object action of the endofunctor `τ_1`: `τ_1(X) = X ⊟_1 T_X`. -/
@[expose] def tauOneObj (k : Type v) [Ring k] [IsDomain k]
    (X : OrderedSimplicialComplex.{u}) : OrderedSimplicialComplex.{u} where
  Vertex := X.Vertex
  decEq := X.decEq
  complex :=
    simplicialDiff X.complex (orderMinimalSpanningTree X.wellOrder X.complex X.faces_finite k) 1
  faces_finite := X.faces_finite.subset (simplicialDiff_le _ _ 1)
  simplexOrder := X.simplexOrder
  wellOrder := X.wellOrder

/-- Morphism action of the endofunctor `τ_1`: restricts `f : X ⟶ Y` to
`τ_1(f) : X ⊟_1 T_X ⟶ Y ⊟_1 T_Y`. -/
@[expose] def tauOneMap (k : Type v) [Ring k] [IsDomain k]
    {X Y : OrderedSimplicialComplex.{u}} (f : OrderedSimplicialHom X Y) :
    OrderedSimplicialHom (tauOneObj k X) (tauOneObj k Y) :=
  let _ := Y.decEq
  { toSimplicialMap :=
      @PreAbstractSimplicialComplex.SimplicialMap.mk X.Vertex Y.Vertex Y.decEq
        (tauOneObj k X).complex (tauOneObj k Y).complex f.toSimplicialMap fun {_} hσ ↦
          simplicialMap_simplicialDiff_one_subset X.wellOrder Y.wellOrder
            X.faces_finite Y.faces_finite
            f.toSimplicialMap f.dimPreserving f.orderPreserving f.edgeInjective k hσ
    dimPreserving := fun _ hσ ↦ f.dimPreserving hσ.1
    orderPreserving := fun _ _ hσ hτ hle ↦ f.orderPreserving hσ.1 hτ.1 hle
    edgeInjective := fun _ hσ _ hτ heq ↦
      f.edgeInjective ⟨hσ.1.1, hσ.2⟩ ⟨hτ.1.1, hτ.2⟩ heq }

/-- Corollary 4.13: The endofunctor
`τ_1 : OrderedSimplicialComplex.{u} ⥤ OrderedSimplicialComplex.{u}` sending `X ↦ X ⊟_1 T_X` and
restricting order-preserving, dimension-preserving, edge-injective morphisms. -/
@[expose] def tauOneEndofunctor (k : Type v) [Ring k] [IsDomain k] :
    OrderedSimplicialComplex.{u} ⥤ OrderedSimplicialComplex.{u} where
  obj := tauOneObj k
  map := tauOneMap k
  map_id X := OrderedSimplicialHom.ext (by
    let _ := X.decEq
    let _ : DecidableEq (tauOneObj k X).Vertex := (tauOneObj k X).decEq
    rw [orderedSimplicialHom_id_toSimplicialMap]
    exact DFunLike.ext _ _ fun v ↦ by
      have hid1 : (tauOneMap k (𝟙 X)).toSimplicialMap v =
          (𝟙 X : OrderedSimplicialHom X X).toSimplicialMap v := rfl
      have hid2 : (PreAbstractSimplicialComplex.SimplicialMap.id X.complex) v = v :=
        PreAbstractSimplicialComplex.SimplicialMap.id_apply v
      have hid3 : (PreAbstractSimplicialComplex.SimplicialMap.id (tauOneObj k X).complex) v = v :=
        PreAbstractSimplicialComplex.SimplicialMap.id_apply v
      rw [hid1, orderedSimplicialHom_id_toSimplicialMap, hid2, hid3])
  map_comp {X Y Z} f g := OrderedSimplicialHom.ext (by
    let _ := Y.decEq
    let _ := Z.decEq
    let _ : DecidableEq (tauOneObj k Y).Vertex := (tauOneObj k Y).decEq
    let _ : DecidableEq (tauOneObj k Z).Vertex := (tauOneObj k Z).decEq
    rw [orderedSimplicialHom_comp_toSimplicialMap]
    exact DFunLike.ext _ _ fun v ↦ by
      have hc1 : (tauOneMap k (f ≫ g) : OrderedSimplicialHom (tauOneObj k X) (tauOneObj k Z)
          ).toSimplicialMap v =
          ((g : OrderedSimplicialHom Y Z).toSimplicialMap.comp
            (f : OrderedSimplicialHom X Y).toSimplicialMap) v := rfl
      have hc2 : ((g : OrderedSimplicialHom Y Z).toSimplicialMap.comp
          (f : OrderedSimplicialHom X Y).toSimplicialMap) v =
          g.toSimplicialMap (f.toSimplicialMap v) :=
        PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ v
      have hc3 : ((tauOneMap k g).toSimplicialMap.comp
          (tauOneMap k f).toSimplicialMap) v =
          (tauOneMap k g).toSimplicialMap ((tauOneMap k f).toSimplicialMap v) :=
        PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ v
      rw [hc1, hc2, hc3]
      rfl)

/-- Corollary 4.13: `τ_1` is faithful on morphisms. -/
theorem tauOneMap_injective (k : Type v) [Ring k] [IsDomain k]
    {X Y : OrderedSimplicialComplex.{u}} {f g : OrderedSimplicialHom X Y}
    (h : tauOneMap k f = tauOneMap k g) : f = g := by
  exact OrderedSimplicialHom.ext (DFunLike.ext _ _ fun v ↦ congrArg
    (fun m : OrderedSimplicialHom (tauOneObj k X) (tauOneObj k Y) ↦ m.toSimplicialMap v) h)

/-- Corollary 4.13: `tauOneEndofunctor k` is a faithful functor. -/
theorem faithful_tauOneEndofunctor (k : Type v) [Ring k] [IsDomain k] :
    (tauOneEndofunctor.{v, u} k).Faithful where
  map_injective := by
    intro X Y f g h
    exact tauOneMap_injective k (f := f) (g := g) h

@[instance_reducible]
private def uliftFinGradedColexOrder (n : ℕ) : LinearOrder (Finset (ULift.{u} (Fin n))) :=
  LinearOrder.lift'
    (fun s : Finset (ULift.{u} (Fin n)) ↦
      toLex ((Finset.image ULift.down s).card, toColex (Finset.image ULift.down s)))
    fun _ _ h ↦ Finset.image_injective ULift.down_injective
      (toColex_inj.mp (Prod.ext_iff.mp (ofLex_inj.mp h)).2)

private lemma uliftFinGradedColexOrder_wellOrder (n : ℕ) :
    IsSimplicialWellOrder (ULift.{u} (Fin n)) (uliftFinGradedColexOrder.{u} n) := by
  refine isSimplicialWellOrder_of_finite (uliftFinGradedColexOrder.{u} n) fun {σ τ} hστ ↦ ?_
  change toLex ((σ.image ULift.down).card, toColex (σ.image ULift.down)) ≤
    toLex ((τ.image ULift.down).card, toColex (τ.image ULift.down))
  by_cases heq : σ = τ
  · subst heq; exact le_rfl
  · have himg : σ.image ULift.down ⊂ τ.image ULift.down :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image hστ,
        fun h ↦ heq (Finset.image_injective ULift.down_injective h)⟩
    exact le_of_lt (Prod.Lex.left _ _ (Finset.card_lt_card himg))

/-- `τ_1` is not full in general: on two disjoint edges `X = {{0, 1}, {2, 3}}`, `τ_1(X)` deletes
all edges, so collapsing all four isolated vertices of `τ_1(X)` to `0` defines an endomorphism of
`τ_1(X)` that does not lift to a dimension-preserving endomorphism of `X`. -/
theorem not_tauOneMap_surjective (k : Type v) [Ring k] [IsDomain k] :
    ∃ (X : OrderedSimplicialComplex.{u})
      (h : OrderedSimplicialHom (tauOneObj k X) (tauOneObj k X)),
      ∀ f : OrderedSimplicialHom X X, tauOneMap k f ≠ h := by
  let ord4 : LinearOrder (Finset (ULift.{u} (Fin 4))) := uliftFinGradedColexOrder.{u} 4
  let hwo4 : IsSimplicialWellOrder (ULift.{u} (Fin 4)) ord4 :=
    uliftFinGradedColexOrder_wellOrder.{u} 4
  let X0 : PreAbstractSimplicialComplex (Fin 4) :=
    finsetClosureComplex {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}}
  let Xc : PreAbstractSimplicialComplex (ULift.{u} (Fin 4)) :=
    { faces := Finset.image ULift.down ⁻¹' X0.faces
      isRelLowerSet_faces := fun {σ} hσ ↦ by
        refine ⟨(Finset.image_nonempty.mp (X0.isRelLowerSet_faces hσ).1), fun τ hτσ hτ ↦ ?_⟩
        exact X0.isRelLowerSet_faces.mem_of_le hσ (Finset.image_subset_image hτσ)
          (Finset.image_nonempty.mpr hτ) }
  have hXc_fin : Xc.faces.Finite := by
    change Set.Finite {σ : Finset (ULift.{u} (Fin 4)) | σ ∈ Xc}
    exact Set.toFinite _
  let X : OrderedSimplicialComplex.{u} :=
    { Vertex := ULift.{u} (Fin 4)
      decEq := inferInstance
      complex := Xc
      faces_finite := hXc_fin
      simplexOrder := ord4
      wellOrder := hwo4 }
  let u0 : ULift.{u} (Fin 4) := ULift.up 0
  let u1 : ULift.{u} (Fin 4) := ULift.up 1
  let u2 : ULift.{u} (Fin 4) := ULift.up 2
  let u3 : ULift.{u} (Fin 4) := ULift.up 3
  have h0_mem : ({u0} : Finset (ULift.{u} (Fin 4))) ∈ Xc := by
    change ({0} : Finset (Fin 4)) ∈ X0
    exact ⟨by decide, {0}, by simp, Finset.Subset.rfl⟩
  have hno_edges : ∀ s ∈ (tauOneObj k X).complex, s.card ≤ 1 := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hnot_TX : s ∉ orderMinimalSpanningTree hwo4 Xc hXc_fin k := by
      rcases hs.2 with hle1 | ⟨_, hn⟩
      · exact absurd hle1 (not_le_of_gt hgt)
      · exact hn
    have hTX := isOrderMinimalSpanningTree_orderMinimalSpanningTree hwo4 Xc hXc_fin k
    let _ := vertexLinearOrderOfSimplexOrder ord4
    have h01 : ({u0, u1} : Finset (ULift.{u} (Fin 4))) ∈ Xc := by
      change (Finset.image ULift.down ({u0, u1} : Finset (ULift.{u} (Fin 4)))) ∈ X0
      have himg : Finset.image ULift.down ({u0, u1} : Finset (ULift.{u} (Fin 4))) = {0, 1} := by
        ext x; simp [u0, u1]
      rw [himg]; exact ⟨by decide, {0, 1}, by simp, Finset.Subset.rfl⟩
    have h23 : ({u2, u3} : Finset (ULift.{u} (Fin 4))) ∈ Xc := by
      change (Finset.image ULift.down ({u2, u3} : Finset (ULift.{u} (Fin 4)))) ∈ X0
      have himg : Finset.image ULift.down ({u2, u3} : Finset (ULift.{u} (Fin 4))) = {2, 3} := by
        ext x; simp [u2, u3]
      rw [himg]; exact ⟨by decide, {2, 3}, by simp, Finset.Subset.rfl⟩
    have h2_mem : ({u2} : Finset (ULift.{u} (Fin 4))) ∈ Xc := by
      change ({2} : Finset (Fin 4)) ∈ X0
      exact ⟨by decide, {2}, by simp, Finset.Subset.rfl⟩
    have hXc_st : IsHomologicalSpanningTree Xc k Xc :=
      { le := le_refl Xc
        zero_simplices_eq := fun _ ↦ Iff.rfl
        boundary_one_injective := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          let e01 : Xc.Simplex 1 := ⟨{u0, u1}, ⟨h01, by
            rw [Finset.card_pair]; exact fun h ↦ by cases congrArg ULift.down h⟩⟩
          let e23 : Xc.Simplex 1 := ⟨{u2, u3}, ⟨h23, by
            rw [Finset.card_pair]; exact fun h ↦ by cases congrArg ULift.down h⟩⟩
          have h01' : Finset.image ULift.down e01.1 = {0, 1} := by ext x; simp [e01, u0, u1]
          have h23' : Finset.image ULift.down e23.1 = {2, 3} := by ext x; simp [e23, u2, u3]
          have hsupp : z.support ⊆ {e01, e23} := by
            intro e _
            simp only [Finset.mem_insert, Finset.mem_singleton]
            obtain ⟨hs'_ne, t', ht', hst'⟩ := e.2.1
            have hc : (Finset.image ULift.down e.1).card = 2 := by
              rw [Finset.card_image_of_injective _ ULift.down_injective, e.2.2]
            have himg_ne : (Finset.image ULift.down e.1).Nonempty :=
              Finset.image_nonempty.mpr (Finset.card_pos.mp (by omega))
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
            rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
            all_goals first
              | rw [subset_singleton_eq himg_ne hst'] at hc; simp at hc
              | rcases subset_pair_cases himg_ne hst' with h | h | h
                · rw [h] at hc; simp at hc
                · rw [h] at hc; simp at hc
                · first
                  | exact Or.inl (Subtype.ext (Finset.image_injective ULift.down_injective
                      (h.trans h01'.symm)))
                  | exact Or.inr (Subtype.ext (Finset.image_injective ULift.down_injective
                      (h.trans h23'.symm)))
          have hbd := LinearMap.mem_ker.mp hz
          rw [simplicialBoundary_apply_of_subset Xc k z hsupp] at hbd
          have hne0123 : e01 ≠ e23 := fun h ↦ by
            have hv := congrArg (fun s : Xc.Simplex 1 ↦ Finset.image ULift.down s.1) h
            rw [h01', h23'] at hv; revert hv; decide
          rw [Finset.sum_pair hne0123, simplicialBoundary_zero_single,
            simplicialBoundary_zero_single] at hbd
          let v0 : Xc.Simplex 0 := ⟨{u0}, ⟨h0_mem, Finset.card_singleton u0⟩⟩
          let v2 : Xc.Simplex 0 := ⟨{u2}, ⟨h2_mem, Finset.card_singleton u2⟩⟩
          have hbd0 := congrFun (congrArg DFunLike.coe hbd) v0
          have hbd2 := congrFun (congrArg DFunLike.coe hbd) v2
          have hlt01 :
              @LT.lt (ULift.{u} (Fin 4)) (vertexLinearOrderOfSimplexOrder ord4).toLT u0 u1 := by
            have h0s : Finset.image ULift.down ({u0} : Finset (ULift.{u} (Fin 4))) = {0} := by
              ext x; simp [u0]
            have h1s : Finset.image ULift.down ({u1} : Finset (ULift.{u} (Fin 4))) = {1} := by
              ext x; simp [u1]
            change toLex ((Finset.image ULift.down {u0}).card,
                toColex (Finset.image ULift.down {u0})) <
              toLex ((Finset.image ULift.down {u1}).card,
                toColex (Finset.image ULift.down {u1}))
            rw [h0s, h1s]
            simp only [Finset.card_singleton]
            exact Prod.Lex.right _
              (Finset.Colex.singleton_lt_singleton.mpr (by decide : (0 : Fin 4) < 1))
          have hlt23 :
              @LT.lt (ULift.{u} (Fin 4)) (vertexLinearOrderOfSimplexOrder ord4).toLT u2 u3 := by
            have h2s : Finset.image ULift.down ({u2} : Finset (ULift.{u} (Fin 4))) = {2} := by
              ext x; simp [u2]
            have h3s : Finset.image ULift.down ({u3} : Finset (ULift.{u} (Fin 4))) = {3} := by
              ext x; simp [u3]
            change toLex ((Finset.image ULift.down {u2}).card,
                toColex (Finset.image ULift.down {u2})) <
              toLex ((Finset.image ULift.down {u3}).card,
                toColex (Finset.image ULift.down {u3}))
            rw [h2s, h3s]
            simp only [Finset.card_singleton]
            exact Prod.Lex.right _
              (Finset.Colex.singleton_lt_singleton.mpr (by decide : (2 : Fin 4) < 3))
          obtain ⟨hemb01_0, hemb01_1⟩ := vertexEmbedding_pair_mem_aux e01 hlt01
            (by simp [e01]) (by simp [e01])
          obtain ⟨hemb23_0, hemb23_1⟩ := vertexEmbedding_pair_mem_aux e23 hlt23
            (by simp [e23]) (by simp [e23])
          have hface_ne : ∀ (e : Xc.Simplex 1) (i : Fin 2) (v : Xc.Simplex 0)
              (w : ULift.{u} (Fin 4)), w ∈ (Simplex.face e i).1 → w ∉ v.1 →
              Simplex.face e i ≠ v := fun _ _ _ _ hw hnv h ↦ hnv (h ▸ hw)
          have hne_up : ∀ {a b : Fin 4}, a ≠ b → ULift.up.{u} a ≠ ULift.up.{u} b :=
            fun h h' ↦ h (congrArg ULift.down h')
          have h01_f0 : Simplex.face e01 0 ≠ v0 := hface_ne e01 0 v0 u1
            (by rw [Simplex.face_zero_one_val, hemb01_1]; simp)
            (fun h ↦ hne_up (by decide : (1 : Fin 4) ≠ 0) (Finset.mem_singleton.mp h))
          have h01_f1 : Simplex.face e01 1 = v0 :=
            Subtype.ext (by rw [Simplex.face_one_one_val, hemb01_0])
          have h23_f0_ne0 : Simplex.face e23 0 ≠ v0 := hface_ne e23 0 v0 u3
            (by rw [Simplex.face_zero_one_val, hemb23_1]; simp)
            (fun h ↦ hne_up (by decide : (3 : Fin 4) ≠ 0) (Finset.mem_singleton.mp h))
          have h23_f1_ne0 : Simplex.face e23 1 ≠ v0 := hface_ne e23 1 v0 u2
            (by rw [Simplex.face_one_one_val, hemb23_0]; simp)
            (fun h ↦ hne_up (by decide : (2 : Fin 4) ≠ 0) (Finset.mem_singleton.mp h))
          have h01_f0_ne2 : Simplex.face e01 0 ≠ v2 := hface_ne e01 0 v2 u1
            (by rw [Simplex.face_zero_one_val, hemb01_1]; simp)
            (fun h ↦ hne_up (by decide : (1 : Fin 4) ≠ 2) (Finset.mem_singleton.mp h))
          have h01_f1_ne2 : Simplex.face e01 1 ≠ v2 := hface_ne e01 1 v2 u0
            (by rw [Simplex.face_one_one_val, hemb01_0]; simp)
            (fun h ↦ hne_up (by decide : (0 : Fin 4) ≠ 2) (Finset.mem_singleton.mp h))
          have h23_f0 : Simplex.face e23 0 ≠ v2 := hface_ne e23 0 v2 u3
            (by rw [Simplex.face_zero_one_val, hemb23_1]; simp)
            (fun h ↦ hne_up (by decide : (3 : Fin 4) ≠ 2) (Finset.mem_singleton.mp h))
          have h23_f1 : Simplex.face e23 1 = v2 :=
            Subtype.ext (by rw [Simplex.face_one_one_val, hemb23_0])
          simp only [Finsupp.add_apply, Finsupp.sub_apply, single_apply, Finsupp.zero_apply]
            at hbd0 hbd2
          simp only [h01_f0, h01_f1, h23_f0_ne0, h23_f1_ne0, ↓reduceIte, zero_sub, neg_zero,
            add_zero, neg_eq_zero] at hbd0
          simp only [h01_f0_ne2, h01_f1_ne2, h23_f0, h23_f1, ↓reduceIte, zero_sub, neg_zero,
            zero_add, neg_eq_zero] at hbd2
          ext e
          simp only [Finsupp.zero_apply]
          by_cases he : e ∈ z.support
          · rcases Finset.mem_insert.mp (hsupp he) with rfl | h23m
            · exact hbd0
            · rw [Finset.mem_singleton.mp h23m]; exact hbd2
          · exact Finsupp.notMem_support_iff.mp he
        boundary_zero_range_eq := by simp }
    have hTX_eq : orderMinimalSpanningTree hwo4 Xc hXc_fin k = Xc :=
      hTX.unique ⟨hXc_st, fun T' hT' ↦
        subset_imp_setLexGE (α := Finset (ULift.{u} (Fin 4))) (A := T'.faces) (B := Xc.faces)
          hwo4.wf hT'.le⟩
    rw [hTX_eq] at hnot_TX
    exact hnot_TX hs.1
  have himg0 : ∀ {s : Finset (ULift.{u} (Fin 4))},
      s.Nonempty → s.image (fun _ ↦ u0) = {u0} := by
    intro s ⟨x, hx⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, hx, hy.symm⟩⟩
  let h : tauOneObj k X ⟶ tauOneObj k X :=
    ({ toSimplicialMap :=
        @PreAbstractSimplicialComplex.SimplicialMap.mk (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4))
          inferInstance (tauOneObj k X).complex (tauOneObj k X).complex (fun _ ↦ u0)
          fun s hs ↦ by
            have hne : s.Nonempty := ((tauOneObj k X).complex.isRelLowerSet_faces hs).1
            rw [himg0 hne]
            exact ⟨h0_mem, Or.inl (by simp)⟩
       dimPreserving := fun s hs ↦ by
        have hne : s.Nonempty := ((tauOneObj k X).complex.isRelLowerSet_faces hs).1
        have hc1 : s.card = 1 := le_antisymm (hno_edges s hs) (Finset.card_pos.mpr hne)
        have himg : @Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance
            (fun _ ↦ u0) s = {u0} := himg0 hne
        change (@Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance
            (fun _ ↦ u0) s).card = s.card
        rw [himg, Finset.card_singleton, hc1]
       orderPreserving := fun s t hs ht _ ↦ by
        have himg_s : @Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance
            (fun _ ↦ u0) s = {u0} :=
          himg0 ((tauOneObj k X).complex.isRelLowerSet_faces hs).1
        have himg_t : @Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance
            (fun _ ↦ u0) t = {u0} :=
          himg0 ((tauOneObj k X).complex.isRelLowerSet_faces ht).1
        change @LE.le (Finset (ULift.{u} (Fin 4))) ord4.toLE
          (@Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance (fun _ ↦ u0) s)
          (@Finset.image (ULift.{u} (Fin 4)) (ULift.{u} (Fin 4)) inferInstance (fun _ ↦ u0) t)
        rw [himg_s, himg_t]
        exact ord4.le_refl {u0}
       edgeInjective := fun _ hs _ _ _ ↦ absurd hs.2 (by have := hno_edges _ hs.1; omega) } :
      OrderedSimplicialHom (tauOneObj k X) (tauOneObj k X))
  refine ⟨X, h, fun f hf ↦ ?_⟩
  have hf0 : ∀ v : ULift.{u} (Fin 4), f.toSimplicialMap v = u0 := fun v ↦
    congrArg (fun m : tauOneObj k X ⟶ tauOneObj k X ↦ m.toSimplicialMap v) hf
  have h01 : ({u0, u1} : Finset (ULift.{u} (Fin 4))) ∈ X.complex := by
    change (Finset.image ULift.down ({u0, u1} : Finset (ULift.{u} (Fin 4)))) ∈ X0
    have himg : Finset.image ULift.down ({u0, u1} : Finset (ULift.{u} (Fin 4))) = {0, 1} := by
      ext x; simp [u0, u1]
    rw [himg]; exact ⟨by decide, {0, 1}, by simp, Finset.Subset.rfl⟩
  have hdim := f.dimPreserving h01
  have himg : ({u0, u1} : Finset (ULift.{u} (Fin 4))).image f.toSimplicialMap = {u0} := by
    ext x; simp [hf0]
  have hne01 : u0 ≠ u1 := fun h'' ↦ by cases congrArg ULift.down h''
  rw [himg, Finset.card_singleton, Finset.card_pair hne01] at hdim
  simp at hdim

/-- Corollary 4.13: `tauOneEndofunctor k` is not full in general. -/
theorem isEmpty_full_tauOneEndofunctor (k : Type v) [Ring k] [IsDomain k] :
    IsEmpty (tauOneEndofunctor.{v, u} k).Full := by
  refine ⟨fun hfull ↦ ?_⟩
  obtain ⟨X, h, hno⟩ := not_tauOneMap_surjective.{v, u} k
  exact hno ((tauOneEndofunctor.{v, u} k).preimage h) ((tauOneEndofunctor.{v, u} k).map_preimage h)

/-- Remark 4.14 (lines 884–894): Every subcomplex inclusion `A ≤ X` defines a morphism
`subcomplexInclOrderedHom` in `OrderedSimplicialComplex.{u}` with respect to the restricted
simplex order on `A`. -/
@[expose] def subcomplexInclOrderedHom {V : Type u} [DecidableEq V]
    {ordV : LinearOrder (Finset V)} (hwoV : IsSimplicialWellOrder V ordV)
    {A X : PreAbstractSimplicialComplex V} (hAX : A ≤ X) (hXfin : X.faces.Finite) :
    OrderedSimplicialHom
      (OrderedSimplicialComplex.mk V A (hXfin.subset hAX) ordV hwoV)
      (OrderedSimplicialComplex.mk V X hXfin ordV hwoV) where
  toSimplicialMap :=
    { toFun := id
      map_face' := fun {σ} hσ ↦ by
        rw [Finset.image_id]
        exact hAX hσ }
  dimPreserving := fun σ _ ↦ by
    change (Finset.image id σ).card = σ.card
    simp
  orderPreserving := fun σ τ _ _ hle ↦ by
    change @LE.le (Finset V) ordV.toLE (Finset.image id σ) (Finset.image id τ)
    simpa using hle
  edgeInjective := fun σ _ τ _ heq ↦ by
    change Finset.image id σ = Finset.image id τ at heq
    simpa using heq

/-- Remark 4.14 (lines 884–894): Applying `tauOneEndofunctor k` to the canonical subcomplex
inclusion `A ↪ X` gives `τ_1(i) : A ⊟_1 T_A ⟶ X ⊟_1 T_X`, which directly recovers the set
inclusion `A_1 \ T_A ⊆ X_1 \ T_X` of Lemma 4.7 / Theorem 4.8. -/
theorem tauOne_subcomplexIncl_diff_subset {V : Type u}
    {ordV : LinearOrder (Finset V)} (hwoV : IsSimplicialWellOrder V ordV)
    {A X : PreAbstractSimplicialComplex V} (hAX : A ≤ X) (hXfin : X.faces.Finite)
    (k : Type v) [Ring k] [IsDomain k] {σ : Finset V} (hσ2 : σ.card = 2)
    (hσA : σ ∈ A) (hσTA : σ ∉ orderMinimalSpanningTree hwoV A (hXfin.subset hAX) k) :
    σ ∈ X ∧ σ ∉ orderMinimalSpanningTree hwoV X hXfin k := by
  classical
  let XA := OrderedSimplicialComplex.mk V A (hXfin.subset hAX) ordV hwoV
  let XX := OrderedSimplicialComplex.mk V X hXfin ordV hwoV
  have hmem : σ ∈ (tauOneObj k XA).complex := ⟨hσA, Or.inr ⟨hσ2, hσTA⟩⟩
  let fmor : OrderedSimplicialHom (tauOneObj k XA) (tauOneObj k XX) :=
    tauOneMap k (subcomplexInclOrderedHom hwoV hAX hXfin)
  have himg := fmor.toSimplicialMap.map_face hmem
  have himg_eq : @Finset.image V V XX.decEq id σ = σ := @Finset.image_id V σ _
  change @Finset.image V V XX.decEq id σ ∈ (tauOneObj k XX).complex at himg
  rw [himg_eq] at himg
  refine ⟨himg.1, ?_⟩
  rcases himg.2 with hle1 | ⟨_, hnot_TX⟩
  · omega
  · exact hnot_TX

end EndofunctorTauOne

end Papers.arxiv_2312_00235
