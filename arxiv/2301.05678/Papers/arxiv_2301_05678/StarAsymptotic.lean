module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Kirsch, JD Nir, "A Localized
   Approach to Generalized Turán Problems", arXiv:2301.05678 (v2),
   https://arxiv.org/abs/2301.05678v2, DOI: https://doi.org/10.37236/12132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2301_05678.StarCorollaries

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.MoonMoser
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Generalized Turán Results for Graphs with Dominating Vertices

Formalization of Theorem 5.6 (`thm:H`) and the concluding remark on cliques, stars, and
connected threshold graphs from Section 5.1.2 of Kirsch and Nir, *A Localized Approach to
Generalized Turán Problems* (`arXiv:2301.05678v2`, `version2.tex` lines 665–699), proved under
standard Lean axioms.

## Main declarations

* Copy-count decomposition and monotonicity: `copyCount_le_of_injective_hom`,
  `copyCount_top_eq_of_one_le_universalFinset`, `copyCount_cliqueUnion_const_eq`.
* Theorem 5.6(i) (`thm:H`, vertex order): `generalizedExtremalNumber_starGraph_le`,
  `copyCount_cliqueUnion_le_generalizedExtremalNumber_starGraph`,
  `tendsto_generalizedExtremalNumber_starGraph_div`,
  `isLittleO_generalizedExtremalNumber_starGraph`.
* Theorem 5.6(ii) (`thm:H`, edge count): `forall_exists_adj_of_two_le_universalFinset`,
  `generalizedEdgeExtremalNumber_starGraph_le`,
  `copyCount_cliqueUnion_le_generalizedEdgeExtremalNumber_starGraph`,
  `tendsto_generalizedEdgeExtremalNumber_starGraph_div`,
  `isLittleO_generalizedEdgeExtremalNumber_starGraph`.
* `r < t` boundary counterexample and remark on cliques, stars, and threshold graphs:
  `not_tendsto_generalizedExtremalNumber_top_fin_three_starGraph_two`,
  `one_le_card_universalFinset_top`, `one_le_card_universalFinset_starGraph`,
  `isThresholdGraph_iff_isCograph_and_isSplit`,
  `one_le_card_universalFinset_of_isThresholdGraph`.

## Formalization Notes

* In `thm:H` (`version2.tex` lines 671–680), the hypothesis `t ≤ r` (where `t = |V(H)|`) is
  tacitly omitted: when `r < t`, `K_r` contains `0` copies of `H`, so the ratio
  `ex(n, H, S_r) / N(H, ⌊n/r⌋ K_r)` is identically `0 / 0 = 0` and fails to tend to `1`
  (`not_tendsto_generalizedExtremalNumber_top_fin_three_starGraph_two`), and when `r = 1` the
  denominator `r.choose 2` vanishes in `(ii)`. Also in `version2.tex`, line 668 writes
  `\mex(n,H,S_r)` for `\mex(m,H,S_r)` and lines 689 and 691 write `K_{t-1}` for `K_{t-2}`.
-/

public section

namespace Papers.arxiv_2301_05678

open Filter Finset SimpleGraph
open scoped Asymptotics Topology

/-! ### 1. Exact Copy Counts on `K_r` and Disjoint Unions of `K_r` -/

section CopyCountDecomposition

private lemma connected_of_one_le_universalFinset {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hdom : 1 ≤ #(universalFinset H)) : H.Connected := by
  obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < #(universalFinset H))
  have _ : Nonempty W := ⟨w₀⟩
  have huniv : H.IsUniversal w₀ := mem_universalFinset_iff.mp hw₀
  classical
  exact Connected.mk fun u v ↦ by
    have hto0 : ∀ x : W, H.Reachable x w₀ := fun x ↦
      if hx : x = w₀ then hx ▸ Reachable.rfl else Adj.reachable (huniv (Ne.symm hx)).symm
    exact (hto0 u).trans (hto0 v).symm

/-- Any injective graph homomorphism `f : G₁ →g G₂` gives `G₁.copyCount H ≤ G₂.copyCount H`. -/
theorem copyCount_le_of_injective_hom {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ →g G₂) (hf : Function.Injective f)
    (H : SimpleGraph W) : G₁.copyCount H ≤ G₂.copyCount H := by
  classical
  let mapSub (T : G₁.Subgraph) : G₂.Subgraph :=
    { verts := f '' T.verts
      Adj := fun a b ↦ ∃ x y, T.Adj x y ∧ f x = a ∧ f y = b
      adj_sub := by rintro a b ⟨x, y, hxy, rfl, rfl⟩; exact f.map_rel (T.adj_sub hxy)
      edge_vert := by rintro a _ ⟨x, y, hxy, rfl, _⟩; exact ⟨x, T.edge_vert hxy, rfl⟩
      symm := ⟨fun _ _ ⟨x, y, hxy, hx, hy⟩ ↦ ⟨y, x, hxy.symm, hy, hx⟩⟩ }
  have hmem : ∀ T ∈ subgraphCopies G₁ H, mapSub T ∈ subgraphCopies G₂ H := fun T hT ↦ by
    obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
    let fE : T.verts ≃ (mapSub T).verts :=
      { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨Exists.choose y.2, (Exists.choose_spec y.2).1⟩
        left_inv := fun x ↦ Subtype.ext <| hf
          (Exists.choose_spec (⟨x.1, x.2, rfl⟩ : f x.1 ∈ f '' T.verts)).2
        right_inv := fun y ↦ Subtype.ext (Exists.choose_spec y.2).2 }
    refine mem_subgraphCopies_iff.mpr
      ⟨φ.trans { toEquiv := fE, map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (mapSub T).Adj (f a.1) (f b.1) ↔ T.Adj a.1 b.1
    constructor
    · rintro ⟨x, y, hxy, hxa, hyb⟩
      rw [← hf hxa, ← hf hyb]
      exact hxy
    · exact fun h ↦ ⟨a.1, b.1, h, rfl, rfl⟩
  have hinj : Set.InjOn mapSub (subgraphCopies G₁ H : Set G₁.Subgraph) := fun T₁ _ T₂ _ heq ↦ by
    have hv : f '' T₁.verts = f '' T₂.verts := congrArg Subgraph.verts heq
    have hadj : mapSub T₁ = mapSub T₂ := heq
    refine Subgraph.ext (hf.image_injective hv) (funext fun x ↦ funext fun y ↦ propext ?_)
    have h12 : (mapSub T₁).Adj (f x) (f y) ↔ (mapSub T₂).Adj (f x) (f y) := by rw [hadj]
    simp only [mapSub] at h12
    exact ⟨fun h ↦ by
      obtain ⟨x', y', h', hx', hy'⟩ := h12.mp ⟨x, y, h, rfl, rfl⟩
      rwa [← hf hx', ← hf hy'], fun h ↦ by
      obtain ⟨x', y', h', hx', hy'⟩ := h12.mpr ⟨x, y, h, rfl, rfl⟩
      rwa [← hf hx', ← hf hy']⟩
  rw [← card_subgraphCopies_eq_copyCount, ← card_subgraphCopies_eq_copyCount]
  exact card_le_card_of_injOn mapSub hmem hinj

private lemma copyCount_top_pos_of_le {W : Type*} [Fintype W] (H : SimpleGraph W) {r : ℕ}
    (hr : Fintype.card W ≤ r) : 0 < (⊤ : SimpleGraph (Fin r)).copyCount H := by
  rw [SimpleGraph.copyCount_pos]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin r) (by simpa using hr)
  exact ⟨{
    toHom := ⟨e, fun {u v} huv ↦ e.injective.ne (H.ne_of_adj huv)⟩
    injective' := e.injective }⟩

private lemma starWeight_top_eq_of_le {W : Type*} [Fintype W] {H : SimpleGraph W} {u r : ℕ}
    (hu1 : 1 ≤ u) (hdom : u ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r)
    {T : (⊤ : SimpleGraph (Fin r)).Subgraph}
    (hT : T ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) H) :
    starWeight (⊤ : SimpleGraph (Fin r)) (Fintype.card W) u T =
      1 / ((r - u).choose (Fintype.card W - u) : ℝ) := by
  have hcard_dom := card_subgraphDomFinset_eq_of_mem_subgraphCopies hT
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < #(subgraphDomFinset T))
  have hθ : starMaxDegree (⊤ : SimpleGraph (Fin r)) T = r - 1 := by
    rw [starMaxDegree_def]
    refine le_antisymm (Finset.sup_le fun w _ ↦ by simp) ?_
    calc r - 1 = (⊤ : SimpleGraph (Fin r)).degree v := by simp
      _ ≤ (subgraphDomFinset T).sup fun z ↦ (⊤ : SimpleGraph (Fin r)).degree z :=
        Finset.le_sup (f := fun z ↦ (⊤ : SimpleGraph (Fin r)).degree z) hv
  rw [starWeight_def, starAuxWeight_def, hθ]
  by_cases hut : Fintype.card W = u
  · simp [hut]
  · have hlt : u < Fintype.card W :=
      lt_of_le_of_ne (hdom.trans ((card_le_univ _).trans_eq (card_univ))) (Ne.symm hut)
    rw [show r - 1 - u + 1 = r - u by omega]

private lemma sum_starWeight_top_eq {W : Type*} [Fintype W] {H : SimpleGraph W} {u r : ℕ}
    (hu1 : 1 ≤ u) (hdom : u ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    ∑ T ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) H,
        starWeight (⊤ : SimpleGraph (Fin r)) (Fintype.card W) u T =
      (((⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount
        (dropUniversalVerts H u) : ℝ) / ((#(universalFinset H)).choose u : ℝ)) *
        ((⊤ : SimpleGraph (Fin r)).copyCount (⊤ : SimpleGraph (Fin u)) : ℝ) := by
  classical
  have hcardW_le : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
  by_cases hut : Fintype.card W = u
  · have hsub : Fintype.card W - u = 0 := by omega
    have hdom_eq : #(universalFinset H) = u := by omega
    have huniv : universalFinset H = univ := eq_univ_of_card _ (by simp [hdom_eq, hut])
    have eW : W ≃ Fin u := Fintype.equivFinOfCardEq hut
    have isoH : H ≃g (⊤ : SimpleGraph (Fin u)) :=
      { toEquiv := eW
        map_rel_iff' := fun {a b} ↦ by
          refine ⟨fun hab ↦ ?_, fun hab ↦ eW.injective.ne (H.ne_of_adj hab)⟩
          have ha : a ∈ universalFinset H := huniv ▸ mem_univ a
          exact (mem_universalFinset_iff.mp ha) (eW.injective.ne_iff.mp hab) }
    have hdrop1 : (⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount
        (dropUniversalVerts H u) = 1 := by
      have isoDrop : dropUniversalVerts H u ≃g (⊤ : SimpleGraph (Fin 0)) :=
        { toEquiv := finCongr hsub
          map_rel_iff' := fun {x _} ↦ (Fin.cast hsub x).elim0 }
      rw [copyCount_iso_congr .refl isoDrop, SimpleGraph.copyCount_top_eq_card_cliqueFinset,
        PaperLib.SimpleGraph.card_cliqueFinset_top, Fintype.card_fin]
      simp [hsub]
    have hcc : (⊤ : SimpleGraph (Fin r)).copyCount H =
        (⊤ : SimpleGraph (Fin r)).copyCount (⊤ : SimpleGraph (Fin u)) :=
      copyCount_iso_congr .refl isoH
    have hw1 : ∀ T ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) H,
        starWeight (⊤ : SimpleGraph (Fin r)) (Fintype.card W) u T = 1 := fun T hT ↦ by
      rw [starWeight_top_eq_of_le hu1 hdom hr hT, hut, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, div_one]
    rw [sum_congr rfl hw1, sum_const, card_subgraphCopies_eq_copyCount, nsmul_eq_mul, mul_one,
      hdrop1, hdom_eq, Nat.choose_self, hcc]; simp
  · have hlt : u < Fintype.card W := lt_of_le_of_ne (hdom.trans hcardW_le) (Ne.symm hut)
    by_cases hcase : 2 ≤ u ∨ ∀ c : W, H ≠ starGraph c
    · refine (sum_starWeight_eq_iff_of_two_le_or_not_starGraph (⊤ : SimpleGraph (Fin r))
        rfl hu1 hdom hlt hcase).mpr fun C _ ↦ ⟨fun _ _ _ _ h ↦ h, ?_⟩
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hsupp : C.supp = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦
        (ConnectedComponent.mem_supp_iff C w).mpr <|
          (ConnectedComponent.eq.mpr
            (if hvw : v = w then hvw ▸ Reachable.rfl
             else Adj.reachable (by simp [hvw]))).symm.trans
            ((ConnectedComponent.mem_supp_iff C v).mp hv)
      rw [hsupp, Set.ncard_univ, Nat.card_fin]; exact hr
    · push Not at hcase
      have hu_eq : u = 1 := by omega
      subst hu_eq
      obtain ⟨c, rfl⟩ := hcase.2
      by_cases ht2 : Fintype.card W = 2
      · let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq ht2
        let f : W ≃ Fin 2 := e.trans (Equiv.swap (e c) 0)
        have hfc : f c = 0 := by simp [f]
        have isoS : starGraph c ≃g starGraph (0 : Fin 2) :=
          { toEquiv := f
            map_rel_iff' := fun {a b} ↦ by
              simp only [starGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
              constructor
              · rintro ⟨hne, ha0 | hb0⟩
                exacts [⟨hne, .inl (f.injective (ha0.trans hfc.symm))⟩,
                  ⟨hne, .inr (f.injective (hb0.trans hfc.symm))⟩]
              · rintro ⟨hne, rfl | rfl⟩
                exacts [⟨hne, .inl hfc⟩, ⟨hne, .inr hfc⟩] }
        have hlhs :
            ∑ T ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) (starGraph c),
              starWeight (⊤ : SimpleGraph (Fin r)) (Fintype.card W) 1 T =
            ∑ T ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) (starGraph c),
              starWeight (⊤ : SimpleGraph (Fin r)) 2 1 T :=
          sum_congr rfl fun _ _ ↦ by simp [starWeight_def, ht2]
        have hcopy :
            (⊤ : SimpleGraph (Fin (Fintype.card W - 1))).copyCount
              (dropUniversalVerts (starGraph c) 1) =
            (⊤ : SimpleGraph (Fin (2 - 1))).copyCount
              (dropUniversalVerts (starGraph c) 1) :=
          copyCount_iso_congr
            { toEquiv := finCongr (by rw [ht2])
              map_rel_iff' := fun {a b} ↦ by simp [top_adj] } .refl
        rw [hlhs, hcopy]
        refine (sum_starWeight_eq_iff_of_starGraph_one (⊤ : SimpleGraph (Fin r))
          ht2 ⟨isoS⟩).mpr ⟨fun v ↦ by simp; omega, fun C ↦ ⟨r - 1, fun x ↦ ?_⟩⟩
        rw [← card_neighborFinset_eq_degree]
        have hsupp : C.supp = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦
          (ConnectedComponent.mem_supp_iff C w).mpr <|
            (ConnectedComponent.eq.mpr
              (if hxw : x.1 = w then hxw ▸ Reachable.rfl
               else Adj.reachable (by simp [hxw]))).symm.trans
              ((ConnectedComponent.mem_supp_iff C x.1).mp x.2)
        have hne : ((⊤ : SimpleGraph (Fin r)).induce C.supp).neighborFinset x = univ.erase x := by
          ext y; simp [mem_neighborFinset, ne_comm]
        rw [hne, card_erase_of_mem (mem_univ x), card_univ, ← Nat.card_eq_fintype_card,
          Nat.card_coe_set_eq, hsupp, Set.ncard_univ, Nat.card_fin]
      · have ht3 : 3 ≤ Fintype.card W := by omega
        let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
        have isoS : starGraph c ≃g starGraph (e c) :=
          { toEquiv := e
            map_rel_iff' := fun {a b} ↦ by
              simp [starGraph_adj, e.injective.eq_iff] }
        exact (sum_starWeight_eq_iff_of_starGraph (⊤ : SimpleGraph (Fin r))
          ht3 rfl (le_refl 1) hdom ⟨isoS⟩).mpr fun v ↦ by simp; omega

/-- Exact copy count of `H` (`1 ≤ u ≤ #(universalFinset H)`, `Fintype.card W ≤ r`) inside `K_r`.
-/
theorem copyCount_top_eq_of_one_le_universalFinset {W : Type*} [Fintype W] {H : SimpleGraph W}
    {u r : ℕ} (hu1 : 1 ≤ u) (hdom : u ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    ((⊤ : SimpleGraph (Fin r)).copyCount H : ℝ) =
      ((r - u).choose (Fintype.card W - u) : ℝ) *
        ((((⊤ : SimpleGraph (Fin (Fintype.card W - u))).copyCount
          (dropUniversalVerts H u) : ℝ) / ((#(universalFinset H)).choose u : ℝ)) *
          ((⊤ : SimpleGraph (Fin r)).copyCount (⊤ : SimpleGraph (Fin u)) : ℝ)) := by
  have hsum := sum_starWeight_top_eq hu1 hdom hr
  rw [sum_congr rfl fun T hT ↦ starWeight_top_eq_of_le hu1 hdom hr hT, sum_const,
    card_subgraphCopies_eq_copyCount, nsmul_eq_mul, mul_one_div] at hsum
  have hpos : (0 : ℝ) < ((r - u).choose (Fintype.card W - u) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact ((div_eq_iff hpos.ne').mp hsum).trans (mul_comm _ _)

/-- For connected `H` (via `1 ≤ #(universalFinset H)`),
`(cliqueUnion (fun _ : Fin k ↦ r)).copyCount H = k * (⊤ : SimpleGraph (Fin r)).copyCount H`. -/
theorem copyCount_cliqueUnion_const_eq {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hdom : 1 ≤ #(universalFinset H)) (k r : ℕ) :
    (cliqueUnion (fun _ : Fin k ↦ r)).copyCount H =
      k * (⊤ : SimpleGraph (Fin r)).copyCount H := by
  classical
  have hconn := connected_of_one_le_universalFinset hdom
  have _ : Nonempty W := ⟨(card_pos.mp (by omega : 0 < #(universalFinset H))).choose⟩
  let G := cliqueUnion (fun _ : Fin k ↦ r)
  have hfiber : ∀ {T : G.Subgraph}, T ∈ subgraphCopies G H →
      ∃ i : Fin k, T.verts.Nonempty ∧ ∀ x ∈ T.verts, x.1 = i := fun {T} hT ↦ by
    obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
    obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
    refine ⟨(φ w₀).1.1, ⟨(φ w₀).1, (φ w₀).2⟩, fun x hx ↦ ?_⟩
    have hreachT : T.coe.Reachable ⟨(φ w₀).1, (φ w₀).2⟩ ⟨x, hx⟩ := by
      obtain ⟨p⟩ := hconn.preconnected w₀ (φ.symm ⟨x, hx⟩)
      exact ⟨(p.map φ.toHom).copy rfl (by simp)⟩
    obtain ⟨q⟩ := hreachT
    have hqG : G.Reachable (φ w₀).1 x := ⟨q.map T.hom⟩
    rcases hqG with ⟨qG⟩
    suffices ∀ {a b : Σ _ : Fin k, Fin r}, G.Walk a b → a.1 = b.1 from (this qG).symm
    intro a b qG
    induction qG with
    | nil => rfl
    | cons hadj _ ih => exact (cliqueUnion_adj.mp hadj).2.trans ih
  let toProd : subgraphCopies G H → Fin k × subgraphCopies (⊤ : SimpleGraph (Fin r)) H :=
    fun ⟨T, hT⟩ ↦
      let i := (hfiber hT).choose
      let hne := (hfiber hT).choose_spec.1
      let hall := (hfiber hT).choose_spec.2
      let S : (⊤ : SimpleGraph (Fin r)).Subgraph :=
        { verts := {a : Fin r | ⟨i, a⟩ ∈ T.verts}
          Adj := fun a b ↦ T.Adj ⟨i, a⟩ ⟨i, b⟩
          adj_sub := fun hadj ↦ (cliqueUnion_adj.mp (T.adj_sub hadj)).1 ∘ fun h ↦ by subst h; rfl
          edge_vert := fun hadj ↦ T.edge_vert hadj
          symm := ⟨fun _ _ hadj ↦ hadj.symm⟩ }
      have hS : S ∈ subgraphCopies (⊤ : SimpleGraph (Fin r)) H := by
        obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hT
        refine mem_subgraphCopies_iff.mpr ⟨φ.trans
          { toFun := fun x ↦ ⟨x.1.2, by
              rcases x with ⟨⟨ix, ax⟩, hxT⟩
              have hix : ix = i := hall ⟨ix, ax⟩ hxT
              subst hix
              exact hxT⟩
            invFun := fun y ↦ ⟨⟨i, y.1⟩, y.2⟩
            left_inv := fun x ↦ Subtype.ext (Sigma.ext (hall x.1 x.2).symm (by simp))
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {x y} ↦ by
              have hx := hall x.1 x.2
              have hy := hall y.1 y.2
              rcases x with ⟨⟨ix, ax⟩, hxp⟩
              rcases y with ⟨⟨iy, ay⟩, hyp⟩
              dsimp only at hx hy
              subst hx hy
              rfl }⟩
      (i, ⟨S, hS⟩)
  let ofProd : Fin k × subgraphCopies (⊤ : SimpleGraph (Fin r)) H → subgraphCopies G H :=
    fun (i, ⟨S, hS⟩) ↦
      let T : G.Subgraph :=
        { verts := {x : Σ _ : Fin k, Fin r | x.1 = i ∧ x.2 ∈ S.verts}
          Adj := fun x y ↦ x.1 = i ∧ y.1 = i ∧ S.Adj x.2 y.2
          adj_sub := by
            rintro ⟨ix, ax⟩ ⟨iy, ay⟩ ⟨rfl, rfl, hadj⟩
            exact cliqueUnion_adj.mpr
              ⟨fun h ↦ (⊤ : SimpleGraph (Fin r)).ne_of_adj (S.adj_sub hadj) (by simpa using h),
               rfl⟩
          edge_vert := fun ⟨hx, _, hadj⟩ ↦ ⟨hx, S.edge_vert hadj⟩
          symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩ }
      have hT : T ∈ subgraphCopies G H := by
        obtain ⟨φ⟩ := mem_subgraphCopies_iff.mp hS
        refine mem_subgraphCopies_iff.mpr ⟨φ.trans
          { toFun := fun a ↦ ⟨⟨i, a.1⟩, rfl, a.2⟩
            invFun := fun x ↦ ⟨x.1.2, x.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨ix, ax⟩, hx1, hx2⟩ ↦ by subst hx1; rfl
            map_rel_iff' := fun {a b} ↦ by simp [T] }⟩
      ⟨T, hT⟩
  have heq : subgraphCopies G H ≃ Fin k × subgraphCopies (⊤ : SimpleGraph (Fin r)) H :=
    { toFun := toProd
      invFun := ofProd
      left_inv := fun ⟨T, hT⟩ ↦ by
        let i := (hfiber hT).choose
        have hall := (hfiber hT).choose_spec.2
        refine Subtype.ext <| Subgraph.ext (Set.ext fun ⟨ix, ax⟩ ↦ ?_)
          (funext fun ⟨ix, ax⟩ ↦ funext fun ⟨iy, ay⟩ ↦ propext ?_)
        · dsimp only [ofProd, toProd]
          refine ⟨fun ⟨hx, hmem⟩ ↦ ?_, fun hmem ↦ ⟨hall ⟨ix, ax⟩ hmem, ?_⟩⟩
          · change ix = i at hx
            change ⟨i, ax⟩ ∈ T.verts at hmem
            subst hx
            exact hmem
          · have hix : ix = i := hall ⟨ix, ax⟩ hmem
            change ⟨i, ax⟩ ∈ T.verts
            rw [← hix]
            exact hmem
        · dsimp only [ofProd, toProd]
          refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun hadj ↦
            ⟨hall ⟨ix, ax⟩ (T.edge_vert hadj), hall ⟨iy, ay⟩ (T.edge_vert hadj.symm), ?_⟩⟩
          · change ix = i at hx
            change iy = i at hy
            subst hx hy
            exact hadj
          · have hix : ix = i := hall ⟨ix, ax⟩ (T.edge_vert hadj)
            have hiy : iy = i := hall ⟨iy, ay⟩ (T.edge_vert hadj.symm)
            change T.Adj ⟨i, ax⟩ ⟨i, ay⟩
            rw [hix, hiy] at hadj
            exact hadj
      right_inv := fun (i, ⟨S, hS⟩) ↦ by
        have hT := (ofProd (i, ⟨S, hS⟩)).2
        have hne := (hfiber hT).choose_spec.1
        have hall := (hfiber hT).choose_spec.2
        obtain ⟨x₀, hx₀⟩ := hne
        have hi_eq : (hfiber hT).choose = i := (hall x₀ hx₀).symm.trans hx₀.1
        apply Prod.ext hi_eq
        refine Subtype.ext <| Subgraph.ext (Set.ext fun a ↦ ?_)
          (funext fun a ↦ funext fun b ↦ propext ?_)
        · change (⟨(hfiber hT).choose, a⟩ ∈ (ofProd (i, ⟨S, hS⟩)).1.verts) ↔ a ∈ S.verts
          dsimp only [ofProd]
          rw [hi_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩
        · change (ofProd (i, ⟨S, hS⟩)).1.Adj ⟨(hfiber hT).choose, a⟩ ⟨(hfiber hT).choose, b⟩ ↔
            S.Adj a b
          dsimp only [ofProd]
          rw [hi_eq]
          exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨rfl, rfl, h⟩⟩ }
  rw [← card_subgraphCopies_eq_copyCount, ← card_subgraphCopies_eq_copyCount,
    ← Fintype.card_coe (subgraphCopies G H),
    ← Fintype.card_coe (subgraphCopies (⊤ : SimpleGraph (Fin r)) H), Fintype.card_congr heq,
    Fintype.card_prod, Fintype.card_fin]

end CopyCountDecomposition

/-! ### 2. Theorem 5.6 (`thm:H`): Asymptotics for Vertex Order and Edge Count -/

section TheoremH

private lemma tendsto_div_const_atTop (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ ((n / d : ℕ) : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(Nat.ceil b + 1) * d, fun n hn ↦ ?_⟩
  have hdiv : Nat.ceil b + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hn
  have hcast : (Nat.ceil b : ℝ) + 1 ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hdiv
  linarith [Nat.le_ceil b]

private lemma tendsto_and_isLittleO_of_div_bounds {d c : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (f : ℕ → ℕ) (hlow : ∀ n, (n / d) * c ≤ f n)
    (hupp : ∀ n, (f n : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * (c : ℝ)) :
    Tendsto (fun n ↦ (f n : ℝ) / (((n / d) * c : ℕ) : ℝ)) atTop (𝓝 1) ∧
      (fun n ↦ (f n : ℝ) - (((n / d) * c : ℕ) : ℝ)) =o[atTop]
        (fun n ↦ (((n / d) * c : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have htend_top : Tendsto (fun n : ℕ ↦ 1 + (1 : ℝ) / ((n / d : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_div_const_atTop d hd))
  have htend_div : Tendsto (fun n ↦ (f n : ℝ) / (((n / d) * c : ℕ) : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_top ?_ ?_
    · filter_upwards [eventually_ge_atTop d] with n hn
      have hq : 1 ≤ n / d := Nat.div_pos hn hd
      have hden : (0 : ℝ) < (((n / d) * c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hc)
      exact (le_div_iff₀ hden).mpr <| by
        simpa [one_mul] using (Nat.cast_le (α := ℝ).mpr (hlow n))
    · filter_upwards [eventually_ge_atTop d] with n hn
      have hq : 1 ≤ n / d := Nat.div_pos hn hd
      have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := Nat.cast_pos.mpr hq
      have hden : (0 : ℝ) < (((n / d) * c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hc)
      have hdiv_mod : (n : ℝ) = ((n / d : ℕ) : ℝ) * (d : ℝ) + ((n % d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod' n d).symm
      have hrem : ((n % d : ℕ) : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (Nat.mod_lt n hd).le
      calc (f n : ℝ) / (((n / d) * c : ℕ) : ℝ)
          ≤ (((n : ℝ) / (d : ℝ)) * (c : ℝ)) / (((n / d : ℕ) : ℝ) * (c : ℝ)) := by
            rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_right (hupp n) (mul_nonneg hq_pos.le hc_pos.le)
        _ = (n : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by
            rw [mul_div_mul_right _ _ hc_pos.ne', div_div]
        _ = 1 + ((n % d : ℕ) : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by
            rw [hdiv_mod, add_div, mul_comm ((n / d : ℕ) : ℝ) (d : ℝ),
              div_self (mul_pos hd_pos hq_pos).ne']
        _ ≤ 1 + (d : ℝ) / ((d : ℝ) * ((n / d : ℕ) : ℝ)) := by
            gcongr
        _ = 1 + (1 : ℝ) / ((n / d : ℕ) : ℝ) := by
            field_simp
  refine ⟨htend_div, Asymptotics.isLittleO_iff_tendsto' ?_ |>.mpr ?_⟩
  · filter_upwards [eventually_ge_atTop d] with n hn h0
    have hq : 1 ≤ n / d := Nat.div_pos hn hd
    have hpos : (0 : ℝ) < (((n / d) * c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hc)
    exact absurd h0 hpos.ne'
  · have hsub : Tendsto (fun n ↦ (f n : ℝ) / (((n / d) * c : ℕ) : ℝ) - 1) atTop (𝓝 0) := by
      simpa using htend_div.sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    have hq : 1 ≤ n / d := Nat.div_pos hn hd
    have hpos : (0 : ℝ) < (((n / d) * c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hq hc)
    rw [sub_div, div_self hpos.ne']

/-- **Theorem 5.6(i) (`thm:H`), upper bound**: for any `t`-vertex graph `H` with
`1 ≤ #(universalFinset H)` and `t ≤ r`,
`ex(n, H, S_r) ≤ (n / r) * N(H, K_r)`. -/
theorem generalizedExtremalNumber_starGraph_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    (n r : ℕ) (hdom : 1 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    (generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))) : ℝ) ≤
      ((n : ℝ) / (r : ℝ)) * ((⊤ : SimpleGraph (Fin r)).copyCount H : ℝ) := by
  have hr1 : 1 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  have hbot : (starGraph (0 : Fin (r + 1))).Free (⊥ : SimpleGraph (Fin n)) := by
    rintro ⟨f⟩
    exact absurd (f.toHom.map_rel
      (starGraph_adj.mpr ⟨Fin.ne_of_val_ne (by simp :
        ((0 : Fin (r + 1)) : ℕ) ≠ ((⟨1, by omega⟩ : Fin (r + 1)) : ℕ)), Or.inl rfl⟩)) (by simp)
  obtain ⟨G, hG, hcc⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (H := H) ⟨⊥, hbot⟩
  rw [← hcc]
  classical
  have hdeg := (starGraph_free_iff_forall_degree_le G hr1).mp hG
  have hlow : ∀ T ∈ subgraphCopies G H,
      1 / ((r - 1).choose (Fintype.card W - 1) : ℝ) ≤
        starWeight G (Fintype.card W) 1 T := fun T hT ↦ by
    have hsub := sub_one_le_starMaxDegree G rfl hdom hT
    have hsup : starMaxDegree G T ≤ r - 1 := by
      rw [starMaxDegree_def]; exact Finset.sup_le fun v _ ↦ hdeg v
    have h1W : 1 ≤ Fintype.card W := by
      have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
      omega
    have hanti := antitoneOn_starAuxWeight (t := Fintype.card W) (u := 1) (le_refl 1) h1W
      (Set.mem_Ici.mpr hsub) (Set.mem_Ici.mpr (by omega)) hsup
    rw [starWeight_def]
    refine le_trans ?_ hanti
    rw [starAuxWeight_def]
    by_cases hW1 : Fintype.card W = 1
    · simp [hW1]
    · rw [show r - 1 - 1 + 1 = r - 1 by omega]
  have hsum := (sum_le_sum hlow).trans (sum_starWeight_le G rfl (le_refl 1) hdom)
  rw [sum_const, card_subgraphCopies_eq_copyCount, nsmul_eq_mul, mul_one_div,
    G.copyCount_top_fin_one, Fintype.card_fin] at hsum
  have hch_pos : (0 : ℝ) < ((r - 1).choose (Fintype.card W - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hmul := (div_le_iff₀ hch_pos).mp hsum
  have htop := copyCount_top_eq_of_one_le_universalFinset (le_refl 1) hdom hr
  rw [(⊤ : SimpleGraph (Fin r)).copyCount_top_fin_one, Fintype.card_fin] at htop
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  calc (G.copyCount H : ℝ)
      ≤ ((((⊤ : SimpleGraph (Fin (Fintype.card W - 1))).copyCount
            (dropUniversalVerts H 1) : ℝ) / ((#(universalFinset H)).choose 1 : ℝ)) *
          (n : ℝ)) * ((r - 1).choose (Fintype.card W - 1) : ℝ) := hmul
    _ = ((n : ℝ) / (r : ℝ)) * (((r - 1).choose (Fintype.card W - 1) : ℝ) *
          ((((⊤ : SimpleGraph (Fin (Fintype.card W - 1))).copyCount
              (dropUniversalVerts H 1) : ℝ) / ((#(universalFinset H)).choose 1 : ℝ)) *
            (r : ℝ))) := by field_simp
    _ = ((n : ℝ) / (r : ℝ)) * ((⊤ : SimpleGraph (Fin r)).copyCount H : ℝ) := by rw [htop]

/-- **Theorem 5.6(i) (`thm:H`), lower bound**: for `1 ≤ r` and any `H`,
`N(H, ⌊n/r⌋ K_r) ≤ ex(n, H, S_r)`. -/
theorem copyCount_cliqueUnion_le_generalizedExtremalNumber_starGraph {W : Type*}
    (H : SimpleGraph W) (n r : ℕ) (hr : 1 ≤ r) :
    (cliqueUnion (fun _ : Fin (n / r) ↦ r)).copyCount H ≤
      generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))) := by
  let G0 := cliqueUnion (fun _ : Fin (n / r) ↦ r) ⊕g (⊥ : SimpleGraph (Fin (n % r)))
  have hcard : Fintype.card ((Σ _ : Fin (n / r), Fin r) ⊕ Fin (n % r)) = n := by
    rw [Fintype.card_sum, card_cliqueUnion_verts, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, Fintype.card_fin, Nat.div_add_mod']
  let e := Fintype.equivFinOfCardEq hcard
  let G : SimpleGraph (Fin n) := G0.comap e.symm
  have isoG : G0 ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
  have hfree0 : (starGraph (0 : Fin (r + 1))).Free G0 := by
    rw [starGraph_free_iff_forall_degree_le _ hr]
    rintro (v | v)
    · rw [degree_sum_inl, degree_cliqueUnion]
    · rw [degree_sum_inr]; simp
  have hfreeG : (starGraph (0 : Fin (r + 1))).Free G := fun ⟨f⟩ ↦
    hfree0 ⟨isoG.symm.toCopy.comp f⟩
  have hle_ext := copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n) hfreeG
  have hle_sum : (cliqueUnion (fun _ : Fin (n / r) ↦ r)).copyCount H ≤ G0.copyCount H :=
    copyCount_le_of_injective_hom
      { toFun := Sum.inl, map_rel' := fun h ↦ sum_adj_inl.mpr h } Sum.inl_injective H
  exact hle_sum.trans ((copyCount_iso_congr isoG .refl).symm ▸ hle_ext)

/-- **Theorem 5.6(i) (`thm:H`), ratio limit**: for `1 ≤ #(universalFinset H)` and
`Fintype.card W ≤ r`, `ex(n, H, S_r) / N(H, ⌊n/r⌋ K_r) → 1`. -/
theorem tendsto_generalizedExtremalNumber_starGraph_div {W : Type*} [Fintype W]
    (H : SimpleGraph W) {r : ℕ} (hdom : 1 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    Tendsto (fun n ↦ (generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))) : ℝ) /
        ((cliqueUnion (fun _ : Fin (n / r) ↦ r)).copyCount H : ℝ))
      atTop (𝓝 1) := by
  have hr1 : 1 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  have hc : 1 ≤ (⊤ : SimpleGraph (Fin r)).copyCount H := copyCount_top_pos_of_le H hr
  have hres := tendsto_and_isLittleO_of_div_bounds hr1 hc
    (fun n ↦ generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))))
    (fun n ↦ (copyCount_cliqueUnion_const_eq hdom (n / r) r).symm ▸
      copyCount_cliqueUnion_le_generalizedExtremalNumber_starGraph H n r hr1)
    (fun n ↦ generalizedExtremalNumber_starGraph_le H n r hdom hr)
  simpa [copyCount_cliqueUnion_const_eq hdom] using hres.1

/-- **Theorem 5.6(i) (`thm:H`), little-o form**:
`ex(n, H, S_r) - N(H, ⌊n/r⌋ K_r) = o(N(H, ⌊n/r⌋ K_r))`. -/
theorem isLittleO_generalizedExtremalNumber_starGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) {r : ℕ} (hdom : 1 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    (fun n ↦ (generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))) : ℝ) -
        ((cliqueUnion (fun _ : Fin (n / r) ↦ r)).copyCount H : ℝ)) =o[atTop]
      (fun n ↦ ((cliqueUnion (fun _ : Fin (n / r) ↦ r)).copyCount H : ℝ)) := by
  have hr1 : 1 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  have hc : 1 ≤ (⊤ : SimpleGraph (Fin r)).copyCount H := copyCount_top_pos_of_le H hr
  have hres := tendsto_and_isLittleO_of_div_bounds hr1 hc
    (fun n ↦ generalizedExtremalNumber n H (starGraph (0 : Fin (r + 1))))
    (fun n ↦ (copyCount_cliqueUnion_const_eq hdom (n / r) r).symm ▸
      copyCount_cliqueUnion_le_generalizedExtremalNumber_starGraph H n r hr1)
    (fun n ↦ generalizedExtremalNumber_starGraph_le H n r hdom hr)
  simpa [copyCount_cliqueUnion_const_eq hdom] using hres.2

/-- Any graph `H` with at least two dominating vertices has no isolated vertices. -/
theorem forall_exists_adj_of_two_le_universalFinset {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hdom : 2 ≤ #(universalFinset H)) (w : W) : ∃ w' : W, H.Adj w w' := by
  obtain ⟨u₀, hu₀, u₁, hu₁, hne⟩ := one_lt_card.mp (by omega : 1 < #(universalFinset H))
  by_cases hw : w = u₀
  · refine ⟨u₁, ((mem_universalFinset_iff.mp hu₁) (by rwa [hw, ne_comm])).symm⟩
  · refine ⟨u₀, ((mem_universalFinset_iff.mp hu₀) (Ne.symm hw)).symm⟩

/-- **Theorem 5.6(ii) (`thm:H`), upper bound**: for any `t`-vertex graph `H` with
`2 ≤ #(universalFinset H)` and `t ≤ r`,
`mex(m, H, S_r) ≤ (m / r.choose 2) * N(H, K_r)`. -/
theorem generalizedEdgeExtremalNumber_starGraph_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    (m r : ℕ) (hdom : 2 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    (generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))) : ℝ) ≤
      ((m : ℝ) / (r.choose 2 : ℝ)) * ((⊤ : SimpleGraph (Fin r)).copyCount H : ℝ) := by
  have hr2 : 2 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  rw [generalizedEdgeExtremalNumber_def]
  set S := {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧
    (starGraph (0 : Fin (r + 1))).Free G ∧ G.copyCount H = k}
  by_cases hne : S.Nonempty
  · obtain ⟨n, G, hmG, hFG, hcc⟩ := Nat.sSup_mem (s := S) hne
      (bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj
        (forall_exists_adj_of_two_le_universalFinset hdom) m (starGraph (0 : Fin (r + 1))))
    classical
    have hm_fin : #G.edgeFinset = m := by
      rw [← hmG, Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
    rw [← hcc]
    have hdeg := (starGraph_free_iff_forall_degree_le G (by omega : 1 ≤ r)).mp hFG
    have hlow : ∀ T ∈ subgraphCopies G H,
        1 / ((r - 2).choose (Fintype.card W - 2) : ℝ) ≤
          starWeight G (Fintype.card W) 2 T := fun T hT ↦ by
      have hsub := sub_one_le_starMaxDegree G rfl (by omega : 1 ≤ #(universalFinset H)) hT
      have hsup : starMaxDegree G T ≤ r - 1 := by
        rw [starMaxDegree_def]; exact Finset.sup_le fun v _ ↦ hdeg v
      have h2W : 2 ≤ Fintype.card W := by
        have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
        omega
      have hanti := antitoneOn_starAuxWeight (t := Fintype.card W) (u := 2) (by omega) h2W
        (Set.mem_Ici.mpr hsub) (Set.mem_Ici.mpr (by omega)) hsup
      rw [starWeight_def]
      refine le_trans ?_ hanti
      rw [starAuxWeight_def]
      by_cases hW2 : Fintype.card W = 2
      · simp [hW2]
      · rw [show r - 1 - 2 + 1 = r - 2 by omega]
    have hsum := (sum_le_sum hlow).trans (sum_starWeight_le G rfl (by omega : 1 ≤ 2) hdom)
    rw [sum_const, card_subgraphCopies_eq_copyCount, nsmul_eq_mul, mul_one_div,
      G.copyCount_top_fin_two, hm_fin] at hsum
    have hch_pos : (0 : ℝ) < ((r - 2).choose (Fintype.card W - 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul := (div_le_iff₀ hch_pos).mp hsum
    have htop := copyCount_top_eq_of_one_le_universalFinset (by omega : 1 ≤ 2) hdom hr
    rw [(⊤ : SimpleGraph (Fin r)).copyCount_top_fin_two, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin] at htop
    have hr2_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr2)
    have hr2_ne : (r.choose 2 : ℝ) ≠ 0 := hr2_pos.ne'
    calc (G.copyCount H : ℝ)
        ≤ ((((⊤ : SimpleGraph (Fin (Fintype.card W - 2))).copyCount
              (dropUniversalVerts H 2) : ℝ) / ((#(universalFinset H)).choose 2 : ℝ)) *
            (m : ℝ)) * ((r - 2).choose (Fintype.card W - 2) : ℝ) := hmul
      _ = ((m : ℝ) / (r.choose 2 : ℝ)) * (((r - 2).choose (Fintype.card W - 2) : ℝ) *
            ((((⊤ : SimpleGraph (Fin (Fintype.card W - 2))).copyCount
                (dropUniversalVerts H 2) : ℝ) / ((#(universalFinset H)).choose 2 : ℝ)) *
              (r.choose 2 : ℝ))) := by field_simp
      _ = ((m : ℝ) / (r.choose 2 : ℝ)) * ((⊤ : SimpleGraph (Fin r)).copyCount H : ℝ) := by
          rw [htop]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

/-- **Theorem 5.6(ii) (`thm:H`), lower bound**: for `2 ≤ r` and `2 ≤ #(universalFinset H)`,
`N(H, ⌊m / r.choose 2⌋ K_r) ≤ mex(m, H, S_r)`. -/
theorem copyCount_cliqueUnion_le_generalizedEdgeExtremalNumber_starGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) (m r : ℕ) (hr : 2 ≤ r) (hdom : 2 ≤ #(universalFinset H)) :
    (cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r)).copyCount H ≤
      generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))) := by
  let G0 := cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r) ⊕g
    cliqueUnion (fun _ : Fin (m % r.choose 2) ↦ 2)
  let V0 := (Σ _ : Fin (m / r.choose 2), Fin r) ⊕ (Σ _ : Fin (m % r.choose 2), Fin 2)
  let e : V0 ≃ Fin (Fintype.card V0) := Fintype.equivFin V0
  let G : SimpleGraph (Fin (Fintype.card V0)) := G0.comap e.symm
  have isoG : G0 ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
  have hfree0 : (starGraph (0 : Fin (r + 1))).Free G0 := by
    rw [starGraph_free_iff_forall_degree_le _ (by omega : 1 ≤ r)]
    rintro (v | v)
    · rw [degree_sum_inl, degree_cliqueUnion]
    · rw [degree_sum_inr, degree_cliqueUnion]; omega
  have hfreeG : (starGraph (0 : Fin (r + 1))).Free G := fun ⟨f⟩ ↦
    hfree0 ⟨isoG.symm.toCopy.comp f⟩
  have hm0 : #G0.edgeFinset = m := by
    rw [card_edgeFinset_sum, card_edgeFinset_cliqueUnion, card_edgeFinset_cliqueUnion, sum_const,
      sum_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
      show (2 : ℕ).choose 2 = 1 by decide, mul_one,
      Nat.div_add_mod' m (r.choose 2)]
  have hmG : G.edgeSet.ncard = m := by
    rw [Set.ncard_eq_toFinset_card' G.edgeSet]
    have hcard_e : #G.edgeFinset = #G0.edgeFinset := by
      rw [← G.copyCount_top_fin_two, ← G0.copyCount_top_fin_two]
      exact copyCount_iso_congr isoG.symm .refl
    trans #G.edgeFinset
    · congr 1
    · exact hcard_e.trans hm0
  have hle_ext := copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj
    (forall_exists_adj_of_two_le_universalFinset hdom) hmG hfreeG
  have hle_sum : (cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r)).copyCount H ≤ G0.copyCount H :=
    copyCount_le_of_injective_hom
      { toFun := Sum.inl, map_rel' := fun h ↦ sum_adj_inl.mpr h } Sum.inl_injective H
  exact hle_sum.trans ((copyCount_iso_congr isoG .refl).symm ▸ hle_ext)

/-- **Theorem 5.6(ii) (`thm:H`), ratio limit**: for `2 ≤ #(universalFinset H)` and
`Fintype.card W ≤ r`, `mex(m, H, S_r) / N(H, ⌊m / r.choose 2⌋ K_r) → 1`. -/
theorem tendsto_generalizedEdgeExtremalNumber_starGraph_div {W : Type*} [Fintype W]
    (H : SimpleGraph W) {r : ℕ} (hdom : 2 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    Tendsto (fun m ↦ (generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))) : ℝ) /
        ((cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r)).copyCount H : ℝ))
      atTop (𝓝 1) := by
  have hr2 : 2 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  have hc : 1 ≤ (⊤ : SimpleGraph (Fin r)).copyCount H := copyCount_top_pos_of_le H hr
  have hdom1 : 1 ≤ #(universalFinset H) := by omega
  have hres := tendsto_and_isLittleO_of_div_bounds (Nat.choose_pos hr2) hc
    (fun m ↦ generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))))
    (fun m ↦ (copyCount_cliqueUnion_const_eq hdom1 (m / r.choose 2) r).symm ▸
      copyCount_cliqueUnion_le_generalizedEdgeExtremalNumber_starGraph H m r hr2 hdom)
    (fun m ↦ generalizedEdgeExtremalNumber_starGraph_le H m r hdom hr)
  simpa [copyCount_cliqueUnion_const_eq hdom1] using hres.1

/-- **Theorem 5.6(ii) (`thm:H`), little-o form**:
`mex(m, H, S_r) - N(H, ⌊m / r.choose 2⌋ K_r) = o(N(H, ⌊m / r.choose 2⌋ K_r))`. -/
theorem isLittleO_generalizedEdgeExtremalNumber_starGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) {r : ℕ} (hdom : 2 ≤ #(universalFinset H)) (hr : Fintype.card W ≤ r) :
    (fun m ↦ (generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))) : ℝ) -
        ((cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r)).copyCount H : ℝ)) =o[atTop]
      (fun m ↦ ((cliqueUnion (fun _ : Fin (m / r.choose 2) ↦ r)).copyCount H : ℝ)) := by
  have hr2 : 2 ≤ r := by
    have hle : #(universalFinset H) ≤ Fintype.card W := by simpa using card_le_univ _
    omega
  have hc : 1 ≤ (⊤ : SimpleGraph (Fin r)).copyCount H := copyCount_top_pos_of_le H hr
  have hdom1 : 1 ≤ #(universalFinset H) := by omega
  have hres := tendsto_and_isLittleO_of_div_bounds (Nat.choose_pos hr2) hc
    (fun m ↦ generalizedEdgeExtremalNumber m H (starGraph (0 : Fin (r + 1))))
    (fun m ↦ (copyCount_cliqueUnion_const_eq hdom1 (m / r.choose 2) r).symm ▸
      copyCount_cliqueUnion_le_generalizedEdgeExtremalNumber_starGraph H m r hr2 hdom)
    (fun m ↦ generalizedEdgeExtremalNumber_starGraph_le H m r hdom hr)
  simpa [copyCount_cliqueUnion_const_eq hdom1] using hres.2

end TheoremH

/-! ### 3. Boundary Counterexample (`r < t`) and Remark on Cliques, Stars, and Threshold Graphs -/

section ErrataAndRemark

/-- Boundary counterexample for `thm:H`: when `r < t` (`H = K_3`, `r = 2`),
`N(K_3, ⌊n/2⌋ K_2) = 0`, so the ratio `ex(n, K_3, S_2) / N(K_3, ⌊n/2⌋ K_2)` is identically `0`
and does not tend to `1`. -/
theorem not_tendsto_generalizedExtremalNumber_top_fin_three_starGraph_two :
    ¬ Tendsto (fun n ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
          (starGraph (0 : Fin 3)) : ℝ) /
        ((cliqueUnion (fun _ : Fin (n / 2) ↦ 2)).copyCount
          (⊤ : SimpleGraph (Fin 3)) : ℝ)) atTop (𝓝 1) := by
  have hdom : 1 ≤ #(universalFinset (⊤ : SimpleGraph (Fin 3))) := by simp
  have hcc2 : (⊤ : SimpleGraph (Fin 2)).copyCount (⊤ : SimpleGraph (Fin 3)) = 0 := by
    rw [SimpleGraph.copyCount_top_eq_card_cliqueFinset, PaperLib.SimpleGraph.card_cliqueFinset_top,
      Fintype.card_fin]
    decide
  have hzero : (fun n ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
        (starGraph (0 : Fin 3)) : ℝ) /
      ((cliqueUnion (fun _ : Fin (n / 2) ↦ 2)).copyCount
        (⊤ : SimpleGraph (Fin 3)) : ℝ)) = fun _ ↦ (0 : ℝ) := by
    ext n
    rw [copyCount_cliqueUnion_const_eq hdom (n / 2) 2, hcc2, mul_zero, Nat.cast_zero, div_zero]
  intro hlim
  rw [hzero] at hlim
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h01

/-- Every nonempty complete graph `K_t` has at least one dominating vertex. -/
theorem one_le_card_universalFinset_top {W : Type*} [Fintype W] [Nonempty W] :
    1 ≤ #(universalFinset (⊤ : SimpleGraph W)) := by
  rw [universalFinset_top, card_univ]; exact Fintype.card_pos

/-- Every star `starGraph c` has at least one dominating vertex. -/
theorem one_le_card_universalFinset_starGraph {t : ℕ} (c : Fin t) :
    1 ≤ #(universalFinset (starGraph c)) :=
  one_le_card.mpr ⟨c, mem_universalFinset_iff.mpr isUniversal_starGraph_self⟩

private lemma exists_isolated_or_universal_of_isCograph_of_isSplit {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} (hcog : G.IsCograph) (hspl : G.IsSplit) :
    ∃ v : V, (∀ u : V, ¬ G.Adj v u) ∨ G.IsUniversal v := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨K, hK, hKc⟩ := isSplit_iff_exists_isClique_isIndepSet_compl.mp hspl
  let Kfin : Finset V := univ.filter (· ∈ K)
  let Ifin : Finset V := univ.filter (· ∉ K)
  by_cases hKne : Kfin.Nonempty
  · by_cases hiso : ∃ x ∈ Ifin, ∀ y ∈ Kfin, ¬ G.Adj x y
    · obtain ⟨x, hxI, hxK⟩ := hiso
      refine ⟨x, Or.inl fun u hadj ↦ ?_⟩
      by_cases huK : u ∈ K
      · exact hxK u (mem_filter.mpr ⟨mem_univ u, huK⟩) hadj
      · exact hKc (mem_filter.mp hxI).2 huK (G.ne_of_adj hadj) hadj
    · push Not at hiso
      obtain ⟨v₀, hv₀K, hv₀_max⟩ := exists_max_image Kfin (fun v ↦ G.degree v) hKne
      refine ⟨v₀, Or.inr fun x hxv ↦ ?_⟩
      by_contra hnot
      have hxK : x ∉ K := fun hx ↦ hnot (hK (mem_filter.mp hv₀K).2 hx hxv)
      have hxI : x ∈ Ifin := mem_filter.mpr ⟨mem_univ x, hxK⟩
      obtain ⟨u, huK, hxu⟩ := hiso x hxI
      have hne_uv : u ≠ v₀ := fun h ↦ hnot (h ▸ hxu.symm)
      have hcardK (z : V) (hzK : z ∈ K) : #(G.neighborFinset z ∩ Kfin) = #Kfin - 1 := by
        have heq : G.neighborFinset z ∩ Kfin = Kfin.erase z := by
          ext w
          simp only [mem_inter, mem_neighborFinset, mem_erase, mem_filter, mem_univ, true_and,
            Kfin]
          exact ⟨fun ⟨hadj, hwK⟩ ↦ ⟨(G.ne_of_adj hadj).symm, hwK⟩,
            fun ⟨hwz, hwK⟩ ↦ ⟨hK hzK hwK hwz.symm, hwK⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ z, hzK⟩)]
      have hpart (z : V) :
          G.degree z = #(G.neighborFinset z ∩ Kfin) + #(G.neighborFinset z ∩ Ifin) := by
        rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint]
        · congr 1; ext w; by_cases hw : w ∈ K <;> simp [Kfin, Ifin, hw]
        · rw [Finset.disjoint_left]; intro w hw1 hw2
          exact (mem_filter.mp (mem_inter.mp hw2).2).2 (mem_filter.mp (mem_inter.mp hw1).2).2
      have hI_le : #(G.neighborFinset u ∩ Ifin) ≤ #(G.neighborFinset v₀ ∩ Ifin) := by
        have hdeg_le := hv₀_max u huK
        rw [hpart u, hpart v₀, hcardK u (mem_filter.mp huK).2,
          hcardK v₀ (mem_filter.mp hv₀K).2] at hdeg_le
        omega
      have hnot_sub : ¬ (G.neighborFinset v₀ ∩ Ifin ⊆ G.neighborFinset u ∩ Ifin) := by
        intro hsub
        have hx_in : x ∈ G.neighborFinset u ∩ Ifin :=
          mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hxu.symm, hxI⟩
        have hx_notin : x ∉ G.neighborFinset v₀ ∩ Ifin :=
          fun h ↦ hnot ((G.mem_neighborFinset v₀ x).mp (mem_inter.mp h).1)
        have hins : insert x (G.neighborFinset v₀ ∩ Ifin) ⊆ G.neighborFinset u ∩ Ifin :=
          insert_subset hx_in hsub
        have hlt := card_le_card hins
        rw [card_insert_of_notMem hx_notin] at hlt
        omega
      obtain ⟨y, hy_v₀, hy_u⟩ := not_subset.mp hnot_sub
      have hyI : y ∈ Ifin := (mem_inter.mp hy_v₀).2
      have hv₀y : G.Adj v₀ y := (G.mem_neighborFinset v₀ y).mp (mem_inter.mp hy_v₀).1
      have hnu : ¬ G.Adj u y := fun h ↦
        hy_u (mem_inter.mpr ⟨(G.mem_neighborFinset u y).mpr h, hyI⟩)
      have huv₀ : G.Adj u v₀ := hK (mem_filter.mp huK).2 (mem_filter.mp hv₀K).2 hne_uv
      have hxy : ¬ G.Adj x y := fun h ↦
        hKc (mem_filter.mp hxI).2 (mem_filter.mp hyI).2 (G.ne_of_adj h) h
      exact (isCograph_iff_forall_four.mp hcog x u v₀ y)
        ⟨hxu, huv₀, hv₀y, fun h ↦ hnot h.symm, hxy, hnu⟩
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    refine ⟨v₀, Or.inl fun u hadj ↦ ?_⟩
    have hvK : v₀ ∉ K := fun h ↦ hKne ⟨v₀, mem_filter.mpr ⟨mem_univ v₀, h⟩⟩
    have huK : u ∉ K := fun h ↦ hKne ⟨u, mem_filter.mpr ⟨mem_univ u, h⟩⟩
    exact hKc hvK huK (G.ne_of_adj hadj) hadj

private lemma isThresholdGraph_of_card_eq :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsCograph → G.IsSplit → G.IsThresholdGraph
  | 0, V, _, G, hcard, _, _ => by
    have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    rw [isThresholdGraph_iff]
    refine ⟨fun _ ↦ 0, 0, ?_⟩
    ext u
    exact IsEmpty.elim ‹IsEmpty V› u
  | n + 1, V, _, G, hcard, hcog, hspl => by
    classical
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := exists_isolated_or_universal_of_isCograph_of_isSplit hcog hspl
    let V' := ({v₀}ᶜ : Set V)
    have hcard' : Fintype.card V' = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl,
        Nat.card_eq_fintype_card, Set.ncard_singleton, hcard, Nat.add_sub_cancel]
    obtain ⟨w', t', hwt'⟩ :=
      isThresholdGraph_iff.mp (isThresholdGraph_of_card_eq n (G.induce V') hcard'
        (hcog.induce V') (hspl.induce V'))
    let M : ℝ := 1 + |t'| + Finset.univ.sum fun u : V' ↦ |w' u|
    let w : V → ℝ := fun x ↦ if hx : x = v₀ then
      (if G.IsUniversal v₀ then M else t' - M) else w' ⟨x, hx⟩
    rw [isThresholdGraph_iff]
    refine ⟨w, t', ?_⟩
    ext x y
    rw [weightedThresholdGraph_adj]
    have hM_bound (u : V') : |w' u| + |t'| < M := by
      have hsum : |w' u| ≤ Finset.univ.sum fun z : V' ↦ |w' z| :=
        Finset.single_le_sum (fun z _ ↦ abs_nonneg (w' z)) (mem_univ u)
      linarith [abs_nonneg t']
    by_cases hx : x = v₀ <;> by_cases hy : y = v₀
    · subst hx hy; simp
    · subst hx
      have hwu : w y = w' ⟨y, hy⟩ := by simp [w, hy]
      have hbound := hM_bound ⟨y, hy⟩
      rcases abs_le.mp (le_rfl : |w' ⟨y, hy⟩| ≤ |w' ⟨y, hy⟩|) with ⟨hw_lo, hw_hi⟩
      rcases abs_le.mp (le_rfl : |t'| ≤ |t'|) with ⟨ht_lo, ht_hi⟩
      rcases hv₀ with hiso | huniv
      · have hnot : ¬ G.IsUniversal x := fun h ↦ hiso y (h (Ne.symm hy))
        have hwx : w x = t' - M := by simp [w, hnot]
        exact iff_of_false (hiso y) fun ⟨_, hlt⟩ ↦ by linarith
      · have hwx : w x = M := by simp [w, huniv]
        exact iff_of_true (huniv (Ne.symm hy)) ⟨Ne.symm hy, by linarith⟩
    · subst hy
      have hwu : w x = w' ⟨x, hx⟩ := by simp [w, hx]
      have hbound := hM_bound ⟨x, hx⟩
      rcases abs_le.mp (le_rfl : |w' ⟨x, hx⟩| ≤ |w' ⟨x, hx⟩|) with ⟨hw_lo, hw_hi⟩
      rcases abs_le.mp (le_rfl : |t'| ≤ |t'|) with ⟨ht_lo, ht_hi⟩
      rcases hv₀ with hiso | huniv
      · have hnot : ¬ G.IsUniversal y := fun h ↦ hiso x (h (Ne.symm hx))
        have hwy : w y = t' - M := by simp [w, hnot]
        exact iff_of_false (fun h ↦ hiso x h.symm) fun ⟨_, hlt⟩ ↦ by linarith
      · have hwy : w y = M := by simp [w, huniv]
        exact iff_of_true (huniv (Ne.symm hx)).symm ⟨hx, by linarith⟩
    · have hwx : w x = w' ⟨x, hx⟩ := by simp [w, hx]
      have hwy : w y = w' ⟨y, hy⟩ := by simp [w, hy]
      have hadj : G.Adj x y ↔ (G.induce V').Adj ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl
      rw [hadj, hwt', weightedThresholdGraph_adj, hwx, hwy]
      simp [Subtype.ext_iff]

/-- Chvátal–Hammer characterization on finite graphs: a finite graph is a threshold graph
(`SimpleGraph.IsThresholdGraph`) iff it is both a cograph (`P_4`-free) and a split graph
(`{2K_2, C_4, C_5}`-free). -/
theorem isThresholdGraph_iff_isCograph_and_isSplit {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsThresholdGraph ↔ G.IsCograph ∧ G.IsSplit := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun hG ↦ ?_, fun ⟨hcog, hspl⟩ ↦
    isThresholdGraph_of_card_eq (Fintype.card V) G rfl hcog hspl⟩
  obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hG
  refine ⟨?_, ?_⟩
  · rw [isCograph_iff_forall_four]
    rintro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    have hac : a ≠ c := fun h ↦ hnad (h ▸ hcd)
    have hbd : b ≠ d := fun h ↦ hnad (h ▸ hab)
    have h1 := (weightedThresholdGraph_adj.mp hab).2
    have h2 := (weightedThresholdGraph_adj.mp hcd).2
    have h3 : w a + w c ≤ t := not_lt.mp fun h ↦ hnac (weightedThresholdGraph_adj.mpr ⟨hac, h⟩)
    have h4 : w b + w d ≤ t := not_lt.mp fun h ↦ hnbd (weightedThresholdGraph_adj.mpr ⟨hbd, h⟩)
    linarith
  · rw [isSplit_iff_exists_isClique_isIndepSet_compl]
    refine ⟨{v : V | t / 2 < w v}, fun u hu v hv huv ↦
      weightedThresholdGraph_adj.mpr ⟨huv, by dsimp at hu hv; linarith⟩,
      fun u hu v hv huv hadj ↦ ?_⟩
    obtain ⟨_, hlt⟩ := weightedThresholdGraph_adj.mp hadj
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hu hv
    linarith

/-- Every connected finite nonempty threshold graph has at least one dominating vertex. -/
theorem one_le_card_universalFinset_of_isThresholdGraph {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} (hconn : H.Connected) (hthr : H.IsThresholdGraph) :
    1 ≤ #(universalFinset H) := by
  by_cases hsub : Subsingleton W
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty W)
    exact one_le_card.mpr ⟨v₀, mem_universalFinset_iff.mpr fun w hw ↦
      absurd (Subsingleton.elim v₀ w) hw⟩
  · obtain ⟨w, t, rfl⟩ := isThresholdGraph_iff.mp hthr
    obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image (univ : Finset W) w univ_nonempty
    refine one_le_card.mpr ⟨v₀, mem_universalFinset_iff.mpr fun u huv ↦ ?_⟩
    obtain ⟨p⟩ := hconn.preconnected u v₀
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ z _ huz _ =>
      exact weightedThresholdGraph_neighbor_mono huz.symm (hv₀_max z (mem_univ z)) huv

end ErrataAndRemark

end Papers.arxiv_2301_05678
