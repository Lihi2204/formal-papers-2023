module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Arora, Rajiv Mishra, "Eccentric graph
   of trees and their Cartesian products", arXiv:2309.06338v2, https://arxiv.org/abs/2309.06338,
   DOI: https://doi.org/10.1016/j.disc.2024.114062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06338.TreeGirth

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Bipartite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Eccentric Graph and Eccentric Girth of Cartesian Products (Sections 4.0 and 4.1)

Formalizes **Section 4.0** and **Section 4.1** of Anita Arora and Rajiv Mishra, *Eccentric graph
of trees and
their Cartesian products* (`arXiv:2309.06338v2`): Definitions 4–5, Equations (2)–(3), **Lemma 1**,
Figure 10 (`P₄ □ P₄`), **Corollary 1**, **Lemma 2** (counterexamples + sharp repair), and
**Theorems 3, 4, and 5** (`{0, 3, 4, 6}` classification for Cartesian products of trees).

## Main declarations

- `Papers.arxiv_2309_06338.dist_boxProd_eq_add`
- `Papers.arxiv_2309_06338.natEccent_boxProd_eq_add`
- `Papers.arxiv_2309_06338.isEccentricTo_piBoxProd_iff_forall`
- `Papers.arxiv_2309_06338.exists_coord_eccentricGraph_adj_not_boxProd_adj_pathGraph_four`
- `Papers.arxiv_2309_06338.eccentricGraphBoxProdIsoTensorProdOfConstNatEccent`
- `Papers.arxiv_2309_06338.counterexample_lemma2_same_factor`
- `Papers.arxiv_2309_06338.counterexample_lemma2_equal_endpoints`
- `Papers.arxiv_2309_06338.exists_four_cycle_eccentricGraph_piBoxProd`
- `Papers.arxiv_2309_06338.girth_eccentricGraph_piBoxProd_eq_three_iff`
- `Papers.arxiv_2309_06338.girth_eccentricGraph_piBoxProd_eq_four`
- `Papers.arxiv_2309_06338.girth_eccentricGraph_piBoxProd_trees`
- `Papers.arxiv_2309_06338.girth_eccentricGraph_piBoxProd_trees_mem`

## Source correspondence & errata

Corresponds to `Verson2.tex`, Sections 4.0–4.1 (lines 1211–1600).
Lemma 2 (`Verson2.tex:1402-1404`) implicitly uses `s ≠ t`, `u_s ≠ w_s`, and `u_t ≠ w_t`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_06338

open SimpleGraph

/-! ### 1. Cartesian Products, Lemma 1, and Corollary 1 -/

section ProductBasics

/-- Equation (2) (`\label{eqn:dis is sum of dis}`, `Verson2.tex:1224-1226`): distance additivity
across binary Cartesian products `G₁ □ G₂` of connected graphs. -/
theorem dist_boxProd_eq_add {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (u v : V₁ × V₂) :
    (G₁ □ G₂).dist u v = G₁.dist u.1 v.1 + G₂.dist u.2 v.2 := by
  have hr₁ : G₁.edist u.1 v.1 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (h₁ u.1 v.1)
  have hr₂ : G₂.edist u.2 v.2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (h₂ u.2 v.2)
  rw [SimpleGraph.dist, edist_boxProd, ENat.toNat_add hr₁ hr₂, ← SimpleGraph.dist,
    ← SimpleGraph.dist]

/-- Equation (3) (`\label{eqn:ecc is sum of ecc}`, `Verson2.tex:1229-1231`): natural eccentricity
additivity across binary Cartesian products `G₁ □ G₂` of finite connected graphs. -/
theorem natEccent_boxProd_eq_add {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (u : V₁ × V₂) :
    (G₁ □ G₂).natEccent u = G₁.natEccent u.1 + G₂.natEccent u.2 :=
  h₁.natEccent_boxProd h₂ u

/-- Indexed `k`-fold distance additivity across `piBoxProd G` of connected graphs. -/
theorem dist_piBoxProd_eq_sum {ι : Type*} [Fintype ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) (u v : ∀ i, V i) :
    (piBoxProd G).dist u v = ∑ i, (G i).dist (u i) (v i) :=
  dist_piBoxProd_of_reachable fun i ↦ hG i (u i) (v i)

/-- Indexed `k`-fold natural eccentricity additivity across `piBoxProd G`. -/
theorem natEccent_piBoxProd_eq_sum {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Finite (V i)]
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, (G i).Connected) (u : ∀ i, V i) :
    (piBoxProd G).natEccent u = ∑ i, (G i).natEccent (u i) :=
  Connected.natEccent_piBoxProd hG u

/-- **Lemma 1** (`\label{lem:eccentricity_in_cartesian_product}`, `Verson2.tex:1244-1247`): in a
Cartesian product `piBoxProd G` over a nonempty finite index type with nontrivial factors, `v` is
eccentric to `u` if and only if `v i` is eccentric to `u i` in `G i` for every `i`. -/
theorem isEccentricTo_piBoxProd_iff_forall {ι : Type*} [Finite ι] [Nonempty ι] {V : ι → Type*}
    [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)} {u v : ∀ i, V i} :
    (piBoxProd G).IsEccentricTo v u ↔ ∀ i, (G i).IsEccentricTo (v i) (u i) :=
  isEccentricTo_piBoxProd_iff

/-- Inline observation after **Lemma 1** (`Verson2.tex:1267-1268`): if `u` and `v` are adjacent in
`(piBoxProd G).eccentricGraph`, then `u i ≠ v i` and `(G i).eccentricGraph.Adj (u i) (v i)` for
every `i`. -/
theorem ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)} {u v : ∀ i, V i}
    (h : (piBoxProd G).eccentricGraph.Adj u v) (i : ι) :
    u i ≠ v i ∧ (G i).eccentricGraph.Adj (u i) (v i) := by
  rcases h with huv | hvu
  · have hi := isEccentricTo_piBoxProd_iff.mp huv i
    exact ⟨hi.ne, Or.inl hi⟩
  · have hi := isEccentricTo_piBoxProd_iff.mp hvu i
    exact ⟨hi.ne.symm, Or.inr hi⟩

/-- Counterexample to the converse of coordinatewise `eccentricGraph` projection (Figure 10,
`Verson2.tex:1268-1269`): `0 ~_{E(P₄)} 2` and `1 ~_{E(P₄)} 3`, whereas
`(0, 1)` and `(2, 3)` are not adjacent in `(pathGraph 4 □ pathGraph 4).eccentricGraph`. -/
theorem exists_coord_eccentricGraph_adj_not_boxProd_adj_pathGraph_four :
    (pathGraph 4).eccentricGraph.Adj 0 2 ∧
      (pathGraph 4).eccentricGraph.Adj 1 3 ∧
      ¬ (pathGraph 4 □ pathGraph 4).eccentricGraph.Adj (0, 1) (2, 3) := by
  have h2 : 2 ≤ 4 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [eccentricGraph_adj, isEccentricTo_pathGraph_iff h2, isEccentricTo_pathGraph_iff h2]; decide
  · rw [eccentricGraph_adj, isEccentricTo_pathGraph_iff h2, isEccentricTo_pathGraph_iff h2]; decide
  · rw [eccentricGraph_adj, isEccentricTo_boxProd_iff, isEccentricTo_boxProd_iff,
      isEccentricTo_pathGraph_iff h2, isEccentricTo_pathGraph_iff h2,
      isEccentricTo_pathGraph_iff h2, isEccentricTo_pathGraph_iff h2]
    decide

/-- **Corollary 1** (`\label{cor: sameEccentricityProduct}`, `Verson2.tex:1398-1400`): when each
factor has constant natural eccentricity, `(G₁ □ G₂).eccentricGraph` equals
`G₁.eccentricGraph.tensorProd G₂.eccentricGraph`. -/
theorem eccentricGraph_boxProd_eq_tensorProd_of_const_natEccent {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (hc₁ : ∀ u v : V₁, G₁.natEccent u = G₁.natEccent v)
    (hc₂ : ∀ x y : V₂, G₂.natEccent x = G₂.natEccent y) :
    (G₁ □ G₂).eccentricGraph = G₁.eccentricGraph.tensorProd G₂.eccentricGraph := by
  refine eccentricGraph_boxProd_eq_tensorProd (fun u v ↦ ?_) (fun x y ↦ ?_)
  · rw [← h₁.coe_natEccent u, ← h₁.coe_natEccent v, hc₁ u v]
  · rw [← h₂.coe_natEccent x, ← h₂.coe_natEccent y, hc₂ x y]

/-- Graph-isomorphism form of **Corollary 1**. -/
def eccentricGraphBoxProdIsoTensorProdOfConstNatEccent {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] [Nontrivial V₁] [Nontrivial V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (hc₁ : ∀ u v : V₁, G₁.natEccent u = G₁.natEccent v)
    (hc₂ : ∀ x y : V₂, G₂.natEccent x = G₂.natEccent y) :
    (G₁ □ G₂).eccentricGraph ≃g G₁.eccentricGraph.tensorProd G₂.eccentricGraph :=
  eccentricGraph_boxProd_eq_tensorProd_of_const_natEccent h₁ h₂ hc₁ hc₂ ▸ SimpleGraph.Iso.refl

end ProductBasics

/-! ### 2. Lemma 2 Counterexamples, Repaired Lemma 2, Theorem 3, and Theorem 4 -/

section ProductGirthGeneral

/-- **Counterexample 1 to literal Lemma 2** (`\label{lem:4Cycle_in_E(G)}`, `Verson2.tex:1402-1404`
without `s ≠ t`): on `G₀ = cycleGraph 5`, `G₁ = pathGraph 2`, `s = t = 0`, `(u₀, v₀, w₀) =
(0, 2, 4)` satisfies all literal hypotheses yet `E(C₅ □ P₂)` is `C₄`-free. -/
theorem counterexample_lemma2_same_factor :
    let G : Fin 2 → Type
      | 0 => Fin 5
      | 1 => Fin 2
    let H : ∀ i : Fin 2, SimpleGraph (G i)
      | 0 => cycleGraph 5
      | 1 => pathGraph 2
    (∀ i, (H i).Connected) ∧
      (H 0).eccentricGraph.Adj 0 2 ∧ (H 0).eccentricGraph.Adj 2 4 ∧ (0 : Fin 5) ≠ 4 ∧
      max ((H 0).natEccent 0) ((H 0).natEccent 4) ≤ (H 0).natEccent 2 ∧
      (H 0).natEccent 2 ≤ min ((H 0).natEccent 0) ((H 0).natEccent 4) ∧
      IsC4Free (piBoxProd H).eccentricGraph := by
  intro G H
  have hconn0 : (cycleGraph 5).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hstep : ∀ x : Fin 5, (cycleGraph 5).Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.rfl
      · exact (TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 0).reachable
      · exact ((TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 0).reachable).trans
          (TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 1).reachable
      · exact ((TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 4).symm.reachable).trans
          (TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 3).symm.reachable
      · exact (TauCeti.cycleGraph_adj_add_one (m := 5) (by decide) 4).symm.reachable
    exact (hstep u).symm.trans (hstep v)
  have hconn : ∀ i : Fin 2, (H i).Connected := fun i ↦ by
    fin_cases i
    · exact hconn0
    · exact connected_pathGraph_add_one 1
  have hadj02 : (cycleGraph 5).eccentricGraph.Adj 0 2 := by
    rw [eccentricGraph_cycleGraph_odd_adj (k := 2) (by decide)]; decide
  have hadj24 : (cycleGraph 5).eccentricGraph.Adj 2 4 := by
    rw [eccentricGraph_cycleGraph_odd_adj (k := 2) (by decide)]; decide
  have hecc : ∀ x : Fin 5, (cycleGraph 5).natEccent x = 2 := fun x ↦ natEccent_cycleGraph x
  refine ⟨hconn, hadj02, hadj24, by decide, by simp [H, hecc], by simp [H, hecc], ?_⟩
  rw [isC4Free_iff_forall_four_verts]
  intro a b c d hac hbd hab hbc hcd hda
  have hnt : ∀ i : Fin 2, Nontrivial (G i) := fun i ↦ by fin_cases i <;> infer_instance
  have h1_ne : ∀ {x y : ∀ i, G i}, (piBoxProd H).eccentricGraph.Adj x y →
      (cycleGraph 5).eccentricGraph.Adj (x 0) (y 0) ∧ x 1 ≠ y 1 := fun hxy ↦
    ⟨(ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hxy 0).2,
      (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hxy 1).1⟩
  obtain ⟨hab0, hab1⟩ := h1_ne hab
  obtain ⟨hbc0, hbc1⟩ := h1_ne hbc
  obtain ⟨hcd0, hcd1⟩ := h1_ne hcd
  obtain ⟨hda0, hda1⟩ := h1_ne hda
  have hfin2 : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x = z := by decide
  have hac1 : a 1 = c 1 := hfin2 (a 1) (b 1) (c 1) hab1 hbc1
  have hbd1 : b 1 = d 1 := hfin2 (b 1) (c 1) (d 1) hbc1 hcd1
  have hac0 : a 0 ≠ c 0 := fun h0 ↦ hac (funext fun i ↦ by fin_cases i <;> assumption)
  have hbd0 : b 0 ≠ d 0 := fun h0 ↦ hbd (funext fun i ↦ by fin_cases i <;> assumption)
  let cyc : (cycleGraph 5).eccentricGraph.Walk (a 0) (a 0) :=
    Walk.cons hab0 (Walk.cons hbc0 (Walk.cons hcd0 (Walk.cons hda0 .nil)))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [cyc]⟩
    rw [Walk.isPath_def]
    simp [cyc, hab0.ne.symm, hbc0.ne, hcd0.ne, hda0.ne, hbd0, hac0.symm]
  have hle : (cycleGraph 5).eccentricGraph.girth ≤ 4 := hcyc.girth_le_length
  rw [girth_eccentricGraph_cycleGraph_five] at hle
  omega

/-- **Counterexample 2 to literal Lemma 2** (`\label{lem:4Cycle_in_E(G)}`, `Verson2.tex:1402-1404`
without `u_s ≠ w_s` and `u_t ≠ w_t`): on `G₀ = G₁ = pathGraph 2` with `s = 0 ≠ 1 = t` and
`u_i = w_i = 0, v_i = 1`, all literal hypotheses hold yet `E(P₂ □ P₂)` is acyclic. -/
theorem counterexample_lemma2_equal_endpoints :
    let H : Fin 2 → SimpleGraph (Fin 2) := fun _ ↦ pathGraph 2
    (0 : Fin 2) ≠ 1 ∧ (∀ i, (H i).Connected) ∧
      (H 0).eccentricGraph.Adj 0 1 ∧ (H 0).eccentricGraph.Adj 1 0 ∧
      max ((H 0).natEccent 0) ((H 0).natEccent 0) ≤ (H 0).natEccent 1 ∧
      (H 1).eccentricGraph.Adj 0 1 ∧ (H 1).eccentricGraph.Adj 1 0 ∧
      (H 1).natEccent 1 ≤ min ((H 1).natEccent 0) ((H 1).natEccent 0) ∧
      (piBoxProd H).eccentricGraph.IsAcyclic := by
  intro H
  have hadj01 : (pathGraph 2).eccentricGraph.Adj 0 1 := by
    rw [eccentricGraph_pathGraph_eq_top_of_le_three (by decide)]; decide
  refine ⟨by decide, fun _ ↦ connected_pathGraph_add_one 1,
    hadj01, hadj01.symm, by simp [H], hadj01, hadj01.symm, by simp [H], ?_⟩
  intro x c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ y _ hxy c1 =>
    cases c1 with
    | nil => exact (piBoxProd H).eccentricGraph.loopless.irrefl x hxy
    | @cons _ z _ hyz c2 =>
      have hxz : z = x := by
        ext i
        have h1 := (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hxy i).1
        have h2 := (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hyz i).1
        omega
      subst hxz
      have hnd := hc.edges_nodup
      simp [Sym2.eq_swap] at hnd

/-- **Repaired Lemma 2** (`\label{lem:4Cycle_in_E(G)}`, `Verson2.tex:1402-1404`): let `(G i)` be
finite connected simple graphs on nontrivial vertex types over a finite index type `ι`. If for
distinct indices `s ≠ t` there exist `u_s, v_s, w_s` in `G s` with `u_s ≠ w_s`,
`u_s ~_{E(G s)} v_s ~_{E(G s)} w_s`, and `max (e(u_s)) (e(w_s)) ≤ e(v_s)`, and `u_t, v_t, w_t` in
`G t` with `u_t ≠ w_t`, `u_t ~_{E(G t)} v_t ~_{E(G t)} w_t`, and `e(v_t) ≤ min (e(u_t)) (e(w_t))`,
then `(piBoxProd G).eccentricGraph` contains a `4`-cycle. -/
theorem exists_four_cycle_eccentricGraph_piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) {s t : ι} (hst : s ≠ t)
    {us vs ws : V s} (hus_ne : us ≠ ws)
    (hus : (G s).eccentricGraph.Adj us vs) (hws : (G s).eccentricGraph.Adj vs ws)
    (hmax : max ((G s).natEccent us) ((G s).natEccent ws) ≤ (G s).natEccent vs)
    {ut vt wt : V t} (hut_ne : ut ≠ wt)
    (hut : (G t).eccentricGraph.Adj ut vt) (hwt : (G t).eccentricGraph.Adj vt wt)
    (hmin : (G t).natEccent vt ≤ min ((G t).natEccent ut) ((G t).natEccent wt)) :
    ∃ (a : ∀ i, V i) (c : (piBoxProd G).eccentricGraph.Walk a a),
      c.IsCycle ∧ c.length = 4 := by
  classical
  have : Nonempty ι := ⟨s⟩
  have hbase : ∀ i : ι, ∃ p q : V i, (G i).IsEccentricTo p q := fun i ↦ by
    obtain ⟨q⟩ := (inferInstance : Nontrivial (V i)).to_nonempty
    obtain ⟨p, hp⟩ := (hG i).exists_isEccentricTo q
    exact ⟨p, q, hp⟩
  choose p q hpq using hbase
  have hv_us : (G s).IsEccentricTo vs us :=
    IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le hus.symm ((le_max_left _ _).trans hmax)
  have hv_ws : (G s).IsEccentricTo vs ws :=
    IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le hws ((le_max_right _ _).trans hmax)
  have hu_vt : (G t).IsEccentricTo ut vt :=
    IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le hut (hmin.trans (min_le_left _ _))
  have hw_vt : (G t).IsEccentricTo wt vt :=
    IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le hwt.symm (hmin.trans (min_le_right _ _))
  let a := Function.update (Function.update q s us) t vt
  let b := Function.update (Function.update p s vs) t wt
  let c := Function.update (Function.update q s ws) t vt
  let d := Function.update (Function.update p s vs) t ut
  have hts : t ≠ s := hst.symm
  have hab : (piBoxProd G).eccentricGraph.Adj a b := by
    refine Or.inr (isEccentricTo_piBoxProd_iff.mpr fun i ↦ ?_)
    by_cases hit : i = t
    · subst hit; simpa only [a, b, Function.update_self] using hw_vt
    · by_cases his : i = s
      · subst his; simpa only [a, b, hit, Function.update_of_ne, Function.update_self, ne_eq,
          not_false_eq_true] using hv_us
      · simpa only [a, b, hit, his, Function.update_of_ne, ne_eq, not_false_eq_true] using hpq i
  have hbc : (piBoxProd G).eccentricGraph.Adj b c := by
    refine Or.inl (isEccentricTo_piBoxProd_iff.mpr fun i ↦ ?_)
    by_cases hit : i = t
    · subst hit; simpa only [b, c, Function.update_self] using hw_vt
    · by_cases his : i = s
      · subst his; simpa only [b, c, hit, Function.update_of_ne, Function.update_self, ne_eq,
          not_false_eq_true] using hv_ws
      · simpa only [b, c, hit, his, Function.update_of_ne, ne_eq, not_false_eq_true] using hpq i
  have hcd : (piBoxProd G).eccentricGraph.Adj c d := by
    refine Or.inr (isEccentricTo_piBoxProd_iff.mpr fun i ↦ ?_)
    by_cases hit : i = t
    · subst hit; simpa only [c, d, Function.update_self] using hu_vt
    · by_cases his : i = s
      · subst his; simpa only [c, d, hit, Function.update_of_ne, Function.update_self, ne_eq,
          not_false_eq_true] using hv_ws
      · simpa only [c, d, hit, his, Function.update_of_ne, ne_eq, not_false_eq_true] using hpq i
  have hda : (piBoxProd G).eccentricGraph.Adj d a := by
    refine Or.inl (isEccentricTo_piBoxProd_iff.mpr fun i ↦ ?_)
    by_cases hit : i = t
    · subst hit; simpa only [d, a, Function.update_self] using hu_vt
    · by_cases his : i = s
      · subst his; simpa only [d, a, hit, Function.update_of_ne, Function.update_self, ne_eq,
          not_false_eq_true] using hv_us
      · simpa only [d, a, hit, his, Function.update_of_ne, ne_eq, not_false_eq_true] using hpq i
  have hac : a ≠ c := fun h ↦ hus_ne (by simpa [a, c, hst] using congrFun h s)
  have hbd : b ≠ d := fun h ↦ hut_ne (by simpa [b, d] using (congrFun h t).symm)
  let cyc : (piBoxProd G).eccentricGraph.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda .nil)))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [cyc]⟩
    rw [Walk.isPath_def]
    simp [cyc, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hbd, hac.symm]
  exact ⟨a, cyc, hcyc, rfl⟩

private lemma girth_eq_three_iff_exists_triangle {W : Type*} {H : SimpleGraph W} :
    H.girth = 3 ↔ ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a := by
  constructor
  · intro hg
    have hna : ¬ H.IsAcyclic := girth_eq_zero.not.mp (by omega)
    obtain ⟨a, w, hw, hlen⟩ := exists_girth_eq_length.mpr hna
    rw [hg] at hlen
    cases w with
    | nil => simp at hlen
    | @cons _ b _ hab w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ c _ hbc w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ _ _ hca w3 =>
          cases w3 with
          | nil => exact ⟨a, b, c, hab, hbc, hca⟩
          | cons _ _ => simp at hlen
  · rintro ⟨a, b, c, hab, hbc, hca⟩
    let w : H.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
    have hcyc : w.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [w]⟩
      rw [Walk.isPath_def]
      simp [w, hab.ne.symm, hbc.ne, hca.ne]
    have hle : H.girth ≤ 3 := hcyc.girth_le_length
    have hge : 3 ≤ H.girth := three_le_girth (fun ha ↦ ha w hcyc)
    omega

private lemma exists_sorted_triangle {W : Type*} {H : SimpleGraph W} (f : W → ℕ)
    {x y z : W} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x) :
    ∃ u v w : W, H.Adj u v ∧ H.Adj v w ∧ H.Adj w u ∧ f u ≤ f v ∧ f v ≤ f w := by
  rcases le_total (f x) (f y) with h1 | h1 <;>
    rcases le_total (f y) (f z) with h2 | h2 <;>
    rcases le_total (f x) (f z) with h3 | h3
  · exact ⟨x, y, z, hxy, hyz, hzx, h1, h2⟩
  · exact ⟨z, x, y, hzx, hxy, hyz, h3, h1⟩
  · exact ⟨x, z, y, hzx.symm, hyz.symm, hxy.symm, h3, h2⟩
  · exact ⟨z, x, y, hzx, hxy, hyz, h3, h1⟩
  · exact ⟨y, x, z, hxy.symm, hzx.symm, hyz.symm, h1, h3⟩
  · exact ⟨y, z, x, hyz, hzx, hxy, h2, h3⟩
  · exact ⟨z, y, x, hyz.symm, hxy.symm, hzx.symm, h2, h1⟩
  · exact ⟨z, y, x, hyz.symm, hxy.symm, hzx.symm, h2, h1⟩

/-- **Theorem 3** (`\label{Thm:EGirth3_iff_both_EGirth3}`, `Verson2.tex:1473-1476`): for any
finite nonempty family `(G i)` of simple graphs on nontrivial vertex types, the eccentric girth of
`piBoxProd G` equals `3` if and only if `(G i).eccentricGraph.girth = 3` for every `i`. -/
theorem girth_eccentricGraph_piBoxProd_eq_three_iff {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)} :
    (piBoxProd G).eccentricGraph.girth = 3 ↔ ∀ i, (G i).eccentricGraph.girth = 3 := by
  rw [girth_eq_three_iff_exists_triangle]
  simp_rw [girth_eq_three_iff_exists_triangle]
  constructor
  · rintro ⟨a, b, c, hab, hbc, hca⟩ i
    exact ⟨a i, b i, c i,
      (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hab i).2,
      (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hbc i).2,
      (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hca i).2⟩
  · intro hall
    have hsorted : ∀ i : ι, ∃ u v w : V i,
        (G i).eccentricGraph.Adj u v ∧ (G i).eccentricGraph.Adj v w ∧
          (G i).eccentricGraph.Adj w u ∧
          (G i).natEccent u ≤ (G i).natEccent v ∧ (G i).natEccent v ≤ (G i).natEccent w := by
      intro i
      obtain ⟨x, y, z, hxy, hyz, hzx⟩ := hall i
      exact exists_sorted_triangle (G i).natEccent hxy hyz hzx
    choose u v w huv hvw hwu hle1 hle2 using hsorted
    have h1 : (piBoxProd G).eccentricGraph.Adj u v :=
      Or.inr <| isEccentricTo_piBoxProd_iff.mpr fun i ↦
        IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le (huv i).symm (hle1 i)
    have h2 : (piBoxProd G).eccentricGraph.Adj v w :=
      Or.inr <| isEccentricTo_piBoxProd_iff.mpr fun i ↦
        IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le (hvw i).symm (hle2 i)
    have h3 : (piBoxProd G).eccentricGraph.Adj w u :=
      Or.inl <| isEccentricTo_piBoxProd_iff.mpr fun i ↦
        IsEccentricTo.of_eccentricGraph_adj_of_natEccent_le (hwu i) ((hle1 i).trans (hle2 i))
    exact ⟨u, v, w, h1, h2, h3⟩

private lemma exists_distinct_cycle_neighbors {W : Type*} {H : SimpleGraph W} {x₀ : W}
    {c : H.Walk x₀ x₀} (hc : c.IsCycle) {v : W} (hv : v ∈ c.support) :
    ∃ u w : W, u ≠ w ∧ u ∈ c.support ∧ w ∈ c.support ∧ H.Adj u v ∧ H.Adj v w := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have htail_inj : ∀ {i j : ℕ}, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      c.getVert i = c.getVert j → i = j := by
    intro i j hi1 hiL hj1 hjL heq
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ c.length),
        c.support.tail[k - 1]'(by omega) = c.getVert k := fun k hk1 hkL ↦ by
      rw [List.getElem_tail]
      have hk_eq : k - 1 + 1 = k := by omega
      simpa only [hk_eq] using (c.getVert_eq_support_getElem hkL).symm
    have heq' : c.support.tail[i - 1]'(by omega) = c.support.tail[j - 1]'(by omega) := by
      rw [hget i hi1 hiL, hget j hj1 hjL, heq]
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq'
    omega
  by_cases hv0 : v = x₀
  · subst hv0
    let u := c.getVert (c.length - 1)
    let w := c.getVert 1
    have hu_adj : H.Adj u v := by
      have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
      have hs : c.length - 1 + 1 = c.length := by omega
      rwa [hs, Walk.getVert_length] at h
    have hw_adj : H.Adj v w := by
      have h := c.adj_getVert_succ (i := 0) (by omega)
      rwa [Walk.getVert_zero] at h
    have hne : u ≠ w := fun heq ↦ by
      have hinj := htail_inj (by omega) (by omega) (by omega) (by omega) heq
      omega
    exact ⟨u, w, hne, Walk.getVert_mem_support c _, Walk.getVert_mem_support c _, hu_adj, hw_adj⟩
  · obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦
      hv0 (by rw [← hi_eq, h0, Walk.getVert_zero])
    have hiL : i < c.length := lt_of_le_of_ne hi_le fun hL ↦
      hv0 (by rw [← hi_eq, hL, Walk.getVert_length])
    let u := c.getVert (i - 1)
    let w := c.getVert (i + 1)
    have hu_adj : H.Adj u v := by
      have h := c.adj_getVert_succ (i := i - 1) (by omega)
      have hs : i - 1 + 1 = i := by omega
      rwa [hs, hi_eq] at h
    have hw_adj : H.Adj v w := by
      have h := c.adj_getVert_succ (i := i) hiL
      rwa [hi_eq] at h
    have hne : u ≠ w := fun heq ↦ by
      by_cases hi1 : i = 1
      · subst hi1
        have heq' : c.getVert c.length = c.getVert 2 := by
          simpa [u, w, Walk.getVert_length, Walk.getVert_zero] using heq
        have hinj := htail_inj (by omega) le_rfl (by omega) (by omega) heq'
        omega
      · have hinj := htail_inj (by omega) (by omega) (by omega) (by omega) heq
        omega
    exact ⟨u, w, hne, Walk.getVert_mem_support c _, Walk.getVert_mem_support c _, hu_adj, hw_adj⟩

/-- **Theorem 4** (`\label{thm:C_prod_Girth_4_if_both_girths_more_than_4}`,
`Verson2.tex:1483-1486`): let `(G i)` be finite connected simple graphs on nontrivial vertex types
such that at least two distinct factors `s ≠ t` have eccentric girth `> 2`. Unless every factor has
eccentric girth `3`, `(piBoxProd G).eccentricGraph.girth = 4`. -/
theorem girth_eccentricGraph_piBoxProd_eq_four {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) {s t : ι} (hst : s ≠ t)
    (hs : 2 < (G s).eccentricGraph.girth) (ht : 2 < (G t).eccentricGraph.girth)
    (hnot3 : ¬ ∀ i, (G i).eccentricGraph.girth = 3) :
    (piBoxProd G).eccentricGraph.girth = 4 := by
  have : Nonempty ι := ⟨s⟩
  have hnas : ¬ (G s).eccentricGraph.IsAcyclic := girth_eq_zero.not.mp (by omega)
  have hnat : ¬ (G t).eccentricGraph.IsAcyclic := girth_eq_zero.not.mp (by omega)
  obtain ⟨xs, cs, hcs, _⟩ := exists_girth_eq_length.mpr hnas
  obtain ⟨xt, ct, hct, _⟩ := exists_girth_eq_length.mpr hnat
  let Ss : Set (V s) := {v | v ∈ cs.support}
  let St : Set (V t) := {v | v ∈ ct.support}
  obtain ⟨vs, hvs_mem, hvs_max⟩ :=
    Set.exists_max_image Ss (G s).natEccent (Set.toFinite Ss) ⟨xs, Walk.start_mem_support cs⟩
  obtain ⟨vt, hvt_mem, hvt_min⟩ :=
    Set.exists_min_image St (G t).natEccent (Set.toFinite St) ⟨xt, Walk.start_mem_support ct⟩
  obtain ⟨us, ws, hus_ne, hus_m, hws_m, hus_adj, hws_adj⟩ :=
    exists_distinct_cycle_neighbors hcs hvs_mem
  obtain ⟨ut, wt, hut_ne, hut_m, hwt_m, hut_adj, hwt_adj⟩ :=
    exists_distinct_cycle_neighbors hct hvt_mem
  obtain ⟨a, cyc, hcyc, hlen4⟩ := exists_four_cycle_eccentricGraph_piBoxProd hG hst
    hus_ne hus_adj hws_adj (max_le (hvs_max us hus_m) (hvs_max ws hws_m))
    hut_ne hut_adj hwt_adj (le_min (hvt_min ut hut_m) (hvt_min wt hwt_m))
  have hle4 : (piBoxProd G).eccentricGraph.girth ≤ 4 := hlen4 ▸ hcyc.girth_le_length
  have hge3 : 3 ≤ (piBoxProd G).eccentricGraph.girth := three_le_girth (fun ha ↦ ha cyc hcyc)
  have hne3 : (piBoxProd G).eccentricGraph.girth ≠ 3 :=
    mt girth_eccentricGraph_piBoxProd_eq_three_iff.mp hnot3
  omega

/-- Consequence of **Theorems 3 and 4** (`Verson2.tex:1498-1499`): whenever at least two factors
have nonzero eccentric girth, `(piBoxProd G).eccentricGraph.girth ∈ {3, 4}`. -/
theorem girth_eccentricGraph_piBoxProd_mem_three_four {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, (G i).Connected) {s t : ι} (hst : s ≠ t)
    (hs : (G s).eccentricGraph.girth ≠ 0) (ht : (G t).eccentricGraph.girth ≠ 0) :
    (piBoxProd G).eccentricGraph.girth ∈ ({3, 4} : Set ℕ) := by
  have : Nonempty ι := ⟨s⟩
  have hs2 : 2 < (G s).eccentricGraph.girth := by
    have := three_le_girth (girth_eq_zero.not.mp hs); omega
  have ht2 : 2 < (G t).eccentricGraph.girth := by
    have := three_le_girth (girth_eq_zero.not.mp ht); omega
  by_cases hall3 : ∀ i, (G i).eccentricGraph.girth = 3
  · exact Or.inl (girth_eccentricGraph_piBoxProd_eq_three_iff.mpr hall3)
  · exact Or.inr (girth_eccentricGraph_piBoxProd_eq_four hG hst hs2 ht2 hall3)

end ProductGirthGeneral

/-! ### 3. Section 4.1: Eccentric Girth of the Cartesian Product of Trees (Theorem 5) -/

section ProductGirthTrees

private lemma exists_unique_eccentric_endpoints_of_girth_zero {W : Type*} [Finite W] [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) (hg0 : T.eccentricGraph.girth = 0) :
    ∃ u v : W, u ≠ v ∧ T.IsEccentricTo u v ∧ T.IsEccentricTo v u ∧
      (∀ a b : W, T.IsEccentricTo a b → a = u ∨ a = v) ∧
      (∀ b : W, ¬ (T.IsEccentricTo u b ∧ T.IsEccentricTo v b)) := by
  obtain ⟨hodd, huniq⟩ := (girth_eccentricGraph_eq_zero_iff_of_isTree hT).mp hg0
  obtain ⟨u, v, huv, hpair⟩ := (hasUniqueDiametricalPath_iff_unique_pair_of_isTree hT).mp huniq
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hpos : 0 < T.diam := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hed)
  have huv_ne : u ≠ v := fun h ↦ by rw [h, SimpleGraph.dist_self] at huv; omega
  have hu_ecc : T.natEccent u = T.diam :=
    le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
      (huv ▸ hT.connected.dist_le_natEccent u v)
  have hv_ecc : T.natEccent v = T.diam :=
    le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
      (by rw [← huv, SimpleGraph.dist_comm]; exact hT.connected.dist_le_natEccent v u)
  have huv_e : T.IsEccentricTo u v :=
    hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr (by rw [huv, hv_ecc])
  have hvu_e : T.IsEccentricTo v u :=
    hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
      (by rw [SimpleGraph.dist_comm, huv, hu_ecc])
  have hbip := hT.isBipartite_eccentricGraph_of_odd_diam hodd
  refine ⟨u, v, huv_ne, huv_e, hvu_e, fun a b hab ↦ ?_, fun b ⟨hub, hvb⟩ ↦ ?_⟩
  · have ha_d := hT.natEccent_eq_diam_of_isEccentricTo hed hab
    obtain ⟨c, hac⟩ := hT.connected.exists_dist_eq_natEccent a
    rw [SimpleGraph.dist_comm, ha_d] at hac
    rcases Sym2.eq_iff.mp (hpair a c hac) with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · let cyc : T.eccentricGraph.Walk b b :=
      Walk.cons hub.eccentricGraph_adj_right
        (Walk.cons huv_e.eccentricGraph_adj_left
          (Walk.cons hvb.eccentricGraph_adj_left .nil))
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [cyc]⟩
      rw [Walk.isPath_def]
      simp [cyc, hub.ne, huv_ne, hvb.ne]
    exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip)
      ⟨b, cyc, hcyc, by simp only [cyc, Walk.length_cons, Walk.length_nil]; decide⟩

private lemma exists_third_vert_of_not_iso_pathGraph_two {W : Type*}
    {T : SimpleGraph W} (hT : T.IsTree) (hnot : ¬ Nonempty (T ≃g pathGraph 2)) (u v : W)
    (huv : u ≠ v) : ∃ w : W, w ≠ u ∧ w ≠ v := by
  classical
  by_contra hall_imp
  push Not at hall_imp
  have hall : ∀ w : W, w = u ∨ w = v := fun w ↦ or_iff_not_imp_left.mpr (hall_imp w)
  have hadj_uv : T.Adj u v := by
    obtain ⟨p⟩ := hT.connected u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ z _ huz _ =>
      obtain hz | hz := hall z
      · rw [hz] at huz; exact (T.loopless.irrefl u huz).elim
      · rw [hz] at huz; exact huz
  let e : T ≃g pathGraph 2 :=
    { toFun := fun x ↦ if x = u then 0 else 1
      invFun := fun i ↦ if i.1 = 0 then u else v
      left_inv := fun x ↦ by
        obtain hx | hx := hall x <;> rw [hx]
        · simp
        · simp [huv.symm]
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [huv.symm]
      map_rel_iff' := fun {x y} ↦ by
        obtain hx | hx := hall x <;> obtain hy | hy := hall y <;> rw [hx, hy]
        · simp
        · exact ⟨fun _ ↦ hadj_uv, fun _ ↦ by dsimp; simp only [↓reduceIte, huv.symm]; decide⟩
        · exact ⟨fun _ ↦ hadj_uv.symm, fun _ ↦ by dsimp; simp only [↓reduceIte, huv.symm]; decide⟩
        · simp }
  exact hnot ⟨e⟩

private def piBoxProd_subsingleton_iso {ι : Type*} [Subsingleton ι] {V : ι → Type*}
    (G : ∀ i, SimpleGraph (V i)) (i₀ : ι) :
    piBoxProd G ≃g G i₀ where
  toFun x := x i₀
  invFun v i := Subsingleton.elim i₀ i ▸ v
  left_inv x := funext fun i ↦ by cases Subsingleton.elim i₀ i; rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    dsimp; rw [piBoxProd_adj]
    refine ⟨fun hadj ↦ ⟨i₀, hadj, fun j hj ↦ (hj (Subsingleton.elim j i₀)).elim⟩,
      fun ⟨i, hadj, _⟩ ↦ ?_⟩
    cases Subsingleton.elim i₀ i; exact hadj

private lemma isEccentricTo_iff_ne_of_iso_pathGraph_two {W : Type*} {T : SimpleGraph W}
    (h : Nonempty (T ≃g pathGraph 2)) (x y : W) :
    T.IsEccentricTo x y ↔ x ≠ y := by
  obtain ⟨e⟩ := h
  rw [← e.isEccentricTo_iff, isEccentricTo_pathGraph_iff (by decide), ← e.injective.ne_iff,
    ne_eq, Fin.ext_iff]
  have hx := (e x).isLt; have hy := (e y).isLt
  omega

/-- **Theorem 5** (`Verson2.tex:1569-1578`): complete classification of the eccentric girth of the
Cartesian product `piBoxProd T` of a finite nonempty family of nontrivial finite trees `(T i)`:
- `0` if `(T i).eccentricGraph.girth = 0` for every `i`,
- `3` if `(T i).eccentricGraph.girth = 3` for every `i`,
- `6` if one factor `T i₀` has `C₄`-free eccentric graph of girth `3` and all remaining factors
  `j ≠ i₀` (at least one) are isomorphic to `pathGraph 2`,
- `4` otherwise. -/
theorem girth_eccentricGraph_piBoxProd_trees {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] {T : ∀ i, SimpleGraph (V i)}
    (hT : ∀ i, (T i).IsTree) :
    ((∀ i, (T i).eccentricGraph.girth = 0) → (piBoxProd T).eccentricGraph.girth = 0) ∧
      ((∀ i, (T i).eccentricGraph.girth = 3) → (piBoxProd T).eccentricGraph.girth = 3) ∧
      ((∃ i₀ : ι, (∃ j : ι, j ≠ i₀) ∧ IsC4Free (T i₀).eccentricGraph ∧
          (T i₀).eccentricGraph.girth = 3 ∧
          ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)) →
        (piBoxProd T).eccentricGraph.girth = 6) ∧
      (¬ (∀ i, (T i).eccentricGraph.girth = 0) →
        ¬ (∀ i, (T i).eccentricGraph.girth = 3) →
        ¬ (∃ i₀ : ι, (∃ j : ι, j ≠ i₀) ∧ IsC4Free (T i₀).eccentricGraph ∧
            (T i₀).eccentricGraph.girth = 3 ∧
            ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)) →
        (piBoxProd T).eccentricGraph.girth = 4) := by
  classical
  suffices h : (piBoxProd T).eccentricGraph.girth =
      if ∀ i, (T i).eccentricGraph.girth = 0 then 0
      else if ∀ i, (T i).eccentricGraph.girth = 3 then 3
      else if ∃ i₀ : ι, (∃ j : ι, j ≠ i₀) ∧ IsC4Free (T i₀).eccentricGraph ∧
          (T i₀).eccentricGraph.girth = 3 ∧
          ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2) then 6
      else 4 by
    rw [h]
    refine ⟨fun h0 ↦ by rw [ite_eq_left h0], fun h3 ↦ ?_, fun h6 ↦ ?_,
      fun hn0 hn3 hn6 ↦ by rw [ite_eq_right hn0, ite_eq_right hn3, ite_eq_right hn6]⟩
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hn0 : ¬ ∀ i, (T i).eccentricGraph.girth = 0 := fun h0 ↦ by
        have := h0 i₀; have := h3 i₀; omega
      rw [ite_eq_right hn0, ite_eq_left h3]
    · have ⟨i₀, ⟨j₀, hj₀⟩, _, hi₀3, hrem⟩ := h6
      have hn0 : ¬ ∀ i, (T i).eccentricGraph.girth = 0 := fun h0 ↦ by
        have := h0 i₀; omega
      have hn3 : ¬ ∀ i, (T i).eccentricGraph.girth = 3 := fun h3 ↦ by
        cases hrem j₀ hj₀ with
        | intro e =>
          have hdiam1 : (T j₀).diam = 1 := by
            obtain ⟨u, v, huv⟩ := (T j₀).exists_dist_eq_diam
            have hpos := ((hT j₀).connected u v).pos_dist_of_ne fun heq ↦ by
              obtain ⟨x, y, hxy⟩ := exists_pair_ne (V j₀)
              have hle := dist_le_diam (G := T j₀) (u := x) (v := y)
                (connected_iff_ediam_ne_top.mp (hT j₀).connected)
              have hxp := ((hT j₀).connected x y).pos_dist_of_ne hxy
              rw [heq, SimpleGraph.dist_self] at huv; omega
            have hd := dist_le_diam (G := pathGraph 2) (u := e u) (v := e v)
              (connected_iff_ediam_ne_top.mp (connected_pathGraph_add_one 1))
            rw [e.dist_eq, diam_pathGraph] at hd; omega
          have hev := (girth_eccentricGraph_eq_three_iff_of_isTree (hT j₀)).mp (h3 j₀)
          rw [hdiam1] at hev; exact absurd hev (by decide)
      rw [ite_eq_right hn0, ite_eq_right hn3, ite_eq_left h6]
  split_ifs with hall0 hall3 hex6
  · -- Branch 1: all factors have eccentric girth `0` -> acyclic (`girth = 0`).
    have hend : ∀ i : ι, ∃ u v : V i, u ≠ v ∧ (T i).IsEccentricTo u v ∧
        (T i).IsEccentricTo v u ∧
        (∀ a b : V i, (T i).IsEccentricTo a b → a = u ∨ a = v) ∧
        (∀ b : V i, ¬ ((T i).IsEccentricTo u b ∧ (T i).IsEccentricTo v b)) :=
      fun i ↦ exists_unique_eccentric_endpoints_of_girth_zero (hT i) (hall0 i)
    choose u v huv_ne huv_e hvu_e honly hnot_both using hend
    let S : Set (∀ i, V i) := {x | ∀ i, x i = u i ∨ x i = v i}
    have hnot_ecc_outside : ∀ {x y : ∀ i, V i}, x ∉ S → ¬ (piBoxProd T).IsEccentricTo x y := by
      intro x y hx hxy
      dsimp [S] at hx; push Not at hx
      obtain ⟨i, hnu, hnv⟩ := hx
      rcases honly i (x i) (y i) (isEccentricTo_piBoxProd_iff.mp hxy i) with h | h
      · exact hnu h
      · exact hnv h
    have huniq_ecc : ∀ (y : ∀ i, V i) {a b : ∀ i, V i},
        (piBoxProd T).IsEccentricTo a y → (piBoxProd T).IsEccentricTo b y → a = b := by
      intro y a b ha hb
      ext i
      have hai := isEccentricTo_piBoxProd_iff.mp ha i
      have hbi := isEccentricTo_piBoxProd_iff.mp hb i
      rcases honly i (a i) (y i) hai with ha' | ha' <;>
        rcases honly i (b i) (y i) hbi with hb' | hb'
      · exact ha'.trans hb'.symm
      · exact False.elim (hnot_both i (y i) ⟨ha' ▸ hai, hb' ▸ hbi⟩)
      · exact False.elim (hnot_both i (y i) ⟨hb' ▸ hbi, ha' ▸ hai⟩)
      · exact ha'.trans hb'.symm
    have hacyc : (piBoxProd T).eccentricGraph.IsAcyclic := by
      refine isAcyclic_of_forall_adj_le_eq (fun x ↦ if x ∈ S then (0 : ℕ) else 1) ?_
      intro x a b hxa hxb hle1 hle2
      by_cases hxS : x ∈ S
      · have haS : a ∈ S := by by_contra h; simp [hxS, h] at hle1
        have hbS : b ∈ S := by by_contra h; simp [hxS, h] at hle2
        have hinS : ∀ {w : ∀ i, V i}, w ∈ S → (piBoxProd T).eccentricGraph.Adj x w →
            ∀ i, w i = if x i = u i then v i else u i := fun {w} hw hxw i ↦ by
          have hne := (ne_and_eccentricGraph_adj_coord_of_piBoxProd_adj hxw i).1
          rcases hxS i with hxu | hxv <;> rcases hw i with hwu | hwv
          · exact False.elim (hne (hxu.trans hwu.symm))
          · simp [hxu, hwv]
          · simp [hxv, (huv_ne i).symm, hwu]
          · exact False.elim (hne (hxv.trans hwv.symm))
        ext i; exact (hinS haS hxa i).trans (hinS hbS hxb i).symm
      · have hax : (piBoxProd T).IsEccentricTo a x := by
          rcases hxa with h | h
          · exact False.elim (hnot_ecc_outside hxS h)
          · exact h
        have hbx : (piBoxProd T).IsEccentricTo b x := by
          rcases hxb with h | h
          · exact False.elim (hnot_ecc_outside hxS h)
          · exact h
        exact huniq_ecc x hax hbx
    exact hacyc.girth_eq_zero
  · -- Branch 2: all factors have eccentric girth `3`.
    exact girth_eccentricGraph_piBoxProd_eq_three_iff.mpr hall3
  · -- Branch 3: `T i₀` is `C₄`-free of girth `3` and all `j ≠ i₀` are `pathGraph 2` -> `girth = 6`.
    obtain ⟨i₀, ⟨j₀, hj₀⟩, hc4, hg3, hp2⟩ := hex6
    have hev_p2 : ∀ {j : ι}, j ≠ i₀ → ∀ x y : V j, (T j).IsEccentricTo x y ↔ x ≠ y :=
      fun hj x y ↦ isEccentricTo_iff_ne_of_iso_pathGraph_two (hp2 _ hj) x y
    have hadj_prod : ∀ x y : ∀ i, V i,
        (piBoxProd T).eccentricGraph.Adj x y ↔
          (T i₀).eccentricGraph.Adj (x i₀) (y i₀) ∧ ∀ j, j ≠ i₀ → x j ≠ y j := by
      intro x y
      rw [eccentricGraph_adj, isEccentricTo_piBoxProd_iff, isEccentricTo_piBoxProd_iff,
        eccentricGraph_adj]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl (h i₀), fun j hj ↦ (hev_p2 hj (x j) (y j)).mp (h j)⟩
        · exact ⟨Or.inr (h i₀), fun j hj ↦ ((hev_p2 hj (y j) (x j)).mp (h j)).symm⟩
      · rintro ⟨h0 | h0, hne⟩
        · left; intro j
          by_cases hj : j = i₀
          · subst hj; exact h0
          · exact (hev_p2 hj (x j) (y j)).mpr (hne j hj)
        · right; intro j
          by_cases hj : j = i₀
          · subst hj; exact h0
          · exact (hev_p2 hj (y j) (x j)).mpr (hne j hj).symm
    obtain ⟨ej₀⟩ := hp2 j₀ hj₀
    have hbip : (piBoxProd T).eccentricGraph.IsBipartite :=
      ⟨SimpleGraph.Coloring.mk (fun x ↦ ej₀ (x j₀)) fun {x y} hxy ↦
        ej₀.injective.ne (((hadj_prod x y).mp hxy).2 j₀ hj₀)⟩
    have hc4_prod : IsC4Free (piBoxProd T).eccentricGraph := by
      rw [isC4Free_iff_forall_four_verts]
      intro a b c d hac hbd hab hbc hcd hda
      obtain ⟨hab0, hab_ne⟩ := (hadj_prod a b).mp hab
      obtain ⟨hbc0, hbc_ne⟩ := (hadj_prod b c).mp hbc
      obtain ⟨hcd0, hcd_ne⟩ := (hadj_prod c d).mp hcd
      obtain ⟨hda0, _⟩ := (hadj_prod d a).mp hda
      have heq_ac : ∀ j, j ≠ i₀ → a j = c j := fun j hj ↦ by
        obtain ⟨ej⟩ := hp2 j hj
        apply ej.injective; apply Fin.ext
        have h1 := Fin.val_ne_of_ne (ej.injective.ne (hab_ne j hj))
        have h2 := Fin.val_ne_of_ne (ej.injective.ne (hbc_ne j hj))
        have l1 := (ej (a j)).isLt; have l2 := (ej (b j)).isLt; have l3 := (ej (c j)).isLt
        omega
      have heq_bd : ∀ j, j ≠ i₀ → b j = d j := fun j hj ↦ by
        obtain ⟨ej⟩ := hp2 j hj
        apply ej.injective; apply Fin.ext
        have h1 := Fin.val_ne_of_ne (ej.injective.ne (hbc_ne j hj))
        have h2 := Fin.val_ne_of_ne (ej.injective.ne (hcd_ne j hj))
        have l1 := (ej (b j)).isLt; have l2 := (ej (c j)).isLt; have l3 := (ej (d j)).isLt
        omega
      have hac0 : a i₀ ≠ c i₀ := fun h0 ↦ hac <| funext fun j ↦ by
        by_cases hj : j = i₀ <;> [exact hj ▸ h0; exact heq_ac j hj]
      have hbd0 : b i₀ ≠ d i₀ := fun h0 ↦ hbd <| funext fun j ↦ by
        by_cases hj : j = i₀ <;> [exact hj ▸ h0; exact heq_bd j hj]
      exact (isC4Free_iff_forall_four_verts.mp hc4) _ _ _ _ hac0 hbd0 hab0 hbc0 hcd0 hda0
    -- Build a `6`-cycle from a `3`-cycle in `(T i₀).eccentricGraph`!
    obtain ⟨u₀, v₀, w₀, huv₀, hvw₀, hwu₀⟩ := girth_eq_three_iff_exists_triangle.mp hg3
    have hpair : ∀ i : ι, ∃ p₀ p₁ : V i, p₀ ≠ p₁ := fun i ↦ exists_pair_ne (V i)
    choose p₀ p₁ hp01 using hpair
    let x₁ := Function.update p₀ i₀ u₀
    let x₂ := Function.update p₁ i₀ v₀
    let x₃ := Function.update p₀ i₀ w₀
    let x₄ := Function.update p₁ i₀ u₀
    let x₅ := Function.update p₀ i₀ v₀
    let x₆ := Function.update p₁ i₀ w₀
    have hne01 : ∀ (a b : V i₀) (j : ι), j ≠ i₀ →
        Function.update p₀ i₀ a j ≠ Function.update p₁ i₀ b j := fun a b j hj ↦ by
      simp [hj, hp01 j]
    have hne10 : ∀ (a b : V i₀) (j : ι), j ≠ i₀ →
        Function.update p₁ i₀ a j ≠ Function.update p₀ i₀ b j := fun a b j hj ↦ by
      simp [hj, (hp01 j).symm]
    have e12 : (piBoxProd T).eccentricGraph.Adj x₁ x₂ :=
      (hadj_prod x₁ x₂).mpr ⟨by simpa only [x₁, x₂, Function.update_self] using huv₀, hne01 u₀ v₀⟩
    have e23 : (piBoxProd T).eccentricGraph.Adj x₂ x₃ :=
      (hadj_prod x₂ x₃).mpr ⟨by simpa only [x₂, x₃, Function.update_self] using hvw₀, hne10 v₀ w₀⟩
    have e34 : (piBoxProd T).eccentricGraph.Adj x₃ x₄ :=
      (hadj_prod x₃ x₄).mpr ⟨by simpa only [x₃, x₄, Function.update_self] using hwu₀, hne01 w₀ u₀⟩
    have e45 : (piBoxProd T).eccentricGraph.Adj x₄ x₅ :=
      (hadj_prod x₄ x₅).mpr ⟨by simpa only [x₄, x₅, Function.update_self] using huv₀, hne10 u₀ v₀⟩
    have e56 : (piBoxProd T).eccentricGraph.Adj x₅ x₆ :=
      (hadj_prod x₅ x₆).mpr ⟨by simpa only [x₅, x₆, Function.update_self] using hvw₀, hne01 v₀ w₀⟩
    have e61 : (piBoxProd T).eccentricGraph.Adj x₆ x₁ :=
      (hadj_prod x₆ x₁).mpr ⟨by simpa only [x₆, x₁, Function.update_self] using hwu₀, hne10 w₀ u₀⟩
    let cyc6 : (piBoxProd T).eccentricGraph.Walk x₁ x₁ :=
      Walk.cons e12 (Walk.cons e23 (Walk.cons e34 (Walk.cons e45 (Walk.cons e56
        (Walk.cons e61 .nil)))))
    have hdiff0 : ∀ {a b : V i₀} {f g : ∀ i, V i}, a ≠ b →
        Function.update f i₀ a ≠ Function.update g i₀ b := fun hab h ↦
      hab (by simpa using congrFun h i₀)
    have hdiffj : ∀ {a b : V i₀},
        Function.update p₀ i₀ a ≠ Function.update p₁ i₀ b := fun h ↦
      hp01 j₀ (by simpa [hj₀] using congrFun h j₀)
    have hcyc6 : cyc6.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [cyc6]⟩
      rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [cyc6])]
      simp only [cyc6, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      exact ⟨⟨e23.ne, hdiff0 huv₀.ne.symm, hdiffj.symm, hdiff0 hvw₀.ne, e12.ne.symm⟩,
        ⟨e34.ne, hdiff0 hvw₀.ne.symm, hdiffj, hdiff0 hwu₀.ne⟩,
        ⟨e45.ne, hdiff0 hwu₀.ne.symm, hdiffj.symm⟩,
        ⟨e56.ne, hdiff0 huv₀.ne.symm⟩, ⟨e61.ne, not_false⟩⟩
    have hle6 : (piBoxProd T).eccentricGraph.girth ≤ 6 := hcyc6.girth_le_length
    have hna : ¬ (piBoxProd T).eccentricGraph.IsAcyclic := fun ha ↦ ha cyc6 hcyc6
    obtain ⟨z, cz, hcz, hcz_len⟩ := exists_girth_eq_length.mpr hna
    have hge3 := hcz.three_le_length
    have heven_cz : Even cz.length := by
      by_contra hn
      exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip)
        ⟨z, cz, hcz, Nat.not_even_iff_odd.mp hn⟩
    have hne4 : cz.length ≠ 4 := fun h4 ↦ hc4_prod ⟨z, cz, hcz, h4⟩
    have hne3 : cz.length ≠ 3 := fun h3 ↦ by rw [h3] at heven_cz; exact absurd heven_cz (by decide)
    have hne5 : cz.length ≠ 5 := fun h5 ↦ by rw [h5] at heven_cz; exact absurd heven_cz (by decide)
    rw [hcz_len] at hle6 ⊢
    omega
  · -- Branch 4: `otherwise` -> `girth = 4`.
    push Not at hall0
    obtain ⟨i₀, hi₀_ne0⟩ := hall0
    have hi₀_mem := girth_eccentricGraph_mem_of_isTree (hT i₀)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi₀_mem
    have hi₀_gt2 : 2 < (T i₀).eccentricGraph.girth := by
      rcases hi₀_mem with h0 | h3 | h4 <;> omega
    by_cases hex2 : ∃ j₀ : ι, j₀ ≠ i₀ ∧ (T j₀).eccentricGraph.girth ≠ 0
    · obtain ⟨j₀, hj₀_ne, hj₀_ne0⟩ := hex2
      have hj₀_mem := girth_eccentricGraph_mem_of_isTree (hT j₀)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj₀_mem
      have hj₀_gt2 : 2 < (T j₀).eccentricGraph.girth := by
        rcases hj₀_mem with h0 | h3 | h4 <;> omega
      exact girth_eccentricGraph_piBoxProd_eq_four (fun i ↦ (hT i).connected) hj₀_ne.symm
        hi₀_gt2 hj₀_gt2 hall3
    · push Not at hex2
      by_cases hex_j : ∃ j : ι, j ≠ i₀
      · obtain ⟨j₁, hj₁⟩ := hex_j
        by_cases hall_p2 : ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)
        · -- Every `j ≠ i₀` is `pathGraph 2`, so `E(T i₀)` is NOT (`C₄`-free with girth `3`),
          -- hence `¬ IsC4Free (T i₀).eccentricGraph`!
          have hnot_c4 : ¬ IsC4Free (T i₀).eccentricGraph := by
            intro hc4
            rcases hi₀_mem with h0 | hg3 | hg4
            · exact hi₀_ne0 h0
            · exact hex6 ⟨i₀, ⟨j₁, hj₁⟩, hc4, hg3, hall_p2⟩
            · obtain ⟨x, c, hc, hlen⟩ :=
                exists_girth_eq_length.mpr (girth_eq_zero.not.mp (by omega))
              exact hc4 ⟨x, c, hc, hlen.symm.trans hg4⟩
          rw [isC4Free_iff_forall_four_verts] at hnot_c4; push Not at hnot_c4
          obtain ⟨a₀, b₀, d₀, f₀, had_ne, hbf_ne, e1, e2, e3, e4⟩ := hnot_c4
          have hpair : ∀ i : ι, ∃ p₀ p₁ : V i, p₀ ≠ p₁ := fun i ↦ exists_pair_ne (V i)
          choose p₀ p₁ hp01 using hpair
          have hev_p2 : ∀ {j : ι}, j ≠ i₀ → ∀ x y : V j, (T j).IsEccentricTo x y ↔ x ≠ y :=
            fun hj x y ↦ isEccentricTo_iff_ne_of_iso_pathGraph_two (hall_p2 _ hj) x y
          have hadj_mk : ∀ {x y : V i₀} (h : (T i₀).eccentricGraph.Adj x y),
              (piBoxProd T).eccentricGraph.Adj
                (Function.update p₀ i₀ x) (Function.update p₁ i₀ y) := by
            intro x y h
            rcases h with h | h
            · refine Or.inl (isEccentricTo_piBoxProd_iff.mpr fun j ↦ ?_)
              by_cases hj : j = i₀
              · subst hj; simpa only [Function.update_self] using h
              · simpa only [hj, Function.update_of_ne, ne_eq, not_false_eq_true] using
                  (hev_p2 hj _ _).mpr (hp01 j)
            · refine Or.inr (isEccentricTo_piBoxProd_iff.mpr fun j ↦ ?_)
              by_cases hj : j = i₀
              · subst hj; simpa only [Function.update_self] using h
              · simpa only [hj, Function.update_of_ne, ne_eq, not_false_eq_true] using
                  (hev_p2 hj _ _).mpr (hp01 j).symm
          let z₁ := Function.update p₀ i₀ a₀
          let z₂ := Function.update p₁ i₀ b₀
          let z₃ := Function.update p₀ i₀ d₀
          let z₄ := Function.update p₁ i₀ f₀
          have g1 := hadj_mk e1
          have g2 := (hadj_mk e2.symm).symm
          have g3 := hadj_mk e3
          have g4 := (hadj_mk e4.symm).symm
          have hz13 : z₁ ≠ z₃ := fun h ↦ had_ne (by simpa [z₁, z₃] using congrFun h i₀)
          have hz24 : z₂ ≠ z₄ := fun h ↦ hbf_ne (by simpa [z₂, z₄] using congrFun h i₀)
          let cyc : (piBoxProd T).eccentricGraph.Walk z₁ z₁ :=
            Walk.cons g1 (Walk.cons g2 (Walk.cons g3 (Walk.cons g4 .nil)))
          have hcyc : cyc.IsCycle := by
            rw [Walk.isCycle_iff_isPath_tail_and_le_length]
            refine ⟨?_, by simp [cyc]⟩
            rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ (by simp [cyc])]
            simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            exact ⟨⟨g2.ne, hz24, g1.ne.symm⟩, ⟨g3.ne, hz13.symm⟩, ⟨g4.ne, not_false⟩⟩
          have hle4 : (piBoxProd T).eccentricGraph.girth ≤ 4 := hcyc.girth_le_length
          have hge3 : 3 ≤ (piBoxProd T).eccentricGraph.girth :=
            three_le_girth (fun ha ↦ ha cyc hcyc)
          have hne3 : (piBoxProd T).eccentricGraph.girth ≠ 3 :=
            mt girth_eccentricGraph_piBoxProd_eq_three_iff.mp hall3
          omega
        · -- Some `j₂ ≠ i₀` has girth `0` and is NOT `pathGraph 2` (`|V j₂| ≥ 3`) -> Lemma 2!
          push Not at hall_p2
          obtain ⟨j₂, hj₂_ne, hnot_p2⟩ := hall_p2
          have hj₂_g0 : (T j₂).eccentricGraph.girth = 0 := hex2 j₂ hj₂_ne
          obtain ⟨u₂, v₂, huv₂_ne, huv₂_e, hvu₂_e, honly₂, _⟩ :=
            exists_unique_eccentric_endpoints_of_girth_zero (hT j₂) hj₂_g0
          obtain ⟨w₂, hwu₂, hwv₂⟩ :=
            exists_third_vert_of_not_iso_pathGraph_two (hT j₂) (not_nonempty_iff.mpr hnot_p2)
              u₂ v₂ huv₂_ne
          obtain ⟨p₂, hp₂_w⟩ := (hT j₂).connected.exists_isEccentricTo w₂
          have hed₂ : (T j₂).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp (hT j₂).connected
          have hu₂_d := (hT j₂).natEccent_eq_diam_of_isEccentricTo hed₂ huv₂_e
          have hv₂_d := (hT j₂).natEccent_eq_diam_of_isEccentricTo hed₂ hvu₂_e
          have hw₂_le : (T j₂).natEccent w₂ ≤ (T j₂).diam :=
            ENat.toNat_le_toNat eccent_le_ediam hed₂
          -- Min-eccentricity cycle neighbors in `T i₀`:
          have hna₀ : ¬ (T i₀).eccentricGraph.IsAcyclic := girth_eq_zero.not.mp hi₀_ne0
          obtain ⟨x₀, c₀, hc₀, _⟩ := exists_girth_eq_length.mpr hna₀
          let S₀ : Set (V i₀) := {x | x ∈ c₀.support}
          obtain ⟨vi₀, hvi₀_m, hvi₀_min⟩ :=
            Set.exists_min_image S₀ (T i₀).natEccent (Set.toFinite S₀)
              ⟨x₀, Walk.start_mem_support c₀⟩
          obtain ⟨ui₀, wi₀, hui₀_ne, hui₀_m, hwi₀_m, hui₀_adj, hwi₀_adj⟩ :=
            exists_distinct_cycle_neighbors hc₀ hvi₀_m
          have h4cyc : ∃ (a : ∀ i, V i) (c : (piBoxProd T).eccentricGraph.Walk a a),
              c.IsCycle ∧ c.length = 4 := by
            rcases honly₂ p₂ w₂ hp₂_w with rfl | rfl
            · exact exists_four_cycle_eccentricGraph_piBoxProd (fun i ↦ (hT i).connected) hj₂_ne
                hwv₂.symm huv₂_e.eccentricGraph_adj_right hp₂_w.eccentricGraph_adj_left
                (by omega) hui₀_ne hui₀_adj hwi₀_adj
                (le_min (hvi₀_min ui₀ hui₀_m) (hvi₀_min wi₀ hwi₀_m))
            · exact exists_four_cycle_eccentricGraph_piBoxProd (fun i ↦ (hT i).connected) hj₂_ne
                hwu₂.symm huv₂_e.eccentricGraph_adj_left hp₂_w.eccentricGraph_adj_left
                (by omega) hui₀_ne hui₀_adj hwi₀_adj
                (le_min (hvi₀_min ui₀ hui₀_m) (hvi₀_min wi₀ hwi₀_m))
          obtain ⟨a, cyc, hcyc, hlen4⟩ := h4cyc
          have hle4 : (piBoxProd T).eccentricGraph.girth ≤ 4 := hlen4 ▸ hcyc.girth_le_length
          have hge3 : 3 ≤ (piBoxProd T).eccentricGraph.girth :=
            three_le_girth (fun ha ↦ ha cyc hcyc)
          have hne3 : (piBoxProd T).eccentricGraph.girth ≠ 3 :=
            mt girth_eccentricGraph_piBoxProd_eq_three_iff.mp hall3
          omega
      · -- `Subsingleton ι` (`k = 1`): `girth = (T i₀).eccentricGraph.girth = 4`!
        push Not at hex_j
        have hsub : Subsingleton ι := ⟨fun a b ↦ (hex_j a).trans (hex_j b).symm⟩
        have hg4 : (T i₀).eccentricGraph.girth = 4 := by
          have hi₀_ne3 : (T i₀).eccentricGraph.girth ≠ 3 := fun h3 ↦
            hall3 fun j ↦ (hex_j j).symm ▸ h3
          rcases hi₀_mem with h0 | h3 | h4
          · exact (hi₀_ne0 h0).elim
          · exact (hi₀_ne3 h3).elim
          · exact h4
        exact (piBoxProd_subsingleton_iso T i₀).eccentricGraphIso.girth_eq.trans hg4

/-- For every finite nonempty family `(T i)` of nontrivial finite trees,
`(piBoxProd T).eccentricGraph.girth ∈ {0, 3, 4, 6}`. -/
theorem girth_eccentricGraph_piBoxProd_trees_mem {ι : Type*} [Finite ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Finite (V i)] [∀ i, Nontrivial (V i)] {T : ∀ i, SimpleGraph (V i)}
    (hT : ∀ i, (T i).IsTree) :
    (piBoxProd T).eccentricGraph.girth ∈ ({0, 3, 4, 6} : Set ℕ) := by
  classical
  have h := girth_eccentricGraph_piBoxProd_trees hT
  by_cases h0 : ∀ i, (T i).eccentricGraph.girth = 0
  · simp [h.1 h0]
  · by_cases h3 : ∀ i, (T i).eccentricGraph.girth = 3
    · simp [h.2.1 h3]
    · by_cases h6 : ∃ i₀ : ι, (∃ j : ι, j ≠ i₀) ∧ IsC4Free (T i₀).eccentricGraph ∧
          (T i₀).eccentricGraph.girth = 3 ∧
          ∀ j : ι, j ≠ i₀ → Nonempty (T j ≃g pathGraph 2)
      · simp [h.2.2.1 h6]
      · simp [h.2.2.2 h0 h3 h6]

end ProductGirthTrees

end Papers.arxiv_2309_06338
