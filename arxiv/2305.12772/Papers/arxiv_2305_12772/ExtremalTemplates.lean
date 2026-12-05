module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Falgas-Ravry, Klas Markström, Eero
   Räty, "Minimum‐degree conditions for rainbow triangles", arXiv:2305.12772,
   https://arxiv.org/abs/2305.12772v1, DOI: https://doi.org/10.1002/jgt.23109. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2305_12772.TuranTemplate

import Mathlib.Tactic.Linarith

/-!
# General Building-Block Gallai Templates and Errata Witnesses

Formalization of the general pattern-graph building-block Gallai `3`-colouring template family
`C_{P, c}` (Construction 1.6 and Figure 1) showing non-stability of the minimum-degree
rainbow-triangle threshold in `arXiv:2305.12772v1`, together with compiling witnesses for two
statement discrepancies in the source text:

1. **Pattern graphs and general building-block templates (`IsPatternGraph`,
   `generalTemplateOfPart`, `generalTemplate`)**: pattern graphs whose connected components are
   cliques of size `1`, `2`, or `4` (`isPatternGraph_iff_adj_trans_and_degree`,
   `isPatternGraph_bot`, `isPatternGraph_top_fin_four`), proper edge colourings with palette
   `Fin 3` encoding `{0, 2, 3}`, Gallai proofs `isGallai_generalTemplateOfPart` and
   `isGallai_generalTemplate`, and specialization `generalTemplate_bot_eq_turanTemplate`.
2. **Fibre degrees, minimum-degree bounds, and $K_4$ witness
   (`minDegree_generalTemplate_zero_bounds`, `minDegree_generalTemplate_one_two_bounds`,
   `generalTemplate_topFinFour_witness`)**: two-sided minimum-degree bounds across all pattern
   graphs and non-stability witness on `Fin (4 * m)` via `SimpleGraph.topFinFourEdgeColoring`.
3. **Compiling errata witnesses (`proseGeneralTemplate_containsRainbowTriangle`,
   `rOneEqualityTemplate_spec`, `exists_gallai_r_one_minDegree_sum_eq_card`)**: formal verification
   of the prose-versus-diagram discrepancy in $(C_{P, c})_1$ and equality attainment at $r = 1$.

## Main declarations

* `Papers.arxiv_2305_12772.IsPatternGraph`,
  `Papers.arxiv_2305_12772.isPatternGraph_iff_adj_trans_and_degree`,
  `Papers.arxiv_2305_12772.isPatternGraph_bot`,
  `Papers.arxiv_2305_12772.isPatternGraph_top_fin_four`
* `Papers.arxiv_2305_12772.generalBlockGraphZero`,
  `Papers.arxiv_2305_12772.generalBlockGraphSide`,
  `Papers.arxiv_2305_12772.generalTemplateOfPart`,
  `Papers.arxiv_2305_12772.generalTemplate`
* `Papers.arxiv_2305_12772.isGallai_generalTemplateOfPart`,
  `Papers.arxiv_2305_12772.isGallai_generalTemplate`,
  `Papers.arxiv_2305_12772.generalTemplate_bot_eq_turanTemplate`
* `Papers.arxiv_2305_12772.minDegree_generalTemplate_zero_bounds`,
  `Papers.arxiv_2305_12772.minDegree_generalTemplate_one_two_bounds`,
  `Papers.arxiv_2305_12772.generalTemplate_topFinFour_witness`
* `Papers.arxiv_2305_12772.proseGeneralTemplate`,
  `Papers.arxiv_2305_12772.proseGeneralTemplate_containsRainbowTriangle`
* `Papers.arxiv_2305_12772.rOneEqualityTemplate`,
  `Papers.arxiv_2305_12772.rOneEqualityTemplate_spec`,
  `Papers.arxiv_2305_12772.exists_gallai_r_one_minDegree_sum_eq_card`

## Source correspondence

* `main.tex` (`arXiv:2305.12772v1`):
  - Construction  and Figure
    (`main.tex`, lines 128–316): `IsPatternGraph`, `isPatternGraph_iff_adj_trans_and_degree`,
    `generalTemplateOfPart`, `generalTemplate`, `isGallai_generalTemplateOfPart`,
    `isGallai_generalTemplate`, `generalTemplate_bot_eq_turanTemplate`,
    `minDegree_generalTemplate_zero_bounds`, `minDegree_generalTemplate_one_two_bounds`,
    `generalTemplate_topFinFour_witness`.
  - Section 2.1 base-case $r = 1$ boundary (`main.tex`, line 340):
    `rOneEqualityTemplate_spec`, `exists_gallai_r_one_minDegree_sum_eq_card`.

## Formalization Notes

1. **Construction  prose vs. Figure
   (`main.tex`, lines 133–135 vs. lines 136–315)**: In `arXiv:2305.12772v1`, the prose description
   of $(C_{P, c})_1$ includes intra-part pairs $V_i^{(2)}$ for every non-isolated vertex $i$ of $P$
   (including size-$2$ components of colour $0$) and crossing pairs $(V_i, V_j)^{(2)}$ for edges
   $ij \in E(P)$ with $c(ij) \in \{2, 3\}$ (including size-$2$ components). Both inclusions create
   rainbow triangles when $|V_i| \ge 2$, as verified on $r = 3$, $n = 6$ in
   `proseGeneralTemplate_containsRainbowTriangle`. Figure  depicts
   the intended building blocks accurately, which `generalTemplate` formalizes and proves Gallai
   with the stated minimum-degree bounds (`main.tex`, lines 314–315).
2. **Section 2.1 base-case $r = 1$ strictness (`main.tex`, line 340)**: In `arXiv:2305.12772v1`,
   the $r = 1$ reduction states that Proposition `\ref{prop: trivial min degree bound}` with colours
   $1$ and $3$ interchanged implies $\delta(G_2) + \delta(G_3) < n$. Interchanging colours $1$ and
   $3$ yields the non-strict inequality $\delta(G_2) + \delta(G_3) \le n$ (matching $\frac{2n}{2} =
   n$), and equality $\delta(G_2) + \delta(G_3) = n$ is attained on `Fin 4`
   (`rOneEqualityTemplate_spec`, `exists_gallai_r_one_minDegree_sum_eq_card`).
-/

public section

namespace Papers.arxiv_2305_12772

open SimpleGraph Finset

private lemma minDegree_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : G.minDegree = H.minDegree := by
  subst h; congr!

/-! ### 1. Pattern Graphs and the General Building-Block Template -/

/-- A simple graph `P` is a building-block pattern graph if every connected component of `P` is a
clique in `P` of cardinality `1`, `2`, or `4` (that is, `P` is a vertex-disjoint union of isolated
vertices, single edges, and copies of `K_4`). -/
def IsPatternGraph {I : Type*} (P : SimpleGraph I) : Prop :=
  ∀ C : P.ConnectedComponent,
    P.IsClique C.supp ∧ (C.supp.ncard = 1 ∨ C.supp.ncard = 2 ∨ C.supp.ncard = 4)

/-- Definitional equation for `IsPatternGraph`. -/
lemma isPatternGraph_def {I : Type*} (P : SimpleGraph I) :
    IsPatternGraph P = ∀ C : P.ConnectedComponent,
      P.IsClique C.supp ∧ (C.supp.ncard = 1 ∨ C.supp.ncard = 2 ∨ C.supp.ncard = 4) := by rfl

@[simp, grind =]
lemma isPatternGraph_iff {I : Type*} (P : SimpleGraph I) :
    IsPatternGraph P ↔ ∀ C : P.ConnectedComponent,
      P.IsClique C.supp ∧ (C.supp.ncard = 1 ∨ C.supp.ncard = 2 ∨ C.supp.ncard = 4) := by rfl

private lemma ncard_supp_eq_degree_add_one_of_isClique {I : Type*} [Fintype I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (i : I)
    (hcliq : P.IsClique (P.connectedComponentMk i).supp) :
    (P.connectedComponentMk i).supp.ncard = P.degree i + 1 := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have hfin : (P.connectedComponentMk i).supp.toFinset = insert i (P.neighborFinset i) := by
    ext j
    simp only [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, Finset.mem_insert,
      SimpleGraph.mem_neighborFinset]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, false_or]
      exact ⟨fun hcomp ↦ hcliq ConnectedComponent.connectedComponentMk_mem
        ((ConnectedComponent.mem_supp_iff _ _).mpr hcomp) (Ne.symm hji),
        fun hadj ↦ ConnectedComponent.connectedComponentMk_eq_of_adj hadj.symm⟩
  rw [hfin, Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]

private lemma adj_of_walk_of_trans {I : Type*} {P : SimpleGraph I}
    (htrans : ∀ ⦃x y z : I⦄, P.Adj x y → P.Adj y z → x ≠ z → P.Adj x z) {u v : I}
    (p : P.Walk u v) (hne : u ≠ v) : P.Adj u v := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons _ w v' huw _ ih =>
      by_cases hwv : w = v'
      · exact hwv ▸ huw
      · exact htrans huw (ih hwv) hne

/-- Finite-graph characterization of `IsPatternGraph`: `P` is a disjoint union of isolated
vertices, single edges, and `K_4` components if and only if adjacency in `P` is transitive on
distinct vertices and every vertex has degree `0`, `1`, or `3`. -/
theorem isPatternGraph_iff_adj_trans_and_degree {I : Type*} [Fintype I] (P : SimpleGraph I)
    [DecidableRel P.Adj] :
    IsPatternGraph P ↔
      (∀ ⦃x y z : I⦄, P.Adj x y → P.Adj y z → x ≠ z → P.Adj x z) ∧
        (∀ i : I, P.degree i = 0 ∨ P.degree i = 1 ∨ P.degree i = 3) := by
  constructor
  · intro hP
    refine ⟨fun x y z hxy hyz hxz ↦ ?_, fun i ↦ ?_⟩
    · let C := P.connectedComponentMk y
      exact (hP C).1
        ((ConnectedComponent.mem_supp_iff C x).mpr
          (ConnectedComponent.connectedComponentMk_eq_of_adj hxy))
        ((ConnectedComponent.mem_supp_iff C z).mpr
          (ConnectedComponent.connectedComponentMk_eq_of_adj hyz.symm)) hxz
    · obtain ⟨hcliq, hcard⟩ := hP (P.connectedComponentMk i)
      have hdeg := ncard_supp_eq_degree_add_one_of_isClique P i hcliq
      omega
  · rintro ⟨htrans, hdeg⟩ C
    induction C using ConnectedComponent.ind with | _ i =>
    have hcliq : P.IsClique (P.connectedComponentMk i).supp := by
      intro x hx y hy hxy
      rw [ConnectedComponent.mem_supp_iff] at hx hy
      obtain ⟨p⟩ := ConnectedComponent.exact (hx.trans hy.symm)
      exact adj_of_walk_of_trans htrans p hxy
    refine ⟨hcliq, ?_⟩
    rw [ncard_supp_eq_degree_add_one_of_isClique P i hcliq]
    rcases hdeg i with h0 | h1 | h3 <;> omega

/-- The edgeless graph `⊥` on any vertex type is a pattern graph (all components have size `1`). -/
theorem isPatternGraph_bot (I : Type*) : IsPatternGraph (⊥ : SimpleGraph I) := by
  intro C
  induction C using ConnectedComponent.ind with | _ i =>
  have hsupp : ((⊥ : SimpleGraph I).connectedComponentMk i).supp = {i} := by
    ext j; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  rw [hsupp]
  exact ⟨Set.pairwise_singleton _ _, Or.inl (Set.ncard_singleton i)⟩

/-- The complete graph `⊤ : SimpleGraph (Fin 4)` is a `K_4` pattern graph. -/
theorem isPatternGraph_top_fin_four : IsPatternGraph (⊤ : SimpleGraph (Fin 4)) := by
  rw [isPatternGraph_iff_adj_trans_and_degree]
  exact ⟨fun _ _ _ _ _ hxz ↦ hxz, fun _ ↦ Or.inr (Or.inr (by simp))⟩

private lemma edge_get_symm {I K : Type*} {P : SimpleGraph I} (c : P.EdgeLabeling K) {x y : I}
    (h : P.Adj x y) : c.get y x h.symm = c.get x y h :=
  c.get_comm x y h.symm

private lemma edge_get_congr_left {I K : Type*} {P : SimpleGraph I} (c : P.EdgeLabeling K)
    {x₁ x₂ y : I} (hx : x₁ = x₂) (h₁ : P.Adj x₁ y) :
    c.get x₁ y h₁ = c.get x₂ y (hx ▸ h₁) := by
  subst hx; rfl

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma IsPatternGraph.degree_eq_of_adj {I : Type*} [Fintype I] {P : SimpleGraph I}
    [DecidableRel P.Adj] (hP : IsPatternGraph P) {i j : I} (hij : P.Adj i j) :
    P.degree i = P.degree j := by
  have hcomp := ConnectedComponent.connectedComponentMk_eq_of_adj hij
  have hi := ncard_supp_eq_degree_add_one_of_isClique P i (hP (P.connectedComponentMk i)).1
  have hj := ncard_supp_eq_degree_add_one_of_isClique P j (hP (P.connectedComponentMk j)).1
  rw [hcomp] at hi; omega

private lemma exists_unique_adj_of_degree_eq_one {I : Type*} [Fintype I] {P : SimpleGraph I}
    [DecidableRel P.Adj] {i : I} (hdeg : P.degree i = 1) :
    ∃ j : I, P.Adj i j ∧ ∀ k : I, P.Adj i k → k = j := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hdeg
  exact ⟨j, (SimpleGraph.mem_neighborFinset P i j).mp (hj ▸ Finset.mem_singleton_self j),
    fun k hik ↦ Finset.mem_singleton.mp (hj ▸ (SimpleGraph.mem_neighborFinset P i k).mpr hik)⟩

private lemma exists_unique_color_neighbor_of_degree_eq_three {I : Type*} [Fintype I]
    {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)}
    (hc : P.IsProperEdgeColoring c) {i : I} (hdeg : P.degree i = 3) (col : Fin 3) :
    ∃ j : I, ∃ hij : P.Adj i j,
      c.get i j hij = col ∧ ∀ (k : I) (hik : P.Adj i k), c.get i k hik = col → k = j := by
  let f : P.neighborSet i → Fin 3 := fun x ↦ c.get i x.1 x.2
  have hinj : Function.Injective f := fun x₁ x₂ hfx ↦ Subtype.ext <|
    (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc) i x₁.1 x₂.1 x₁.2 x₂.2 hfx
  have hcard : Fintype.card (P.neighborSet i) = Fintype.card (Fin 3) := by
    rw [SimpleGraph.card_neighborSet_eq_degree, hdeg, Fintype.card_fin]
  obtain ⟨⟨j, hij⟩, hj_col⟩ :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 col
  exact ⟨j, hij, hj_col, fun k hik hk_col ↦
    congrArg Subtype.val (hinj (show f ⟨k, hik⟩ = f ⟨j, hij⟩ from hk_col.trans hj_col.symm))⟩

private lemma k4_opposite_edge_color_zero {I : Type*} [Fintype I] {P : SimpleGraph I}
    [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)} (hP : IsPatternGraph P)
    (hc : P.IsProperEdgeColoring c) {u v w : I} (hdeg : P.degree w = 3)
    (hvw : P.Adj v w) (huw : P.Adj u w) (hcvw : c.get v w hvw = 1)
    (hcuw : c.get u w huw = 2) :
    ∃ huv : P.Adj u v, c.get u v huv = 0 := by
  have htrans := ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).1
  have hprop := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc
  have huv_ne : u ≠ v := fun heq ↦ by subst heq; exact absurd (hcvw.symm.trans hcuw) (by decide)
  have huv : P.Adj u v := htrans huw hvw.symm huv_ne
  refine ⟨huv, ?_⟩
  obtain ⟨z, hwz, hcwz, _⟩ := exists_unique_color_neighbor_of_degree_eq_three hc hdeg 0
  have hzv : z ≠ v := fun h ↦ by
    subst h; exact absurd (hcwz.symm.trans ((edge_get_symm c hvw).trans hcvw)) (by decide)
  have hzu : z ≠ u := fun h ↦ by
    subst h; exact absurd (hcwz.symm.trans ((edge_get_symm c huw).trans hcuw)) (by decide)
  have huz : P.Adj u z := htrans huw hwz hzu.symm
  have hczw0 : c.get z w hwz.symm = 0 := (edge_get_symm c hwz).trans hcwz
  have hcuz_ne0 : c.get u z huz ≠ 0 := fun h0 ↦
    P.ne_of_adj huw (hprop z u w huz.symm hwz.symm (((edge_get_symm c huz).trans h0).trans
      hczw0.symm))
  have hcuz_ne2 : c.get u z huz ≠ 2 := fun h2 ↦
    (P.ne_of_adj hwz).symm (hprop u z w huz huw (h2.trans hcuw.symm))
  have hcuz1 : c.get u z huz = 1 :=
    ((fin_three_cases (c.get u z huz)).resolve_left hcuz_ne0).resolve_right hcuz_ne2
  have hcuv_ne1 : c.get u v huv ≠ 1 := fun h1 ↦
    hzv.symm (hprop u v z huv huz (h1.trans hcuz1.symm))
  have hcuv_ne2 : c.get u v huv ≠ 2 := fun h2 ↦
    P.ne_of_adj hvw (hprop u v w huv huw (h2.trans hcuw.symm))
  exact (fin_three_cases (c.get u v huv)).resolve_right fun h ↦ h.elim hcuv_ne1 hcuv_ne2

/-- Colour-`1` (index `0`) graph of the general building-block construction over `part : V → I`. -/
def generalBlockGraphZero {V I : Type*} [Fintype I] [DecidableEq I] (P : SimpleGraph I)
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    if part u = part v then P.degree (part u) = 3 ∨
      (P.degree (part u) = 1 ∧ ∃ k : I, ∃ h : P.Adj (part u) k, c.get (part u) k h ≠ 0)
    else ¬ P.Adj (part u) (part v) ∨ ∃ h : P.Adj (part u) (part v),
      (P.degree (part u) = 3 ∧ P.degree (part v) = 3 ∧ c.get (part u) (part v) h ≠ 0) ∨
      (P.degree (part u) = 1 ∧ P.degree (part v) = 1 ∧ c.get (part u) (part v) h = 0)
  symm := ⟨fun u v ⟨hne, hbody⟩ ↦ by
    refine ⟨hne.symm, ?_⟩; generalize part u = iu, part v = iv at hbody ⊢
    by_cases hp : iu = iv
    · subst hp; exact hbody
    · have hp' : iv ≠ iu := Ne.symm hp; simp only [hp, hp', ↓reduceIte] at hbody ⊢
      rcases hbody with hnot | ⟨h, h3 | h1⟩
      · exact Or.inl fun hadj ↦ hnot hadj.symm
      · exact Or.inr ⟨h.symm, Or.inl ⟨h3.2.1, h3.1, (edge_get_symm c h).symm ▸ h3.2.2⟩⟩
      · exact Or.inr ⟨h.symm, Or.inr ⟨h1.2.1, h1.1, (edge_get_symm c h).trans h1.2.2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Side-colour graph (used for colours `2` and `3`, indices `1` and `2`) of the general
building-block construction over `part : V → I`. -/
def generalBlockGraphSide {V I : Type*} [Fintype I] [DecidableEq I] (P : SimpleGraph I)
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I)
    (intraCol interCol : Fin 3) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    if part u = part v then P.degree (part u) = 0 ∨
      (P.degree (part u) = 1 ∧ ∃ k : I, ∃ h : P.Adj (part u) k, c.get (part u) k h = intraCol)
    else ∃ h : P.Adj (part u) (part v), c.get (part u) (part v) h = interCol ∨
      (P.degree (part u) = 1 ∧ P.degree (part v) = 1 ∧ c.get (part u) (part v) h = 0)
  symm := ⟨fun u v ⟨hne, hbody⟩ ↦ by
    refine ⟨hne.symm, ?_⟩; generalize part u = iu, part v = iv at hbody ⊢
    by_cases hp : iu = iv
    · subst hp; exact hbody
    · have hp' : iv ≠ iu := Ne.symm hp; simp only [hp, hp', ↓reduceIte] at hbody ⊢
      obtain ⟨h, hcol | h1⟩ := hbody
      · exact ⟨h.symm, Or.inl ((edge_get_symm c h).trans hcol)⟩
      · exact ⟨h.symm, Or.inr ⟨h1.2.1, h1.1, (edge_get_symm c h).trans h1.2.2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `generalBlockGraphZero`. -/
lemma generalBlockGraphZero_adj {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I)
    (u v : V) : (generalBlockGraphZero P c part).Adj u v ↔ u ≠ v ∧
      if part u = part v then P.degree (part u) = 3 ∨
        (P.degree (part u) = 1 ∧ ∃ k : I, ∃ h : P.Adj (part u) k, c.get (part u) k h ≠ 0)
      else ¬ P.Adj (part u) (part v) ∨ ∃ h : P.Adj (part u) (part v),
        (P.degree (part u) = 3 ∧ P.degree (part v) = 3 ∧ c.get (part u) (part v) h ≠ 0) ∨
        (P.degree (part u) = 1 ∧ P.degree (part v) = 1 ∧ c.get (part u) (part v) h = 0) := by rfl

/-- Adjacency characterization for `generalBlockGraphSide`. -/
lemma generalBlockGraphSide_adj {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I)
    (ic oc : Fin 3) (u v : V) : (generalBlockGraphSide P c part ic oc).Adj u v ↔ u ≠ v ∧
      if part u = part v then P.degree (part u) = 0 ∨
        (P.degree (part u) = 1 ∧ ∃ k : I, ∃ h : P.Adj (part u) k, c.get (part u) k h = ic)
      else ∃ h : P.Adj (part u) (part v), c.get (part u) (part v) h = oc ∨
        (P.degree (part u) = 1 ∧ P.degree (part v) = 1 ∧ c.get (part u) (part v) h = 0) := by rfl

/-- Decidability of adjacency in `generalBlockGraphZero`. -/
instance instDecidableRelGeneralBlockGraphZero {V I : Type*} [DecidableEq V] [Fintype I]
    [DecidableEq I] (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3))
    (part : V → I) : DecidableRel (generalBlockGraphZero P c part).Adj :=
  fun u v ↦ decidable_of_iff' _ (generalBlockGraphZero_adj P c part u v)

/-- Decidability of adjacency in `generalBlockGraphSide`. -/
instance instDecidableRelGeneralBlockGraphSide {V I : Type*} [DecidableEq V] [Fintype I]
    [DecidableEq I] (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3))
    (part : V → I) (intraCol interCol : Fin 3) :
    DecidableRel (generalBlockGraphSide P c part intraCol interCol).Adj :=
  fun u v ↦ decidable_of_iff' _ (generalBlockGraphSide_adj P c part intraCol interCol u v)

/-- General building-block `3`-colouring template `C_{P, c}` over an arbitrary vertex-partition map
`part : V → I`, where `c : P.EdgeLabeling (Fin 3)` encodes the edge palette `{0, 2, 3}` via
`0 ↦ 0`, `1 ↦ 2`, `2 ↦ 3`. -/
def generalTemplateOfPart {V I : Type*} [Fintype I] [DecidableEq I] (P : SimpleGraph I)
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) : ColouringTemplate V 3 :=
  ColouringTemplate.triple (generalBlockGraphZero P c part)
    (generalBlockGraphSide P c part 2 1) (generalBlockGraphSide P c part 1 2)

/-- Definitional equation for `generalTemplateOfPart`. -/
lemma generalTemplateOfPart_def {V I : Type*} [Fintype I] [DecidableEq I] (P : SimpleGraph I)
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) :
    generalTemplateOfPart P c part =
      ColouringTemplate.triple (generalBlockGraphZero P c part)
        (generalBlockGraphSide P c part 2 1) (generalBlockGraphSide P c part 1 2) := by rfl

@[simp, grind =] lemma generalTemplateOfPart_zero {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) :
    (generalTemplateOfPart P c part) 0 = generalBlockGraphZero P c part := by
  simp [generalTemplateOfPart_def]

@[simp, grind =] lemma generalTemplateOfPart_one {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) :
    (generalTemplateOfPart P c part) 1 = generalBlockGraphSide P c part 2 1 := by
  simp [generalTemplateOfPart_def]

@[simp, grind =] lemma generalTemplateOfPart_two {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) :
    (generalTemplateOfPart P c part) 2 = generalBlockGraphSide P c part 1 2 := by
  simp [generalTemplateOfPart_def]

/-- Decidability of adjacency for every colour class of `generalTemplateOfPart P c part`. -/
instance instDecidableRelGeneralTemplateOfPart {V I : Type*} [DecidableEq V] [Fintype I]
    [DecidableEq I] (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3))
    (part : V → I) (i : Fin 3) : DecidableRel (generalTemplateOfPart P c part i).Adj := by
  rw [generalTemplateOfPart_def]; infer_instance

private lemma connectedComponent_eq_of_side_adj {V I : Type*} [Fintype I] [DecidableEq I]
    {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)} {part : V → I}
    {intraCol interCol : Fin 3} {u v : V}
    (hadj : (generalBlockGraphSide P c part intraCol interCol).Adj u v) :
    P.connectedComponentMk (part u) = P.connectedComponentMk (part v) := by
  obtain ⟨_, hbody⟩ := hadj
  by_cases hp : part u = part v
  · exact congrArg P.connectedComponentMk hp
  · simp only [hp, ↓reduceIte] at hbody
    exact ConnectedComponent.connectedComponentMk_eq_of_adj hbody.1

/-- For any pattern graph `P`, any proper `3`-edge-colouring `c` of `P`, and any vertex partition
`part : V → I`, the building-block template `generalTemplateOfPart P c part` is Gallai. -/
theorem isGallai_generalTemplateOfPart {V I : Type*} [Fintype I] [DecidableEq I]
    (P : SimpleGraph I) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I)
    (hP : IsPatternGraph P) (hc : P.IsProperEdgeColoring c) :
    (generalTemplateOfPart P c part).IsGallai := by
  rw [ColouringTemplate.isGallai_three_iff]
  rintro ⟨u, v, w, h0, h1, h2⟩
  rw [generalTemplateOfPart_zero] at h0
  rw [generalTemplateOfPart_one] at h1
  rw [generalTemplateOfPart_two] at h2
  have hcomp_vw := connectedComponent_eq_of_side_adj h1
  have hcomp_uw := connectedComponent_eq_of_side_adj h2
  let C := P.connectedComponentMk (part w)
  have huC : part u ∈ C.supp := (ConnectedComponent.mem_supp_iff C _).mpr hcomp_uw
  have hvC : part v ∈ C.supp := (ConnectedComponent.mem_supp_iff C _).mpr hcomp_vw
  have hwC : part w ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
  have hcliq : P.IsClique C.supp := (hP C).1
  have hdeg_u : P.degree (part u) = P.degree (part w) :=
    if hxw : part u = part w then by rw [hxw] else hP.degree_eq_of_adj (hcliq huC hwC hxw)
  have hdeg_v : P.degree (part v) = P.degree (part w) :=
    if hxw : part v = part w then by rw [hxw] else hP.degree_eq_of_adj (hcliq hvC hwC hxw)
  rcases ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).2 (part w) with hd0 | hd1 | hd3
  · have hu_eq : part u = part w := by
      by_contra hne; have := (hcliq huC hwC hne).degree_pos_right; omega
    have hv_eq : part v = part w := by
      by_contra hne; have := (hcliq hvC hwC hne).degree_pos_right; omega
    obtain ⟨_, h0_body⟩ := h0
    have huv : part u = part v := hu_eq.trans hv_eq.symm
    simp only [← huv, ↓reduceIte] at h0_body
    rw [hdeg_u, hd0] at h0_body
    rcases h0_body with h | ⟨h, _⟩ <;> omega
  · obtain ⟨j, hwm_adj, hwm_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
    have htwo : ∀ x ∈ C.supp, x = part w ∨ x = j := fun x hx ↦
      if hxw : x = part w then Or.inl hxw else Or.inr (hwm_uniq x (hcliq hx hwC hxw).symm)
    have hedg_col : ∀ {x y : I} (hx : x ∈ C.supp) (hy : y ∈ C.supp) (hxy : P.Adj x y),
        c.get x y hxy = c.get (part w) j hwm_adj := by
      intro x y hx hy hxy
      have hne : x ≠ y := P.ne_of_adj hxy
      rcases htwo x hx with rfl | rfl <;> rcases htwo y hy with rfl | rfl
      · exact (hne rfl).elim
      · rfl
      · exact edge_get_symm c hwm_adj
      · exact (hne rfl).elim
    have hno_side_intra : ∀ {a b : V} {ic oc : Fin 3}, c.get (part w) j hwm_adj ≠ ic →
        part a ∈ C.supp → part a = part b →
        ¬ (generalBlockGraphSide P c part ic oc).Adj a b := by
      intro a b ic oc hne_ic haC hp ⟨_, hb⟩
      have hd_a : P.degree (part a) = 1 :=
        if haw : part a = part w then by rw [haw, hd1]
        else (hP.degree_eq_of_adj (hcliq haC hwC haw)).trans hd1
      simp only [← hp, ↓reduceIte] at hb
      rw [hd_a] at hb
      rcases hb with h0' | ⟨_, k, hk, hk_ic⟩
      · omega
      · have hkC : k ∈ C.supp := (ConnectedComponent.mem_supp_iff C k).mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hk.symm).trans
            ((ConnectedComponent.mem_supp_iff C _).mp haC))
        exact hne_ic ((hedg_col haC hkC hk).symm.trans hk_ic)
    have hno_side_cross : ∀ {a b : V} {ic oc : Fin 3},
        c.get (part w) j hwm_adj ≠ oc → c.get (part w) j hwm_adj ≠ 0 →
        part a ∈ C.supp → part b ∈ C.supp →
        (generalBlockGraphSide P c part ic oc).Adj a b → part a = part b := by
      intro a b ic oc hne_oc hne_0 haC hbC ⟨_, hb⟩
      by_contra hp
      simp only [hp, ↓reduceIte] at hb
      obtain ⟨hadj, hc_oc | ⟨_, _, hc0⟩⟩ := hb
      · exact hne_oc ((hedg_col haC hbC hadj).symm.trans hc_oc)
      · exact hne_0 ((hedg_col haC hbC hadj).symm.trans hc0)
    have hno_zero_cross : c.get (part w) j hwm_adj ≠ 0 → part u = part v := by
      intro hne0
      by_contra hp
      obtain ⟨_, hb⟩ := h0
      simp only [hp, ↓reduceIte] at hb
      rw [hdeg_u, hdeg_v, hd1] at hb
      rcases hb with hnot | ⟨hadj, ⟨h3, _⟩ | ⟨_, _, hc0⟩⟩
      · exact hnot (hcliq huC hvC hp)
      · omega
      · exact hne0 ((hedg_col huC hvC hadj).symm.trans hc0)
    rcases fin_three_cases (c.get (part w) j hwm_adj) with hcol0 | hcol1 | hcol2
    · have hne_uv : part u ≠ part v := by
        intro hp
        obtain ⟨_, hb⟩ := h0
        simp only [← hp, ↓reduceIte] at hb
        rw [hdeg_u, hd1] at hb
        rcases hb with h3 | ⟨_, k, hk, hkne⟩
        · omega
        · have hkC : k ∈ C.supp := (ConnectedComponent.mem_supp_iff C k).mpr
            ((ConnectedComponent.connectedComponentMk_eq_of_adj hk.symm).trans hcomp_uw)
          exact hkne ((hedg_col huC hkC hk).trans hcol0)
      have hne_vw : part v ≠ part w := fun hp ↦ hno_side_intra (hcol0 ▸ by decide) hvC hp h1
      have hne_uw : part u ≠ part w := fun hp ↦ hno_side_intra (hcol0 ▸ by decide) huC hp h2
      exact hne_uv (((htwo _ huC).resolve_left hne_uw).trans
        ((htwo _ hvC).resolve_left hne_vw).symm)
    · have huw_eq := hno_side_cross (hcol1 ▸ by decide) (hcol1 ▸ by decide) huC hwC h2
      have huv_eq := hno_zero_cross (hcol1 ▸ by decide)
      exact hno_side_intra (hcol1 ▸ by decide) hvC (huv_eq.symm.trans huw_eq) h1
    · have hvw_eq := hno_side_cross (hcol2 ▸ by decide) (hcol2 ▸ by decide) hvC hwC h1
      have huv_eq := hno_zero_cross (hcol2 ▸ by decide)
      exact hno_side_intra (hcol2 ▸ by decide) huC (huv_eq.trans hvw_eq) h2
  · have hvw_ne : part v ≠ part w := by
      intro hp; obtain ⟨_, hb⟩ := h1; simp only [← hp, ↓reduceIte] at hb
      rw [hdeg_v, hd3] at hb; rcases hb with h | ⟨h, _⟩ <;> omega
    have huw_ne : part u ≠ part w := by
      intro hp; obtain ⟨_, hb⟩ := h2; simp only [← hp, ↓reduceIte] at hb
      rw [hdeg_u, hd3] at hb; rcases hb with h | ⟨h, _⟩ <;> omega
    obtain ⟨_, hb1⟩ := h1; simp only [hvw_ne, ↓reduceIte] at hb1
    obtain ⟨hvw_adj, hcvw1 | ⟨hbad, _⟩⟩ := hb1; swap; · omega
    obtain ⟨_, hb2⟩ := h2; simp only [huw_ne, ↓reduceIte] at hb2
    obtain ⟨huw_adj, hcuw2 | ⟨hbad, _⟩⟩ := hb2; swap; · omega
    obtain ⟨huv_adj, hcuv0⟩ :=
      k4_opposite_edge_color_zero hP hc hd3 hvw_adj huw_adj hcvw1 hcuw2
    obtain ⟨_, hb0⟩ := h0; simp only [P.ne_of_adj huv_adj, ↓reduceIte] at hb0
    rcases hb0 with hnot | ⟨_, ⟨_, _, hcne0⟩ | ⟨hbad, _⟩⟩
    · exact hnot huv_adj
    · exact hcne0 hcuv0
    · omega

/-- The canonical balanced building-block `3`-colouring template `C_{P, c}(n)` on `Fin n` using the
residue-class equipartition `u ↦ u.val % r` into `r` parts (`⊥` when `r = 0`). -/
def generalTemplate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (c : P.EdgeLabeling (Fin 3)) (n : ℕ) : ColouringTemplate (Fin n) 3 :=
  if hr : 0 < r then generalTemplateOfPart P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩)
  else ColouringTemplate.triple ⊥ ⊥ ⊥

/-- Definitional equation for `generalTemplate`. -/
lemma generalTemplate_def {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (c : P.EdgeLabeling (Fin 3)) (n : ℕ) :
    generalTemplate P c n =
      if hr : 0 < r then
        generalTemplateOfPart P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩)
      else ColouringTemplate.triple ⊥ ⊥ ⊥ := by rfl

/-- Unfolding `generalTemplate P c n` when `0 < r`. -/
lemma generalTemplate_eq_of_pos {r : ℕ} (hr : 0 < r) (P : SimpleGraph (Fin r))
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (n : ℕ) :
    generalTemplate P c n =
      generalTemplateOfPart P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩) := by
  simp [generalTemplate_def, hr]

/-- Decidability of adjacency for every colour class of `generalTemplate P c n`. -/
instance instDecidableRelGeneralTemplate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (c : P.EdgeLabeling (Fin 3)) (n : ℕ) (i : Fin 3) :
    DecidableRel (generalTemplate P c n i).Adj := by
  rw [generalTemplate_def]; split_ifs <;> infer_instance

/-- When `P = ⊥` on `Fin r` (`0 < r`), `generalTemplate` recovers `turanTemplate r n` exactly. -/
theorem generalTemplate_bot_eq_turanTemplate {r : ℕ} (hr : 0 < r)
    (c : (⊥ : SimpleGraph (Fin r)).EdgeLabeling (Fin 3)) (n : ℕ) :
    generalTemplate (⊥ : SimpleGraph (Fin r)) c n = turanTemplate r n := by
  rw [generalTemplate_eq_of_pos hr]
  have hpart_eq : ∀ u v : Fin n, (⟨u.val % r, Nat.mod_lt u.val hr⟩ : Fin r) =
      ⟨v.val % r, Nat.mod_lt v.val hr⟩ ↔ u.val % r = v.val % r := fun _ _ ↦ Fin.ext_iff
  ext i u v
  fin_cases i
  · simp only [Fin.zero_eta, generalTemplateOfPart_zero, turanTemplate_zero]
    change (u ≠ v ∧ _) ↔ u.val % r ≠ v.val % r
    simp only [hpart_eq u v, bot_degree, bot_adj]
    by_cases hm : u.val % r = v.val % r
    · simp [hm]
    · simp [hm, show u ≠ v from fun h ↦ hm (by rw [h])]
  · simp only [Fin.mk_one, generalTemplateOfPart_one, turanTemplate_one]
    change (u ≠ v ∧ _) ↔ ((turanGraph n r)ᶜ).Adj u v
    simp only [compl_adj, turanGraph_adj, not_not, hpart_eq u v, bot_degree, bot_adj]
    by_cases hm : u.val % r = v.val % r <;> simp [hm]
  · simp only [Fin.reduceFinMk, generalTemplateOfPart_two, turanTemplate_two]
    change (u ≠ v ∧ _) ↔ ((turanGraph n r)ᶜ).Adj u v
    simp only [compl_adj, turanGraph_adj, not_not, hpart_eq u v, bot_degree, bot_adj]
    by_cases hm : u.val % r = v.val % r <;> simp [hm]

/-- Every building-block template `generalTemplate P c n` built from a pattern graph `P` and proper
`3`-edge-colouring `c` is Gallai. -/
theorem isGallai_generalTemplate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (c : P.EdgeLabeling (Fin 3)) (n : ℕ) (hP : IsPatternGraph P)
    (hc : P.IsProperEdgeColoring c) :
    (generalTemplate P c n).IsGallai := by
  rw [generalTemplate_def]
  split_ifs with hr
  · exact isGallai_generalTemplateOfPart P c _ hP hc
  · rw [ColouringTemplate.isGallai_three_iff]
    rintro ⟨_, _, _, h0, _, _⟩
    simp at h0

/-! ### 2. Exact Fibre Degrees and Minimum-Degree Bounds for `generalTemplate` -/

section GeneralTemplateDegrees

private def partFiber {V I : Type*} [Fintype V] [DecidableEq I] (part : V → I) (i : I) :
    Finset V :=
  Finset.univ.filter fun v : V ↦ part v = i

private lemma degree_zero_eq_card_sub_self {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)}
    (hP : IsPatternGraph P) {part : V → I} {u : V}
    (hcase : P.degree (part u) = 0 ∨
      (P.degree (part u) = 1 ∧ ∀ k : I, ∀ h : P.Adj (part u) k, c.get (part u) k h = 0)) :
    (generalBlockGraphZero P c part).degree u =
      Fintype.card V - #(partFiber part (part u)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (generalBlockGraphZero P c part).neighborFinset u = (partFiber part (part u))ᶜ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, partFiber, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change (u ≠ v ∧ _) ↔ part v ≠ part u
    constructor
    · rintro ⟨_, hb⟩ hp
      simp only [hp, ↓reduceIte] at hb
      rcases hcase with hd0 | ⟨hd1, hall0⟩
      · rcases hb with h | ⟨h, _⟩ <;> omega
      · rcases hb with h3 | ⟨_, k, hik, hne0⟩
        · omega
        · exact hne0 (hall0 k hik)
    · intro hp
      have hp' : part u ≠ part v := hp.symm
      refine ⟨fun heq ↦ hp' (congrArg part heq), ?_⟩
      simp only [hp', ↓reduceIte]
      by_cases hadj : P.Adj (part u) (part v)
      · rcases hcase with hd0 | ⟨hd1, hall0⟩
        · have := hadj.degree_pos_left; omega
        · exact Or.inr ⟨hadj, Or.inr ⟨hd1, (hP.degree_eq_of_adj hadj).symm.trans hd1,
            hall0 (part v) hadj⟩⟩
      · exact Or.inl hadj
  rw [hnb, Finset.card_compl]

private lemma degree_zero_eq_card_sub_other {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)}
    (hP : IsPatternGraph P) (hc : P.IsProperEdgeColoring c) {part : V → I} {u : V} {j : I}
    (hij : P.Adj (part u) j)
    (hcase : (P.degree (part u) = 1 ∧ c.get (part u) j hij ≠ 0) ∨
      (P.degree (part u) = 3 ∧ c.get (part u) j hij = 0)) :
    (generalBlockGraphZero P c part).degree u = Fintype.card V - #(partFiber part j) - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (generalBlockGraphZero P c part).neighborFinset u =
      (insert u (partFiber part j))ᶜ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_compl, Finset.mem_insert, partFiber,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    change (u ≠ v ∧ _) ↔ v ≠ u ∧ part v ≠ j
    constructor
    · rintro ⟨hne, hb⟩
      refine ⟨hne.symm, fun hvj ↦ ?_⟩
      subst hvj
      have hp : part u ≠ part v := P.ne_of_adj hij
      simp only [hp, ↓reduceIte] at hb
      rcases hb with hnot | ⟨_, ⟨h3, _, hne0⟩ | ⟨h1, _, h0⟩⟩
      · exact hnot hij
      · rcases hcase with ⟨hd1, _⟩ | ⟨_, hc0⟩
        · omega
        · exact hne0 hc0
      · rcases hcase with ⟨_, hne0⟩ | ⟨hd3, _⟩
        · exact hne0 h0
        · omega
    · rintro ⟨hne, hvj⟩
      refine ⟨hne.symm, ?_⟩
      by_cases hp : part u = part v
      · simp only [← hp, ↓reduceIte]
        rcases hcase with ⟨hd1, hne0⟩ | ⟨hd3, _⟩
        · exact Or.inr ⟨hd1, j, hij, hne0⟩
        · exact Or.inl hd3
      · simp only [hp, ↓reduceIte]
        by_cases hadj : P.Adj (part u) (part v)
        · rcases hcase with ⟨hd1, _⟩ | ⟨hd3, hc0⟩
          · obtain ⟨j', _, hj'_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
            exact (hvj ((hj'_uniq (part v) hadj).trans (hj'_uniq j hij).symm)).elim
          · have hdv : P.degree (part v) = 3 := (hP.degree_eq_of_adj hadj).symm.trans hd3
            have hcne : c.get (part u) (part v) hadj ≠ 0 := fun h0 ↦
              hvj ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc)
                (part u) (part v) j hadj hij (h0.trans hc0.symm))
            exact Or.inr ⟨hadj, Or.inl ⟨hd3, hdv, hcne⟩⟩
        · exact Or.inl hadj
  have hu_not : u ∉ partFiber part j := by simp [partFiber, P.ne_of_adj hij]
  rw [hnb, Finset.card_compl, Finset.card_insert_of_notMem hu_not]
  omega

private lemma degree_side_eq_self_sub_one {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)}
    {part : V → I} {intraCol interCol : Fin 3} (hintra_ne0 : intraCol ≠ 0)
    (hcol_ne : intraCol ≠ interCol) {u : V}
    (hcase : P.degree (part u) = 0 ∨
      (P.degree (part u) = 1 ∧ ∃ k : I, ∃ h : P.Adj (part u) k, c.get (part u) k h = intraCol)) :
    (generalBlockGraphSide P c part intraCol interCol).degree u =
      #(partFiber part (part u)) - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (generalBlockGraphSide P c part intraCol interCol).neighborFinset u =
      (partFiber part (part u)).erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, partFiber, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change (u ≠ v ∧ _) ↔ v ≠ u ∧ part v = part u
    constructor
    · rintro ⟨hne, hb⟩
      refine ⟨hne.symm, ?_⟩
      by_contra hp
      have hp' : part u ≠ part v := Ne.symm hp
      simp only [hp', ↓reduceIte] at hb
      obtain ⟨hadj, hdisj⟩ := hb
      rcases hcase with hd0 | ⟨hd1, k, hik, hk_col⟩
      · have := hadj.degree_pos_left; omega
      · obtain ⟨j', _, hj'_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
        have hkv : k = part v := (hj'_uniq k hik).trans (hj'_uniq (part v) hadj).symm
        subst hkv
        rcases hdisj with h_inter | ⟨_, _, hc0⟩
        · exact hcol_ne (hk_col.symm.trans h_inter)
        · exact hintra_ne0 (hk_col.symm.trans hc0)
    · rintro ⟨hne, hp⟩
      refine ⟨hne.symm, ?_⟩
      simp only [hp, ↓reduceIte]
      exact hcase
  rw [hnb, Finset.card_erase_of_mem (by simp [partFiber])]

private lemma degree_side_eq_other {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    [DecidableEq I] {P : SimpleGraph I} [DecidableRel P.Adj] {c : P.EdgeLabeling (Fin 3)}
    (hP : IsPatternGraph P) (hc : P.IsProperEdgeColoring c) {part : V → I}
    {intraCol interCol : Fin 3} (hintra_ne0 : intraCol ≠ 0) (hcol_ne : intraCol ≠ interCol)
    {u : V} {j : I} (hij : P.Adj (part u) j)
    (hcase : c.get (part u) j hij = interCol ∨
      (P.degree (part u) = 1 ∧ c.get (part u) j hij = 0)) :
    (generalBlockGraphSide P c part intraCol interCol).degree u = #(partFiber part j) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnb : (generalBlockGraphSide P c part intraCol interCol).neighborFinset u =
      partFiber part j := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, partFiber, Finset.mem_filter, Finset.mem_univ,
      true_and]
    change (u ≠ v ∧ _) ↔ part v = j
    constructor
    · rintro ⟨_, hb⟩
      by_cases hp : part u = part v
      · exfalso
        simp only [← hp, ↓reduceIte] at hb
        rcases hb with hd0 | ⟨hd1, k, hik, hk_col⟩
        · have := hij.degree_pos_left; omega
        · obtain ⟨j', _, hj'_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
          have hkj : k = j := (hj'_uniq k hik).trans (hj'_uniq j hij).symm
          subst hkj
          rcases hcase with h_inter | ⟨_, hc0⟩
          · exact hcol_ne (hk_col.symm.trans h_inter)
          · exact hintra_ne0 (hk_col.symm.trans hc0)
      · simp only [hp, ↓reduceIte] at hb
        obtain ⟨hadj, h_inter | ⟨hd1, _, _⟩⟩ := hb
        · rcases hcase with hj_inter | ⟨hd1', _⟩
          · exact (SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc)
              (part u) (part v) j hadj hij (h_inter.trans hj_inter.symm)
          · obtain ⟨j', _, hj'_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1'
            exact (hj'_uniq (part v) hadj).trans (hj'_uniq j hij).symm
        · obtain ⟨j', _, hj'_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
          exact (hj'_uniq (part v) hadj).trans (hj'_uniq j hij).symm
    · intro hvj
      subst hvj
      have hp : part u ≠ part v := P.ne_of_adj hij
      refine ⟨fun heq ↦ hp (congrArg part heq), ?_⟩
      simp only [hp, ↓reduceIte]
      rcases hcase with h_inter | ⟨hd1, hc0⟩
      · exact ⟨hij, Or.inl h_inter⟩
      · exact ⟨hij, Or.inr ⟨hd1, (hP.degree_eq_of_adj hij).symm.trans hd1, hc0⟩⟩
  rw [hnb]

private lemma card_partFiber_mod {r n : ℕ} (hr : 0 < r) (i : Fin r) :
    #(partFiber (fun u : Fin n ↦ (⟨u.val % r, Nat.mod_lt u.val hr⟩ : Fin r)) i) =
      (n + (r - 1 - i.val)) / r := by
  have hfilt : partFiber (fun u : Fin n ↦ (⟨u.val % r, Nat.mod_lt u.val hr⟩ : Fin r)) i =
      Finset.univ.filter (fun u : Fin n ↦ u.val % r = i.val) := by
    ext u; simp [partFiber, Fin.ext_iff]
  rw [hfilt, card_residueClass_fin i.isLt]

private lemma exists_mem_partFiber_mod {r n : ℕ} (hn : r ≤ n) (i : Fin r) :
    ∃ u : Fin n, u.val % r = i.val :=
  ⟨⟨i.val, lt_of_lt_of_le i.isLt hn⟩, Nat.mod_eq_of_lt i.isLt⟩

/-- Two-sided bounds on the minimum degree of colour `1` (index `0`) in `generalTemplate P c n`:
for `2 ≤ r` and `r ≤ n`, `n - ⌈n / r⌉ - 1 ≤ δ((C_{P, c})_1) ≤ n - n / r`. -/
theorem minDegree_generalTemplate_zero_bounds {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3))
    (hP : IsPatternGraph P) (hc : P.IsProperEdgeColoring c) :
    n - (n + r - 1) / r - 1 ≤ ((generalTemplate P c n) 0).minDegree ∧
      (((generalTemplate P c n) 0).minDegree : ℝ) ≤ n - (n : ℝ) / r := by
  have hr_pos : 0 < r := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let part : Fin n → Fin r := fun u ↦ ⟨u.val % r, Nat.mod_lt u.val hr_pos⟩
  have heq : (generalTemplate P c n) 0 = generalBlockGraphZero P c part := by
    rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_zero]
  rw [minDegree_congr heq]
  constructor
  · obtain ⟨u, hu⟩ := (generalBlockGraphZero P c part).exists_minimal_degree_vertex
    rw [hu]
    rcases ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).2 (part u) with hd0 | hd1 | hd3
    · rw [degree_zero_eq_card_sub_self hP (Or.inl hd0), Fintype.card_fin, card_partFiber_mod hr_pos]
      have hb := (card_residueClass_fin_bounds (n := n) (part u).isLt).2; omega
    · obtain ⟨j, hij, hj_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
      by_cases hc0 : c.get (part u) j hij = 0
      · rw [degree_zero_eq_card_sub_self hP (Or.inr ⟨hd1, fun k hik ↦ by
            have hkj := hj_uniq k hik; subst hkj; exact hc0⟩),
          Fintype.card_fin, card_partFiber_mod hr_pos]
        have hb := (card_residueClass_fin_bounds (n := n) (part u).isLt).2; omega
      · rw [degree_zero_eq_card_sub_other hP hc hij (Or.inl ⟨hd1, hc0⟩), Fintype.card_fin,
          card_partFiber_mod hr_pos]
        have hb := (card_residueClass_fin_bounds (n := n) j.isLt).2; omega
    · obtain ⟨j₀, hij₀, hcol0, _⟩ := exists_unique_color_neighbor_of_degree_eq_three hc hd3 0
      rw [degree_zero_eq_card_sub_other hP hc hij₀ (Or.inr ⟨hd3, hcol0⟩), Fintype.card_fin,
        card_partFiber_mod hr_pos]
      have hb := (card_residueClass_fin_bounds (n := n) j₀.isLt).2; omega
  · let i₀ : Fin r := ⟨0, hr_pos⟩
    have hs₀ : #(partFiber part i₀) = (n + r - 1) / r := by
      simpa [i₀, Nat.add_sub_assoc hr_pos] using card_partFiber_mod (n := n) hr_pos i₀
    have hex_le : ∃ u : Fin n, (generalBlockGraphZero P c part).degree u ≤
        n - (n + r - 1) / r := by
      rcases ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).2 i₀ with hd0 | hd1 | hd3
      · obtain ⟨u, hu0⟩ := exists_mem_partFiber_mod hn i₀
        have hpu : part u = i₀ := Fin.ext hu0
        exact ⟨u, by rw [degree_zero_eq_card_sub_self hP (Or.inl (hpu ▸ hd0)),
          Fintype.card_fin, hpu, hs₀]⟩
      · obtain ⟨j, hij, hj_uniq⟩ := exists_unique_adj_of_degree_eq_one hd1
        by_cases hc0 : c.get i₀ j hij = 0
        · obtain ⟨u, hu0⟩ := exists_mem_partFiber_mod hn i₀
          have hpu : part u = i₀ := Fin.ext hu0
          refine ⟨u, ?_⟩
          rw [degree_zero_eq_card_sub_self hP (Or.inr ⟨hpu ▸ hd1, fun k hik ↦ ?_⟩),
            Fintype.card_fin, hpu, hs₀]
          have hkj : k = j := hj_uniq k (hpu ▸ hik); subst hkj
          exact (edge_get_congr_left c hpu hik).trans hc0
        · obtain ⟨u, huj⟩ := exists_mem_partFiber_mod hn j
          have hpu : part u = j := Fin.ext huj
          have hdj : P.degree (part u) = 1 := hpu ▸ (hP.degree_eq_of_adj hij).symm.trans hd1
          have hp_adj : P.Adj (part u) i₀ := hpu ▸ hij.symm
          have hp_ne0 : c.get (part u) i₀ hp_adj ≠ 0 := by
            rw [edge_get_congr_left c hpu hp_adj, edge_get_symm]; exact hc0
          exact ⟨u, by rw [degree_zero_eq_card_sub_other hP hc hp_adj (Or.inl ⟨hdj, hp_ne0⟩),
            Fintype.card_fin, hs₀]; omega⟩
      · obtain ⟨j₀, hij₀, hcol0, _⟩ := exists_unique_color_neighbor_of_degree_eq_three hc hd3 0
        obtain ⟨u, huj⟩ := exists_mem_partFiber_mod hn j₀
        have hpu : part u = j₀ := Fin.ext huj
        have hdj : P.degree (part u) = 3 := hpu ▸ (hP.degree_eq_of_adj hij₀).symm.trans hd3
        have hp_adj : P.Adj (part u) i₀ := hpu ▸ hij₀.symm
        have hp_eq0 : c.get (part u) i₀ hp_adj = 0 := by
          rw [edge_get_congr_left c hpu hp_adj, edge_get_symm]; exact hcol0
        exact ⟨u, by rw [degree_zero_eq_card_sub_other hP hc hp_adj (Or.inr ⟨hdj, hp_eq0⟩),
          Fintype.card_fin, hs₀]; omega⟩
    obtain ⟨u, hu_le⟩ := hex_le
    have hmin_nat : (generalBlockGraphZero P c part).minDegree ≤ n - (n + r - 1) / r :=
      le_trans ((generalBlockGraphZero P c part).minDegree_le_degree u) hu_le
    have hdiv_le : (n : ℝ) / r ≤ ((n + r - 1) / r : ℕ) := by
      rw [← ceil_div_nat_eq (n := n) hr_pos]; exact Nat.le_ceil _
    have hcast_min : (((generalBlockGraphZero P c part).minDegree : ℕ) : ℝ) ≤
        ((n - (n + r - 1) / r : ℕ) : ℝ) := by exact_mod_cast hmin_nat
    rw [Nat.cast_sub (ceil_div_le_self hr_pos)] at hcast_min
    linarith

/-- Two-sided bounds on `min(δ((C_{P, c})_2), δ((C_{P, c})_3))` in `generalTemplate P c n`:
for `2 ≤ r` and `r ≤ n`, `⌊n / r⌋ - 1 ≤ min(δ((C_{P, c})_2), δ((C_{P, c})_3)) ≤ n / r`. -/
theorem minDegree_generalTemplate_one_two_bounds {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (P : SimpleGraph (Fin r)) [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3))
    (hP : IsPatternGraph P) (hc : P.IsProperEdgeColoring c) :
    n / r - 1 ≤ min (((generalTemplate P c n) 1).minDegree)
        (((generalTemplate P c n) 2).minDegree) ∧
      ((min (((generalTemplate P c n) 1).minDegree)
        (((generalTemplate P c n) 2).minDegree) : ℕ) : ℝ) ≤ (n : ℝ) / r := by
  have hr_pos : 0 < r := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let part : Fin n → Fin r := fun u ↦ ⟨u.val % r, Nat.mod_lt u.val hr_pos⟩
  have heq1 : (generalTemplate P c n) 1 = generalBlockGraphSide P c part 2 1 := by
    rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_one]
  have heq2 : (generalTemplate P c n) 2 = generalBlockGraphSide P c part 1 2 := by
    rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_two]
  rw [minDegree_congr heq1, minDegree_congr heq2]
  have hlb_side : ∀ {ic oc : Fin 3}, ic ≠ 0 → ic ≠ oc →
      (∀ x : Fin 3, x = 0 ∨ x = ic ∨ x = oc) →
      n / r - 1 ≤ (generalBlockGraphSide P c part ic oc).minDegree := by
    intro ic oc hic hne hcov
    obtain ⟨u, hu⟩ := (generalBlockGraphSide P c part ic oc).exists_minimal_degree_vertex
    rw [hu]
    rcases ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).2 (part u) with hd0 | hd1 | hd3
    · rw [degree_side_eq_self_sub_one hic hne (Or.inl hd0), card_partFiber_mod hr_pos]
      exact Nat.sub_le_sub_right (card_residueClass_fin_bounds (part u).isLt).1 1
    · obtain ⟨j, hij, _⟩ := exists_unique_adj_of_degree_eq_one hd1
      rcases hcov (c.get (part u) j hij) with hc0 | hc_ic | hc_oc
      · rw [degree_side_eq_other hP hc hic hne hij (Or.inr ⟨hd1, hc0⟩), card_partFiber_mod hr_pos]
        exact (Nat.sub_le _ 1).trans (card_residueClass_fin_bounds j.isLt).1
      · rw [degree_side_eq_self_sub_one hic hne (Or.inr ⟨hd1, j, hij, hc_ic⟩),
          card_partFiber_mod hr_pos]
        exact Nat.sub_le_sub_right (card_residueClass_fin_bounds (part u).isLt).1 1
      · rw [degree_side_eq_other hP hc hic hne hij (Or.inl hc_oc), card_partFiber_mod hr_pos]
        exact (Nat.sub_le _ 1).trans (card_residueClass_fin_bounds j.isLt).1
    · obtain ⟨j, hij, hcol, _⟩ := exists_unique_color_neighbor_of_degree_eq_three hc hd3 oc
      rw [degree_side_eq_other hP hc hic hne hij (Or.inl hcol), card_partFiber_mod hr_pos]
      exact (Nat.sub_le _ 1).trans (card_residueClass_fin_bounds j.isLt).1
  constructor
  · exact le_min (hlb_side (by decide) (by decide) fun x ↦ by fin_cases x <;> simp)
      (hlb_side (by decide) (by decide) fun x ↦ by fin_cases x <;> simp)
  · let imin : Fin r := ⟨r - 1, by omega⟩
    have hsmin : #(partFiber part imin) = n / r := by
      simpa [imin] using card_partFiber_mod (n := n) hr_pos imin
    have hex_le1 : ∃ u : Fin n, (generalBlockGraphSide P c part 2 1).degree u ≤ n / r := by
      rcases ((isPatternGraph_iff_adj_trans_and_degree P).mp hP).2 imin with hd0 | hd1 | hd3
      · obtain ⟨u, hu⟩ := exists_mem_partFiber_mod hn imin
        have hpu : part u = imin := Fin.ext hu
        exact ⟨u, by rw [degree_side_eq_self_sub_one (by decide) (by decide)
          (Or.inl (hpu ▸ hd0)), hpu, hsmin]; omega⟩
      · obtain ⟨j, hij, _⟩ := exists_unique_adj_of_degree_eq_one hd1
        rcases fin_three_cases (c.get imin j hij) with hc0 | hc1 | hc2
        · obtain ⟨u, huj⟩ := exists_mem_partFiber_mod hn j
          have hpu : part u = j := Fin.ext huj
          have hdj : P.degree (part u) = 1 := hpu ▸ (hP.degree_eq_of_adj hij).symm.trans hd1
          have hp_adj : P.Adj (part u) imin := hpu ▸ hij.symm
          have hp_c0 : c.get (part u) imin hp_adj = 0 := by
            rw [edge_get_congr_left c hpu hp_adj, edge_get_symm]; exact hc0
          exact ⟨u, by rw [degree_side_eq_other hP hc (by decide) (by decide) hp_adj
            (Or.inr ⟨hdj, hp_c0⟩), hsmin]⟩
        · obtain ⟨u, huj⟩ := exists_mem_partFiber_mod hn j
          have hpu : part u = j := Fin.ext huj
          have hp_adj : P.Adj (part u) imin := hpu ▸ hij.symm
          have hp_c1 : c.get (part u) imin hp_adj = 1 := by
            rw [edge_get_congr_left c hpu hp_adj, edge_get_symm]; exact hc1
          exact ⟨u, by rw [degree_side_eq_other hP hc (by decide) (by decide) hp_adj
            (Or.inl hp_c1), hsmin]⟩
        · obtain ⟨u, hu⟩ := exists_mem_partFiber_mod hn imin
          have hpu : part u = imin := Fin.ext hu
          have hp_adj : P.Adj (part u) j := hpu ▸ hij
          have hp_c2 : c.get (part u) j hp_adj = 2 :=
            (edge_get_congr_left c hpu hp_adj).trans hc2
          exact ⟨u, by rw [degree_side_eq_self_sub_one (by decide) (by decide)
            (Or.inr ⟨hpu ▸ hd1, j, hp_adj, hp_c2⟩), hpu, hsmin]; omega⟩
      · obtain ⟨j₁, hij₁, hcol1, _⟩ := exists_unique_color_neighbor_of_degree_eq_three hc hd3 1
        obtain ⟨u, huj⟩ := exists_mem_partFiber_mod hn j₁
        have hpu : part u = j₁ := Fin.ext huj
        have hp_adj : P.Adj (part u) imin := hpu ▸ hij₁.symm
        have hp_c1 : c.get (part u) imin hp_adj = 1 := by
          rw [edge_get_congr_left c hpu hp_adj, edge_get_symm]; exact hcol1
        exact ⟨u, by rw [degree_side_eq_other hP hc (by decide) (by decide) hp_adj
          (Or.inl hp_c1), hsmin]⟩
    obtain ⟨u, hu_le⟩ := hex_le1
    have hmin_nat : min ((generalBlockGraphSide P c part 2 1).minDegree)
        ((generalBlockGraphSide P c part 1 2).minDegree) ≤ n / r :=
      le_trans (min_le_left _ _)
        (le_trans ((generalBlockGraphSide P c part 2 1).minDegree_le_degree u) hu_le)
    have hcast : ((min ((generalBlockGraphSide P c part 2 1).minDegree)
        ((generalBlockGraphSide P c part 1 2).minDegree) : ℕ) : ℝ) ≤ (n / r : ℕ) := by
      exact_mod_cast hmin_nat
    have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / r := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hr_pos), mul_comm]
      exact_mod_cast Nat.mul_div_le n r
    exact le_trans hcast hdiv_le

/-- Concrete non-vacuity and non-stability witness for `generalTemplate` on `r = 4` using the
1-factorization `SimpleGraph.topFinFourEdgeColoring` of `K_4`: for every `1 ≤ m`, the `K_4`
building-block template on `4 * m` vertices is Gallai and attains `δ_1 = 3 m - 1 = n - ⌈n / 4⌉ - 1`
and `δ_2 = δ_3 = m = n / 4` (strictly distinct from `turanTemplate 4 (4 * m)`). -/
theorem generalTemplate_topFinFour_witness {m : ℕ} (hm : 1 ≤ m) :
    IsPatternGraph (⊤ : SimpleGraph (Fin 4)) ∧
      (⊤ : SimpleGraph (Fin 4)).IsProperEdgeColoring SimpleGraph.topFinFourEdgeColoring ∧
      (generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)).IsGallai ∧
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 0).minDegree = 3 * m - 1 ∧
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 1).minDegree = m ∧
      ((generalTemplate (⊤ : SimpleGraph (Fin 4)) SimpleGraph.topFinFourEdgeColoring
        (4 * m)) 2).minDegree = m := by
  let K₄ : SimpleGraph (Fin 4) := ⊤
  let c₄ := SimpleGraph.topFinFourEdgeColoring
  have hP : IsPatternGraph K₄ := isPatternGraph_top_fin_four
  have hc : K₄.IsProperEdgeColoring c₄ := SimpleGraph.isProperEdgeColoring_topFinFour
  have hr_pos : 0 < 4 := by decide
  have : Nonempty (Fin (4 * m)) := ⟨⟨0, by omega⟩⟩
  let part : Fin (4 * m) → Fin 4 := fun u ↦ ⟨u.val % 4, Nat.mod_lt u.val hr_pos⟩
  have hpart_card : ∀ i : Fin 4, #(partFiber part i) = m := by
    intro i
    rw [card_partFiber_mod hr_pos, show 4 * m + (4 - 1 - i.val) = (3 - i.val) + m * 4 by
      have := i.isLt; omega, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt
      (by have := i.isLt; omega), zero_add]
  have hd3 : ∀ i : Fin 4, K₄.degree i = 3 := fun _ ↦ by simp [K₄]
  refine ⟨hP, hc, isGallai_generalTemplate K₄ c₄ (4 * m) hP hc, ?_, ?_, ?_⟩
  · have heq : (generalTemplate K₄ c₄ (4 * m)) 0 = generalBlockGraphZero K₄ c₄ part := by
      rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_zero]
    rw [minDegree_congr heq]
    obtain ⟨u, hu⟩ := (generalBlockGraphZero K₄ c₄ part).exists_minimal_degree_vertex
    obtain ⟨j₀, hij₀, hcol0, _⟩ :=
      exists_unique_color_neighbor_of_degree_eq_three hc (hd3 (part u)) 0
    rw [hu, degree_zero_eq_card_sub_other hP hc hij₀ (Or.inr ⟨hd3 _, hcol0⟩), Fintype.card_fin,
      hpart_card j₀]
    omega
  · have heq : (generalTemplate K₄ c₄ (4 * m)) 1 = generalBlockGraphSide K₄ c₄ part 2 1 := by
      rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_one]
    rw [minDegree_congr heq]
    obtain ⟨u, hu⟩ := (generalBlockGraphSide K₄ c₄ part 2 1).exists_minimal_degree_vertex
    obtain ⟨j₁, hij₁, hcol1, _⟩ :=
      exists_unique_color_neighbor_of_degree_eq_three hc (hd3 (part u)) 1
    rw [hu, degree_side_eq_other hP hc (by decide) (by decide) hij₁ (Or.inl hcol1),
      hpart_card j₁]
  · have heq : (generalTemplate K₄ c₄ (4 * m)) 2 = generalBlockGraphSide K₄ c₄ part 1 2 := by
      rw [generalTemplate_eq_of_pos hr_pos, generalTemplateOfPart_two]
    rw [minDegree_congr heq]
    obtain ⟨u, hu⟩ := (generalBlockGraphSide K₄ c₄ part 1 2).exists_minimal_degree_vertex
    obtain ⟨j₂, hij₂, hcol2, _⟩ :=
      exists_unique_color_neighbor_of_degree_eq_three hc (hd3 (part u)) 2
    rw [hu, degree_side_eq_other hP hc (by decide) (by decide) hij₂ (Or.inl hcol2),
      hpart_card j₂]

end GeneralTemplateDegrees

/-! ### 3. Compiling Errata Counterexamples -/

private def proseBlockGraphZero {V I : Type*} [Fintype I] [DecidableEq I] (P : SimpleGraph I)
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (part : V → I) : SimpleGraph V where
  Adj u v :=
    u ≠ v ∧
      if part u = part v then
        P.degree (part u) ≠ 0
      else
        ¬ P.Adj (part u) (part v) ∨
          ∃ h : P.Adj (part u) (part v),
            c.get (part u) (part v) h ≠ 0 ∨
              (P.degree (part u) = 1 ∧ P.degree (part v) = 1 ∧ c.get (part u) (part v) h = 0)
  symm := ⟨fun u v ⟨hne, hbody⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    by_cases hp : part u = part v
    · simp only [hp, ↓reduceIte] at hbody ⊢; exact hp ▸ hbody
    · have hp' : part v ≠ part u := Ne.symm hp
      simp only [hp, hp', ↓reduceIte] at hbody ⊢
      rcases hbody with hnot | ⟨h, hne0 | h1⟩
      · exact Or.inl fun hadj ↦ hnot hadj.symm
      · exact Or.inr ⟨h.symm, Or.inl ((edge_get_symm c h).symm ▸ hne0)⟩
      · exact Or.inr ⟨h.symm, Or.inr ⟨h1.2.1, h1.1, (edge_get_symm c h).trans h1.2.2⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Literal prose variant of the general building-block template on `Fin n` in which colour `1`
(index `0`) includes intra-part cliques for every non-isolated vertex of `P` and crossing bicliques
for every edge of `P` coloured in `{2, 3}` (indices `1, 2 : Fin 3`). -/
def proseGeneralTemplate {r : ℕ} (P : SimpleGraph (Fin r)) [DecidableRel P.Adj]
    (c : P.EdgeLabeling (Fin 3)) (n : ℕ) : ColouringTemplate (Fin n) 3 :=
  if hr : 0 < r then
    let part : Fin n → Fin r := fun u ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩
    ColouringTemplate.triple
      (proseBlockGraphZero P c part)
      (generalBlockGraphSide P c part 2 1)
      (generalBlockGraphSide P c part 1 2)
  else
    ColouringTemplate.triple ⊥ ⊥ ⊥

private lemma proseGeneralTemplate_pos_eq {r : ℕ} (hr : 0 < r) (P : SimpleGraph (Fin r))
    [DecidableRel P.Adj] (c : P.EdgeLabeling (Fin 3)) (n : ℕ) :
    proseGeneralTemplate P c n =
      ColouringTemplate.triple
        (proseBlockGraphZero P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩))
        (generalBlockGraphSide P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩) 2 1)
        (generalBlockGraphSide P c (fun u : Fin n ↦ ⟨u.val % r, Nat.mod_lt u.val hr⟩) 1 2) := by
  simp [proseGeneralTemplate, hr]

/-- Pattern graph on `Fin 3` (`r = 3`) with single edge `{0, 1}` and isolated vertex `2`. -/
def errataPatternThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun i h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Definitional characterization of adjacency in `errataPatternThree`. -/
lemma errataPatternThree_adj (i j : Fin 3) :
    errataPatternThree.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by rfl

/-- Decidability of adjacency in `errataPatternThree`. -/
instance instDecidableRelErrataPatternThree : DecidableRel errataPatternThree.Adj :=
  fun i j ↦ decidable_of_iff' _ (errataPatternThree_adj i j)

/-- Proper `3`-edge-colouring of `errataPatternThree` assigning colour `0` to the unique edge
`{0, 1}`. -/
def errataColoringZero : errataPatternThree.EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)

/-- Definitional evaluation of `errataColoringZero`. -/
lemma errataColoringZero_get (i j : Fin 3) (h : errataPatternThree.Adj i j) :
    errataColoringZero.get i j h = 0 := by rfl

/-- Compiling errata counterexample on `r = 3, n = 6`: `errataPatternThree` is a building-block
pattern graph and `errataColoringZero` is a proper `3`-edge-colouring, yet the literal prose
formula `proseGeneralTemplate errataPatternThree errataColoringZero 6` contains a rainbow triangle
on vertices `(0, 3, 1)` (hence is not Gallai), whereas `generalTemplate` is Gallai. -/
theorem proseGeneralTemplate_containsRainbowTriangle :
    IsPatternGraph errataPatternThree ∧
      errataPatternThree.IsProperEdgeColoring errataColoringZero ∧
      (proseGeneralTemplate errataPatternThree errataColoringZero 6).ContainsRainbowTriangle ∧
      ¬ (proseGeneralTemplate errataPatternThree errataColoringZero 6).IsGallai ∧
      (generalTemplate errataPatternThree errataColoringZero 6).IsGallai := by
  have hdeg0 : errataPatternThree.degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, show errataPatternThree.neighborFinset 0 = {1} by
      ext j; fin_cases j <;> decide]; rfl
  have hdeg1 : errataPatternThree.degree 1 = 1 := by
    rw [← card_neighborFinset_eq_degree, show errataPatternThree.neighborFinset 1 = {0} by
      ext j; fin_cases j <;> decide]; rfl
  have hdeg2 : errataPatternThree.degree 2 = 0 := by
    rw [← card_neighborFinset_eq_degree, show errataPatternThree.neighborFinset 2 = ∅ by
      ext j; fin_cases j <;> decide]; rfl
  have hP : IsPatternGraph errataPatternThree := by
    rw [isPatternGraph_iff_adj_trans_and_degree]
    refine ⟨fun x y z hxy hyz hxz ↦ ?_, fun i ↦ ?_⟩
    · fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [errataPatternThree_adj]
    · fin_cases i
      · exact Or.inr (Or.inl hdeg0)
      · exact Or.inr (Or.inl hdeg1)
      · exact Or.inl hdeg2
  have hc : errataPatternThree.IsProperEdgeColoring errataColoringZero := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ _; rw [errataPatternThree_adj] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | exact absurd h1 (by decide)
  have htri :
      (proseGeneralTemplate errataPatternThree errataColoringZero 6).ContainsRainbowTriangle := by
    rw [ColouringTemplate.containsRainbowTriangle_three_iff,
      proseGeneralTemplate_pos_eq (by decide : 0 < 3)]
    simp only [ColouringTemplate.triple_zero, ColouringTemplate.triple_one,
      ColouringTemplate.triple_two]
    refine ⟨(0 : Fin 6), (3 : Fin 6), (1 : Fin 6), ?_, ?_, ?_⟩
    · unfold proseBlockGraphZero; dsimp only
      refine ⟨by decide, ?_⟩; split_ifs with h
      · change errataPatternThree.degree 0 ≠ 0; rw [hdeg0]; decide
      · exact absurd (by decide) h
    · unfold generalBlockGraphSide; dsimp only
      refine ⟨by decide, ?_⟩; split_ifs with h
      · exact absurd h (by decide)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hdeg0, hdeg1, rfl⟩⟩
    · unfold generalBlockGraphSide; dsimp only
      refine ⟨by decide, ?_⟩; split_ifs with h
      · exact absurd h (by decide)
      · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hdeg0, hdeg1, rfl⟩⟩
  refine ⟨hP, hc, htri, ?_, isGallai_generalTemplate _ _ 6 hP hc⟩
  rw [ColouringTemplate.isGallai_iff]; exact fun hG ↦ hG htri

/-- Gallai `3`-colouring template on `Fin 4` in which colours `1` and `3` are the perfect matching
`(turanGraph 4 2)ᶜ` (`minDegree = 1`) and colour `2` is `⊤` (`minDegree = 3`), achieving exact
equality `δ(G_2) + δ(G_3) = 4 = |Fin 4|` at `r = 1`. -/
def rOneEqualityTemplate : ColouringTemplate (Fin 4) 3 :=
  ColouringTemplate.triple (turanGraph 4 2)ᶜ ⊤ (turanGraph 4 2)ᶜ

/-- Definitional equation for `rOneEqualityTemplate`. -/
lemma rOneEqualityTemplate_def :
    rOneEqualityTemplate = ColouringTemplate.triple (turanGraph 4 2)ᶜ ⊤ (turanGraph 4 2)ᶜ := by
  rfl

/-- Decidability of adjacency for every colour class of `rOneEqualityTemplate`. -/
instance instDecidableRelROneEqualityTemplate (i : Fin 3) :
    DecidableRel (rOneEqualityTemplate i).Adj := by
  rw [rOneEqualityTemplate_def]; infer_instance

/-- Verification of `rOneEqualityTemplate` on `Fin 4`: it is Gallai, has `δ(G_1) = 1 > 0`,
`δ(G_2) = 3 ≥ δ(G_3) = 1 > 0`, and achieves equality `δ(G_2) + δ(G_3) = 4 = |Fin 4|`. -/
theorem rOneEqualityTemplate_spec :
    rOneEqualityTemplate.IsGallai ∧
      (rOneEqualityTemplate 0).minDegree = 1 ∧
      (rOneEqualityTemplate 1).minDegree = 3 ∧
      (rOneEqualityTemplate 2).minDegree = 1 ∧
      (rOneEqualityTemplate 1).minDegree + (rOneEqualityTemplate 2).minDegree =
        Fintype.card (Fin 4) := by
  have h0_eq : rOneEqualityTemplate 0 = (turanTemplate 2 4) 1 := by simp [rOneEqualityTemplate_def]
  have h1_eq : rOneEqualityTemplate 1 = (⊤ : SimpleGraph (Fin 4)) := by
    simp [rOneEqualityTemplate_def]
  have h2_eq : rOneEqualityTemplate 2 = (turanTemplate 2 4) 1 := by simp [rOneEqualityTemplate_def]
  have hgallai : rOneEqualityTemplate.IsGallai := by
    rw [ColouringTemplate.isGallai_three_iff]; rintro ⟨u, v, w, h0, h1, h2⟩
    rw [rOneEqualityTemplate_def] at h0 h1 h2
    simp only [ColouringTemplate.triple_zero, ColouringTemplate.triple_one,
      ColouringTemplate.triple_two, compl_adj, turanGraph_adj, not_not, top_adj] at h0 h1 h2
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  have hd0 : (rOneEqualityTemplate 0).minDegree = 1 := by
    rw [minDegree_congr h0_eq, minDegree_turanTemplate_one (by decide) (by decide)]
  have hd1 : (rOneEqualityTemplate 1).minDegree = 3 := by
    rw [minDegree_congr h1_eq]
    obtain ⟨u, hu⟩ := (⊤ : SimpleGraph (Fin 4)).exists_minimal_degree_vertex; rw [hu]; simp
  have hd2 : (rOneEqualityTemplate 2).minDegree = 1 := by
    rw [minDegree_congr h2_eq, minDegree_turanTemplate_one (by decide) (by decide)]
  exact ⟨hgallai, hd0, hd1, hd2, by rw [hd1, hd2, Fintype.card_fin]⟩

/-- Existential errata witness at `r = 1`: there exists a Gallai `3`-colouring template on `Fin 4`
satisfying `(1 - 1 / 1) |V| < δ(G_1)` and `δ(G_2) ≥ δ(G_3) > 0` for which `δ(G_2) + δ(G_3) = |V|`,
showing that the `r = 1` bound `δ(G_2) + δ(G_3) ≤ |V|` is non-strict. -/
theorem exists_gallai_r_one_minDegree_sum_eq_card :
    ∃ (G : ColouringTemplate (Fin 4) 3) (_ : DecidableRel (G 0).Adj)
      (_ : DecidableRel (G 1).Adj) (_ : DecidableRel (G 2).Adj),
      G.IsGallai ∧
        (1 - (1 : ℝ) / (1 : ℕ)) * Fintype.card (Fin 4) < (G 0).minDegree ∧
        0 < (G 2).minDegree ∧
        (G 2).minDegree ≤ (G 1).minDegree ∧
        (G 1).minDegree + (G 2).minDegree = Fintype.card (Fin 4) := by
  obtain ⟨hgallai, hd0, hd1, hd2, hsum⟩ := rOneEqualityTemplate_spec
  exact ⟨rOneEqualityTemplate, inferInstance, inferInstance, inferInstance,
    hgallai, by rw [hd0]; norm_num, by omega, by omega, hsum⟩

end Papers.arxiv_2305_12772
