module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.RainbowFactorNP

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Problem 4 (`d$d$c-$r$-fac`), Bounded-Walk Line-Graph Power, and $d \ge 3$ Reduction

Formalizes the decision languages for Problem 4 (`d$d$c-$r$-fac`) and its `(2 * r - 1)`-colour
linear-palette restriction at `d = 2` from Section 3 of Čada, Furuya, Kimura, Ozeki, Purcell, and
Yashima (`arXiv:2311.09042`), together with unconditional $\mathrm{NP}$ membership (`InNP`), graph
isomorphism transport, and the polynomial-time Karp reduction for `d ≥ 3` and `r ≥ 2`.

## Main declarations

- `Papers.arxiv_2311_09042.distanceColoredRFactorLanguage`,
  `Papers.arxiv_2311_09042.distanceColoredTwoRFactorLinearPaletteLanguage`: decision languages
  for Problem 4 (`d$d$c-$r$-fac`) and its `(2 * r - 1)`-colour restriction at `d = 2`.
- `ncard_range_coloring_le_of_mem_distanceColoredTwoRFactorLinearPaletteLanguage`:
  palette cardinality bound `≤ 2 * r - 1` for linear-palette `d2c-$r$-fac` instances.
- `Papers.arxiv_2311_09042.graphPower_lineGraph_adj_iff_walk`,
  `Papers.arxiv_2311_09042.distanceColoredRFactorLanguage_inNP`,
  `Papers.arxiv_2311_09042.distanceColoredTwoRFactorLinearPaletteLanguage_inNP`: bounded-walk
  line-graph power characterization of `(L(F))^d` and unconditional $\mathrm{NP}$ membership.
- `Papers.arxiv_2311_09042.hasDistanceColoredFFactor_map`,
  `Papers.arxiv_2311_09042.hasDistanceColoredFFactor_congr`,
  `Papers.arxiv_2311_09042.polyTimeManyOneReducible_kRegular_distanceColoredRFactor_ge_three`:
  graph isomorphism transport for distance-`d`-coloured `f`-factors and polynomial-time Karp
  reduction from `(r + 1)`-regular `3`-uniform hypergraph `1`-in-`3`-colouring for `d ≥ 3, r ≥ 2`.

## Source correspondence

- Section 3 (`main.tex:888-949`, Problem 4 `d$d$c-$r$-fac` and the `d ≥ 3` reduction).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Computability

/-! ### Section 1: Decision Languages, Line-Graph Walk Distance, and $\mathrm{NP}$ Membership -/

/-- Decision language `d$d$c-$r$-fac` (Problem 4, `main.tex:896-904`): finite edge-coloured graphs
admitting a distance-`d`-coloured `r`-factor. -/
def distanceColoredRFactorLanguage (d r : ℕ) : Set FinEdgeColoredGraph :=
  {X : FinEdgeColoredGraph | HasDistanceColoredFFactor X.2.2.1 d X.2.2.2 (fun _ ↦ r)}

lemma distanceColoredRFactorLanguage_def (d r : ℕ) :
    distanceColoredRFactorLanguage d r =
      {X : FinEdgeColoredGraph | HasDistanceColoredFFactor X.2.2.1 d X.2.2.2 (fun _ ↦ r)} := by
  rfl

@[simp, grind =]
lemma mem_distanceColoredRFactorLanguage_iff {d r : ℕ} {X : FinEdgeColoredGraph} :
    X ∈ distanceColoredRFactorLanguage d r ↔
      HasDistanceColoredFFactor X.2.2.1 d X.2.2.2 (fun _ ↦ r) := Iff.rfl

/-- Linear-palette `d2c-$r$-fac` (`main.tex:946-948`): finite edge-coloured graphs with colour
palette size `X.2.1 ≤ 2 * r - 1` admitting a distance-`2`-coloured `r`-factor. -/
def distanceColoredTwoRFactorLinearPaletteLanguage (r : ℕ) : Set FinEdgeColoredGraph :=
  {X : FinEdgeColoredGraph |
    X.2.1 ≤ 2 * r - 1 ∧ HasDistanceColoredFFactor X.2.2.1 2 X.2.2.2 (fun _ ↦ r)}

lemma distanceColoredTwoRFactorLinearPaletteLanguage_def (r : ℕ) :
    distanceColoredTwoRFactorLinearPaletteLanguage r =
      {X : FinEdgeColoredGraph |
        X.2.1 ≤ 2 * r - 1 ∧ HasDistanceColoredFFactor X.2.2.1 2 X.2.2.2 (fun _ ↦ r)} := by
  rfl

@[simp, grind =]
lemma mem_distanceColoredTwoRFactorLinearPaletteLanguage_iff {r : ℕ} {X : FinEdgeColoredGraph} :
    X ∈ distanceColoredTwoRFactorLinearPaletteLanguage r ↔
      X.2.1 ≤ 2 * r - 1 ∧ HasDistanceColoredFFactor X.2.2.1 2 X.2.2.2 (fun _ ↦ r) := Iff.rfl

/-- Every graph in `distanceColoredTwoRFactorLinearPaletteLanguage r` uses at most `2 * r - 1`
distinct edge colours. -/
theorem ncard_range_coloring_le_of_mem_distanceColoredTwoRFactorLinearPaletteLanguage {r : ℕ}
    {X : FinEdgeColoredGraph}
    (hX : X ∈ distanceColoredTwoRFactorLinearPaletteLanguage r) :
    (Set.range X.2.2.2).ncard ≤ 2 * r - 1 := by
  have hle : (Set.range X.2.2.2).ncard ≤ X.2.1 :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
  exact hle.trans hX.1

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma poly_graphNumColors :
    ComputableInPolyTime encodeFinEdgeColoredGraph unaryUnit
      (fun X : FinEdgeColoredGraph ↦ X.2.1) :=
  (((computableInPolyTime_id (id : List Bool → List Bool)).reencode
      (fun _ ↦ rfl)).prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken |>.of_eq
    fun X ↦ nthUnaryToken_encodeFinEdgeColoredGraph_one X

private lemma lineWalk_to_vertWalk {V : Type*} {F : SimpleGraph V} :
    ∀ {a b : F.edgeSet} (q : F.lineGraph.Walk a b), 1 ≤ q.length →
      ∃ u ∈ a.1, ∃ v ∈ b.1, ∃ p : F.Walk u v, p.length + 1 ≤ q.length
  | _, _, .nil, h => by cases h
  | a, b, .cons (v := m) ham q', _ => by
    have ih : 1 ≤ q'.length → ∃ u ∈ m.1, ∃ v ∈ b.1, ∃ p : F.Walk u v, p.length + 1 ≤ q'.length :=
      fun h ↦ lineWalk_to_vertWalk q' h
    cases q' with
    | nil =>
      obtain ⟨_, w, hwa, hwb⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ham
      exact ⟨w, hwa, w, hwb, SimpleGraph.Walk.nil, le_rfl⟩
    | cons hm' q'' =>
      obtain ⟨u', hu', v, hv, p', hp'⟩ := ih (by simp)
      obtain ⟨_, w, hwa, hwm⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp ham
      by_cases hwu : w = u'
      · subst hwu
        exact ⟨w, hwa, v, hv, p', by simp only [SimpleGraph.Walk.length_cons] at hp' ⊢; omega⟩
      · obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hwm
        have hzu : u' = z := (Sym2.mem_iff.mp (hz ▸ hu')).resolve_left (Ne.symm hwu)
        subst hzu
        have hadj : F.Adj w u' := F.mem_edgeSet.mp (hz ▸ m.2)
        exact ⟨w, hwa, v, hv, SimpleGraph.Walk.cons hadj p',
          by simp only [SimpleGraph.Walk.length_cons] at hp' ⊢; omega⟩

private lemma vertWalk_to_lineWalk {V : Type*} {F : SimpleGraph V} :
    ∀ {u v : V} (p : F.Walk u v) (e₁ e₂ : F.edgeSet),
      u ∈ e₁.1 → v ∈ e₂.1 → ∃ q : F.lineGraph.Walk e₁ e₂, q.length ≤ p.length + 1
  | u, _, .nil, e₁, e₂, hu₁, hu₂ => by
    by_cases he : e₁ = e₂
    · subst he; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have hadj : F.lineGraph.Adj e₁ e₂ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he, u, hu₁, hu₂⟩
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩
  | u, v, .cons (v := w) huw p', e₁, e₂, hu₁, hv₂ => by
    let em : F.edgeSet := ⟨s(u, w), F.mem_edgeSet.mpr huw⟩
    obtain ⟨q', hq'⟩ := vertWalk_to_lineWalk p' em e₂ (Sym2.mem_mk_right u w) hv₂
    by_cases he : e₁ = em
    · subst he; exact ⟨q', by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · have hadj : F.lineGraph.Adj e₁ em :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he, u, hu₁, Sym2.mem_mk_left u w⟩
      exact ⟨SimpleGraph.Walk.cons hadj q', by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Walk-length characterization of adjacency in the `d`-th power `(L(F))^d` (`1 ≤ d`): distinct
edges `e₁ ≠ e₂` are adjacent in `(L(F))^d` iff some endpoints `u ∈ e₁`, `v ∈ e₂` are joined by
a walk of length `≤ d - 1` in `F`. -/
lemma graphPower_lineGraph_adj_iff_walk {V : Type*} {F : SimpleGraph V} {d : ℕ}
    (hd : 1 ≤ d) {e₁ e₂ : F.edgeSet} :
    (F.lineGraph.graphPower d).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ u ∈ e₁.1, ∃ v ∈ e₂.1, ∃ p : F.Walk u v, p.length ≤ d - 1 := by
  constructor
  · intro hadj
    rw [SimpleGraph.graphPower_adj] at hadj
    rcases hadj with ⟨hne, hdist⟩
    have hlt : F.lineGraph.edist e₁ e₂ < ⊤ := lt_of_le_of_lt hdist (ENat.natCast_lt_top d)
    obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne
    have hqlen : q.length ≤ d := by exact_mod_cast (hq ▸ hdist)
    have hqpos : 1 ≤ q.length := by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    obtain ⟨u, hu, v, hv, p, hp⟩ := lineWalk_to_vertWalk q hqpos
    exact ⟨hne, u, hu, v, hv, p, by omega⟩
  · rintro ⟨hne, u, hu, v, hv, p, hp⟩
    obtain ⟨q, hq⟩ := vertWalk_to_lineWalk p e₁ e₂ hu hv
    exact SimpleGraph.graphPower_adj.mpr
      ⟨hne, (SimpleGraph.edist_le q).trans (by exact_mod_cast (by omega : q.length ≤ d))⟩

private lemma isDistanceEdgeColoring_reach_iff (X : FinEdgeColoredGraph) (t : ℕ) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1) :
    (∀ u₁ v₁ u₂ v₂ : Fin X.1,
        (w.getD (u₁.1 * X.1 + v₁.1) false = true ∧ w.getD (u₂.1 * X.1 + v₂.1) false = true ∧
          (reachIter X.1 w t).getD (u₁.1 * X.1 + u₂.1) false = true ∧
          graphEdgeCodeAt (X, u₁.1, v₁.1) = graphEdgeCodeAt (X, u₂.1, v₂.1)) →
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) ↔
      IsDistanceEdgeColoring (bitsToSubgraph X.1 w hd hs) (t + 1)
        (restrictEdgeLabeling hle X.2.2.2) := by
  let F := bitsToSubgraph X.1 w hd hs
  rw [isDistanceEdgeColoring_def]
  constructor
  · intro hall e₁ e₂ hadj hceq
    obtain ⟨hne, a, ha₁, b, hb₂, p, hp⟩ :=
      (graphPower_lineGraph_adj_iff_walk (by omega : 1 ≤ t + 1)).mp hadj
    obtain ⟨a', ha'⟩ := Sym2.mem_iff_exists.mp ha₁
    obtain ⟨b', hb'⟩ := Sym2.mem_iff_exists.mp hb₂
    have he₁F : F.Adj a a' := by
      have hm := e₁.2; rw [ha'] at hm; exact F.mem_edgeSet.mp hm
    have he₂F : F.Adj b b' := by
      have hm := e₂.2; rw [hb'] at hm; exact F.mem_edgeSet.mp hm
    have hwa : w.getD (a.1 * X.1 + a'.1) false = true :=
      (bitsToSubgraph_adj X.1 w hd hs a a').mp he₁F
    have hwb : w.getD (b.1 * X.1 + b'.1) false = true :=
      (bitsToSubgraph_adj X.1 w hd hs b b').mp he₂F
    have hreach : (reachIter X.1 w t).getD (a.1 * X.1 + b.1) false = true :=
      (reachIter_spec X.1 w hd hs t a b).mpr ⟨p, by omega⟩
    have hc₁_eq : restrictEdgeLabeling hle X.2.2.2 e₁ = X.2.2.2 ⟨s(a, a'), hle he₁F⟩ :=
      congrArg X.2.2.2 (Subtype.ext (p := (· ∈ X.2.2.1.edgeSet)) ha')
    have hc₂_eq : restrictEdgeLabeling hle X.2.2.2 e₂ = X.2.2.2 ⟨s(b, b'), hle he₂F⟩ :=
      congrArg X.2.2.2 (Subtype.ext (p := (· ∈ X.2.2.1.edgeSet)) hb')
    have hcol : graphEdgeCodeAt (X, a.1, a'.1) = graphEdgeCodeAt (X, b.1, b'.1) :=
      (graphEdgeCodeAt_eq_iff X (hle he₁F) (hle he₂F)).mpr (hc₁_eq.symm.trans (hceq.trans hc₂_eq))
    rcases hall a a' b b' ⟨hwa, hwb, hreach, hcol⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (Subtype.ext (ha'.trans hb'.symm))
    · exact hne (Subtype.ext (ha'.trans (Sym2.eq_swap.trans hb'.symm)))
  · intro hdc u₁ v₁ u₂ v₂ ⟨hw1, hw2, hreach, hcol⟩
    have h1F : F.Adj u₁ v₁ := (bitsToSubgraph_adj X.1 w hd hs u₁ v₁).mpr hw1
    have h2F : F.Adj u₂ v₂ := (bitsToSubgraph_adj X.1 w hd hs u₂ v₂).mpr hw2
    let e₁ : F.edgeSet := ⟨s(u₁, v₁), F.mem_edgeSet.mpr h1F⟩
    let e₂ : F.edgeSet := ⟨s(u₂, v₂), F.mem_edgeSet.mpr h2F⟩
    obtain ⟨p, hp⟩ := (reachIter_spec X.1 w hd hs t u₁ u₂).mp hreach
    have hceq : restrictEdgeLabeling hle X.2.2.2 e₁ = restrictEdgeLabeling hle X.2.2.2 e₂ :=
      (graphEdgeCodeAt_eq_iff X (hle h1F) (hle h2F)).mp hcol
    by_cases he : e₁ = e₂
    · exact Sym2.eq_iff.mp (congrArg Subtype.val he)
    · have hadj : (F.lineGraph.graphPower (t + 1)).Adj e₁ e₂ :=
        (graphPower_lineGraph_adj_iff_walk (by omega : 1 ≤ t + 1)).mpr
          ⟨he, u₁, Sym2.mem_mk_left _ _, u₂, Sym2.mem_mk_left _ _, p, by omega⟩
      exact absurd hceq (hdc hadj)

private lemma poly_distCheck (t : ℕ) :
    ComputableInPolyTime (encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool))
      encodeBool
      (fun p : FinEdgeColoredGraph × List Bool ↦
        (List.range (p.1.1 * p.1.1 * p.1.1 * p.1.1)).all fun idx ↦
          let n := p.1.1
          let n2 := n * n
          let n3 := n2 * n
          let u₁ := idx / n3
          let v₁ := (idx / n2) % n
          let u₂ := (idx / n) % n
          let v₂ := idx % n
          let R := reachIter n p.2 t
          !(p.2.getD (u₁ * n + v₁) false && p.2.getD (u₂ * n + v₂) false &&
              R.getD (u₁ * n + u₂) false &&
              decide (graphEdgeCodeAt (p.1, u₁, v₁) = graphEdgeCodeAt (p.1, u₂, v₂))) ||
            ((decide (u₁ = u₂) && decide (v₁ = v₂)) ||
              (decide (u₁ = v₂) && decide (v₁ = u₂)))) := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p : FinEdgeColoredGraph × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_graphNumVerts
  have hR0 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : FinEdgeColoredGraph × List Bool ↦ reachIter p.1.1 p.2 t) :=
    computableInPolyTime_reachIter hn0 (pconst t) psnd
  have hX1 : ComputableInPolyTime enc1 encodeFinEdgeColoredGraph
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hn0
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hR1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ reachIter q.1.1.1 q.1.2 t) :=
    pfst.comp hR0
  have hn2 := pmul hn1 hn1
  have hn3 := pmul hn2 hn1
  have hu₁ := pdiv psnd hn3
  have hv₁ := pmod (pdiv psnd hn2) hn1
  have hu₂ := pmod (pdiv psnd hn1) hn1
  have hv₂ := pmod psnd hn1
  have hc₁ := (hX1.prodMk (hu₁.prodMk hv₁)).comp computableInPolyTime_graphEdgeCodeAt
  have hc₂ := (hX1.prodMk (hu₂.prodMk hv₂)).comp computableInPolyTime_graphEdgeCodeAt
  have hAnt := (((pgetD hw1 (padd (pmul hu₁ hn1) hv₁)).and
    (pgetD hw1 (padd (pmul hu₂ hn1) hv₂))).and
    (pgetD hR1 (padd (pmul hu₁ hn1) hu₂))).and (peq hc₁ hc₂)
  have hCon := ((peq hu₁ hu₂).and (peq hv₁ hv₂)).or ((peq hu₁ hv₂).and (peq hv₁ hu₂))
  exact (pmul (pmul (pmul hn0 hn0) hn0) hn0).forall_lt (hAnt.not.or hCon)

private lemma distCheck_fwd (X : FinEdgeColoredGraph) (t : ℕ) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1)
    (hdc : IsDistanceEdgeColoring (bitsToSubgraph X.1 w hd hs) (t + 1)
      (restrictEdgeLabeling hle X.2.2.2)) :
    ∀ idx < X.1 * X.1 * X.1 * X.1,
      let n := X.1; let n2 := n * n; let n3 := n2 * n
      let u₁ := idx / n3; let v₁ := (idx / n2) % n; let u₂ := (idx / n) % n; let v₂ := idx % n
      (!(w.getD (u₁ * n + v₁) false && w.getD (u₂ * n + v₂) false &&
          (reachIter n w t).getD (u₁ * n + u₂) false &&
          decide (graphEdgeCodeAt (X, u₁, v₁) = graphEdgeCodeAt (X, u₂, v₂)))) = true ∨
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  intro idx hidx
  obtain ⟨_, hu₁, hv₁, hu₂, hv₂⟩ := idx4_bounds hidx
  by_cases hcond :
      (w.getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / (X.1 * X.1) % X.1) false = true ∧
       w.getD (idx / X.1 % X.1 * X.1 + idx % X.1) false = true ∧
       (reachIter X.1 w t).getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / X.1 % X.1) false = true ∧
       graphEdgeCodeAt (X, idx / (X.1 * X.1 * X.1), idx / (X.1 * X.1) % X.1) =
         graphEdgeCodeAt (X, idx / X.1 % X.1, idx % X.1))
  · right
    have hreach := (isDistanceEdgeColoring_reach_iff X t w hd hs hle).mpr hdc
    rcases hreach ⟨_, hu₁⟩ ⟨_, hv₁⟩ ⟨_, hu₂⟩ ⟨_, hv₂⟩ hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · right; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  · left
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr; intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact hcond ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

private lemma distCheck_bwd (X : FinEdgeColoredGraph) (t : ℕ) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1)
    (hdist : ∀ idx < X.1 * X.1 * X.1 * X.1,
      (!(w.getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / (X.1 * X.1) % X.1) false &&
          w.getD (idx / X.1 % X.1 * X.1 + idx % X.1) false &&
          (reachIter X.1 w t).getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / X.1 % X.1) false &&
          decide (graphEdgeCodeAt (X, idx / (X.1 * X.1 * X.1), idx / (X.1 * X.1) % X.1) =
            graphEdgeCodeAt (X, idx / X.1 % X.1, idx % X.1)))) = true ∨
        (idx / (X.1 * X.1 * X.1) = (idx / X.1) % X.1 ∧
          (idx / (X.1 * X.1)) % X.1 = idx % X.1) ∨
        (idx / (X.1 * X.1 * X.1) = idx % X.1 ∧
          (idx / (X.1 * X.1)) % X.1 = (idx / X.1) % X.1)) :
    IsDistanceEdgeColoring (bitsToSubgraph X.1 w hd hs) (t + 1)
      (restrictEdgeLabeling hle X.2.2.2) := by
  refine (isDistanceEdgeColoring_reach_iff X t w hd hs hle).mp fun u₁ v₁ u₂ v₂ hcond ↦ ?_
  obtain ⟨hlt, ha1, hb1, ha2, hb2⟩ := lin4_mk u₁.2 v₁.2 u₂.2 v₂.2
  have hstep := hdist (((u₁.1 * X.1 + v₁.1) * X.1 + u₂.1) * X.1 + v₂.1) hlt
  rw [ha1, hb1, ha2, hb2] at hstep
  rcases hstep with hf | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
    rcases hcond with ⟨h1, h2, h3, h4⟩
    rcases hf with ((hf | hf) | hf) | hf <;>
      [rw [h1] at hf; rw [h2] at hf; rw [h3] at hf; exact absurd h4 hf] <;> cases hf
  · left; exact ⟨Fin.ext h1, Fin.ext h2⟩
  · right; exact ⟨Fin.ext h1, Fin.ext h2⟩

private lemma isDistanceEdgeColoring_of_eq {V κ : Type*} {G F₁ F₂ : SimpleGraph V}
    {d : ℕ} {c : G.EdgeLabeling κ} (hEq : F₁ = F₂) (h₁ : F₁ ≤ G) (h₂ : F₂ ≤ G)
    (hc : IsDistanceEdgeColoring F₁ d (restrictEdgeLabeling h₁ c)) :
    IsDistanceEdgeColoring F₂ d (restrictEdgeLabeling h₂ c) := by
  subst hEq; exact hc

/-- Every `distanceColoredRFactorLanguage d r` (`d$d$c-$r$-fac`, Problem 4) belongs to
`InNP encodeFinEdgeColoredGraph`. -/
theorem distanceColoredRFactorLanguage_inNP (d r : ℕ) :
    InNP encodeFinEdgeColoredGraph (distanceColoredRFactorLanguage d r) := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool)
  have hlenEq : ComputableInPolyTime enc encodeBool
      (fun p : FinEdgeColoredGraph × List Bool ↦ decide (p.2.length = p.1.1 * p.1.1)) :=
    peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pmul (pfst.comp computableInPolyTime_graphNumVerts)
        (pfst.comp computableInPolyTime_graphNumVerts))
  cases d with
  | zero =>
    have hV := (hlenEq.and computableInPolyTime_isValidSubgraphBits).and
      (computableInPolyTime_degreeCheck_r r)
    refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, _, hV, fun X ↦ ?_⟩
    simp only [mem_distanceColoredRFactorLanguage_iff, hasDistanceColoredFFactor_def,
      isDistanceColoredFFactor_def, Polynomial.eval_mul, Polynomial.eval_X, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨F, hFF, _⟩
      let w := subgraphToBits X.1 F
      have hd := getD_subgraphToBits_diag X.1 F
      have hs := getD_subgraphToBits_symm X.1 F
      have hF_eq : bitsToSubgraph X.1 w hd hs = F := bitsToSubgraph_subgraphToBits F hd hs
      have hle' : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1 := hF_eq ▸ hFF.1
      have hvalid : isValidSubgraphBits (X, w) = true :=
        (isValidSubgraphBits_iff X w).mpr ⟨hd, hs, hle'⟩
      have hlen_le : w.length ≤ (encodeFinEdgeColoredGraph X).length *
          (encodeFinEdgeColoredGraph X).length := by
        rw [length_subgraphToBits]
        exact Nat.mul_le_mul (numVerts_le_length_encodeFinEdgeColoredGraph X)
          (numVerts_le_length_encodeFinEdgeColoredGraph X)
      refine ⟨w, hlen_le, ⟨length_subgraphToBits X.1 F, hvalid⟩, fun u hu ↦ ?_⟩
      have hdeg := (isFFactor_iff.mp hFF).2 ⟨u, hu⟩
      rwa [← hF_eq, degree_bitsToSubgraph_eq_count w hd hs ⟨u, hu⟩] at hdeg
    · rintro ⟨w, _, ⟨_, hvalid⟩, hdeg⟩
      obtain ⟨hd, hs, hle⟩ := (isValidSubgraphBits_iff X w).mp hvalid
      refine ⟨bitsToSubgraph X.1 w hd hs, isFFactor_iff.mpr ⟨hle, fun u ↦ ?_⟩, ?_⟩
      · rw [degree_bitsToSubgraph_eq_count w hd hs u]; exact hdeg u.1 u.2
      · rw [isDistanceEdgeColoring_def, SimpleGraph.graphPower_zero]
        intro _ _ hadj; exact absurd hadj (SimpleGraph.bot_adj _ _).mp
  | succ t =>
    have hV := (hlenEq.and computableInPolyTime_isValidSubgraphBits).and
      ((computableInPolyTime_degreeCheck_r r).and (poly_distCheck t))
    refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, _, hV, fun X ↦ ?_⟩
    simp only [mem_distanceColoredRFactorLanguage_iff, hasDistanceColoredFFactor_def,
      isDistanceColoredFFactor_def, Polynomial.eval_mul, Polynomial.eval_X, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
    constructor
    · rintro ⟨F, hFF, hdc⟩
      let w := subgraphToBits X.1 F
      have hd := getD_subgraphToBits_diag X.1 F
      have hs := getD_subgraphToBits_symm X.1 F
      have hF_eq : bitsToSubgraph X.1 w hd hs = F := bitsToSubgraph_subgraphToBits F hd hs
      have hle' : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1 := hF_eq ▸ hFF.1
      have hdc' : IsDistanceEdgeColoring (bitsToSubgraph X.1 w hd hs) (t + 1)
          (restrictEdgeLabeling hle' X.2.2.2) :=
        isDistanceEdgeColoring_of_eq hF_eq.symm hFF.1 hle' hdc
      have hvalid : isValidSubgraphBits (X, w) = true :=
        (isValidSubgraphBits_iff X w).mpr ⟨hd, hs, hle'⟩
      have hlen_le : w.length ≤ (encodeFinEdgeColoredGraph X).length *
          (encodeFinEdgeColoredGraph X).length := by
        rw [length_subgraphToBits]
        exact Nat.mul_le_mul (numVerts_le_length_encodeFinEdgeColoredGraph X)
          (numVerts_le_length_encodeFinEdgeColoredGraph X)
      refine ⟨w, hlen_le, ⟨⟨length_subgraphToBits X.1 F, hvalid⟩, ?_, ?_⟩⟩
      · intro u hu
        have hdeg := (isFFactor_iff.mp hFF).2 ⟨u, hu⟩
        rwa [← hF_eq, degree_bitsToSubgraph_eq_count w hd hs ⟨u, hu⟩] at hdeg
      · exact distCheck_fwd X t w hd hs hle' hdc'
    · rintro ⟨w, _, ⟨⟨_, hvalid⟩, hdeg, hdist⟩⟩
      obtain ⟨hd, hs, hle⟩ := (isValidSubgraphBits_iff X w).mp hvalid
      refine ⟨bitsToSubgraph X.1 w hd hs, isFFactor_iff.mpr ⟨hle, fun u ↦ ?_⟩,
        distCheck_bwd X t w hd hs hle hdist⟩
      rw [degree_bitsToSubgraph_eq_count w hd hs u]; exact hdeg u.1 u.2

/-- The linear-palette `d2c-$r$-fac` language belongs to `InNP encodeFinEdgeColoredGraph`. -/
theorem distanceColoredTwoRFactorLinearPaletteLanguage_inNP (r : ℕ) :
    InNP encodeFinEdgeColoredGraph (distanceColoredTwoRFactorLinearPaletteLanguage r) := by
  let P : Set FinEdgeColoredGraph := {X : FinEdgeColoredGraph | X.2.1 ≤ 2 * r - 1}
  have hP_eq : P = {X : FinEdgeColoredGraph | decide (X.2.1 ≤ 2 * r - 1) = true} := by
    ext X; simp [P]
  have hP : InP encodeFinEdgeColoredGraph P := by
    rw [hP_eq]
    exact InP.of_bool_computableInPolyTime _ (ple poly_graphNumColors (pconst (2 * r - 1)))
  have hEq : distanceColoredTwoRFactorLinearPaletteLanguage r =
      distanceColoredRFactorLanguage 2 r ∩ P := by
    ext X; simp [P, and_comm]
  rw [hEq]
  exact (distanceColoredRFactorLanguage_inNP 2 r).inter_inP hP

/-! ### Section 2: Isomorphism Transport and $d \ge 3$ Reduction -/

/-- Forward graph isomorphism transport for `HasDistanceColoredFFactor` along colour-equality
preserving isomorphisms. -/
lemma hasDistanceColoredFFactor_map {A B κA κB : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : GA ≃g GB) {cA : GA.EdgeLabeling κA} {cB : GB.EdgeLabeling κB}
    (hc : ∀ {u₁ v₁ u₂ v₂ : A} (h₁ : GA.Adj u₁ v₁) (h₂ : GA.Adj u₂ v₂),
      cB ⟨s(φ u₁, φ v₁), GB.mem_edgeSet.mpr ((φ.map_adj_iff).mpr h₁)⟩ =
          cB ⟨s(φ u₂, φ v₂), GB.mem_edgeSet.mpr ((φ.map_adj_iff).mpr h₂)⟩ ↔
        cA ⟨s(u₁, v₁), GA.mem_edgeSet.mpr h₁⟩ = cA ⟨s(u₂, v₂), GA.mem_edgeSet.mpr h₂⟩)
    {d : ℕ} {fA : A → ℕ} {fB : B → ℕ} (hf : ∀ u, fB (φ u) = fA u)
    (h : HasDistanceColoredFFactor GA d cA fA) :
    HasDistanceColoredFFactor GB d cB fB := by
  rw [hasDistanceColoredFFactor_def] at h ⊢
  rcases h with ⟨F, hF⟩
  rw [isDistanceColoredFFactor_def] at hF
  rcases hF with ⟨hFF, hdc⟩
  let F' : SimpleGraph B := F.map φ.toEquiv.toEmbedding
  have hF'le : F' ≤ GB := fun w₁ w₂ hw ↦ by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp hw
    exact (φ.map_adj_iff).mpr (hFF.1 huv)
  have hF' : IsFFactor GB fB F' := by
    rw [isFFactor_iff]; refine ⟨hF'le, fun w ↦ ?_⟩
    obtain ⟨u, rfl⟩ := φ.toEquiv.surjective w
    have hset : F'.neighborSet (φ u) = φ.toEquiv '' F.neighborSet u := by
      ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro hy
        obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp hy
        rcases Equiv.injective φ.toEquiv ha with rfl
        exact ⟨b, hab, hb⟩
      · rintro ⟨v, hv, rfl⟩
        exact (SimpleGraph.map_adj ..).mpr ⟨u, v, hv, rfl, rfl⟩
    change (F'.neighborSet (φ u)).ncard = fB (φ u)
    rw [hset, Set.ncard_image_of_injective _ φ.toEquiv.injective, (isFFactor_iff.mp hFF).2 u,
      hf u]
  refine ⟨F', ?_⟩
  rw [isDistanceColoredFFactor_def]
  refine ⟨hF', ?_⟩
  let φF : F ≃g F' :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        change (F.map φ.toEquiv.toEmbedding).Adj (φ u) (φ v) ↔ F.Adj u v
        exact ⟨fun h' ↦ by
          obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp h'
          rwa [← φ.injective ha, ← φ.injective hb],
          fun h' ↦ (SimpleGraph.map_adj ..).mpr ⟨u, v, h', rfl, rfl⟩⟩ }
  let φLP := φF.lineGraph.graphPower d
  rw [isDistanceEdgeColoring_def] at hdc ⊢
  intro e₁' e₂' hadj' hceq'
  let e₁ := φLP.symm e₁'
  let e₂ := φLP.symm e₂'
  have hadj : (F.lineGraph.graphPower d).Adj e₁ e₂ := (φLP.symm.map_adj_iff).mpr hadj'
  have he₁' : φF.lineGraph e₁ = e₁' := φLP.apply_symm_apply e₁'
  have he₂' : φF.lineGraph e₂ = e₂' := φLP.apply_symm_apply e₂'
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have h1F : F.Adj u₁ v₁ := F.mem_edgeSet.mp hs₁
      have h2F : F.Adj u₂ v₂ := F.mem_edgeSet.mp hs₂
      have hv₁ : e₁'.1 = s(φ u₁, φ v₁) := by rw [← he₁']; rfl
      have hv₂ : e₂'.1 = s(φ u₂, φ v₂) := by rw [← he₂']; rfl
      have hc1 : restrictEdgeLabeling hF'le cB e₁' =
          cB ⟨s(φ u₁, φ v₁), GB.mem_edgeSet.mpr ((φ.map_adj_iff).mpr (hFF.1 h1F))⟩ :=
        congrArg cB (Subtype.ext hv₁)
      have hc2 : restrictEdgeLabeling hF'le cB e₂' =
          cB ⟨s(φ u₂, φ v₂), GB.mem_edgeSet.mpr ((φ.map_adj_iff).mpr (hFF.1 h2F))⟩ :=
        congrArg cB (Subtype.ext hv₂)
      have hceqA : restrictEdgeLabeling hFF.1 cA ⟨s(u₁, v₁), hs₁⟩ =
          restrictEdgeLabeling hFF.1 cA ⟨s(u₂, v₂), hs₂⟩ :=
        (hc (hFF.1 h1F) (hFF.1 h2F)).mp (hc1.symm.trans (hceq'.trans hc2))
      exact hdc hadj hceqA

/-- Bidirectional graph isomorphism transport for `HasDistanceColoredFFactor`. -/
lemma hasDistanceColoredFFactor_congr {A B κA κB : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (e : GA ≃g GB) {cA : GA.EdgeLabeling κA} {cB : GB.EdgeLabeling κB}
    (hc : ∀ {u₁ v₁ u₂ v₂ : A} (h₁ : GA.Adj u₁ v₁) (h₂ : GA.Adj u₂ v₂),
      cB ⟨s(e u₁, e v₁), GB.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₁)⟩ =
          cB ⟨s(e u₂, e v₂), GB.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₂)⟩ ↔
        cA ⟨s(u₁, v₁), GA.mem_edgeSet.mpr h₁⟩ = cA ⟨s(u₂, v₂), GA.mem_edgeSet.mpr h₂⟩)
    {d : ℕ} {fA : A → ℕ} {fB : B → ℕ} (hf : ∀ u, fB (e u) = fA u) :
    HasDistanceColoredFFactor GB d cB fB ↔ HasDistanceColoredFFactor GA d cA fA := by
  refine ⟨hasDistanceColoredFFactor_map e.symm (fun {w₁ w₂ w₃ w₄} h₁ h₂ ↦ ?_) (fun w ↦ ?_),
    hasDistanceColoredFFactor_map e hc hf⟩
  · have h₁' : GA.Adj (e.symm w₁) (e.symm w₂) := (e.symm.map_adj_iff).mpr h₁
    have h₂' : GA.Adj (e.symm w₃) (e.symm w₄) := (e.symm.map_adj_iff).mpr h₂
    have he₁ : (⟨s(w₁, w₂), GB.mem_edgeSet.mpr h₁⟩ : GB.edgeSet) =
        ⟨s(e (e.symm w₁), e (e.symm w₂)), GB.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₁')⟩ := by
      apply Subtype.ext; simp
    have he₂ : (⟨s(w₃, w₄), GB.mem_edgeSet.mpr h₂⟩ : GB.edgeSet) =
        ⟨s(e (e.symm w₃), e (e.symm w₄)), GB.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₂')⟩ := by
      apply Subtype.ext; simp
    rw [he₁, he₂]
    exact (hc h₁' h₂').symm
  · simpa [e.apply_symm_apply] using (hf (e.symm w)).symm

/-- For every `d ≥ 3` and `r ≥ 2`, `finHypergraphToGHGraph r hr H` reduces `(r + 1)`-regular
`3`-uniform hypergraph `1`-in-`3`-colouring to `distanceColoredRFactorLanguage d r`. -/
theorem polyTimeManyOneReducible_kRegular_distanceColoredRFactor_ge_three {d r : ℕ}
    (hd : 3 ≤ d) (hr : 2 ≤ r) :
    PolyTimeManyOneReducible encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (kRegularHypergraphOneInThreeLanguage (r + 1)) (distanceColoredRFactorLanguage d r) := by
  refine polyTimeManyOneReducible_iff.mpr
    ⟨finHypergraphToGHGraph r hr, computableInPolyTime_finHypergraphToGHGraph r hr, fun H ↦ ?_⟩
  rw [mem_kRegularHypergraphOneInThreeLanguage_iff, mem_distanceColoredRFactorLanguage_iff]
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = r + 1
  · obtain ⟨e, he⟩ := finHypergraphToGHGraph_exists_iso hr hreg
    have hcongr := hasDistanceColoredFFactor_congr e he (d := d) (fA := fun _ ↦ r)
      (fB := fun _ ↦ r) (fun _ ↦ rfl)
    rw [hcongr, hasDistanceColoredFFactor_ghGraph_iff_hasOneInThreeColoring hr hd H.2
      (finIncOrd H hreg)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hreg, h⟩⟩
  · obtain ⟨c, hc⟩ := finHypergraphToGHGraph_eq_bot_of_not_reg hr hreg
    rw [hc]
    exact iff_of_false (fun h ↦ hreg h.1) (not_hasDistanceColoredFFactor_bot hr c)

end Papers.arxiv_2311_09042
