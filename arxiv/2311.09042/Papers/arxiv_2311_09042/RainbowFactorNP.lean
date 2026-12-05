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

public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2311_09042.EdgeColoredGraphPoly
public import Papers.arxiv_2311_09042.FinFactorDegreePoly
public import Papers.arxiv_2311_09042.HypergraphIncidencePoly
public import Papers.arxiv_2311_09042.RainbowFactorGadget

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Ring

/-!
# $\mathrm{NP}$-Completeness of Rainbow Component Factors (`rc-fac` and `rc-$r$-fac`)

Formalizes Problems 1 and 3 and Theorem 4 of Section 3 of Čada, Furuya,
Kimura, Ozeki, Purcell, and Yashima (`arXiv:2311.09042`):

- Decision languages `rainbowComponentFactorLanguage` (`rc-fac`, Problem 1) and
  `rainbowComponentRFactorLanguage r` (`rc-$r$-fac`, Problem 3), with polynomial-time graph
  reachability closures and binary degree matching (`FinFactorDegreePoly`) proving unconditional
  $\mathrm{NP}$ membership (`InNP`).
- Computable `Fin`-indexed gadget map `finHypergraphToGHGraph r hr H` flattening $G_H^c$ onto
  `Fin N`, giving polynomial-time many-one reductions from
  `kRegularHypergraphOneInThreeLanguage (r + 1)` to `rainbowComponentRFactorLanguage r` (`r ≥ 2`)
  and to `rainbowComponentFactorLanguage`.
- Unconditional $\mathrm{NP}$-completeness (`IsNPComplete`) of
  `rainbowComponentRFactorLanguage r` for every `r ≥ 2` and of
  `rainbowComponentFactorLanguage`, together with $\mathrm{P} = \mathrm{NP}$ collapse equivalences
  and concrete yes/no witnesses.

## Main declarations

- `Papers.arxiv_2311_09042.rainbowComponentFactorLanguage`,
  `Papers.arxiv_2311_09042.rainbowComponentRFactorLanguage`: decision languages `rc-fac` and
  `rc-$r$-fac`.
- `Papers.arxiv_2311_09042.rainbowComponentRFactorLanguage_inNP`,
  `Papers.arxiv_2311_09042.rainbowComponentFactorLanguage_inNP`: unconditional $\mathrm{NP}$
  membership.
- `Papers.arxiv_2311_09042.finHypergraphToGHGraph`,
  `Papers.arxiv_2311_09042.computableInPolyTime_finHypergraphToGHGraph`,
  `Papers.arxiv_2311_09042.polyTimeManyOneReducible_kRegular_rainbowComponentRFactor`:
  polynomial-time Karp reduction from `(r + 1)`-regular `3`-uniform hypergraph `1`-in-`3`-colouring
  to `rc-$r$-fac` for every `2 ≤ r`.
- `Papers.arxiv_2311_09042.isNPComplete_rainbowComponentRFactorLanguage`,
  `Papers.arxiv_2311_09042.isNPComplete_rainbowComponentFactorLanguage`,
  `Papers.arxiv_2311_09042.inP_rainbowComponentRFactorLanguage_iff_eq`,
  `Papers.arxiv_2311_09042.inP_rainbowComponentFactorLanguage_iff_eq`,
  `rainbowComponentRFactor_witness_separation`: Theorem 4, $\mathrm{P} = \mathrm{NP}$ collapse
  corollaries, and witness separation.

## Source correspondence

- Section 1 (`main.tex:352-357`) and Section 3 (`main.tex:734-886`, Problem 1 `rc-fac`, Problem 3
  `rc-$r$-fac`, and Theorem 4 `\label{thm:rcfac}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset Computability

/-! ### Section 1: Decision Languages and $\mathrm{NP}$ Membership -/

/-- Decision language `rc-fac` (Problem 1, `main.tex:734-740`): finite edge-coloured graphs paired
with a target degree function `f` that admit a rainbow component `f`-factor. -/
def rainbowComponentFactorLanguage : Set FinFactorInput :=
  {P : FinFactorInput | HasRainbowComponentFFactor P.1.2.2.1 P.1.2.2.2 P.2}

lemma rainbowComponentFactorLanguage_def :
    rainbowComponentFactorLanguage =
      {P : FinFactorInput | HasRainbowComponentFFactor P.1.2.2.1 P.1.2.2.2 P.2} := by rfl

@[simp, grind =]
lemma mem_rainbowComponentFactorLanguage_iff {P : FinFactorInput} :
    P ∈ rainbowComponentFactorLanguage ↔
      HasRainbowComponentFFactor P.1.2.2.1 P.1.2.2.2 P.2 := Iff.rfl

/-- Decision language `rc-$r$-fac` (Problem 3, `main.tex:765-770`): finite edge-coloured graphs
admitting a rainbow component `r`-factor. -/
def rainbowComponentRFactorLanguage (r : ℕ) : Set FinEdgeColoredGraph :=
  {X : FinEdgeColoredGraph | HasRainbowComponentFFactor X.2.2.1 X.2.2.2 (fun _ ↦ r)}

lemma rainbowComponentRFactorLanguage_def (r : ℕ) :
    rainbowComponentRFactorLanguage r =
      {X : FinEdgeColoredGraph | HasRainbowComponentFFactor X.2.2.1 X.2.2.2 (fun _ ↦ r)} := by
  rfl

@[simp, grind =]
lemma mem_rainbowComponentRFactorLanguage_iff {r : ℕ} {X : FinEdgeColoredGraph} :
    X ∈ rainbowComponentRFactorLanguage r ↔
      HasRainbowComponentFFactor X.2.2.1 X.2.2.2 (fun _ ↦ r) := Iff.rfl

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
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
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
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

lemma isRainbowComponentReach_iff (X : FinEdgeColoredGraph) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1) :
    (∀ u₁ v₁ u₂ v₂ : Fin X.1,
        (w.getD (u₁.1 * X.1 + v₁.1) false = true ∧ w.getD (u₂.1 * X.1 + v₂.1) false = true ∧
          (reachIter X.1 w X.1).getD (u₁.1 * X.1 + u₂.1) false = true ∧
          graphEdgeCodeAt (X, u₁.1, v₁.1) = graphEdgeCodeAt (X, u₂.1, v₂.1)) →
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) ↔
      IsRainbowComponentEdgeColoring (bitsToSubgraph X.1 w hd hs)
        (restrictEdgeLabeling hle X.2.2.2) := by
  let F := bitsToSubgraph X.1 w hd hs
  rw [isRainbowComponentEdgeColoring_iff_reachable]
  constructor
  · intro hall e₁ e₂ ⟨a, ha₁, b, hb₂, hab⟩ hceq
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
    have hreach : (reachIter X.1 w X.1).getD (a.1 * X.1 + b.1) false = true :=
      (reachIter_n_iff_reachable X.1 w hd hs a b).mpr hab
    have hc₁_eq : restrictEdgeLabeling hle X.2.2.2 e₁ = X.2.2.2 ⟨s(a, a'), hle he₁F⟩ :=
      congrArg X.2.2.2 (Subtype.ext (p := (· ∈ X.2.2.1.edgeSet)) ha')
    have hc₂_eq : restrictEdgeLabeling hle X.2.2.2 e₂ = X.2.2.2 ⟨s(b, b'), hle he₂F⟩ :=
      congrArg X.2.2.2 (Subtype.ext (p := (· ∈ X.2.2.1.edgeSet)) hb')
    have hcol : graphEdgeCodeAt (X, a.1, a'.1) = graphEdgeCodeAt (X, b.1, b'.1) :=
      (graphEdgeCodeAt_eq_iff X (hle he₁F) (hle he₂F)).mpr (hc₁_eq.symm.trans (hceq.trans hc₂_eq))
    rcases hall a a' b b' ⟨hwa, hwb, hreach, hcol⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Subtype.ext (ha'.trans hb'.symm)
    · exact Subtype.ext (ha'.trans (Sym2.eq_swap.trans hb'.symm))
  · intro hrc u₁ v₁ u₂ v₂ ⟨hw1, hw2, hreach, hcol⟩
    have h1F : F.Adj u₁ v₁ := (bitsToSubgraph_adj X.1 w hd hs u₁ v₁).mpr hw1
    have h2F : F.Adj u₂ v₂ := (bitsToSubgraph_adj X.1 w hd hs u₂ v₂).mpr hw2
    let e₁ : F.edgeSet := ⟨s(u₁, v₁), F.mem_edgeSet.mpr h1F⟩
    let e₂ : F.edgeSet := ⟨s(u₂, v₂), F.mem_edgeSet.mpr h2F⟩
    have hr : F.Reachable u₁ u₂ := (reachIter_n_iff_reachable X.1 w hd hs u₁ u₂).mp hreach
    have hceq : restrictEdgeLabeling hle X.2.2.2 e₁ = restrictEdgeLabeling hle X.2.2.2 e₂ :=
      (graphEdgeCodeAt_eq_iff X (hle h1F) (hle h2F)).mp hcol
    have heeq := hrc e₁ e₂ ⟨u₁, Sym2.mem_mk_left _ _, u₂, Sym2.mem_mk_left _ _, hr⟩ hceq
    exact Sym2.eq_iff.mp (congrArg Subtype.val heeq)

private lemma poly_rainbowCheck :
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
          let R := reachIter n p.2 n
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
      (fun p : FinEdgeColoredGraph × List Bool ↦ reachIter p.1.1 p.2 p.1.1) :=
    computableInPolyTime_reachIter hn0 hn0 psnd
  have hX1 : ComputableInPolyTime enc1 encodeFinEdgeColoredGraph
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hn1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hn0
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hR1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (FinEdgeColoredGraph × List Bool) × ℕ ↦ reachIter q.1.1.1 q.1.2 q.1.1.1) :=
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

private lemma rainbowCheck_fwd (X : FinEdgeColoredGraph) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1)
    (hrc : IsRainbowComponentEdgeColoring (bitsToSubgraph X.1 w hd hs)
      (restrictEdgeLabeling hle X.2.2.2)) :
    ∀ idx < X.1 * X.1 * X.1 * X.1,
      let n := X.1; let n2 := n * n; let n3 := n2 * n
      let u₁ := idx / n3; let v₁ := (idx / n2) % n; let u₂ := (idx / n) % n; let v₂ := idx % n
      (!(w.getD (u₁ * n + v₁) false && w.getD (u₂ * n + v₂) false &&
          (reachIter n w n).getD (u₁ * n + u₂) false &&
          decide (graphEdgeCodeAt (X, u₁, v₁) = graphEdgeCodeAt (X, u₂, v₂)))) = true ∨
        (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  intro idx hidx
  obtain ⟨_, hu₁, hv₁, hu₂, hv₂⟩ := idx4_bounds hidx
  by_cases hcond :
      (w.getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / (X.1 * X.1) % X.1) false = true ∧
       w.getD (idx / X.1 % X.1 * X.1 + idx % X.1) false = true ∧
       (reachIter X.1 w X.1).getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / X.1 % X.1) false = true ∧
       graphEdgeCodeAt (X, idx / (X.1 * X.1 * X.1), idx / (X.1 * X.1) % X.1) =
         graphEdgeCodeAt (X, idx / X.1 % X.1, idx % X.1))
  · right
    have hreach := (isRainbowComponentReach_iff X w hd hs hle).mpr hrc
    rcases hreach ⟨_, hu₁⟩ ⟨_, hv₁⟩ ⟨_, hu₂⟩ ⟨_, hv₂⟩ hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · right; exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  · left
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr; intro ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    exact hcond ⟨ht.1.1.1, ht.1.1.2, ht.1.2, ht.2⟩

private lemma rainbowCheck_bwd (X : FinEdgeColoredGraph) (w : List Bool)
    (hd : ∀ u < X.1, w.getD (u * X.1 + u) false = false)
    (hs : ∀ u v : Fin X.1, w.getD (u.1 * X.1 + v.1) false = w.getD (v.1 * X.1 + u.1) false)
    (hle : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1)
    (hrain : ∀ idx < X.1 * X.1 * X.1 * X.1,
      (!(w.getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / (X.1 * X.1) % X.1) false &&
          w.getD (idx / X.1 % X.1 * X.1 + idx % X.1) false &&
          (reachIter X.1 w X.1).getD (idx / (X.1 * X.1 * X.1) * X.1 + idx / X.1 % X.1) false &&
          decide (graphEdgeCodeAt (X, idx / (X.1 * X.1 * X.1), idx / (X.1 * X.1) % X.1) =
            graphEdgeCodeAt (X, idx / X.1 % X.1, idx % X.1)))) = true ∨
        (idx / (X.1 * X.1 * X.1) = (idx / X.1) % X.1 ∧
          (idx / (X.1 * X.1)) % X.1 = idx % X.1) ∨
        (idx / (X.1 * X.1 * X.1) = idx % X.1 ∧
          (idx / (X.1 * X.1)) % X.1 = (idx / X.1) % X.1)) :
    IsRainbowComponentEdgeColoring (bitsToSubgraph X.1 w hd hs)
      (restrictEdgeLabeling hle X.2.2.2) := by
  refine (isRainbowComponentReach_iff X w hd hs hle).mp fun u₁ v₁ u₂ v₂ hcond ↦ ?_
  obtain ⟨hlt, ha1, hb1, ha2, hb2⟩ := lin4_mk u₁.2 v₁.2 u₂.2 v₂.2
  have hstep := hrain (((u₁.1 * X.1 + v₁.1) * X.1 + u₂.1) * X.1 + v₂.1) hlt
  rw [ha1, hb1, ha2, hb2] at hstep
  rcases hstep with hf | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
    rcases hcond with ⟨h1, h2, h3, h4⟩
    rcases hf with ((hf | hf) | hf) | hf <;>
      [rw [h1] at hf; rw [h2] at hf; rw [h3] at hf; exact absurd h4 hf] <;> cases hf
  · left; exact ⟨Fin.ext h1, Fin.ext h2⟩
  · right; exact ⟨Fin.ext h1, Fin.ext h2⟩

private lemma isRainbowComponentEdgeColoring_of_eq {V κ : Type*} {G F₁ F₂ : SimpleGraph V}
    {c : G.EdgeLabeling κ} (hEq : F₁ = F₂) (h₁ : F₁ ≤ G) (h₂ : F₂ ≤ G)
    (hc : IsRainbowComponentEdgeColoring F₁ (restrictEdgeLabeling h₁ c)) :
    IsRainbowComponentEdgeColoring F₂ (restrictEdgeLabeling h₂ c) := by
  subst hEq; exact hc

/-- Every `rainbowComponentRFactorLanguage r` (`rc-$r$-fac`, Problem 3) belongs to
`InNP encodeFinEdgeColoredGraph`. -/
theorem rainbowComponentRFactorLanguage_inNP (r : ℕ) :
    InNP encodeFinEdgeColoredGraph (rainbowComponentRFactorLanguage r) := by
  let enc := encodeProdList encodeFinEdgeColoredGraph (id : List Bool → List Bool)
  have hlenEq : ComputableInPolyTime enc encodeBool
      (fun p : FinEdgeColoredGraph × List Bool ↦ decide (p.2.length = p.1.1 * p.1.1)) :=
    peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pmul (pfst.comp computableInPolyTime_graphNumVerts)
        (pfst.comp computableInPolyTime_graphNumVerts))
  have hV := (hlenEq.and computableInPolyTime_isValidSubgraphBits).and
    ((computableInPolyTime_degreeCheck_r r).and poly_rainbowCheck)
  refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, _, hV, fun X ↦ ?_⟩
  simp only [mem_rainbowComponentRFactorLanguage_iff, hasRainbowComponentFFactor_def,
    isRainbowComponentFFactor_def, Polynomial.eval_mul, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨F, hFF, hrc⟩
    let w := subgraphToBits X.1 F
    have hd := getD_subgraphToBits_diag X.1 F
    have hs := getD_subgraphToBits_symm X.1 F
    have hF_eq : bitsToSubgraph X.1 w hd hs = F := bitsToSubgraph_subgraphToBits F hd hs
    have hle' : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1 := hF_eq ▸ hFF.1
    have hrc' : IsRainbowComponentEdgeColoring (bitsToSubgraph X.1 w hd hs)
        (restrictEdgeLabeling hle' X.2.2.2) :=
      isRainbowComponentEdgeColoring_of_eq hF_eq.symm hFF.1 hle' hrc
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
    · exact rainbowCheck_fwd X w hd hs hle' hrc'
  · rintro ⟨w, _, ⟨⟨_, hvalid⟩, hdeg, hrain⟩⟩
    obtain ⟨hd, hs, hle⟩ := (isValidSubgraphBits_iff X w).mp hvalid
    refine ⟨bitsToSubgraph X.1 w hd hs, isFFactor_iff.mpr ⟨hle, fun u ↦ ?_⟩,
      rainbowCheck_bwd X w hd hs hle hrain⟩
    rw [degree_bitsToSubgraph_eq_count w hd hs u]
    exact hdeg u.1 u.2

/-- `rainbowComponentFactorLanguage` (`rc-fac`, Problem 1) belongs to
`InNP encodeFinFactorInput`. -/
theorem rainbowComponentFactorLanguage_inNP :
    InNP encodeFinFactorInput rainbowComponentFactorLanguage := by
  let enc := encodeProdList encodeFinFactorInput (id : List Bool → List Bool)
  have hX : ComputableInPolyTime enc encodeFinEdgeColoredGraph
      (fun p : FinFactorInput × List Bool ↦ p.1.1) :=
    pfst.comp computableInPolyTime_encodeFinFactorInput_fst
  have hlenEq : ComputableInPolyTime enc encodeBool
      (fun p : FinFactorInput × List Bool ↦ decide (p.2.length = p.1.1.1 * p.1.1.1)) :=
    peq (psnd.comp (computableInPolyTime_length (id : List Bool → List Bool)))
      (pmul (hX.comp computableInPolyTime_graphNumVerts)
        (hX.comp computableInPolyTime_graphNumVerts))
  have hsub := (hX.prodMk psnd).comp computableInPolyTime_isValidSubgraphBits
  have hrain := (hX.prodMk psnd).comp poly_rainbowCheck
  refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, _,
    (hlenEq.and hsub).and (computableInPolyTime_degreeMatchBin.and hrain), fun P ↦ ?_⟩
  rcases P with ⟨X, f⟩
  have hlen_X : (encodeFinEdgeColoredGraph X).length ≤
      (encodeFinFactorInput ⟨X, f⟩).length := by
    rw [encodeFinFactorInput_def, encodeProdList_def, List.length_append, List.length_map,
      List.length_map]
    dsimp only
    omega
  simp only [mem_rainbowComponentFactorLanguage_iff, hasRainbowComponentFFactor_def,
    isRainbowComponentFFactor_def, Polynomial.eval_mul, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Function.comp_apply]
  constructor
  · rintro ⟨F, hFF, hrc⟩
    let w := subgraphToBits X.1 F
    have hd := getD_subgraphToBits_diag X.1 F
    have hs := getD_subgraphToBits_symm X.1 F
    have hF_eq : bitsToSubgraph X.1 w hd hs = F := bitsToSubgraph_subgraphToBits F hd hs
    have hle' : bitsToSubgraph X.1 w hd hs ≤ X.2.2.1 := hF_eq ▸ hFF.1
    have hrc' : IsRainbowComponentEdgeColoring (bitsToSubgraph X.1 w hd hs)
        (restrictEdgeLabeling hle' X.2.2.2) :=
      isRainbowComponentEdgeColoring_of_eq hF_eq.symm hFF.1 hle' hrc
    have hvalid : isValidSubgraphBits (X, w) = true :=
      (isValidSubgraphBits_iff X w).mpr ⟨hd, hs, hle'⟩
    have hlen_le : w.length ≤ (encodeFinFactorInput ⟨X, f⟩).length *
        (encodeFinFactorInput ⟨X, f⟩).length := by
      rw [length_subgraphToBits]
      have hn := (numVerts_le_length_encodeFinEdgeColoredGraph X).trans hlen_X
      exact Nat.mul_le_mul hn hn
    refine ⟨w, hlen_le, ⟨⟨length_subgraphToBits X.1 F, hvalid⟩, ?_, ?_⟩⟩
    · have hdm : ∀ u : Fin X.1,
          ((List.range X.1).filter fun v ↦ w.getD (u.1 * X.1 + v) false).length = f u := fun u ↦ by
        have h1 := (isFFactor_iff.mp hFF).2 u
        rwa [← hF_eq, degree_bitsToSubgraph_eq_count w hd hs u] at h1
      have hbin := (degreeMatchBin_iff ⟨X, f⟩ w).mpr hdm
      simpa only [degreeMatchBin_def, List.all_eq_true, List.mem_range, beq_iff_eq] using hbin
    · exact rainbowCheck_fwd X w hd hs hle' hrc'
  · rintro ⟨w, _, ⟨⟨_, hvalid⟩, hdegMatch, hrain⟩⟩
    obtain ⟨hd, hs, hle⟩ := (isValidSubgraphBits_iff X w).mp hvalid
    have hdm : degreeMatchBin (⟨X, f⟩, w) = true := by
      simpa only [degreeMatchBin_def, List.all_eq_true, List.mem_range, beq_iff_eq] using hdegMatch
    have hdeg := (degreeMatchBin_iff ⟨X, f⟩ w).mp hdm
    refine ⟨bitsToSubgraph X.1 w hd hs, isFFactor_iff.mpr ⟨hle, fun u ↦ ?_⟩,
      rainbowCheck_bwd X w hd hs hle hrain⟩
    rw [degree_bitsToSubgraph_eq_count w hd hs u]
    exact hdeg u

/-! ### Section 2: Flattening $G_H^c$ and Polynomial-Time Reduction -/

private lemma hasRainbowComponentFFactor_map {A B κ : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} (φ : GA ≃g GB) {cA : GA.EdgeLabeling κ} {cB : GB.EdgeLabeling κ}
    (hcAB : ∀ {u v} (h : GA.Adj u v), cB ⟨s(φ u, φ v), (φ.map_adj_iff).mpr h⟩ = cA ⟨s(u, v), h⟩)
    {fA : A → ℕ} {fB : B → ℕ} (hfAB : ∀ u, fB (φ u) = fA u)
    (h : HasRainbowComponentFFactor GA cA fA) : HasRainbowComponentFFactor GB cB fB := by
  rw [hasRainbowComponentFFactor_def] at h ⊢
  rcases h with ⟨F, hF⟩
  rw [isRainbowComponentFFactor_def] at hF
  rcases hF with ⟨hFF, hrc⟩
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
        rcases (Equiv.injective φ.toEquiv ha) with rfl
        exact ⟨b, hab, hb⟩
      · rintro ⟨v, hv, rfl⟩
        exact (SimpleGraph.map_adj ..).mpr ⟨u, v, hv, rfl, rfl⟩
    change (F'.neighborSet (φ u)).ncard = fB (φ u)
    rw [hset, Set.ncard_image_of_injective _ φ.toEquiv.injective, (isFFactor_iff.mp hFF).2 u,
      hfAB u]
  refine ⟨F', ?_⟩
  rw [isRainbowComponentFFactor_def]
  refine ⟨hF', (isRainbowComponentEdgeColoring_iff_reachable).mpr fun e₁ e₂ hr hceq ↦ ?_⟩
  rw [isRainbowComponentEdgeColoring_iff_reachable] at hrc
  obtain ⟨w₁, hw₁, w₂, hw₂, hreach'⟩ := hr
  obtain ⟨w₁', hw₁'⟩ := Sym2.mem_iff_exists.mp hw₁
  obtain ⟨w₂', hw₂'⟩ := Sym2.mem_iff_exists.mp hw₂
  have he₁F : F'.Adj w₁ w₁' := F'.mem_edgeSet.mp (hw₁' ▸ e₁.2)
  have he₂F : F'.Adj w₂ w₂' := F'.mem_edgeSet.mp (hw₂' ▸ e₂.2)
  obtain ⟨u₁, v₁, hF1, hu1, hv1⟩ := (SimpleGraph.map_adj ..).mp he₁F
  obtain ⟨u₂, v₂, hF2, hu2, hv2⟩ := (SimpleGraph.map_adj ..).mp he₂F
  have hu1' : φ u₁ = w₁ := hu1
  have hv1' : φ v₁ = w₁' := hv1
  have hu2' : φ u₂ = w₂ := hu2
  have hv2' : φ v₂ = w₂' := hv2
  have hrF : F.Reachable u₁ u₂ := by
    have hmap_reach : ∀ {a b : B}, F'.Walk a b → F.Reachable (φ.symm a) (φ.symm b) := by
      intro a b p; induction p with
      | nil => exact Reachable.refl _
      | @cons a m b ham _ ih =>
        obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp ham
        change F.Reachable (φ.symm (φ y)) (φ.symm b) at ih
        change F.Reachable (φ.symm (φ x)) (φ.symm b)
        rw [φ.symm_apply_apply] at ih ⊢
        exact hxy.reachable.trans ih
    obtain ⟨p⟩ := hreach'
    have hr' := hmap_reach p
    have ha₁ : φ.symm w₁ = u₁ := by rw [← hu1']; exact φ.symm_apply_apply u₁
    have ha₂ : φ.symm w₂ = u₂ := by rw [← hu2']; exact φ.symm_apply_apply u₂
    rwa [ha₁, ha₂] at hr'
  have hc1 : restrictEdgeLabeling hF'le cB e₁ = cA ⟨s(u₁, v₁), hFF.1 hF1⟩ := by
    have heq1 : e₁.1 = s(φ u₁, φ v₁) := hw₁'.trans (by rw [hu1', hv1'])
    exact (congrArg cB (Subtype.ext heq1)).trans (hcAB (hFF.1 hF1))
  have hc2 : restrictEdgeLabeling hF'le cB e₂ = cA ⟨s(u₂, v₂), hFF.1 hF2⟩ := by
    have heq2 : e₂.1 = s(φ u₂, φ v₂) := hw₂'.trans (by rw [hu2', hv2'])
    exact (congrArg cB (Subtype.ext heq2)).trans (hcAB (hFF.1 hF2))
  have heqA := hrc ⟨s(u₁, v₁), F.mem_edgeSet.mpr hF1⟩ ⟨s(u₂, v₂), F.mem_edgeSet.mpr hF2⟩
    ⟨u₁, Sym2.mem_mk_left _ _, u₂, Sym2.mem_mk_left _ _, hrF⟩
    (hc1.symm.trans (hceq.trans hc2))
  have hsval : s(u₁, v₁) = s(u₂, v₂) := congrArg Subtype.val heqA
  have hsB : s(φ u₁, φ v₁) = s(φ u₂, φ v₂) := by
    rcases Sym2.eq_iff.mp hsval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have he₁_eq : e₁.1 = s(φ u₁, φ v₁) := hw₁'.trans (by rw [hu1', hv1'])
  have he₂_eq : e₂.1 = s(φ u₂, φ v₂) := hw₂'.trans (by rw [hu2', hv2'])
  exact Subtype.ext (he₁_eq.trans (hsB.trans he₂_eq.symm))

private lemma hasRainbowComponentFFactor_congr {V W κ : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {cG : G.EdgeLabeling κ} {cH : H.EdgeLabeling κ}
    (hc : ∀ {u v} (h : G.Adj u v), cH ⟨s(e u, e v), (e.map_adj_iff).mpr h⟩ = cG ⟨s(u, v), h⟩)
    {fG : V → ℕ} {fH : W → ℕ} (hf : ∀ u, fH (e u) = fG u) :
    HasRainbowComponentFFactor H cH fH ↔ HasRainbowComponentFFactor G cG fG := by
  refine ⟨hasRainbowComponentFFactor_map e.symm (fun {w₁ w₂} hw ↦ ?_) (fun w ↦ ?_),
    hasRainbowComponentFFactor_map e hc hf⟩
  · have h' : G.Adj (e.symm w₁) (e.symm w₂) := (e.symm.map_adj_iff).mpr hw
    have hcb := hc h'
    have hs1 : s(e (e.symm w₁), e (e.symm w₂)) = s(w₁, w₂) := by simp
    exact ((congrArg cH (Subtype.ext hs1)).symm.trans hcb).symm
  · simpa [e.apply_symm_apply] using (hf (e.symm w)).symm

private def ghNumVerts (r : ℕ) (H : FinHypergraph3) : ℕ :=
  H.1 * (r + 1) * (r + 1) + finNumEdges H

private lemma ghFlat_c_lt {r n m : ℕ} (x : Fin n) (i : Fin (r + 1)) :
    x.1 * (r + 1) + i.1 < n * (r + 1) * (r + 1) + m := by
  have h1 : x.1 * (r + 1) + i.1 < n * (r + 1) := by
    calc x.1 * (r + 1) + i.1 < x.1 * (r + 1) + (r + 1) := Nat.add_lt_add_left i.2 _
      _ = (x.1 + 1) * (r + 1) := by rw [Nat.add_one_mul]
      _ ≤ n * (r + 1) := Nat.mul_le_mul_right _ x.2
  have h2 : n * (r + 1) ≤ n * (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

private lemma ghFlat_q_lt {r n m : ℕ} (x : Fin n) (i : Fin (r + 1)) (a : Fin r) :
    n * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 < n * (r + 1) * (r + 1) + m := by
  have h1 : x.1 * (r + 1) + i.1 < n * (r + 1) := by
    calc x.1 * (r + 1) + i.1 < x.1 * (r + 1) + (r + 1) := Nat.add_lt_add_left i.2 _
      _ = (x.1 + 1) * (r + 1) := by rw [Nat.add_one_mul]
      _ ≤ n * (r + 1) := Nat.mul_le_mul_right _ x.2
  have h2 : (x.1 * (r + 1) + i.1) * r + a.1 < n * (r + 1) * r := by
    calc (x.1 * (r + 1) + i.1) * r + a.1 < (x.1 * (r + 1) + i.1) * r + r :=
        Nat.add_lt_add_left a.2 _
      _ = (x.1 * (r + 1) + i.1 + 1) * r := by rw [Nat.add_one_mul]
      _ ≤ n * (r + 1) * r := Nat.mul_le_mul_right _ h1
  have hmul : n * (r + 1) * (r + 1) = n * (r + 1) + n * (r + 1) * r := by ring
  omega

private lemma ghFlat_e_lt {r : ℕ} (H : FinHypergraph3) (e : H.2.edges) :
    H.1 * (r + 1) * (r + 1) + ((finEdgeEquiv H).symm e).1 <
      H.1 * (r + 1) * (r + 1) + finNumEdges H := by
  have he := ((finEdgeEquiv H).symm e).2
  have hcard := finNumEdges_eq_card H
  omega

private def ghFlattenEquiv (r : ℕ) (H : FinHypergraph3) :
    GHVert (Fin H.1) r H.2 ≃ Fin (ghNumVerts r H) where
  toFun
    | .central x i => ⟨x.1 * (r + 1) + i.1, ghFlat_c_lt x i⟩
    | .cliqueQ x i a => ⟨H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1, ghFlat_q_lt x i a⟩
    | .edgeVert e => ⟨H.1 * (r + 1) * (r + 1) + ((finEdgeEquiv H).symm e).1, ghFlat_e_lt H e⟩
  invFun idx :=
    if h1 : idx.1 < H.1 * (r + 1) then
      have hn : 0 < H.1 := by
        by_contra h0; have : H.1 = 0 := by omega
        rw [this] at h1; simp at h1
      .central ⟨idx.1 / (r + 1), (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1⟩
        ⟨idx.1 % (r + 1), Nat.mod_lt _ (by positivity)⟩
    else if h2 : idx.1 < H.1 * (r + 1) * (r + 1) then
      have hmul : H.1 * (r + 1) * (r + 1) = H.1 * (r + 1) + H.1 * (r + 1) * r := by ring
      have hq : idx.1 - H.1 * (r + 1) < H.1 * (r + 1) * r := by omega
      have hr : 0 < r := by
        by_contra h0; have he0 : r = 0 := by omega
        simp only [he0, Nat.mul_zero] at hq; omega
      have hq2 : (idx.1 - H.1 * (r + 1)) / r < H.1 * (r + 1) :=
        (Nat.div_lt_iff_lt_mul hr).mpr hq
      .cliqueQ ⟨((idx.1 - H.1 * (r + 1)) / r) / (r + 1),
          (Nat.div_lt_iff_lt_mul (by positivity)).mpr hq2⟩
        ⟨((idx.1 - H.1 * (r + 1)) / r) % (r + 1), Nat.mod_lt _ (by positivity)⟩
        ⟨(idx.1 - H.1 * (r + 1)) % r, Nat.mod_lt _ hr⟩
    else
      have he : idx.1 - H.1 * (r + 1) * (r + 1) < #H.2.edges := by
        have hlt := idx.2; dsimp only [ghNumVerts] at hlt; rw [← finNumEdges_eq_card H]; omega
      .edgeVert (finEdgeEquiv H ⟨idx.1 - H.1 * (r + 1) * (r + 1), he⟩)
  left_inv u := by
    cases u with
    | central x i =>
      have h1 : x.1 * (r + 1) + i.1 < H.1 * (r + 1) := by
        calc x.1 * (r + 1) + i.1 < x.1 * (r + 1) + (r + 1) := Nat.add_lt_add_left i.2 _
          _ = (x.1 + 1) * (r + 1) := by rw [Nat.add_one_mul]
          _ ≤ H.1 * (r + 1) := Nat.mul_le_mul_right _ x.2
      simp only [h1, ↓reduceDIte]
      congr 1 <;> [apply Fin.ext; apply Fin.ext] <;> dsimp only
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt i.2,
          Nat.zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    | cliqueQ x i a =>
      have h1 : ¬ (H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 < H.1 * (r + 1)) := by omega
      have h2 : H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 < H.1 * (r + 1) * (r + 1) := by
        have hlt := ghFlat_q_lt (m := 0) x i a; omega
      have hr : 0 < r := Nat.zero_lt_of_lt a.2
      have hsub : H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 - H.1 * (r + 1) =
          (x.1 * (r + 1) + i.1) * r + a.1 := by omega
      have hdiv1 : ((x.1 * (r + 1) + i.1) * r + a.1) / r = x.1 * (r + 1) + i.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt a.2, Nat.zero_add]
      have hmod1 : ((x.1 * (r + 1) + i.1) * r + a.1) % r = a.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      simp only [h1, ↓reduceDIte, h2, hsub, hdiv1, hmod1]
      congr 1
      · apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt i.2,
          Nat.zero_add]
      · apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    | edgeVert e =>
      have hmul : H.1 * (r + 1) ≤ H.1 * (r + 1) * (r + 1) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have h1 : ¬ (H.1 * (r + 1) * (r + 1) + ((finEdgeEquiv H).symm e).1 < H.1 * (r + 1)) := by
        omega
      have h2 : ¬ (H.1 * (r + 1) * (r + 1) + ((finEdgeEquiv H).symm e).1 <
          H.1 * (r + 1) * (r + 1)) := by omega
      simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
  right_inv idx := by
    by_cases h1 : idx.1 < H.1 * (r + 1)
    · simp only [h1, ↓reduceDIte]; apply Fin.ext; dsimp only
      rw [Nat.mul_comm (idx.1 / (r + 1)) (r + 1), Nat.div_add_mod]
    · by_cases h2 : idx.1 < H.1 * (r + 1) * (r + 1)
      · have hmul : H.1 * (r + 1) * (r + 1) = H.1 * (r + 1) + H.1 * (r + 1) * r := by ring
        have hq : idx.1 - H.1 * (r + 1) < H.1 * (r + 1) * r := by omega
        have hr : 0 < r := by
          by_contra h0; have he0 : r = 0 := by omega
          simp only [he0, Nat.mul_zero] at hq; omega
        simp only [h1, ↓reduceDIte, h2]; apply Fin.ext; dsimp only
        have hdm1 : ((idx.1 - H.1 * (r + 1)) / r) / (r + 1) * (r + 1) +
            ((idx.1 - H.1 * (r + 1)) / r) % (r + 1) = (idx.1 - H.1 * (r + 1)) / r := by
          rw [Nat.mul_comm _ (r + 1), Nat.div_add_mod]
        have hdm2 : ((idx.1 - H.1 * (r + 1)) / r) * r + (idx.1 - H.1 * (r + 1)) % r =
            idx.1 - H.1 * (r + 1) := by
          rw [Nat.mul_comm _ r, Nat.div_add_mod]
        have hsub : H.1 * (r + 1) ≤ idx.1 := le_of_not_gt h1
        rw [hdm1]
        calc H.1 * (r + 1) + (idx.1 - H.1 * (r + 1)) / r * r + (idx.1 - H.1 * (r + 1)) % r
            = H.1 * (r + 1) + ((idx.1 - H.1 * (r + 1)) / r * r +
                (idx.1 - H.1 * (r + 1)) % r) := by ring
          _ = H.1 * (r + 1) + (idx.1 - H.1 * (r + 1)) := by rw [hdm2]
          _ = idx.1 := Nat.add_sub_cancel' hsub
      · simp only [h1, ↓reduceDIte, h2, Equiv.symm_apply_apply]; apply Fin.ext; dsimp only; omega

private def ghFlattenGraph (r : ℕ) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = r + 1) : SimpleGraph (Fin (ghNumVerts r H)) :=
  (ghGraph r H.2 (finIncOrd H hreg)).map (ghFlattenEquiv r H).toEmbedding

private def ghFlattenColoring (r : ℕ) (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = r + 1) :
    (ghFlattenGraph r hreg).EdgeLabeling (Fin ((r + 1).choose 2)) :=
  fun ed ↦ ghColoring r hr H.2 (finIncOrd H hreg) ⟨Sym2.map (ghFlattenEquiv r H).symm ed.1, by
    rcases ed with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      obtain ⟨a, b, hab, rfl, rfl⟩ :=
        (SimpleGraph.map_adj ..).mp ((ghFlattenGraph r hreg).mem_edgeSet.mp hs)
      simpa [Equiv.symm_apply_apply] using (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr hab⟩

private def ghFlattenIso (r : ℕ) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = r + 1) :
    ghGraph r H.2 (finIncOrd H hreg) ≃g ghFlattenGraph r hreg where
  toEquiv := ghFlattenEquiv r H
  map_rel_iff' {u v} := by
    change ((ghGraph r H.2 (finIncOrd H hreg)).map (ghFlattenEquiv r H).toEmbedding).Adj
      (ghFlattenEquiv r H u) (ghFlattenEquiv r H v) ↔ _
    constructor
    · intro h
      obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj ..).mp h
      rw [(ghFlattenEquiv r H).injective ha, (ghFlattenEquiv r H).injective hb] at hab
      exact hab
    · intro h; exact (SimpleGraph.map_adj ..).mpr ⟨u, v, h, rfl, rfl⟩

private def botEdgeColoring : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0) :=
  fun e ↦ False.elim (by simpa using e.2)

/-- Computable `Fin`-indexed gadget graph $G_H^c$ (`main.tex:795-825`) used for Theorem 4
and the `d ≥ 3` reduction in Theorem 5; non-`(r + 1)`-regular inputs map to the isolated
`1`-vertex graph (which admits no `r`-factor for `r ≥ 2`). -/
noncomputable def finHypergraphToGHGraph (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3) :
    FinEdgeColoredGraph :=
  if hreg : ∀ x : Fin H.1, H.2.degree x = r + 1 then
    ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩
  else
    ⟨1, 0, ⊥, botEdgeColoring⟩

lemma not_hasRainbowComponentFFactor_bot {r : ℕ} (hr : 2 ≤ r)
    (c : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0)) :
    ¬ HasRainbowComponentFFactor (⊥ : SimpleGraph (Fin 1)) c (fun _ ↦ r) := by
  rw [hasRainbowComponentFFactor_def]
  rintro ⟨F, hF⟩
  rw [isRainbowComponentFFactor_def] at hF
  rcases hF with ⟨hFF, _⟩
  have hFbot : F = ⊥ := le_bot_iff.mp hFF.1
  have hdeg := (isFFactor_iff.mp hFF).2 0
  rw [hFbot, SimpleGraph.neighborSet_bot, Set.ncard_empty] at hdeg
  omega

lemma not_hasDistanceColoredFFactor_bot {d r : ℕ} (hr : 2 ≤ r)
    (c : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0)) :
    ¬ HasDistanceColoredFFactor (⊥ : SimpleGraph (Fin 1)) d c (fun _ ↦ r) := by
  rw [hasDistanceColoredFFactor_def]
  rintro ⟨F, hF⟩
  rw [isDistanceColoredFFactor_def] at hF
  rcases hF with ⟨hFF, _⟩
  have hFbot : F = ⊥ := le_bot_iff.mp hFF.1
  have hdeg := (isFFactor_iff.mp hFF).2 0
  rw [hFbot, SimpleGraph.neighborSet_bot, Set.ncard_empty] at hdeg
  omega

/-- Bidirectional correctness of `finHypergraphToGHGraph` (`main.tex:849-886`): for `2 ≤ r`,
`finHypergraphToGHGraph r hr H` has a rainbow component `r`-factor iff `H` is `(r + 1)`-regular
and admits a `1`-in-`3`-colouring. -/
theorem finHypergraphToGHGraph_mem_iff {r : ℕ} (hr : 2 ≤ r) (H : FinHypergraph3) :
    finHypergraphToGHGraph r hr H ∈ rainbowComponentRFactorLanguage r ↔
      H ∈ kRegularHypergraphOneInThreeLanguage (r + 1) := by
  rw [mem_rainbowComponentRFactorLanguage_iff, mem_kRegularHypergraphOneInThreeLanguage_iff]
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = r + 1
  · have hEq : finHypergraphToGHGraph r hr H =
        ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩ :=
      dite_eq_left hreg
    rw [hEq]; dsimp only
    rw [and_iff_right hreg]
    have hcol : ∀ {u v : GHVert (Fin H.1) r H.2}
        (h : (ghGraph r H.2 (finIncOrd H hreg)).Adj u v),
        ghFlattenColoring r hr hreg ⟨s(ghFlattenIso r hreg u, ghFlattenIso r hreg v),
          ((ghFlattenIso r hreg).map_adj_iff).mpr h⟩ =
          ghColoring r hr H.2 (finIncOrd H hreg) ⟨s(u, v), h⟩ := fun {u v} h ↦ by
      change ghColoring r hr H.2 (finIncOrd H hreg)
        ⟨Sym2.map (ghFlattenEquiv r H).symm s(ghFlattenEquiv r H u, ghFlattenEquiv r H v), _⟩ = _
      congr 1; apply Subtype.ext; simp [(ghFlattenEquiv r H).symm_apply_apply]
    exact (hasRainbowComponentFFactor_congr (ghFlattenIso r hreg) hcol (fun _ ↦ rfl)).trans
      (hasRainbowComponentFFactor_ghGraph_iff hr H.2 (finIncOrd H hreg))
  · have hEq : finHypergraphToGHGraph r hr H = ⟨1, 0, ⊥, botEdgeColoring⟩ :=
      dite_eq_right hreg
    rw [hEq]
    exact iff_of_false (not_hasRainbowComponentFFactor_bot hr _) (fun h ↦ hreg h.1)

/-- For `(r + 1)`-regular `H`, `finHypergraphToGHGraph r hr H` is isomorphic to
`ghGraph r H.2 (finIncOrd H hreg)` via an isomorphism preserving colour equality of edges. -/
theorem finHypergraphToGHGraph_exists_iso {r : ℕ} (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ∀ x : Fin H.1, H.2.degree x = r + 1) :
    ∃ (e : ghGraph r H.2 (finIncOrd H hreg) ≃g (finHypergraphToGHGraph r hr H).2.2.1),
      ∀ {u₁ v₁ u₂ v₂ : GHVert (Fin H.1) r H.2}
        (h₁ : (ghGraph r H.2 (finIncOrd H hreg)).Adj u₁ v₁)
        (h₂ : (ghGraph r H.2 (finIncOrd H hreg)).Adj u₂ v₂),
        ((finHypergraphToGHGraph r hr H).2.2.2
            ⟨s(e u₁, e v₁),
              (finHypergraphToGHGraph r hr H).2.2.1.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₁)⟩ =
            (finHypergraphToGHGraph r hr H).2.2.2
              ⟨s(e u₂, e v₂),
                (finHypergraphToGHGraph r hr H).2.2.1.mem_edgeSet.mpr ((e.map_adj_iff).mpr h₂)⟩ ↔
          ghColoring r hr H.2 (finIncOrd H hreg)
              ⟨s(u₁, v₁), (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr h₁⟩ =
            ghColoring r hr H.2 (finIncOrd H hreg)
              ⟨s(u₂, v₂), (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr h₂⟩) := by
  have hEq : finHypergraphToGHGraph r hr H =
      ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩ :=
    dite_eq_left hreg
  have hcol : ∀ {u v : GHVert (Fin H.1) r H.2}
      (h : (ghGraph r H.2 (finIncOrd H hreg)).Adj u v),
      ghFlattenColoring r hr hreg ⟨s(ghFlattenIso r hreg u, ghFlattenIso r hreg v),
        (ghFlattenGraph r hreg).mem_edgeSet.mpr (((ghFlattenIso r hreg).map_adj_iff).mpr h)⟩ =
        ghColoring r hr H.2 (finIncOrd H hreg)
          ⟨s(u, v), (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr h⟩ := fun {u v} h ↦ by
    change ghColoring r hr H.2 (finIncOrd H hreg)
      ⟨Sym2.map (ghFlattenEquiv r H).symm s(ghFlattenEquiv r H u, ghFlattenEquiv r H v), _⟩ = _
    congr 1; apply Subtype.ext; simp [(ghFlattenEquiv r H).symm_apply_apply]
  rw [hEq]; dsimp only
  refine ⟨ghFlattenIso r hreg, fun h₁ h₂ ↦ ?_⟩
  rw [hcol h₁, hcol h₂]

/-- For non-`(r + 1)`-regular `H`, `finHypergraphToGHGraph r hr H` has empty `1`-vertex graph
`⊥ : SimpleGraph (Fin 1)` and empty colour palette `Fin 0`. -/
theorem finHypergraphToGHGraph_eq_bot_of_not_reg {r : ℕ} (hr : 2 ≤ r) {H : FinHypergraph3}
    (hreg : ¬ ∀ x : Fin H.1, H.2.degree x = r + 1) :
    ∃ c : (⊥ : SimpleGraph (Fin 1)).EdgeLabeling (Fin 0),
      finHypergraphToGHGraph r hr H = ⟨1, 0, ⊥, c⟩ :=
  ⟨botEdgeColoring, dite_eq_right hreg⟩

private def ghPairCode (r i j : ℕ) : ℕ :=
  if h : i < r + 1 ∧ j < r + 1 ∧ i ≠ j then
    (pairColor ⟨i, h.1⟩ ⟨j, h.2.1⟩ (fun heq ↦ h.2.2 (congrArg Fin.val heq))).1 + 1
  else 0

private lemma poly_ghPairCode {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (r : ℕ) {fi fj : α → ℕ}
    (hi : ComputableInPolyTime ea unaryUnit fi)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ghPairCode r (fi x) (fj x)) := by
  refine (computableInPolyTime_bounded2 (r + 1) (r + 1) (ghPairCode r) hi hj).of_eq fun x ↦ ?_
  by_cases h : fi x < r + 1 ∧ fj x < r + 1
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, ghPairCode, dite_eq_right (fun h' ↦ h ⟨h'.1, h'.2.1⟩)]

private noncomputable def ghEdgeCode (r : ℕ) (H : FinHypergraph3) (u v : ℕ) : ℕ :=
  let n := H.1
  let qOff := n * (r + 1)
  let eOff := n * (r + 1) * (r + 1)
  let tot := eOff + finNumEdges H
  if !isKRegular3 (r + 1) H || !(decide (u < tot) && decide (v < tot)) then 0
  else if u < qOff ∧ v < qOff then
    let x₁ := u / (r + 1); let i₁ := u % (r + 1)
    let x₂ := v / (r + 1); let i₂ := v % (r + 1)
    if x₁ = x₂ ∧ i₁ ≠ i₂ then ghPairCode r i₁ i₂ else 0
  else if qOff ≤ u ∧ u < eOff ∧ qOff ≤ v ∧ v < eOff then
    let qu := u - qOff; let qv := v - qOff
    let x₁ := (qu / r) / (r + 1); let i₁ := (qu / r) % (r + 1); let a₁ := qu % r
    let x₂ := (qv / r) / (r + 1); let i₂ := (qv / r) % (r + 1); let a₂ := qv % r
    if x₁ = x₂ ∧ i₁ = i₂ ∧ a₁ ≠ a₂ then ghPairCode r a₁ a₂ else 0
  else if u < qOff ∧ qOff ≤ v ∧ v < eOff then
    let x₁ := u / (r + 1); let i₁ := u % (r + 1)
    let qv := v - qOff
    let x₂ := (qv / r) / (r + 1); let i₂ := (qv / r) % (r + 1); let a₂ := qv % r
    if x₁ = x₂ ∧ i₁ = i₂ then r.choose 2 + a₂ + 1 else 0
  else if qOff ≤ u ∧ u < eOff ∧ v < qOff then
    let qu := u - qOff
    let x₁ := (qu / r) / (r + 1); let i₁ := (qu / r) % (r + 1); let a₁ := qu % r
    let x₂ := v / (r + 1); let i₂ := v % (r + 1)
    if x₁ = x₂ ∧ i₁ = i₂ then r.choose 2 + a₁ + 1 else 0
  else if qOff ≤ u ∧ u < eOff ∧ eOff ≤ v then
    let qu := u - qOff
    let x₁ := (qu / r) / (r + 1); let i₁ := (qu / r) % (r + 1); let a₁ := qu % r
    let eId := v - eOff
    if finIncMatch H x₁ i₁ eId then r.choose 2 + a₁ + 1 else 0
  else if eOff ≤ u ∧ qOff ≤ v ∧ v < eOff then
    let qv := v - qOff
    let x₂ := (qv / r) / (r + 1); let i₂ := (qv / r) % (r + 1); let a₂ := qv % r
    let eId := u - eOff
    if finIncMatch H x₂ i₂ eId then r.choose 2 + a₂ + 1 else 0
  else 0

private lemma poly_ghEdgeCode (r : ℕ) :
    ComputableInPolyTime
      (encodeProdList encodeFinHypergraph3 (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun q ↦ ghEdgeCode r q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeFinHypergraph3 (encodeProdList unaryUnit unaryUnit)
  have pH : ComputableInPolyTime enc encodeFinHypergraph3 (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.1) :=
    pfst
  have pu : ComputableInPolyTime enc unaryUnit (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have pv : ComputableInPolyTime enc unaryUnit (fun q : FinHypergraph3 × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have pn := pH.comp computableInPolyTime_hypergraphNumVerts
  have pm := pH.comp computableInPolyTime_finNumEdges
  have pqOff := pmul pn (pconst (r + 1))
  have peOff := pmul pqOff (pconst (r + 1))
  have ptot := padd peOff pm
  have hreg := pH.comp (computableInPolyTime_isKRegular3 (r + 1))
  have htop := hreg.not.or ((plt pu ptot).and (plt pv ptot)).not
  have ux₁ := pdiv pu (pconst (r + 1)); have ui₁ := pmod pu (pconst (r + 1))
  have vx₂ := pdiv pv (pconst (r + 1)); have vi₂ := pmod pv (pconst (r + 1))
  have hc1 := (plt pu pqOff).and (plt pv pqOff)
  have hb1 := ComputableInPolyTime.ite ((peq ux₁ vx₂).and (peq ui₁ vi₂).not)
    (poly_ghPairCode r ui₁ vi₂) (pconst 0)
  have qu := psub pu pqOff; have qv := psub pv pqOff
  have qx₁ := pdiv (pdiv qu (pconst r)) (pconst (r + 1))
  have qi₁ := pmod (pdiv qu (pconst r)) (pconst (r + 1))
  have qa₁ := pmod qu (pconst r)
  have qx₂ := pdiv (pdiv qv (pconst r)) (pconst (r + 1))
  have qi₂ := pmod (pdiv qv (pconst r)) (pconst (r + 1))
  have qa₂ := pmod qv (pconst r)
  have hqu := (ple pqOff pu).and (plt pu peOff)
  have hqv := (ple pqOff pv).and (plt pv peOff)
  have hc2 := hqu.and hqv
  have hb2 := ComputableInPolyTime.ite ((peq qx₁ qx₂).and ((peq qi₁ qi₂).and (peq qa₁ qa₂).not))
    (poly_ghPairCode r qa₁ qa₂) (pconst 0)
  have hc3 := (plt pu pqOff).and hqv
  have hb3 := ComputableInPolyTime.ite ((peq ux₁ qx₂).and (peq ui₁ qi₂))
    (padd (padd (pconst (r.choose 2)) qa₂) (pconst 1)) (pconst 0)
  have hc4 := hqu.and (plt pv pqOff)
  have hb4 := ComputableInPolyTime.ite ((peq qx₁ vx₂).and (peq qi₁ vi₂))
    (padd (padd (pconst (r.choose 2)) qa₁) (pconst 1)) (pconst 0)
  have hc5 := hqu.and (ple peOff pv)
  have hm5 := (pH.prodMk (qx₁.prodMk (qi₁.prodMk (psub pv peOff)))).comp
    computableInPolyTime_finIncMatch
  have hb5 := ComputableInPolyTime.ite hm5
    (padd (padd (pconst (r.choose 2)) qa₁) (pconst 1)) (pconst 0)
  have hc6 := (ple peOff pu).and hqv
  have hm6 := (pH.prodMk (qx₂.prodMk (qi₂.prodMk (psub pu peOff)))).comp
    computableInPolyTime_finIncMatch
  have hb6 := ComputableInPolyTime.ite hm6
    (padd (padd (pconst (r.choose 2)) qa₂) (pconst 1)) (pconst 0)
  refine (ComputableInPolyTime.ite htop (pconst 0)
    (ComputableInPolyTime.ite hc1 hb1
      (ComputableInPolyTime.ite hc2 hb2
        (ComputableInPolyTime.ite hc3 hb3
          (ComputableInPolyTime.ite hc4 hb4
            (ComputableInPolyTime.ite hc5 hb5
              (ComputableInPolyTime.ite hc6 hb6 (pconst 0)))))))).of_eq fun ⟨H, u, v⟩ ↦ ?_
  dsimp only [ghEdgeCode]
  simp only [hypergraphNumVerts_def, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc, Bool.not_eq_true', decide_eq_false_iff_not]

private lemma ghFlat_c_coords {r : ℕ} {H : FinHypergraph3} (x : Fin H.1) (i : Fin (r + 1)) :
    let u := (ghFlattenEquiv r H (.central x i)).1
    u < H.1 * (r + 1) ∧ u / (r + 1) = x.1 ∧ u % (r + 1) = i.1 := by
  have hu : (ghFlattenEquiv r H (.central x i)).1 = x.1 * (r + 1) + i.1 := rfl
  rw [hu]
  refine ⟨?_, ?_, ?_⟩
  · calc x.1 * (r + 1) + i.1 < x.1 * (r + 1) + (r + 1) := Nat.add_lt_add_left i.2 _
      _ = (x.1 + 1) * (r + 1) := by rw [Nat.add_one_mul]
      _ ≤ H.1 * (r + 1) := Nat.mul_le_mul_right _ x.2
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt i.2,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma ghFlat_q_coords {r : ℕ} {H : FinHypergraph3}
    (x : Fin H.1) (i : Fin (r + 1)) (a : Fin r) :
    let u := (ghFlattenEquiv r H (.cliqueQ x i a)).1
    let q := u - H.1 * (r + 1)
    H.1 * (r + 1) ≤ u ∧ u < H.1 * (r + 1) * (r + 1) ∧
      (q / r) / (r + 1) = x.1 ∧ (q / r) % (r + 1) = i.1 ∧ q % r = a.1 := by
  have hr : 0 < r := Nat.zero_lt_of_lt a.2
  have hu : (ghFlattenEquiv r H (.cliqueQ x i a)).1 =
      H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 := rfl
  rw [hu]
  have hsub : H.1 * (r + 1) + (x.1 * (r + 1) + i.1) * r + a.1 - H.1 * (r + 1) =
      (x.1 * (r + 1) + i.1) * r + a.1 := by omega
  have hdiv : ((x.1 * (r + 1) + i.1) * r + a.1) / r = x.1 * (r + 1) + i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt a.2, Nat.zero_add]
  have hmod : ((x.1 * (r + 1) + i.1) * r + a.1) % r = a.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · have hlt := ghFlat_q_lt (m := 0) x i a; omega
  · rw [hsub, hdiv, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt i.2,
      Nat.zero_add]
  · rw [hsub, hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  · rw [hsub, hmod]

private lemma ghFlat_e_coords {r : ℕ} {H : FinHypergraph3} (e : H.2.edges) :
    let u := (ghFlattenEquiv r H (.edgeVert e)).1
    H.1 * (r + 1) * (r + 1) ≤ u ∧ H.1 * (r + 1) ≤ u ∧
      u - H.1 * (r + 1) * (r + 1) = ((finEdgeEquiv H).symm e).1 := by
  have hu : (ghFlattenEquiv r H (.edgeVert e)).1 =
      H.1 * (r + 1) * (r + 1) + ((finEdgeEquiv H).symm e).1 := rfl
  rw [hu]
  have hmul : H.1 * (r + 1) ≤ H.1 * (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨by omega, by omega, by omega⟩

private lemma ghEdgeCode_flatten (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3)
    (hreg : ∀ x : Fin H.1, H.2.degree x = r + 1) (u₀ v₀ : GHVert (Fin H.1) r H.2) :
    edgeCode (ghNumVerts r H) ((r + 1).choose 2) (ghFlattenGraph r hreg)
      (ghFlattenColoring r hr hreg) (ghFlattenEquiv r H u₀) (ghFlattenEquiv r H v₀) =
      ghEdgeCode r H (ghFlattenEquiv r H u₀).1 (ghFlattenEquiv r H v₀).1 := by
  have hregB : isKRegular3 (r + 1) H = true := (isKRegular3_eq_true_iff (r + 1) H).mpr hreg
  have hu_tot : (ghFlattenEquiv r H u₀).1 < H.1 * (r + 1) * (r + 1) + finNumEdges H :=
    (ghFlattenEquiv r H u₀).2
  have hv_tot : (ghFlattenEquiv r H v₀).1 < H.1 * (r + 1) * (r + 1) + finNumEdges H :=
    (ghFlattenEquiv r H v₀).2
  have htopF : (!isKRegular3 (r + 1) H ||
      !(decide ((ghFlattenEquiv r H u₀).1 < H.1 * (r + 1) * (r + 1) + finNumEdges H) &&
        decide ((ghFlattenEquiv r H v₀).1 < H.1 * (r + 1) * (r + 1) + finNumEdges H))) =
      false := by simp [hregB, hu_tot, hv_tot]
  have hedge_pos : ∀ (h : (ghGraph r H.2 (finIncOrd H hreg)).Adj u₀ v₀),
      edgeCode (ghNumVerts r H) ((r + 1).choose 2) (ghFlattenGraph r hreg)
        (ghFlattenColoring r hr hreg) (ghFlattenEquiv r H u₀) (ghFlattenEquiv r H v₀) =
        (ghColoring r hr H.2 (finIncOrd H hreg)
          ⟨s(u₀, v₀), (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr h⟩).1 + 1 := fun h ↦ by
    have hadj' : (ghFlattenGraph r hreg).Adj (ghFlattenEquiv r H u₀)
        (ghFlattenEquiv r H v₀) := ((ghFlattenIso r hreg).map_adj_iff).mpr h
    rw [edgeCode_eq_add_one _ hadj']
    change (ghColoring r hr H.2 (finIncOrd H hreg) ⟨Sym2.map (ghFlattenEquiv r H).symm
      s(ghFlattenEquiv r H u₀, ghFlattenEquiv r H v₀), _⟩).1 + 1 = _
    refine congrArg (fun e ↦ (ghColoring r hr H.2 (finIncOrd H hreg) e).1 + 1) (Subtype.ext ?_)
    simp [(ghFlattenEquiv r H).symm_apply_apply]
  have hedge_zero : ∀ (h : ¬ (ghGraph r H.2 (finIncOrd H hreg)).Adj u₀ v₀),
      edgeCode (ghNumVerts r H) ((r + 1).choose 2) (ghFlattenGraph r hreg)
        (ghFlattenColoring r hr hreg) (ghFlattenEquiv r H u₀) (ghFlattenEquiv r H v₀) = 0 :=
    fun h ↦ edgeCode_eq_zero _ fun h' ↦ h (((ghFlattenIso r hreg).map_adj_iff).mp h')
  have hpair_pos : ∀ {a b : Fin (r + 1)} (hab : a ≠ b),
      ghPairCode r a.1 b.1 = (pairColor a b hab).1 + 1 := fun {a b} hab ↦ by
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    rw [ghPairCode, dite_eq_left ⟨a.2, b.2, hne⟩]
  have hpair_ext : ∀ {a₁ a₂ b₁ b₂ : Fin (r + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂), pairColor a₁ b₁ h₁ = pairColor a₂ b₂ h₂ := by
    rintro a _ b _ rfl rfl _ _; rfl
  have hpair_cast : ∀ {a b : Fin r} (hab : a ≠ b),
      ghPairCode r a.1 b.1 =
        (pairColor a.castSucc b.castSucc (by simpa using hab)).1 + 1 := fun {a b} hab ↦ by
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    rw [ghPairCode, dite_eq_left ⟨by omega, by omega, hne⟩]
    exact congrArg (fun c ↦ c.1 + 1) (hpair_ext (Fin.ext rfl) (Fin.ext rfl) _ _)
  cases u₀ <;> cases v₀
  · rename_i x₁ i₁ x₂ i₂
    obtain ⟨hc1, hx1, hi1⟩ := ghFlat_c_coords (r := r) x₁ i₁
    obtain ⟨hc2, hx2, hi2⟩ := ghFlat_c_coords (r := r) x₂ i₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true, ite_eq_left ⟨hc1, hc2⟩]
    dsimp only
    rw [hx1, hx2, hi1, hi2]
    by_cases hadj : x₁ = x₂ ∧ i₁ ≠ i₂
    · rw [hedge_pos ((ghGraph_adj_central_central x₁ x₂ i₁ i₂).mpr hadj)]
      rcases hadj with ⟨rfl, hne⟩
      rw [ghColoring_central_central hr x₁ hne,
        ite_eq_left ⟨rfl, fun h ↦ hne (Fin.ext h)⟩, hpair_pos hne]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_central_central x₁ x₂ i₁ i₂).mp h)),
        ite_eq_right (fun ⟨h1, h2⟩ ↦ hadj ⟨Fin.ext h1, fun h ↦ h2 (congrArg Fin.val h)⟩)]
  · rename_i x₁ i₁ x₂ i₂ a₂
    obtain ⟨hc1, hx1, hi1⟩ := ghFlat_c_coords (r := r) x₁ i₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := ghFlat_q_coords x₂ i₂ a₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_left ⟨hc1, hq2l, hq2u⟩]
    dsimp only
    rw [hx1, hx2, hi1, hi2, ha2]
    by_cases hadj : x₁ = x₂ ∧ i₁ = i₂
    · rw [hedge_pos ((ghGraph_adj_central_cliqueQ x₁ x₂ i₁ i₂ a₂).mpr hadj)]
      rcases hadj with ⟨rfl, rfl⟩
      rw [ghColoring_central_cliqueQ hr x₁ i₁ a₂, pairColor_castSucc_last, ite_eq_left ⟨rfl, rfl⟩]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_central_cliqueQ x₁ x₂ i₁ i₂ a₂).mp h)),
        ite_eq_right (fun ⟨h1, h2⟩ ↦ hadj ⟨Fin.ext h1, Fin.ext h2⟩)]
  · rename_i x₁ i₁ e₂
    obtain ⟨hc1, _, _⟩ := ghFlat_c_coords (r := r) x₁ i₁
    obtain ⟨he2l, _, _⟩ := ghFlat_e_coords (r := r) e₂
    rw [hedge_zero (ghGraph_not_adj_central_edgeVert x₁ i₁ e₂), ghEdgeCode, htopF]
    simp [hc1, he2l, show ¬ (ghFlattenEquiv r H (.edgeVert e₂)).1 < H.1 * (r + 1) by omega,
      show ¬ (ghFlattenEquiv r H (.edgeVert e₂)).1 < H.1 * (r + 1) * (r + 1) by omega,
      show ¬ H.1 * (r + 1) ≤ (ghFlattenEquiv r H (.central x₁ i₁)).1 by omega]
  · rename_i x₁ i₁ a₁ x₂ i₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := ghFlat_q_coords x₁ i₁ a₁
    obtain ⟨hc2, hx2, hi2⟩ := ghFlat_c_coords (r := r) x₂ i₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨hq1l, hq1u, hc2⟩]
    dsimp only
    rw [hx1, hx2, hi1, hi2, ha1]
    by_cases hadj : x₁ = x₂ ∧ i₁ = i₂
    · rw [hedge_pos ((ghGraph_adj_cliqueQ_central x₁ x₂ i₁ i₂ a₁).mpr hadj)]
      rcases hadj with ⟨rfl, rfl⟩
      have hsym : s((GHVert.cliqueQ x₁ i₁ a₁ : GHVert (Fin H.1) r H.2),
          GHVert.central x₁ i₁) =
          s(GHVert.central x₁ i₁, GHVert.cliqueQ x₁ i₁ a₁) := Sym2.eq_swap
      have hc : ghColoring r hr H.2 (finIncOrd H hreg)
          ⟨s(.cliqueQ x₁ i₁ a₁, .central x₁ i₁),
            (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr
              ((ghGraph_adj_cliqueQ_central x₁ x₁ i₁ i₁ a₁).mpr ⟨rfl, rfl⟩)⟩ =
          ghColoring r hr H.2 (finIncOrd H hreg)
            ⟨s(.central x₁ i₁, .cliqueQ x₁ i₁ a₁),
              (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr
                ((ghGraph_adj_central_cliqueQ x₁ x₁ i₁ i₁ a₁).mpr ⟨rfl, rfl⟩)⟩ :=
        congrArg (ghColoring r hr H.2 (finIncOrd H hreg)) (Subtype.ext hsym)
      rw [hc, ghColoring_central_cliqueQ hr x₁ i₁ a₁, pairColor_castSucc_last,
        ite_eq_left ⟨rfl, rfl⟩]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_cliqueQ_central x₁ x₂ i₁ i₂ a₁).mp h)),
        ite_eq_right (fun ⟨h1, h2⟩ ↦ hadj ⟨Fin.ext h1, Fin.ext h2⟩)]
  · rename_i x₁ i₁ a₁ x₂ i₂ a₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := ghFlat_q_coords x₁ i₁ a₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := ghFlat_q_coords x₂ i₂ a₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨hq1l, hq1u, hq2l, hq2u⟩]
    dsimp only
    rw [hx1, hx2, hi1, hi2, ha1, ha2]
    by_cases hadj : x₁ = x₂ ∧ i₁ = i₂ ∧ a₁ ≠ a₂
    · rw [hedge_pos ((ghGraph_adj_cliqueQ_cliqueQ x₁ x₂ i₁ i₂ a₁ a₂).mpr hadj)]
      rcases hadj with ⟨rfl, rfl, hab⟩
      rw [ghColoring_cliqueQ_cliqueQ hr x₁ i₁ hab,
        ite_eq_left ⟨rfl, rfl, fun h ↦ hab (Fin.ext h)⟩, hpair_cast hab]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_cliqueQ_cliqueQ x₁ x₂ i₁ i₂ a₁ a₂).mp h)),
        ite_eq_right (fun ⟨h1, h2, h3⟩ ↦
          hadj ⟨Fin.ext h1, Fin.ext h2, fun h ↦ h3 (congrArg Fin.val h)⟩)]
  · rename_i x₁ i₁ a₁ e₂
    obtain ⟨hq1l, hq1u, hx1, hi1, ha1⟩ := ghFlat_q_coords x₁ i₁ a₁
    obtain ⟨he2l, he2c, he2⟩ := ghFlat_e_coords (r := r) e₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_left ⟨hq1l, hq1u, he2l⟩]
    dsimp only
    rw [hx1, hi1, ha1, he2]
    let eId := (finEdgeEquiv H).symm e₂
    have hm_iff : finIncMatch H x₁.1 i₁.1 eId.1 = true ↔
        (finIncOrd H hreg x₁ i₁).1 = e₂.1 := by
      simpa [eId] using finIncMatch_iff H hreg x₁ i₁ eId
    by_cases hadj : (finIncOrd H hreg x₁ i₁).1 = e₂.1
    · rw [hedge_pos ((ghGraph_adj_cliqueQ_edgeVert x₁ i₁ a₁ e₂).mpr hadj)]
      have hsym : s(GHVert.cliqueQ x₁ i₁ a₁, GHVert.edgeVert e₂) =
          s(GHVert.edgeVert e₂, GHVert.cliqueQ x₁ i₁ a₁) := Sym2.eq_swap
      have hc : ghColoring r hr H.2 (finIncOrd H hreg)
          ⟨s(.cliqueQ x₁ i₁ a₁, .edgeVert e₂),
            (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr
              ((ghGraph_adj_cliqueQ_edgeVert x₁ i₁ a₁ e₂).mpr hadj)⟩ =
          ghColoring r hr H.2 (finIncOrd H hreg)
            ⟨s(.edgeVert e₂, .cliqueQ x₁ i₁ a₁),
              (ghGraph r H.2 (finIncOrd H hreg)).mem_edgeSet.mpr
                ((ghGraph_adj_edgeVert_cliqueQ e₂ x₁ i₁ a₁).mpr hadj)⟩ :=
        congrArg (ghColoring r hr H.2 (finIncOrd H hreg)) (Subtype.ext hsym)
      rw [hc, ghColoring_edgeVert_cliqueQ hr a₁, pairColor_castSucc_last,
        ite_eq_left (hm_iff.mpr hadj)]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_cliqueQ_edgeVert x₁ i₁ a₁ e₂).mp h)),
        ite_eq_right (by rw [hm_iff]; exact hadj)]
  · rename_i e₁ x₂ i₂
    obtain ⟨he1l, _, _⟩ := ghFlat_e_coords (r := r) e₁
    obtain ⟨hc2, _, _⟩ := ghFlat_c_coords (r := r) x₂ i₂
    rw [hedge_zero (ghGraph_not_adj_edgeVert_central e₁ x₂ i₂), ghEdgeCode, htopF]
    simp [he1l, hc2, show ¬ (ghFlattenEquiv r H (.edgeVert e₁)).1 < H.1 * (r + 1) by omega,
      show ¬ (ghFlattenEquiv r H (.edgeVert e₁)).1 < H.1 * (r + 1) * (r + 1) by omega,
      show ¬ H.1 * (r + 1) ≤ (ghFlattenEquiv r H (.central x₂ i₂)).1 by omega]
  · rename_i e₁ x₂ i₂ a₂
    obtain ⟨he1l, _, he1⟩ := ghFlat_e_coords (r := r) e₁
    obtain ⟨hq2l, hq2u, hx2, hi2, ha2⟩ := ghFlat_q_coords x₂ i₂ a₂
    rw [ghEdgeCode, htopF, ite_eq_right Bool.false_ne_true,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ by omega), ite_eq_left ⟨he1l, hq2l, hq2u⟩]
    dsimp only
    rw [hx2, hi2, ha2, he1]
    let eId := (finEdgeEquiv H).symm e₁
    have hm_iff : finIncMatch H x₂.1 i₂.1 eId.1 = true ↔
        (finIncOrd H hreg x₂ i₂).1 = e₁.1 := by
      simpa [eId] using finIncMatch_iff H hreg x₂ i₂ eId
    by_cases hadj : (finIncOrd H hreg x₂ i₂).1 = e₁.1
    · rw [hedge_pos ((ghGraph_adj_edgeVert_cliqueQ e₁ x₂ i₂ a₂).mpr hadj),
        ghColoring_edgeVert_cliqueQ hr a₂, pairColor_castSucc_last,
        ite_eq_left (hm_iff.mpr hadj)]
    · rw [hedge_zero (fun h ↦ hadj ((ghGraph_adj_edgeVert_cliqueQ e₁ x₂ i₂ a₂).mp h)),
        ite_eq_right (by rw [hm_iff]; exact hadj)]
  · rename_i e₁ e₂
    obtain ⟨he1l, _, _⟩ := ghFlat_e_coords (r := r) e₁
    obtain ⟨he2l, _, _⟩ := ghFlat_e_coords (r := r) e₂
    rw [hedge_zero (ghGraph_not_adj_edgeVert_edgeVert e₁ e₂), ghEdgeCode, htopF]
    simp [he1l, he2l, show ¬ (ghFlattenEquiv r H (.edgeVert e₁)).1 < H.1 * (r + 1) by omega,
      show ¬ (ghFlattenEquiv r H (.edgeVert e₂)).1 < H.1 * (r + 1) by omega,
      show ¬ (ghFlattenEquiv r H (.edgeVert e₁)).1 < H.1 * (r + 1) * (r + 1) by omega,
      show ¬ (ghFlattenEquiv r H (.edgeVert e₂)).1 < H.1 * (r + 1) * (r + 1) by omega]

private lemma ghEdgeCode_spec (r : ℕ) (hr : 2 ≤ r) (H : FinHypergraph3)
    (u v : Fin (finHypergraphToGHGraph r hr H).1) :
    edgeCode (finHypergraphToGHGraph r hr H).1 (finHypergraphToGHGraph r hr H).2.1
      (finHypergraphToGHGraph r hr H).2.2.1 (finHypergraphToGHGraph r hr H).2.2.2 u v =
      ghEdgeCode r H u.1 v.1 := by
  by_cases hreg : ∀ x : Fin H.1, H.2.degree x = r + 1
  · have hEq : finHypergraphToGHGraph r hr H =
        ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩ :=
      dite_eq_left hreg
    revert u v
    rw [hEq]
    intro u v
    obtain ⟨u₀, rfl⟩ := (ghFlattenEquiv r H).surjective u
    obtain ⟨v₀, rfl⟩ := (ghFlattenEquiv r H).surjective v
    exact ghEdgeCode_flatten r hr H hreg u₀ v₀
  · have hregB : isKRegular3 (r + 1) H = false :=
      Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff (r + 1) H).mp h)
    have hEq : finHypergraphToGHGraph r hr H = ⟨1, 0, ⊥, botEdgeColoring⟩ :=
      dite_eq_right hreg
    revert u v
    rw [hEq]
    intro u v
    rw [edgeCode_eq_zero _ (fun h ↦ h)]
    simp [ghEdgeCode, hregB]

/-- `finHypergraphToGHGraph r hr` is computable in polynomial time from `encodeFinHypergraph3`
to `encodeFinEdgeColoredGraph`. -/
theorem computableInPolyTime_finHypergraphToGHGraph (r : ℕ) (hr : 2 ≤ r) :
    ComputableInPolyTime encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (finHypergraphToGHGraph r hr) := by
  have hn : ComputableInPolyTime encodeFinHypergraph3 unaryUnit
      (fun H ↦ (finHypergraphToGHGraph r hr H).1) := by
    have hp := ComputableInPolyTime.ite (computableInPolyTime_isKRegular3 (r + 1))
      (padd (pmul (pmul computableInPolyTime_hypergraphNumVerts (pconst (r + 1))) (pconst (r + 1)))
        computableInPolyTime_finNumEdges)
      (pconst 1)
    refine hp.of_eq fun H ↦ ?_
    by_cases hreg : ∀ x : Fin H.1, H.2.degree x = r + 1
    · have hregB : isKRegular3 (r + 1) H = true := (isKRegular3_eq_true_iff (r + 1) H).mpr hreg
      have hEq : finHypergraphToGHGraph r hr H =
          ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩ :=
        dite_eq_left hreg
      rw [hEq, ite_eq_left hregB, hypergraphNumVerts_def]; rfl
    · have hregB : isKRegular3 (r + 1) H = false :=
        Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff (r + 1) H).mp h)
      have hEq : finHypergraphToGHGraph r hr H = ⟨1, 0, ⊥, botEdgeColoring⟩ :=
        dite_eq_right hreg
      rw [hEq, ite_eq_right (by simp [hregB])]
  have hκ : ComputableInPolyTime encodeFinHypergraph3 unaryUnit
      (fun H ↦ (finHypergraphToGHGraph r hr H).2.1) := by
    have hp := ComputableInPolyTime.ite (computableInPolyTime_isKRegular3 (r + 1))
      (pconst (eb := unaryUnit) ((r + 1).choose 2)) (pconst (eb := unaryUnit) 0)
    refine hp.of_eq fun H ↦ ?_
    by_cases hreg : ∀ x : Fin H.1, H.2.degree x = r + 1
    · have hregB : isKRegular3 (r + 1) H = true := (isKRegular3_eq_true_iff (r + 1) H).mpr hreg
      have hEq : finHypergraphToGHGraph r hr H =
          ⟨ghNumVerts r H, (r + 1).choose 2, ghFlattenGraph r hreg, ghFlattenColoring r hr hreg⟩ :=
        dite_eq_left hreg
      rw [hEq, ite_eq_left hregB]
    · have hregB : isKRegular3 (r + 1) H = false :=
        Bool.eq_false_iff.mpr fun h ↦ hreg ((isKRegular3_eq_true_iff (r + 1) H).mp h)
      have hEq : finHypergraphToGHGraph r hr H = ⟨1, 0, ⊥, botEdgeColoring⟩ :=
        dite_eq_right hreg
      rw [hEq, ite_eq_right (by simp [hregB])]
  exact computableInPolyTime_mkFinEdgeColoredGraph hn hκ (poly_ghEdgeCode r) (ghEdgeCode_spec r hr)

/-! ### Section 3: Theorem 4, $\mathrm{P} = \mathrm{NP}$ Collapse, and Witness Separation -/

/-- For every `r ≥ 2`, `kRegularHypergraphOneInThreeLanguage (r + 1)` polynomial-time many-one
reduces to `rainbowComponentRFactorLanguage r`. -/
theorem polyTimeManyOneReducible_kRegular_rainbowComponentRFactor {r : ℕ} (hr : 2 ≤ r) :
    PolyTimeManyOneReducible encodeFinHypergraph3 encodeFinEdgeColoredGraph
      (kRegularHypergraphOneInThreeLanguage (r + 1)) (rainbowComponentRFactorLanguage r) :=
  polyTimeManyOneReducible_iff.mpr
    ⟨finHypergraphToGHGraph r hr, computableInPolyTime_finHypergraphToGHGraph r hr,
      fun H ↦ (finHypergraphToGHGraph_mem_iff hr H).symm⟩

/-- For every `r ≥ 2`, `rainbowComponentRFactorLanguage r` (`rc-$r$-fac`) is unconditionally
$\mathrm{NP}$-hard. -/
theorem isNPHard_rainbowComponentRFactorLanguage {r : ℕ} (hr : 2 ≤ r) :
    IsNPHard encodeFinEdgeColoredGraph (rainbowComponentRFactorLanguage r) :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree (by omega)).trans
      (polyTimeManyOneReducible_kRegular_rainbowComponentRFactor hr))

/-- **Theorem 4 (`\label{thm:rcfac}`, fixed-`r` part)**: for every integer `r ≥ 2`,
`rainbowComponentRFactorLanguage r` (`rc-$r$-fac`) is unconditionally $\mathrm{NP}$-complete. -/
theorem isNPComplete_rainbowComponentRFactorLanguage {r : ℕ} (hr : 2 ≤ r) :
    IsNPComplete encodeFinEdgeColoredGraph (rainbowComponentRFactorLanguage r) :=
  isNPComplete_iff.mpr
    ⟨rainbowComponentRFactorLanguage_inNP r, isNPHard_rainbowComponentRFactorLanguage hr⟩

/-- `rainbowComponentRFactorLanguage 2` reduces in polynomial time to
`rainbowComponentFactorLanguage` by pairing `X` with the constant target degree `f ≡ 2`. -/
theorem polyTimeManyOneReducible_rainbowComponentTwo_rainbowComponentFactor :
    PolyTimeManyOneReducible encodeFinEdgeColoredGraph encodeFinFactorInput
      (rainbowComponentRFactorLanguage 2) rainbowComponentFactorLanguage := by
  let tok2 : List Bool := (encodeBinaryNat 2).flatMap (fun b ↦ [true, b]) ++ [false, false]
  have hrep : ∀ n : ℕ, (List.replicate n 2).flatMap
      (fun d ↦ (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]) =
      (List.range n).flatMap fun _ ↦ tok2 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcons : 2 :: List.replicate n 2 = List.replicate n 2 ++ [2] := by
        clear ih
        induction n with
        | zero => rfl
        | succ k ihk => simp only [List.replicate_succ]; exact congrArg (2 :: ·) ihk
      rw [List.replicate_succ, hcons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  have henc : ∀ X : FinEdgeColoredGraph,
      encodeFinFactorInput ⟨X, fun _ ↦ 2⟩ =
        encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
          (encodeFinEdgeColoredGraph X, (List.range X.1).flatMap fun _ ↦ tok2) := fun X ↦ by
    rw [encodeFinFactorInput_def, encodeProdList_def, encodeProdList_def]
    congr 2
    have hmap : (List.finRange X.1).map (fun _ : Fin X.1 ↦ 2) = List.replicate X.1 2 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
    rw [hmap, encodeBinaryNatList_def, hrep]
    rfl
  have h1 : ComputableInPolyTime encodeFinEdgeColoredGraph (id : List Bool → List Bool)
      encodeFinEdgeColoredGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have h2 : ComputableInPolyTime encodeFinEdgeColoredGraph (id : List Bool → List Bool)
      (fun X : FinEdgeColoredGraph ↦ (List.range X.1).flatMap fun _ ↦ tok2) :=
    computableInPolyTime_graphNumVerts.build_flatMap_bool
      (pconst (eb := (id : List Bool → List Bool)) tok2)
  have hpair : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool)) (encodeProdList id id) :=
    (computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode fun _ ↦ rfl
  have hpoly : ComputableInPolyTime encodeFinEdgeColoredGraph encodeFinFactorInput
      (fun X : FinEdgeColoredGraph ↦ (⟨X, fun _ ↦ 2⟩ : FinFactorInput)) :=
    ((h1.prodMk h2).comp hpair).of_encode_eq henc
  exact polyTimeManyOneReducible_iff.mpr ⟨fun X ↦ ⟨X, fun _ ↦ 2⟩, hpoly, fun _ ↦ Iff.rfl⟩

/-- `rainbowComponentFactorLanguage` (`rc-fac`) is unconditionally $\mathrm{NP}$-hard. -/
theorem isNPHard_rainbowComponentFactorLanguage :
    IsNPHard encodeFinFactorInput rainbowComponentFactorLanguage :=
  IsNPHard.of_threeSAT_reducible
    (((polyTimeManyOneReducible_threeSAT_kRegularHypergraphOneInThree (by decide)).trans
        (polyTimeManyOneReducible_kRegular_rainbowComponentRFactor (by decide))).trans
      polyTimeManyOneReducible_rainbowComponentTwo_rainbowComponentFactor)

/-- **Theorem 4 (`\label{thm:rcfac}`, general `f` part)**: `rainbowComponentFactorLanguage`
(`rc-fac`, Problem 1) is unconditionally $\mathrm{NP}$-complete. -/
theorem isNPComplete_rainbowComponentFactorLanguage :
    IsNPComplete encodeFinFactorInput rainbowComponentFactorLanguage :=
  isNPComplete_iff.mpr
    ⟨rainbowComponentFactorLanguage_inNP, isNPHard_rainbowComponentFactorLanguage⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse corollary for `rc-$r$-fac` (`r ≥ 2`, `main.tex:728-729`):
`rainbowComponentRFactorLanguage r` is decidable in polynomial time iff every $\mathrm{NP}$
language over `FinEdgeColoredGraph` lies in $\mathrm{P}$. -/
theorem inP_rainbowComponentRFactorLanguage_iff_eq {r : ℕ} (hr : 2 ≤ r) :
    InP encodeFinEdgeColoredGraph (rainbowComponentRFactorLanguage r) ↔
      {S : Set FinEdgeColoredGraph | InP encodeFinEdgeColoredGraph S} =
        {S : Set FinEdgeColoredGraph | InNP encodeFinEdgeColoredGraph S} :=
  (isNPComplete_rainbowComponentRFactorLanguage hr).inP_iff_eq

/-- $\mathrm{P} = \mathrm{NP}$ collapse corollary for `rc-fac` (`main.tex:728-729`):
`rainbowComponentFactorLanguage` is decidable in polynomial time iff every $\mathrm{NP}$ language
over `FinFactorInput` lies in $\mathrm{P}$. -/
theorem inP_rainbowComponentFactorLanguage_iff_eq :
    InP encodeFinFactorInput rainbowComponentFactorLanguage ↔
      {S : Set FinFactorInput | InP encodeFinFactorInput S} =
        {S : Set FinFactorInput | InNP encodeFinFactorInput S} :=
  isNPComplete_rainbowComponentFactorLanguage.inP_iff_eq

/-- Non-vacuity witness separation (`main.tex:841-844`): explicit `Fin`
positive and negative instances for `rainbowComponentRFactorLanguage 2` and
`rainbowComponentFactorLanguage`. -/
theorem rainbowComponentRFactor_witness_separation :
    ∃ X₁ X₂ : FinEdgeColoredGraph,
      X₁ ∈ rainbowComponentRFactorLanguage 2 ∧ X₂ ∉ rainbowComponentRFactorLanguage 2 ∧
      (⟨X₁, fun _ ↦ 2⟩ : FinFactorInput) ∈ rainbowComponentFactorLanguage ∧
      (⟨X₂, fun _ ↦ 2⟩ : FinFactorInput) ∉ rainbowComponentFactorLanguage := by
  let H₁ : FinHypergraph3 :=
    ⟨6, { edges := {{0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 5}, {1, 2, 4}, {1, 3, 5}}
          edge_card := fun e he ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide }⟩
  let H₂ : FinHypergraph3 := ⟨4, TauCeti.UniformHypergraph.complete 3 (Fin 4)⟩
  have h1deg : ∀ x : Fin H₁.1, H₁.2.degree x = 3 := fun x ↦ by
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def]
    fin_cases x <;> decide
  have h1col : HasOneInThreeColoring H₁.2 := by
    rw [hasOneInThreeColoring_def]
    refine ⟨fun x ↦ decide (x.1 < 2), ?_⟩
    rw [isOneInThreeColoring_def]
    intro e he
    simp only [H₁, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h2col : ¬ HasOneInThreeColoring H₂.2 := not_hasOneInThreeColoring_complete_three_fin_four
  refine ⟨finHypergraphToGHGraph 2 (by decide) H₁, finHypergraphToGHGraph 2 (by decide) H₂,
    ?_, ?_, ?_, ?_⟩
  · rw [finHypergraphToGHGraph_mem_iff (by decide) H₁, mem_kRegularHypergraphOneInThreeLanguage_iff]
    exact ⟨h1deg, h1col⟩
  · rw [finHypergraphToGHGraph_mem_iff (by decide) H₂, mem_kRegularHypergraphOneInThreeLanguage_iff]
    exact fun h ↦ h2col h.2
  · rw [mem_rainbowComponentFactorLanguage_iff]
    change finHypergraphToGHGraph 2 (by decide) H₁ ∈ rainbowComponentRFactorLanguage 2
    rw [finHypergraphToGHGraph_mem_iff (by decide) H₁, mem_kRegularHypergraphOneInThreeLanguage_iff]
    exact ⟨h1deg, h1col⟩
  · rw [mem_rainbowComponentFactorLanguage_iff]
    change finHypergraphToGHGraph 2 (by decide) H₂ ∉ rainbowComponentRFactorLanguage 2
    rw [finHypergraphToGHGraph_mem_iff (by decide) H₂, mem_kRegularHypergraphOneInThreeLanguage_iff]
    exact fun h ↦ h2col h.2

end Papers.arxiv_2311_09042
