module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.BitChunkList
public import Papers.arxiv_2301_09833.ComplexityVerifier

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# Section 3: Quantum-Inspired `FORALL-PMVC` Families in `co-NP`

Instantiates Proposition 2 (`forallPMVC_inCoNP_of_inP_legal`, `mainPaper.tex:243-250`) of Vardi
and Zhang (2023), `arXiv:2301.09833v2`, under standard Lean axioms to prove `Computability.InCoNP`
membership for every legal-coloring family considered in Section 3 (`mainPaper.tex:175-186`):

- **Intersection closure (`inCoNP_inter_inP`)**: intersecting a `co-NP` language with a `P`
  decidable language remains in `co-NP`.
- **Quantum-inspired families**: `Dicke(|V|, k)` (`forallPMVC_dicke_inCoNP`), `W(|V|)`
  (`forallPMVC_w_inCoNP`), `GHZ(|V|, d)` (`forallPMVC_ghz_inCoNP`), and explicitly enumerated
  coloring lists (`forallPMVC_explicitList_inCoNP`).
- **Non-vacuity witnesses (`exists_forallPMVC_witnesses`)**: explicit 2-vertex yes/no witnesses for
  all four `FORALL-PMVC` decision languages.

## Source correspondence

- `mainPaper.tex`:
  - Section 3 (`mainPaper.tex:175-186, 243-250`): `forallPMVCDickeLanguage`,
    `forallPMVCWLanguage`, `forallPMVCGHZLanguage`, `forallPMVCExplicitListLanguage`,
    `forallPMVC_dicke_inCoNP`, `forallPMVC_w_inCoNP`, `forallPMVC_ghz_inCoNP`,
    `forallPMVC_explicitList_inCoNP`, `exists_forallPMVC_witnesses`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Computability
open scoped Graph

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

/-- Intersecting a `co-NP` language with a polynomial-time decidable language stays in `co-NP`. -/
theorem inCoNP_inter_inP {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {L₁ L₂ : Set α} (h₁ : InCoNP ea L₁) (h₂ : InP ea L₂) : InCoNP ea (L₁ ∩ L₂) := by
  rw [inCoNP_iff] at h₁
  rw [inP_iff] at h₂
  rcases h₁ with ⟨q, V, hVP, hVL⟩
  rcases h₂ with ⟨d, hdL, hdP⟩
  refine inCoNP_iff.mpr ⟨q, fun p ↦ d p.1 && V p, (pfst.comp hdP).and hVP, fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, hVL x, hdL x, Bool.and_eq_true]
  exact ⟨fun ⟨h1, h2⟩ w hw ↦ ⟨h2, h1 w hw⟩,
    fun hall ↦ ⟨fun w hw ↦ (hall w hw).2, (hall [] (Nat.zero_le _)).1⟩⟩

/-- `FORALL-PMVC` language for `Dicke(|V|, k)` over `FinTwoColoredGraph × ℕ`. -/
def forallPMVCDickeLanguage : Set (FinTwoColoredGraph × ℕ) :=
  { p | p.1.toBicoloredGraph.SatisfiesForallPMVC (dickeColorings (Fin p.1.numVertices) p.2) }

lemma forallPMVCDickeLanguage_def :
    forallPMVCDickeLanguage =
      { p : FinTwoColoredGraph × ℕ |
        p.1.toBicoloredGraph.SatisfiesForallPMVC (dickeColorings (Fin p.1.numVertices) p.2) } := by
  rfl

/-- `FORALL-PMVC` language for `W(|V|)` (`Dicke(|V|, 1)`) over `FinTwoColoredGraph`. -/
def forallPMVCWLanguage : Set FinTwoColoredGraph :=
  { G | G.toBicoloredGraph.SatisfiesForallPMVC (wColorings (Fin G.numVertices)) }

lemma forallPMVCWLanguage_def :
    forallPMVCWLanguage =
      { G : FinTwoColoredGraph |
        G.toBicoloredGraph.SatisfiesForallPMVC (wColorings (Fin G.numVertices)) } := by rfl

/-- `FORALL-PMVC` language for `GHZ(|V|, d)` over `FinBicoloredGraph`. -/
def forallPMVCGHZLanguage : Set FinBicoloredGraph :=
  { G | G.toBicoloredGraph.SatisfiesForallPMVC (ghzColorings (Fin G.numVertices) G.numColors) }

lemma forallPMVCGHZLanguage_def :
    forallPMVCGHZLanguage =
      { G : FinBicoloredGraph |
        G.toBicoloredGraph.SatisfiesForallPMVC
          (ghzColorings (Fin G.numVertices) G.numColors) } := by
  rfl

/-- `FORALL-PMVC` language for an explicitly enumerated coloring list `C` over
`FinBicoloredGraph × List (List Bool)`. -/
def forallPMVCExplicitListLanguage : Set (FinBicoloredGraph × List (List Bool)) :=
  { p | p.1.toBicoloredGraph.SatisfiesForallPMVC
    { c : Fin p.1.numVertices → Fin p.1.numColors |
      encodeColoring p.1.numVertices p.1.numColors c ∈ p.2 } }

lemma forallPMVCExplicitListLanguage_def :
    forallPMVCExplicitListLanguage =
      { p : FinBicoloredGraph × List (List Bool) |
        p.1.toBicoloredGraph.SatisfiesForallPMVC
          { c : Fin p.1.numVertices → Fin p.1.numColors |
            encodeColoring p.1.numVertices p.1.numColors c ∈ p.2 } } := by rfl

/-- `Dicke` `FORALL-PMVC` belongs to `InCoNP`. -/
theorem forallPMVC_dicke_inCoNP :
    InCoNP (encodeProdList encodeFinTwoColoredGraph unaryUnit) forallPMVCDickeLanguage := by
  let ea := encodeProdList encodeFinTwoColoredGraph unaryUnit
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hgraph : ComputableInPolyTime ea encodeFinBicoloredGraph
      (fun p : FinTwoColoredGraph × ℕ ↦ p.1.toFinBicoloredGraph) :=
    pfst.comp finTwoColoredGraph_toFinBicoloredGraph_polyTime
  let isLegal : (FinTwoColoredGraph × ℕ) × List Bool → Bool := fun q ↦
    let n := q.1.1.numVertices
    decide (((List.range n).filter fun v ↦ q.2.getD (v * 2) false).length = q.1.2)
  have hisLegal : ComputableInPolyTime enc encodeBool isLegal := by
    have hg_n :
        ComputableInPolyTime encodeFinBicoloredGraph unaryUnit FinBicoloredGraph.numVertices :=
      finBicoloredGraph_unpack_polyTime.comp (pfst.comp pfst)
    have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.numVertices) :=
      (pfst.comp hgraph).comp hg_n
    have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hcnt : ComputableInPolyTime enc unaryUnit
        (fun q ↦ ((List.range q.1.1.numVertices).filter
          fun v ↦ q.2.getD (v * 2) false).length) :=
      hn.count_lt (pgetD (pfst.comp psnd) (pmul psnd (pconst 2)))
    exact peq hcnt hk
  have hmem := forallPMVC_inCoNP_of_inP_legal
    (fun p : FinTwoColoredGraph × ℕ ↦ p.1.toFinBicoloredGraph) hgraph
    (fun p ↦ dickeColorings (Fin p.1.numVertices) p.2) isLegal hisLegal fun p c ↦ by
      classical
      let c' : Fin p.1.numVertices → Fin 2 := c
      change decide (((List.range p.1.numVertices).filter
          fun v ↦ (encodeColoring p.1.numVertices 2 c').getD (v * 2) false).length = p.2) =
          true ↔
        c' ∈ dickeColorings (Fin p.1.numVertices) p.2
      rw [mem_dickeColorings_iff, colorCount_eq_card, decide_eq_true_eq]
      have hflt : (List.range p.1.numVertices).filter
            (fun v ↦ (encodeColoring p.1.numVertices 2 c').getD (v * 2) false) =
          (List.range p.1.numVertices).filter fun v ↦
            if h : v < p.1.numVertices then
              (encodeColoring p.1.numVertices 2 c').getD
                ((⟨v, h⟩ : Fin p.1.numVertices).1 * 2) false
            else false :=
        List.filter_congr fun v hv ↦ by simp [List.mem_range.mp hv]
      have hcnt : ((List.range p.1.numVertices).filter
          fun v ↦ (encodeColoring p.1.numVertices 2 c').getD (v * 2) false).length =
          (Finset.univ.filter fun v : Fin p.1.numVertices ↦ c' v = 0).card := by
        rw [hflt, count_range_finset_filter p.1.numVertices
          (fun v : Fin p.1.numVertices ↦
            (encodeColoring p.1.numVertices 2 c').getD (v.1 * 2) false)]
        congr 1; ext v
        have h0 := encodeColoring_getD p.1.numVertices 2 c' v 0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [show v.1 * 2 = v.1 * 2 + (0 : Fin 2).1 from rfl, h0, decide_eq_true_eq]
      rw [hcnt]
      convert Iff.rfl
  have heq : forallPMVCDickeLanguage =
      { p : FinTwoColoredGraph × ℕ |
        p.1.toFinBicoloredGraph.toBicoloredGraph.SatisfiesForallPMVC
          (dickeColorings (Fin p.1.numVertices) p.2) } := by
    ext p
    simp only [forallPMVCDickeLanguage_def, FinTwoColoredGraph.toBicoloredGraph_def,
      Set.mem_ofPred_eq]
    rfl
  rwa [heq]

/-- `W`-state `FORALL-PMVC` belongs to `InCoNP`. -/
theorem forallPMVC_w_inCoNP :
    InCoNP encodeFinTwoColoredGraph forallPMVCWLanguage := by
  let f : FinTwoColoredGraph → FinTwoColoredGraph × ℕ := fun G ↦ (G, 1)
  have hf : ComputableInPolyTime encodeFinTwoColoredGraph
      (encodeProdList encodeFinTwoColoredGraph unaryUnit) f :=
    (computableInPolyTime_id encodeFinTwoColoredGraph).prodMk (pconst 1)
  have hred : PolyTimeManyOneReducible encodeFinTwoColoredGraph
      (encodeProdList encodeFinTwoColoredGraph unaryUnit)
      forallPMVCWLanguage forallPMVCDickeLanguage := by
    refine polyTimeManyOneReducible_iff.mpr ⟨f, hf, fun G ↦ ?_⟩
    have heq : wColorings (Fin G.numVertices) = dickeColorings (Fin G.numVertices) 1 := by
      ext c; rw [mem_wColorings_iff, mem_dickeColorings_iff]
    simp only [forallPMVCWLanguage_def, forallPMVCDickeLanguage_def, Set.mem_ofPred_eq, f, heq]
  exact InCoNP.of_manyOneReducible hred forallPMVC_dicke_inCoNP

/-- `GHZ` `FORALL-PMVC` belongs to `InCoNP`. -/
theorem forallPMVC_ghz_inCoNP :
    InCoNP encodeFinBicoloredGraph forallPMVCGHZLanguage := by
  let enc := encodeProdList encodeFinBicoloredGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  have hgraph : ComputableInPolyTime encodeFinBicoloredGraph encodeFinBicoloredGraph
      (fun G : FinBicoloredGraph ↦ G) :=
    computableInPolyTime_id encodeFinBicoloredGraph
  let isLegal : FinBicoloredGraph × List Bool → Bool := fun q ↦
    let n := q.1.numVertices
    let d := q.1.numColors
    decide (0 < d) &&
      (List.range n).all fun v ↦
        (List.range d).all fun i ↦
          q.2.getD (v * d + i) false == q.2.getD i false
  have hisLegal : ComputableInPolyTime enc encodeBool isLegal := by
    have hg_n :
        ComputableInPolyTime encodeFinBicoloredGraph unaryUnit FinBicoloredGraph.numVertices :=
      finBicoloredGraph_unpack_polyTime.comp (pfst.comp pfst)
    have hg_d :
        ComputableInPolyTime encodeFinBicoloredGraph unaryUnit FinBicoloredGraph.numColors :=
      finBicoloredGraph_unpack_polyTime.comp (pfst.comp psnd)
    have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.numVertices) :=
      pfst.comp hg_n
    have hd : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.numColors) :=
      pfst.comp hg_d
    have hdPos : ComputableInPolyTime enc encodeBool (fun q ↦ decide (0 < q.1.numColors)) :=
      plt (pconst 0) hd
    let enc2 := encodeProdList enc1 unaryUnit
    have h1 : ComputableInPolyTime enc2 encodeBool
        (fun q : ((FinBicoloredGraph × List Bool) × ℕ) × ℕ ↦
          q.1.1.2.getD (q.1.2 * q.1.1.1.numColors + q.2) false) :=
      pgetD ((pfst.comp pfst).comp psnd)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hd)) psnd)
    have h2 : ComputableInPolyTime enc2 encodeBool
        (fun q : ((FinBicoloredGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 false) :=
      pgetD ((pfst.comp pfst).comp psnd) psnd
    have hinner : ComputableInPolyTime enc1 encodeBool
        (fun q ↦ (List.range q.1.1.numColors).all
          fun i ↦ q.1.2.getD (q.2 * q.1.1.numColors + i) false == q.1.2.getD i false) :=
      (pfst.comp hd).forall_lt (h1.beq_bool h2)
    exact hdPos.and (hn.forall_lt hinner)
  have hmem := forallPMVC_inCoNP_of_inP_legal (fun G ↦ G) hgraph
    (fun G ↦ ghzColorings (Fin G.numVertices) G.numColors) isLegal hisLegal fun G c ↦ by
      dsimp only [isLegal]
      rw [mem_ghzColorings_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hd0, hall⟩
        by_cases hn0 : G.numVertices = 0
        · refine ⟨⟨0, hd0⟩, funext fun v ↦ Fin.elim0 (hn0 ▸ v)⟩
        · have hn_pos : 0 < G.numVertices := Nat.pos_of_ne_zero hn0
          let v₀ : Fin G.numVertices := ⟨0, hn_pos⟩
          refine ⟨c v₀, funext fun v ↦ ?_⟩
          have hvc := hall v.1 v.2 (c v₀).1 (c v₀).2
          have hL := encodeColoring_getD G.numVertices G.numColors c v (c v₀)
          have hR := encodeColoring_getD G.numVertices G.numColors c v₀ (c v₀)
          rw [show v₀.1 * G.numColors + (c v₀).1 = (c v₀).1 by simp [v₀]] at hR
          rw [hL, hR] at hvc
          exact of_decide_eq_true (hvc.trans (decide_eq_true rfl))
      · rintro ⟨j, rfl⟩
        refine ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at j; exact Fin.elim0 j,
          fun v hv i hi ↦ ?_⟩
        let vf : Fin G.numVertices := ⟨v, hv⟩
        let ifin : Fin G.numColors := ⟨i, hi⟩
        have hv0 : (0 : ℕ) < G.numVertices := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
        let v₀ : Fin G.numVertices := ⟨0, hv0⟩
        have hL := encodeColoring_getD G.numVertices G.numColors (fun _ ↦ j) vf ifin
        have hR := encodeColoring_getD G.numVertices G.numColors (fun _ ↦ j) v₀ ifin
        simp only [v₀, zero_mul, zero_add] at hR
        rw [hL, hR]
  rw [forallPMVCGHZLanguage_def]
  exact hmem

/-- Explicit-list `FORALL-PMVC` belongs to `InCoNP`. -/
theorem forallPMVC_explicitList_inCoNP :
    InCoNP (encodeProdList encodeFinBicoloredGraph encodeBitChunks)
      forallPMVCExplicitListLanguage := by
  let ea := encodeProdList encodeFinBicoloredGraph encodeBitChunks
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hgraph : ComputableInPolyTime ea encodeFinBicoloredGraph Prod.fst := pfst
  let isLegal : (FinBicoloredGraph × List (List Bool)) × List Bool → Bool := fun q ↦
    (List.range q.1.2.length).any fun idx ↦ decide (q.1.2.getD idx [] = q.2)
  have hisLegal : ComputableInPolyTime enc encodeBool isLegal := by
    have hlen : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2.length) :=
      (pfst.comp psnd).comp computableInPolyTime_bitChunks_length
    have hget : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
        (fun r ↦ r.1.1.2.getD r.2 []) :=
      (((pfst.comp pfst).comp psnd).prodMk psnd).comp computableInPolyTime_bitChunks_getD
    have hc : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
        (fun r ↦ r.1.2) := pfst.comp psnd
    exact hlen.exists_lt ((hget.prodMk hc).comp computableInPolyTime_list_eq_bool)
  have hmem := forallPMVC_inCoNP_of_inP_legal Prod.fst hgraph
    (fun p ↦ { c | encodeColoring p.1.numVertices p.1.numColors c ∈ p.2 })
    isLegal hisLegal fun p c ↦ by
      dsimp only [isLegal]
      rw [Set.mem_ofPred_eq, List.any_eq_true]
      constructor
      · rintro ⟨idx, hidx, heq⟩
        rw [List.mem_range] at hidx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at heq
        rw [← of_decide_eq_true heq]
        exact List.getElem_mem hidx
      · intro hmem
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        refine ⟨idx, List.mem_range.mpr hidx, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, heq,
          decide_eq_true rfl]
  rw [forallPMVCExplicitListLanguage_def]
  exact hmem

/-- Non-vacuity witnesses for `forallPMVCDickeLanguage`, `forallPMVCWLanguage`,
`forallPMVCGHZLanguage`, and `forallPMVCExplicitListLanguage` showing each is nontrivial. -/
theorem exists_forallPMVC_witnesses :
    (∃ p₁ p₂, p₁ ∈ forallPMVCDickeLanguage ∧ p₂ ∉ forallPMVCDickeLanguage) ∧
    (∃ g₁ g₂, g₁ ∈ forallPMVCWLanguage ∧ g₂ ∉ forallPMVCWLanguage) ∧
    (∃ g₁ g₂, g₁ ∈ forallPMVCGHZLanguage ∧ g₂ ∉ forallPMVCGHZLanguage) ∧
    (∃ q₁ q₂, q₁ ∈ forallPMVCExplicitListLanguage ∧ q₂ ∉ forallPMVCExplicitListLanguage) := by
  let K2c : FinTwoColoredGraph :=
    { numVertices := 2
      adjColor := fun u _ v _ ↦ decide (u ≠ v)
      loopless := fun u _ _ ↦ by simp
      symm := fun u _ v _ ↦ by simp [ne_comm] }
  let mono2 : FinTwoColoredGraph :=
    { numVertices := 2
      adjColor := fun u a v b ↦ decide (u ≠ v ∧ a = 0 ∧ b = 0)
      loopless := fun u _ _ ↦ by simp
      symm := fun u a v b ↦ by simp [ne_comm, and_comm] }
  let K2b : FinBicoloredGraph :=
    { numVertices := 2
      numColors := 2
      adjColor := fun u _ v _ ↦ decide (u ≠ v)
      loopless := fun u _ _ ↦ by simp
      symm := fun u _ v _ ↦ by simp [ne_comm] }
  let mono2b : FinBicoloredGraph :=
    { numVertices := 2
      numColors := 2
      adjColor := fun u a v b ↦ decide (u ≠ v ∧ a = 0 ∧ b = 0)
      loopless := fun u _ _ ↦ by simp
      symm := fun u a v b ↦ by simp [ne_comm, and_comm] }
  have hK2 : K2b.toBicoloredGraph.SatisfiesForallPMVC (Set.univ : Set (Fin 2 → Fin 2)) := by
    rw [BicoloredGraph.satisfiesForallPMVC_iff_inducedColorGraph]
    intro c _
    let Gc := (K2b.toBicoloredGraph.inducedColorGraph c).toGraph
    have hadj : Gc.Adj (0 : Fin 2) (1 : Fin 2) := by
      rw [K2b.inducedColorGraph_adj_iff]
      simp [K2b]
    obtain ⟨e, he⟩ := hadj
    refine ⟨{⟨e, he.edge_mem⟩}, ?_⟩
    rw [Graph.isPerfectMatching_def, Graph.isMatching_def]
    refine ⟨⟨fun f _ x hl ↦
        (K2b.toBicoloredGraph.inducedColorGraph c).loopless.not_isLoopAt f.1 x hl,
        fun f₁ hf₁ f₂ hf₂ hne _ _ ↦ by
          rcases hf₁ with rfl; rcases hf₂ with rfl; exact (hne rfl).elim⟩,
      fun v ↦ ?_⟩
    refine ⟨⟨e, he.edge_mem⟩, rfl, ?_⟩
    obtain ⟨v, _⟩ := v
    fin_cases v
    · exact ⟨1, he⟩
    · exact ⟨0, he.symm⟩
  have hmono_not_blue :
      ¬ mono2b.toBicoloredGraph.HasPerfectMatchingWithColoring (fun _ : Fin 2 ↦ (1 : Fin 2)) := by
    rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
    rintro ⟨M, hM⟩
    obtain ⟨e, _, v, hv⟩ := (Graph.isPerfectMatching_def.mp hM).2
      ⟨(0 : Fin 2), BicoloredGraph.mem_vertexSet _ (0 : Fin 2)⟩
    have hadj : ((mono2b.toBicoloredGraph.inducedColorGraph
        (fun _ : Fin 2 ↦ (1 : Fin 2))).toGraph).Adj (0 : Fin 2) v := ⟨e.1, hv⟩
    rw [mono2b.inducedColorGraph_adj_iff] at hadj
    simp [mono2b] at hadj
  have hc01 : (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => 1) ∈ dickeColorings (Fin 2) 1 := by
    rw [mem_dickeColorings_iff, colorCount_eq_card]
    have hfilt : (Finset.univ.filter fun v : Fin 2 ↦
        (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => 1) v = 0) = {0} := by
      ext v; fin_cases v <;> decide
    convert (congrArg Finset.card hfilt).trans (Finset.card_singleton 0)
  have hmono_not_01 : ¬ mono2b.toBicoloredGraph.HasPerfectMatchingWithColoring
      (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => (1 : Fin 2)) := by
    rw [BicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph]
    rintro ⟨M, hM⟩
    obtain ⟨e, _, v, hv⟩ := (Graph.isPerfectMatching_def.mp hM).2
      ⟨(1 : Fin 2), BicoloredGraph.mem_vertexSet _ (1 : Fin 2)⟩
    have hadj : ((mono2b.toBicoloredGraph.inducedColorGraph
        (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => (1 : Fin 2))).toGraph).Adj (1 : Fin 2) v :=
      ⟨e.1, hv⟩
    rw [mono2b.inducedColorGraph_adj_iff] at hadj
    simp [mono2b] at hadj
  have hK2' := BicoloredGraph.satisfiesForallPMVC_iff.mp hK2
  have hK2_two : ∀ c : Fin K2c.numVertices → Fin 2,
      K2c.toBicoloredGraph.HasPerfectMatchingWithColoring c := fun c ↦
    (congrArg (fun X : BicoloredGraph (Fin K2c.numVertices) (Sym2 (Fin K2c.numVertices × Fin 2)) 2 ↦
      X.HasPerfectMatchingWithColoring c) K2c.toBicoloredGraph_def).mpr
      (hK2' c (Set.mem_univ _))
  refine ⟨⟨(K2c, 1), (mono2, 1),
      by rw [forallPMVCDickeLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
         exact fun c _ ↦ hK2_two c,
      fun h ↦ by
        rw [forallPMVCDickeLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
          at h
        exact hmono_not_01
          ((congrArg (fun X : BicoloredGraph (Fin 2) (Sym2 (Fin 2 × Fin 2)) 2 ↦
            X.HasPerfectMatchingWithColoring (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => 1))
            mono2.toBicoloredGraph_def).mp (h _ hc01))⟩,
    ⟨K2c, mono2,
      by rw [forallPMVCWLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
         exact fun c _ ↦ hK2_two c,
      fun h ↦ by
        rw [forallPMVCWLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
          at h
        exact hmono_not_01
          ((congrArg (fun X : BicoloredGraph (Fin 2) (Sym2 (Fin 2 × Fin 2)) 2 ↦
            X.HasPerfectMatchingWithColoring (fun | (0 : Fin 2) => (0 : Fin 2) | 1 => 1))
            mono2.toBicoloredGraph_def).mp
            (h _ (by rwa [mem_wColorings_iff, ← mem_dickeColorings_iff (k := 1)])))⟩,
    ⟨K2b, mono2b,
      by rw [forallPMVCGHZLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
         exact fun c _ ↦ hK2' c (Set.mem_univ c),
      fun h ↦ by
        rw [forallPMVCGHZLanguage_def, Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
          at h
        exact hmono_not_blue (h _ (mem_ghzColorings_iff.mpr ⟨(1 : Fin 2), rfl⟩))⟩,
    ⟨(K2b, [encodeColoring 2 2 (fun _ ↦ 1)]),
      (mono2b, [encodeColoring 2 2 (fun _ ↦ 1)]),
      by rw [forallPMVCExplicitListLanguage_def, Set.mem_ofPred_eq,
           BicoloredGraph.satisfiesForallPMVC_iff]
         exact fun c _ ↦ hK2' c (Set.mem_univ c),
      fun h ↦ by
        rw [forallPMVCExplicitListLanguage_def, Set.mem_ofPred_eq,
          BicoloredGraph.satisfiesForallPMVC_iff] at h
        exact hmono_not_blue
          (h (fun _ ↦ (1 : Fin 2)) (by rw [Set.mem_ofPred_eq, List.mem_singleton]))⟩⟩

end Papers.arxiv_2301_09833
