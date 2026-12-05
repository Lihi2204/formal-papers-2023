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

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Papers.arxiv_2301_09833.ComplexityEncodings
public import Papers.arxiv_2301_09833.TutteBridge

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Polynomial-Time Tutte Witness Verifier (`Proposition 2`)

Constructs the generic polynomial-time `ArrayMachine` Tutte-set counterexample verifier proving
Proposition 2 (`mainPaper.tex:243-250`) of Vardi and Zhang (2023), `arXiv:2301.09833v2`, under
standard Lean axioms:

- Whenever graph extraction `graphOf` and legal-coloring membership `isLegal` are computable in
  polynomial time on `encodeFinBicoloredGraph` and `encodeColoring`, the decision problem
  `{x | (graphOf x).toBicoloredGraph.SatisfiesForallPMVC (legalOf x)}` belongs to
  `Computability.InCoNP` (`forallPMVC_inCoNP_of_inP_legal`), verified via Tutte's Theorem
  (`not_exists_isPerfectMatching_iff_exists_tutteSet`).

## Source correspondence

- `mainPaper.tex`:
  - Section 3 (`mainPaper.tex:243-250`): `forallPMVC_inCoNP_of_inP_legal` (Proposition 2).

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
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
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

private lemma count_range_eq_finset_filter (n : ℕ) (pNat : ℕ → Bool) (pFin : Fin n → Prop)
    [DecidablePred pFin] (hp : ∀ v : Fin n, pNat v.1 = true ↔ pFin v) :
    ((List.range n).filter pNat).length = (Finset.univ.filter pFin).card := by
  have hflt : (List.range n).filter pNat =
      (List.range n).filter fun v ↦ if h : v < n then pNat (⟨v, h⟩ : Fin n).1 else false :=
    List.filter_congr fun v hv ↦ by simp [List.mem_range.mp hv]
  rw [hflt, count_range_finset_filter n (fun v : Fin n ↦ pNat v.1)]
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hp v

private lemma getD_append_right_eq {α : Type*} (L₁ L₂ : List α) (d : α) (k : ℕ) :
    (L₁ ++ L₂).getD (L₁.length + k) d = L₂.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

private lemma getD_append_left_eq {α : Type*} (L₁ L₂ : List α) (d : α) {k : ℕ}
    (hk : k < L₁.length) :
    (L₁ ++ L₂).getD k d = L₁.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- Verifier construction and `InCoNP` proof for `FORALL-PMVC` (`Proposition 2`,
`mainPaper.tex:243-250`): if `graphOf` extracts a `FinBicoloredGraph` in polynomial time and
`isLegal` decides `c ∈ legalOf x` in polynomial time on `encodeColoring`, then
`{x | (graphOf x).toBicoloredGraph.SatisfiesForallPMVC (legalOf x)}` lies in `InCoNP ea`. -/
theorem forallPMVC_inCoNP_of_inP_legal
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (graphOf : α → FinBicoloredGraph)
    (hgraph : ComputableInPolyTime ea encodeFinBicoloredGraph graphOf)
    (legalOf : (x : α) → Set (Fin (graphOf x).numVertices → Fin (graphOf x).numColors))
    (isLegal : α × List Bool → Bool)
    (hisLegal_poly : ComputableInPolyTime (encodeProdList ea id) encodeBool isLegal)
    (hisLegal_spec : ∀ (x : α) (c : Fin (graphOf x).numVertices → Fin (graphOf x).numColors),
      isLegal (x, encodeColoring (graphOf x).numVertices (graphOf x).numColors c) = true ↔
        c ∈ legalOf x) :
    InCoNP ea {x : α | (graphOf x).toBicoloredGraph.SatisfiesForallPMVC (legalOf x)} := by
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let enc4 := encodeProdList enc3 unaryUnit
  have hg_n :
      ComputableInPolyTime encodeFinBicoloredGraph unaryUnit FinBicoloredGraph.numVertices :=
    finBicoloredGraph_unpack_polyTime.comp (pfst.comp pfst)
  have hg_d : ComputableInPolyTime encodeFinBicoloredGraph unaryUnit FinBicoloredGraph.numColors :=
    finBicoloredGraph_unpack_polyTime.comp (pfst.comp psnd)
  have hg_m : ComputableInPolyTime encodeFinBicoloredGraph (id : List Bool → List Bool)
      FinBicoloredGraph.edgeMatrix := finBicoloredGraph_unpack_polyTime.comp psnd
  have hn :
      ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ (graphOf p.1).numVertices) :=
    (pfst.comp hgraph).comp hg_n
  have hd : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ (graphOf p.1).numColors) :=
    (pfst.comp hgraph).comp hg_d
  have hmat : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ (graphOf p.1).edgeMatrix) :=
    (pfst.comp hgraph).comp hg_m
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p : α × List Bool ↦ p.2) :=
    psnd
  -- Check 1: ValidColoring (`∀ v < n, #{i < d | vc(v, i)} = 1`)
  have hvc_count : ComputableInPolyTime enc1 unaryUnit
      (fun q : (α × List Bool) × ℕ ↦
        ((List.range (graphOf q.1.1).numColors).filter
          fun i ↦ q.1.2.getD (q.2 * (graphOf q.1.1).numColors + i) false).length) :=
    (pfst.comp hd).count_lt
      (pgetD ((pfst.comp pfst).comp hw)
        (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hd)) psnd))
  have hchkValidColor : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦
        (List.range (graphOf p.1).numVertices).all fun v ↦
          decide (((List.range (graphOf p.1).numColors).filter
            fun i ↦ p.2.getD (v * (graphOf p.1).numColors + i) false).length = 1)) :=
    hn.forall_lt (peq hvc_count (pconst 1))
  -- Check 2: LegalColoring on `vcSlice p`
  have hvcSlice : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦
        (List.range ((graphOf p.1).numVertices * (graphOf p.1).numColors)).map
          fun k ↦ p.2.getD k false) :=
    (pmul hn hd).build_bool_list (pgetD (pfst.comp hw) psnd)
  have hchkLegal : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦
        isLegal (p.1, (List.range ((graphOf p.1).numVertices * (graphOf p.1).numColors)).map
          fun k ↦ p.2.getD k false)) :=
    (pfst.prodMk hvcSlice).comp hisLegal_poly
  -- Check 3: ValidComponent (`∀ v < n, inS(v) || #{i < n | cc(v, i)} = 1`)
  let offS (x : α) : ℕ := (graphOf x).numVertices * (graphOf x).numColors
  let offCC (x : α) : ℕ := offS x + (graphOf x).numVertices
  have hoffS_enc1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ offS q.1.1) :=
    pmul (pfst.comp hn) (pfst.comp hd)
  have hoffCC_enc2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ offCC q.1.1.1) :=
    padd (pfst.comp hoffS_enc1) ((pfst.comp pfst).comp hn)
  have hcc_count : ComputableInPolyTime enc1 unaryUnit
      (fun q : (α × List Bool) × ℕ ↦
        ((List.range (graphOf q.1.1).numVertices).filter fun i ↦
          q.1.2.getD (offCC q.1.1 + q.2 * (graphOf q.1.1).numVertices + i) false).length) :=
    (pfst.comp hn).count_lt
      (pgetD ((pfst.comp pfst).comp hw)
        (padd (padd hoffCC_enc2 (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn))) psnd))
  have hchkValidComp : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦
        (List.range (graphOf p.1).numVertices).all fun v ↦
          p.2.getD (offS p.1 + v) false ||
            decide (((List.range (graphOf p.1).numVertices).filter fun i ↦
              p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false).length = 1)) :=
    hn.forall_lt
      ((pgetD (pfst.comp hw) (padd hoffS_enc1 psnd)).or (peq hcc_count (pconst 1)))
  -- Check 4: Edge-component preservation (`edgeGc(u, v)`)
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ (graphOf q.1.1.1).numVertices) :=
    (pfst.comp pfst).comp hn
  have hd2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ (graphOf q.1.1.1).numColors) :=
    (pfst.comp pfst).comp hd
  have hmat2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q ↦ (graphOf q.1.1.1).edgeMatrix) := (pfst.comp pfst).comp hmat
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  let edgeGcFn (q : ((α × List Bool) × ℕ) × ℕ) : Bool :=
    let n := (graphOf q.1.1.1).numVertices
    let d := (graphOf q.1.1.1).numColors
    (List.range d).any fun a ↦ (List.range d).any fun b ↦
      q.1.1.2.getD (q.1.2 * d + a) false &&
      q.1.1.2.getD (q.2 * d + b) false &&
      (graphOf q.1.1.1).edgeMatrix.getD (((q.1.2 * d + a) * n + q.2) * d + b) false
  have hedgeGc : ComputableInPolyTime enc2 encodeBool edgeGcFn := by
    have hn4 : ComputableInPolyTime enc4 unaryUnit
        (fun s ↦ (graphOf s.1.1.1.1.1).numVertices) := (pfst.comp pfst).comp hn2
    have hd4 : ComputableInPolyTime enc4 unaryUnit
        (fun s ↦ (graphOf s.1.1.1.1.1).numColors) := (pfst.comp pfst).comp hd2
    have hmat4 : ComputableInPolyTime enc4 (id : List Bool → List Bool)
        (fun s ↦ (graphOf s.1.1.1.1.1).edgeMatrix) := (pfst.comp pfst).comp hmat2
    have hw4 : ComputableInPolyTime enc4 (id : List Bool → List Bool)
        (fun s ↦ s.1.1.1.1.2) := (pfst.comp pfst).comp hw2
    have hu4 : ComputableInPolyTime enc4 unaryUnit (fun s ↦ s.1.1.1.2) :=
      (pfst.comp pfst).comp hu2
    have hv4 : ComputableInPolyTime enc4 unaryUnit (fun s ↦ s.1.1.2) :=
      (pfst.comp pfst).comp hv2
    have ha4 : ComputableInPolyTime enc4 unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
    have hb4 : ComputableInPolyTime enc4 unaryUnit (fun s ↦ s.2) := psnd
    have h1 := pgetD hw4 (padd (pmul hu4 hd4) ha4)
    have h2 := pgetD hw4 (padd (pmul hv4 hd4) hb4)
    have hidx := padd (pmul (padd (pmul (padd (pmul hu4 hd4) ha4) hn4) hv4) hd4) hb4
    have h3 := pgetD hmat4 hidx
    exact hd2.exists_lt ((pfst.comp hd2).exists_lt ((h1.and h2).and h3))
  have hccEq : ComputableInPolyTime enc2 encodeBool
      (fun q : ((α × List Bool) × ℕ) × ℕ ↦
        (List.range (graphOf q.1.1.1).numVertices).all fun i ↦
          q.1.1.2.getD (offCC q.1.1.1 + q.1.2 * (graphOf q.1.1.1).numVertices + i) false ==
          q.1.1.2.getD (offCC q.1.1.1 + q.2 * (graphOf q.1.1.1).numVertices + i) false) := by
    have hn3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ (graphOf r.1.1.1.1).numVertices) :=
      pfst.comp hn2
    have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun r ↦ r.1.1.1.2) :=
      pfst.comp hw2
    have hu3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.1.2) := pfst.comp hu2
    have hv3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.1.2) := pfst.comp hv2
    have hi3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ r.2) := psnd
    have hoffCC3 : ComputableInPolyTime enc3 unaryUnit (fun r ↦ offCC r.1.1.1.1) :=
      pfst.comp hoffCC_enc2
    have hL := pgetD hw3 (padd (padd hoffCC3 (pmul hu3 hn3)) hi3)
    have hR := pgetD hw3 (padd (padd hoffCC3 (pmul hv3 hn3)) hi3)
    exact hn2.forall_lt (hL.beq_bool hR)
  have huInS : ComputableInPolyTime enc2 encodeBool
      (fun q : ((α × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD (offS q.1.1.1 + q.1.2) false) :=
    pgetD hw2 (padd (pfst.comp hoffS_enc1) hu2)
  have hvInS : ComputableInPolyTime enc2 encodeBool
      (fun q : ((α × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD (offS q.1.1.1 + q.2) false) :=
    pgetD hw2 (padd (pfst.comp hoffS_enc1) hv2)
  have hcondEdge : ComputableInPolyTime enc2 encodeBool
      (fun q : ((α × List Bool) × ℕ) × ℕ ↦
        !((!(q.1.1.2.getD (offS q.1.1.1 + q.1.2) false) &&
           !(q.1.1.2.getD (offS q.1.1.1 + q.2) false) &&
           !(decide (q.1.2 = q.2))) && edgeGcFn q) ||
          (List.range (graphOf q.1.1.1).numVertices).all fun i ↦
            q.1.1.2.getD (offCC q.1.1.1 + q.1.2 * (graphOf q.1.1.1).numVertices + i) false ==
            q.1.1.2.getD (offCC q.1.1.1 + q.2 * (graphOf q.1.1.1).numVertices + i) false) :=
    (((huInS.not.and hvInS.not).and (peq hu2 hv2).not).and hedgeGc).not.or hccEq
  have hchkEdgeComp : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦
        (List.range (graphOf p.1).numVertices).all fun u ↦
          (List.range (graphOf p.1).numVertices).all fun v ↦
            !((!(p.2.getD (offS p.1 + u) false) &&
               !(p.2.getD (offS p.1 + v) false) &&
               !(decide (u = v))) && edgeGcFn ((p, u), v)) ||
              (List.range (graphOf p.1).numVertices).all fun i ↦
                p.2.getD (offCC p.1 + u * (graphOf p.1).numVertices + i) false ==
                p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false) :=
    hn.forall_lt ((pfst.comp hn).forall_lt hcondEdge)
  -- Check 5: Tutte inequality (`|S| < #{i < n | Odd #{v ∉ S | cc(v, i)}}`)
  have hcntS : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦
        ((List.range (graphOf p.1).numVertices).filter
          fun v ↦ p.2.getD (offS p.1 + v) false).length) :=
    hn.count_lt (pgetD (pfst.comp hw) (padd hoffS_enc1 psnd))
  have hcompSize : ComputableInPolyTime enc1 unaryUnit
      (fun q : (α × List Bool) × ℕ ↦
        ((List.range (graphOf q.1.1).numVertices).filter fun v ↦
          !(q.1.2.getD (offS q.1.1 + v) false) &&
          q.1.2.getD (offCC q.1.1 + v * (graphOf q.1.1).numVertices + q.2) false).length) := by
    have hvInS2 : ComputableInPolyTime enc2 encodeBool
        (fun r : ((α × List Bool) × ℕ) × ℕ ↦ r.1.1.2.getD (offS r.1.1.1 + r.2) false) :=
      pgetD hw2 (padd (pfst.comp hoffS_enc1) hv2)
    have hvCC2 : ComputableInPolyTime enc2 encodeBool
        (fun r : ((α × List Bool) × ℕ) × ℕ ↦
          r.1.1.2.getD (offCC r.1.1.1 + r.2 * (graphOf r.1.1.1).numVertices + r.1.2) false) :=
      pgetD hw2 (padd (padd hoffCC_enc2 (pmul hv2 hn2)) hu2)
    exact (pfst.comp hn).count_lt (hvInS2.not.and hvCC2)
  have hcntOdd : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦
        ((List.range (graphOf p.1).numVertices).filter fun i ↦
          decide (((List.range (graphOf p.1).numVertices).filter fun v ↦
            !(p.2.getD (offS p.1 + v) false) &&
            p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false).length % 2 =
              1)).length) :=
    hn.count_lt (peq (pmod hcompSize (pconst 2)) (pconst 1))
  have hchkTutte : ComputableInPolyTime enc encodeBool _ := plt hcntS hcntOdd
  let chk (p : α × List Bool) : Bool :=
    ((((List.range (graphOf p.1).numVertices).all fun v ↦
        decide (((List.range (graphOf p.1).numColors).filter
          fun i ↦ p.2.getD (v * (graphOf p.1).numColors + i) false).length = 1)) &&
      isLegal (p.1, (List.range ((graphOf p.1).numVertices * (graphOf p.1).numColors)).map
        fun k ↦ p.2.getD k false)) &&
      ((List.range (graphOf p.1).numVertices).all fun v ↦
        p.2.getD (offS p.1 + v) false ||
          decide (((List.range (graphOf p.1).numVertices).filter
            fun i ↦ p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false).length = 1))) &&
      (((List.range (graphOf p.1).numVertices).all fun u ↦
        (List.range (graphOf p.1).numVertices).all fun v ↦
          !((!(p.2.getD (offS p.1 + u) false) && !(p.2.getD (offS p.1 + v) false) &&
              !(decide (u = v))) && edgeGcFn ((p, u), v)) ||
            (List.range (graphOf p.1).numVertices).all fun i ↦
              p.2.getD (offCC p.1 + u * (graphOf p.1).numVertices + i) false ==
              p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false) &&
      decide (
        ((List.range (graphOf p.1).numVertices).filter
          fun v ↦ p.2.getD (offS p.1 + v) false).length <
        ((List.range (graphOf p.1).numVertices).filter fun i ↦
          decide (((List.range (graphOf p.1).numVertices).filter fun v ↦
            !(p.2.getD (offS p.1 + v) false) &&
            p.2.getD (offCC p.1 + v * (graphOf p.1).numVertices + i) false).length %
              2 = 1)).length))
  have hV_poly : ComputableInPolyTime enc encodeBool (fun p ↦ !(chk p)) :=
    (((hchkValidColor.and hchkLegal).and hchkValidComp).and (hchkEdgeComp.and hchkTutte)).not
  obtain ⟨B, hB⟩ := hgraph.exists_output_length_poly
  let q : Polynomial ℕ := Polynomial.C 2 * B + B * B
  refine inCoNP_iff.mpr ⟨q, fun p ↦ !(chk p), hV_poly, fun x ↦ ?_⟩
  let G := graphOf x
  let n := G.numVertices
  let d := G.numColors
  have hB_len : n + d + (n * d) * (n * d) ≤ B.eval (ea x).length := by
    simpa [G, n, d, length_encodeFinBicoloredGraph] using hB x
  have hq_bound : n * d + n + n * n ≤ q.eval (ea x).length := by
    have hnd : n * d ≤ (n * d) * (n * d) := Nat.le_mul_self (n * d)
    have hnB : n ≤ B.eval (ea x).length := by omega
    have hndB : n * d ≤ B.eval (ea x).length := by omega
    have hnnB : n * n ≤ B.eval (ea x).length * B.eval (ea x).length :=
      Nat.mul_le_mul hnB hnB
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  rw [Set.mem_ofPred_eq, BicoloredGraph.satisfiesForallPMVC_iff]
  constructor
  · intro hforall w _
    by_contra hnot
    change ¬ (!(chk (x, w)) = true) at hnot
    have hce : chk (x, w) = true :=
      Bool.eq_true_of_not_eq_false fun hF ↦ hnot (by rw [hF]; rfl)
    dsimp only [chk] at hce
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at hce
    rcases hce with ⟨⟨⟨hval, hleg⟩, hvcmp⟩, hedge, htut⟩
    have hval' : ∀ v : Fin n,
        (Finset.univ.filter fun i : Fin d ↦ w.getD (v.1 * d + i.1) false = true).card = 1 :=
      fun v ↦ (count_range_eq_finset_filter d _ _ fun _ ↦ Iff.rfl).symm.trans (hval v.1 v.2)
    obtain ⟨c, hc_spec, hslice⟩ := vcSlice_eq_encodeColoring hval'
    rw [hslice, hisLegal_spec x c] at hleg
    let S : Finset (Fin n) := Finset.univ.filter fun v ↦ w.getD (offS x + v.1) false = true
    have hS_card : S.card = ((List.range n).filter fun v ↦ w.getD (offS x + v) false).length :=
      (count_range_eq_finset_filter n (fun v ↦ w.getD (offS x + v) false)
        (fun v : Fin n ↦ w.getD (offS x + v.1) false = true) fun _ ↦ Iff.rfl).symm
    let Gc := (G.toBicoloredGraph.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.toBicoloredGraph.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.toBicoloredGraph.inducedColorGraph c).loopless
    obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
    have hcc_uniq : ∀ {v : Fin n}, v ∉ S →
        ∃! i : Fin n, w.getD (offCC x + v.1 * n + i.1) false = true := by
      intro v hvS
      have hvF : w.getD (offS x + v.1) false = false := by
        simpa [S, Finset.mem_filter] using hvS
      rcases hvcmp v.1 v.2 with hT | hc1
      · rw [hvF] at hT; cases hT
      · have hcard : (Finset.univ.filter fun i : Fin n ↦
            w.getD (offCC x + v.1 * n + i.1) false = true).card = 1 :=
          (count_range_eq_finset_filter n _ _ fun _ ↦ Iff.rfl).symm.trans hc1
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
        refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
        · have hm : i₀ ∈ Finset.univ.filter
              (fun i : Fin n ↦ w.getD (offCC x + v.1 * n + i.1) false = true) := by
            rw [hi₀]; exact Finset.mem_singleton_self i₀
          exact (Finset.mem_filter.mp hm).2
        · have hm : i ∈ ({i₀} : Finset (Fin n)) := by
            rw [← hi₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact Finset.mem_singleton.mp hm
    have hadj_cc : ∀ {u v : Fin n}, u ∉ S → v ∉ S → Gc.Adj u v →
        ∀ i : Fin n,
          w.getD (offCC x + u.1 * n + i.1) false =
          w.getD (offCC x + v.1 * n + i.1) false := by
      intro u v huS hvS hadj i
      have hadj' : G.adjColor u (c u) v (c v) = true :=
        (G.inducedColorGraph_adj_iff c u v).mp hadj
      have hne : u.1 ≠ v.1 := fun heq ↦ by
        have huv : u = v := Fin.ext heq
        subst huv; rw [G.loopless] at hadj'; cases hadj'
      have hedg : edgeGcFn (((x, w), u.1), v.1) = true := by
        simp only [edgeGcFn, List.any_eq_true, List.mem_range]
        refine ⟨(c u).1, (c u).2, (c v).1, (c v).2, ?_⟩
        have h1 : w.getD (u.1 * d + (c u).1) false = true := by
          rw [hc_spec u (c u), decide_eq_true rfl]
        have h2 : w.getD (v.1 * d + (c v).1) false = true := by
          rw [hc_spec v (c v), decide_eq_true rfl]
        have h3 : G.edgeMatrix.getD (((u.1 * d + (c u).1) * n + v.1) * d + (c v).1) false =
            true := by
          rw [edgeMatrix_getD]; exact hadj'
        simp only [Bool.and_eq_true]
        exact ⟨⟨h1, h2⟩, h3⟩
      have hcond := hedge u.1 u.2 v.1 v.2
      have huF : w.getD (offS x + u.1) false = false := by
        simpa [S, Finset.mem_filter] using huS
      have hvF : w.getD (offS x + v.1) false = false := by
        simpa [S, Finset.mem_filter] using hvS
      rcases hcond with hfalse | hall
      · rw [huF, hvF, decide_eq_false hne, hedg] at hfalse
        cases hfalse
      · exact beq_iff_eq.mp (hall i.1 i.2)
    have hcomp_idx : ∀ j : Fin m, ∃ i₀ : Fin n, ∀ v ∈ A j, ∀ i : Fin n,
        w.getD (offCC x + v.1 * n + i.1) false = true ↔ i = i₀ := by
      intro j
      obtain ⟨x₀⟩ := (hconn j).nonempty
      have hx₀_A : x₀.1.1 ∈ A j := by
        simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using x₀.2
      have hx₀_notS : x₀.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h hx₀_A
      obtain ⟨i₀, hi₀, hi₀_uniq⟩ := hcc_uniq hx₀_notS
      refine ⟨i₀, fun v hvA i ↦ ?_⟩
      have hv_coe : (⟨v, hV ▸ Set.mem_univ v⟩ : V(Gc)) ∈
          ((A j).map (vertexSetEmb Gc hV) : Set V(Gc)) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hvA, Subtype.ext (vertexSetEmb_apply Gc hV v)⟩)
      let y : ((A j).map (vertexSetEmb Gc hV) : Set V(Gc)) := ⟨⟨v, hV ▸ Set.mem_univ v⟩, hv_coe⟩
      obtain ⟨p⟩ := (hconn j).preconnected x₀ y
      have hwalk : ∀ {a b : ((A j).map (vertexSetEmb Gc hV) : Set V(Gc))},
          (Gc.toSimpleGraph.induce ((A j).map (vertexSetEmb Gc hV) : Set V(Gc))).Walk a b →
          w.getD (offCC x + b.1.1.1 * n + i.1) false =
          w.getD (offCC x + a.1.1.1 * n + i.1) false := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons a z b hac _ ih =>
          have haA : a.1.1 ∈ A j := by
            simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using a.2
          have hzA : z.1.1 ∈ A j := by
            simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using z.2
          have haS : a.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h haA
          have hzS : z.1.1 ∉ S := fun h ↦ Finset.disjoint_left.mp (hdisjS j) h hzA
          have hadj : Gc.Adj a.1.1 z.1.1 := (Gc.toSimpleGraph_adj_iff a.1 z.1).mp hac
          exact ih.trans (hadj_cc haS hzS hadj i).symm
      rw [hwalk p]
      exact ⟨fun h ↦ hi₀_uniq i h, fun h ↦ h ▸ hi₀⟩
    let label : Fin m → Fin n := fun j ↦ (hcomp_idx j).choose
    have hlabel : ∀ j : Fin m, ∀ v ∈ A j, ∀ i : Fin n,
        w.getD (offCC x + v.1 * n + i.1) false = true ↔ i = label j :=
      fun j ↦ (hcomp_idx j).choose_spec
    let bucket : Fin n → Finset (Fin n) := fun i ↦
      Finset.univ.filter fun v : Fin n ↦ v ∉ S ∧ w.getD (offCC x + v.1 * n + i.1) false = true
    have hbucket_eq : ∀ i : Fin n,
        bucket i = (Finset.univ.filter fun j : Fin m ↦ label j = i).biUnion A := by
      intro i
      ext v
      simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hvS, hvcc⟩
        rcases hcov v with hS | ⟨j, hj⟩
        · exact (hvS hS).elim
        · exact ⟨j, ((hlabel j v hj i).mp hvcc).symm, hj⟩
      · rintro ⟨j, hji, hj⟩
        exact ⟨fun hS ↦ Finset.disjoint_left.mp (hdisjS j) hS hj, (hlabel j v hj i).mpr hji.symm⟩
    have hbucket_card : ∀ i : Fin n,
        (bucket i).card = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ label j = i), (A j).card :=
      fun i ↦ by
        rw [hbucket_eq i, Finset.card_biUnion]
        intro j₁ _ j₂ _ hne
        exact hpair hne
    have hbucket_list : ∀ i : Fin n,
        ((List.range n).filter fun v ↦
          !(w.getD (offS x + v) false) && w.getD (offCC x + v * n + i.1) false).length =
        (bucket i).card := fun i ↦
      count_range_eq_finset_filter n _ _ fun v ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
        cases w.getD (offS x + v.1) false <;> simp
    let oddI : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Odd (bucket i).card
    let oddJ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
    have hoddI_list : oddI.card =
        ((List.range n).filter fun i ↦
          decide (((List.range n).filter fun v ↦
            !(w.getD (offS x + v) false) &&
            w.getD (offCC x + v * n + i) false).length % 2 = 1)).length :=
      (count_range_eq_finset_filter n _ _ fun i ↦ by
        simp only [decide_eq_true_eq, hbucket_list i, Nat.odd_iff]).symm
    have hinj : ∀ i ∈ oddI, ∃ j ∈ oddJ, label j = i := by
      intro i hi
      have hodd : Odd (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ label j = i), (A j).card) := by
        rw [← hbucket_card i]
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨j, hjf, hjodd⟩ := odd_exists_mem_of_odd_sum _ _ hodd
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjodd⟩, (Finset.mem_filter.mp hjf).2⟩
    have hodd_le : oddI.card ≤ oddJ.card := by
      by_cases hm : m = 0
      · subst hm
        have hemp : oddI = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi; exact Fin.elim0 (hinj i hi).choose
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        let f : Fin n → Fin m := fun i ↦ if h : i ∈ oddI then (hinj i h).choose else ⟨0, hm_pos⟩
        have hmaps : Set.MapsTo f oddI oddJ := fun i hi ↦ by
          rw [Finset.mem_coe] at hi ⊢
          simp only [f, hi, ↓reduceDIte]
          exact (hinj i hi).choose_spec.1
        have hinjOn : Set.InjOn f oddI := fun i₁ hi₁ i₂ hi₂ heq ↦ by
          rw [Finset.mem_coe] at hi₁ hi₂
          simp only [f, hi₁, hi₂, ↓reduceDIte] at heq
          rw [← (hinj i₁ hi₁).choose_spec.2, ← (hinj i₂ hi₂).choose_spec.2, heq]
        exact Finset.card_le_card_of_injOn f hmaps hinjOn
    have hcount := oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov
      hconn (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV]
      refine ⟨S, ?_⟩
      change S.card < oddComponentsCount Gc hV S
      rw [hcount]
      change S.card < oddJ.card
      have hS_lt_oddI : S.card < oddI.card := by
        rw [hS_card, hoddI_list]; exact htut
      omega
    exact hno_pm ((G.toBicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph c).mp
      (hforall c hleg))
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨c, hcC, hno_col⟩ := hnot
    let Gc := (G.toBicoloredGraph.inducedColorGraph c).toGraph
    let hV : V(Gc) = Set.univ := (G.toBicoloredGraph.inducedColorGraph c).vertexSet_eq_univ
    let _ : Gc.Loopless := (G.toBicoloredGraph.inducedColorGraph c).loopless
    have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
      rwa [← G.toBicoloredGraph.hasPerfectMatchingWithColoring_iff_inducedColorGraph c]
    rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV] at hno_pm
    obtain ⟨S, hS_tutte⟩ := hno_pm
    obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
    have hrep_j : ∀ j : Fin m, ∃ v : Fin n, v ∈ A j := fun j ↦ by
      obtain ⟨y⟩ := (hconn j).nonempty
      have hyA : y.1.1 ∈ A j := by
        simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using y.2
      exact ⟨y.1.1, hyA⟩
    let rep : Fin m → Fin n := fun j ↦ (hrep_j j).choose
    have hrep_mem : ∀ j : Fin m, rep j ∈ A j := fun j ↦ (hrep_j j).choose_spec
    have hrep_inj : Function.Injective rep := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact Finset.disjoint_left.mp (hpair hne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
    let w_vc : List Bool := encodeColoring n d c
    let w_S : List Bool := (List.finRange n).map fun v ↦ decide (v ∈ S)
    let w_cc : List Bool := (List.finRange n).flatMap fun v ↦
      (List.finRange n).map fun i ↦ decide (∃ j : Fin m, rep j = i ∧ v ∈ A j)
    let w : List Bool := w_vc ++ w_S ++ w_cc
    have hw_vc_len : w_vc.length = n * d := length_encodeColoring n d c
    have hw_S_len : w_S.length = n := by simp [w_S]
    have hw_cc_len : w_cc.length = n * n := by
      rw [length_flatMap_const _ _ n (fun _ ↦ by simp), List.length_finRange]
    have hw_len : w.length ≤ q.eval (ea x).length := by
      have hlen : w.length = n * d + n + n * n := by
        simp [w, hw_vc_len, hw_S_len, hw_cc_len]; omega
      omega
    have hget_vc : ∀ (v : Fin n) (i : Fin d),
        w.getD (v.1 * d + i.1) false = decide (c v = i) := by
      intro v i
      have hlt : v.1 * d + i.1 < n * d := by
        have hv := v.2; have hi := i.2
        have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hv)
        nlinarith
      rw [show w = w_vc ++ (w_S ++ w_cc) by simp [w, List.append_assoc],
        getD_append_left_eq _ _ false (by rw [hw_vc_len]; exact hlt)]
      exact encodeColoring_getD n d c v i
    have hget_S : ∀ v : Fin n, w.getD (offS x + v.1) false = decide (v ∈ S) := by
      intro v
      rw [show w = w_vc ++ (w_S ++ w_cc) by simp [w, List.append_assoc]]
      have hlen : offS x = w_vc.length := by simp [offS, G, n, d, hw_vc_len]
      have hv_len : v.1 < w_S.length := by rw [hw_S_len]; exact v.2
      rw [hlen, getD_append_right_eq, getD_append_left_eq _ _ false hv_len,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact v.2), List.getElem_finRange]
      rfl
    have hget_cc : ∀ v i : Fin n,
        w.getD (offCC x + v.1 * n + i.1) false = decide (∃ j : Fin m, rep j = i ∧ v ∈ A j) := by
      intro v i
      rw [show w = (w_vc ++ w_S) ++ w_cc by rfl]
      have hlen : (w_vc ++ w_S).length = offCC x := by
        simp [offCC, offS, G, n, d, hw_vc_len, hw_S_len]
      rw [add_assoc, ← hlen, getD_append_right_eq, List.getD_eq_getElem?_getD,
        getElem?_flatMap_const (m := n) (fun _ ↦ by simp) _ v.1 i.1 i.2]
      simp [v.2, i.2]
    have hw_slice : ((List.range (n * d)).map fun k ↦ w.getD k false) = encodeColoring n d c := by
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      simp only [List.length_map, List.length_range] at hk
      rw [List.getElem_map, List.getElem_range]
      rw [show w = w_vc ++ (w_S ++ w_cc) by simp [w, List.append_assoc],
        getD_append_left_eq _ _ false (by rw [hw_vc_len]; exact hk),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rwa [hw_vc_len])]
      rfl
    have h1 : ((List.range n).all fun v ↦
        decide (((List.range d).filter fun i ↦ w.getD (v * d + i) false).length = 1)) = true := by
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      intro v hv
      let vf : Fin n := ⟨v, hv⟩
      have hfilt : ((List.range d).filter fun i ↦ w.getD (v * d + i) false).length =
          (Finset.univ.filter fun i : Fin d ↦ c vf = i).card :=
        count_range_eq_finset_filter d _ _ fun i ↦ by
          rw [show v = vf.1 from rfl, hget_vc vf i, decide_eq_true_eq, eq_comm]
      have hsing : (Finset.univ.filter fun i : Fin d ↦ c vf = i) = {c vf} := by
        ext i; simp [eq_comm]
      rw [hfilt, hsing, Finset.card_singleton]
    have h2 : isLegal (x, (List.range (n * d)).map fun k ↦ w.getD k false) = true := by
      rw [hw_slice]
      exact (hisLegal_spec x c).mpr hcC
    have h3 : ((List.range n).all fun v ↦
        w.getD (offS x + v) false ||
          decide (((List.range n).filter fun i ↦ w.getD (offCC x + v * n + i) false).length = 1)) =
        true := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      intro v hv
      let vf : Fin n := ⟨v, hv⟩
      by_cases hvS : vf ∈ S
      · left
        change w.getD (offS x + vf.1) false = true
        rw [hget_S vf, decide_eq_true_eq]; exact hvS
      · right
        rcases hcov vf with hS | ⟨j₀, hj₀⟩
        · exact (hvS hS).elim
        · have hfilt : ((List.range n).filter fun i ↦ w.getD (offCC x + v * n + i) false).length =
              (Finset.univ.filter fun i : Fin n ↦
                ∃ j : Fin m, rep j = i ∧ vf ∈ A j).card :=
            count_range_eq_finset_filter n _ _ fun i ↦ by
              rw [show v = vf.1 from rfl, hget_cc vf i, decide_eq_true_eq]
          have hsing : (Finset.univ.filter fun i : Fin n ↦ ∃ j : Fin m, rep j = i ∧ vf ∈ A j) =
              {rep j₀} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            refine ⟨?_, fun h ↦ ⟨j₀, h.symm, hj₀⟩⟩
            rintro ⟨j, rfl, hj⟩
            have heq : j = j₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hpair hne) hj hj₀
            exact congrArg rep heq
          rw [hfilt, hsing, Finset.card_singleton]
    have h4 : ((List.range n).all fun u ↦ (List.range n).all fun v ↦
        !((!(w.getD (offS x + u) false) && !(w.getD (offS x + v) false) &&
            !(decide (u = v))) && edgeGcFn (((x, w), u), v)) ||
          (List.range n).all fun i ↦
            w.getD (offCC x + u * n + i) false ==
            w.getD (offCC x + v * n + i) false) = true := by
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq]
      intro u hu v hv
      let uf : Fin n := ⟨u, hu⟩
      let vf : Fin n := ⟨v, hv⟩
      by_cases huS : uf ∈ S
      · left; left; left; left
        change w.getD (offS x + uf.1) false = true
        rw [hget_S uf, decide_eq_true_eq]; exact huS
      · by_cases hvS : vf ∈ S
        · left; left; left; right
          change w.getD (offS x + vf.1) false = true
          rw [hget_S vf, decide_eq_true_eq]; exact hvS
        · by_cases huv : u = v
          · left; left; right; simp [huv]
          · by_cases hedg : edgeGcFn (((x, w), u), v) = true
            · right
              intro i hi
              let ifin : Fin n := ⟨i, hi⟩
              simp only [edgeGcFn, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hedg
              obtain ⟨a, ha, b, hb, ⟨hwa, hwb⟩, hmat_ab⟩ := hedg
              let af : Fin d := ⟨a, ha⟩
              let bf : Fin d := ⟨b, hb⟩
              have hca : c uf = af := by
                have := hget_vc uf af
                change w.getD (u * d + a) false = decide (c uf = af) at this
                rw [hwa] at this; exact of_decide_eq_true this.symm
              have hcb : c vf = bf := by
                have := hget_vc vf bf
                change w.getD (v * d + b) false = decide (c vf = bf) at this
                rw [hwb] at this; exact of_decide_eq_true this.symm
              have hadj : G.adjColor uf (c uf) vf (c vf) = true := by
                rw [hca, hcb, ← edgeMatrix_getD G uf af vf bf]
                exact hmat_ab
              have hadjGc : Gc.Adj uf vf := (G.inducedColorGraph_adj_iff c uf vf).mpr hadj
              rcases hcov uf with h | ⟨j₁, hj₁⟩; · exact (huS h).elim
              rcases hcov vf with h | ⟨j₂, hj₂⟩; · exact (hvS h).elim
              have hj12 : j₁ = j₂ := by
                by_contra hne
                exact hno hne hj₁ hj₂ hadjGc
              subst hj12
              have h1' : w.getD (offCC x + u * n + i) false =
                  decide (∃ j : Fin m, rep j = ifin ∧ uf ∈ A j) := hget_cc uf ifin
              have h2' : w.getD (offCC x + v * n + i) false =
                  decide (∃ j : Fin m, rep j = ifin ∧ vf ∈ A j) := hget_cc vf ifin
              rw [h1', h2']
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · rintro ⟨j, hj_rep, huj⟩
                have heq : j = j₁ := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hpair hne) huj hj₁
                exact ⟨j₁, heq ▸ hj_rep, hj₂⟩
              · rintro ⟨j, hj_rep, hvj⟩
                have heq : j = j₁ := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hpair hne) hvj hj₂
                exact ⟨j₁, heq ▸ hj_rep, hj₁⟩
            · left; right; exact Bool.eq_false_iff.mpr hedg
    have h5 : decide (
        ((List.range n).filter fun v ↦ w.getD (offS x + v) false).length <
        ((List.range n).filter fun i ↦
          decide (((List.range n).filter fun v ↦
            !(w.getD (offS x + v) false) &&
            w.getD (offCC x + v * n + i) false).length % 2 = 1)).length) =
        true := by
      rw [decide_eq_true_eq]
      have hS_eq : ((List.range n).filter fun v ↦ w.getD (offS x + v) false).length = S.card :=
        (count_range_eq_finset_filter n (fun v ↦ w.getD (offS x + v) false)
          (fun v : Fin n ↦ v ∈ S) fun v ↦ by rw [hget_S v, decide_eq_true_eq]).trans
          (congrArg Finset.card (by ext v; simp))
      have hbucket_size : ∀ i : Fin n,
          ((List.range n).filter fun v ↦
            !(w.getD (offS x + v) false) && w.getD (offCC x + v * n + i.1) false).length =
          (Finset.univ.filter fun v : Fin n ↦
            v ∉ S ∧ ∃ j : Fin m, rep j = i ∧ v ∈ A j).card := fun i ↦
        count_range_eq_finset_filter n
          (fun v ↦ !(w.getD (offS x + v) false) && w.getD (offCC x + v * n + i.1) false)
          (fun v : Fin n ↦ v ∉ S ∧ ∃ j : Fin m, rep j = i ∧ v ∈ A j)
          fun v ↦ by
            rw [Bool.and_eq_true, Bool.not_eq_true', hget_S v, hget_cc v i,
              decide_eq_false_iff_not, decide_eq_true_eq]
      have hodd_eq :
          ((List.range n).filter fun i ↦
            decide (((List.range n).filter fun v ↦
              !(w.getD (offS x + v) false) &&
              w.getD (offCC x + v * n + i) false).length % 2 = 1)).length =
          (Finset.univ.filter fun j : Fin m ↦ Odd (A j).card).card := by
        have hf1 : ((List.range n).filter fun i ↦
            decide (((List.range n).filter fun v ↦
              !(w.getD (offS x + v) false) &&
              w.getD (offCC x + v * n + i) false).length % 2 = 1)) =
            (List.range n).filter fun i ↦
              if h : i < n then decide (((List.range n).filter fun v ↦
                !(w.getD (offS x + v) false) &&
                w.getD (offCC x + v * n + (⟨i, h⟩ : Fin n).1) false).length % 2 = 1)
              else false :=
          List.filter_congr fun i hi ↦ by simp [List.mem_range.mp hi]
        rw [hf1, count_range_finset_filter n fun i ↦
          decide (((List.range n).filter fun v ↦
            !(w.getD (offS x + v) false) &&
            w.getD (offCC x + v * n + i.1) false).length % 2 = 1)]
        let oddI := Finset.univ.filter fun i : Fin n ↦
          decide (((List.range n).filter fun v ↦
            !(w.getD (offS x + v) false) &&
            w.getD (offCC x + v * n + i.1) false).length % 2 = 1) = true
        let oddJ := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
        change oddI.card = oddJ.card
        have himg : oddJ.image rep = oddI := by
          ext i
          simp only [oddI, oddJ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            decide_eq_true_eq, hbucket_size i, ← Nat.odd_iff]
          constructor
          · rintro ⟨j, hjodd, rfl⟩
            have hset : (Finset.univ.filter fun v : Fin n ↦
                v ∉ S ∧ ∃ j' : Fin m, rep j' = rep j ∧ v ∈ A j') = A j := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, j', hj', hvj'⟩ ↦ hrep_inj hj' ▸ hvj',
                fun hv ↦ ⟨fun hS ↦ Finset.disjoint_left.mp (hdisjS j) hS hv, j, rfl, hv⟩⟩
            rwa [hset]
          · intro hodd
            by_cases hi : ∃ j : Fin m, rep j = i
            · obtain ⟨j, rfl⟩ := hi
              have hset : (Finset.univ.filter fun v : Fin n ↦
                  v ∉ S ∧ ∃ j' : Fin m, rep j' = rep j ∧ v ∈ A j') = A j := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨_, j', hj', hvj'⟩ ↦ hrep_inj hj' ▸ hvj',
                  fun hv ↦ ⟨fun hS ↦ Finset.disjoint_left.mp (hdisjS j) hS hv, j, rfl, hv⟩⟩
              rw [hset] at hodd
              exact ⟨j, hodd, rfl⟩
            · have hemp : (Finset.univ.filter fun v : Fin n ↦
                  v ∉ S ∧ ∃ j : Fin m, rep j = i ∧ v ∈ A j) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro v hv
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
                exact hi ⟨hv.2.choose, hv.2.choose_spec.1⟩
              rw [hemp, Finset.card_empty] at hodd
              exact absurd hodd Nat.not_odd_zero
        rw [← himg, Finset.card_image_of_injective _ hrep_inj]
      have hcount := oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov
        hconn (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
      rw [hS_eq, hodd_eq, ← hcount]
      exact hS_tutte
    have hV_true := hall w hw_len
    change (!(chk (x, w))) = true at hV_true
    have hchk_true : chk (x, w) = true := by
      dsimp only [chk]
      dsimp only [G, n, d] at h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
      rfl
    rw [hchk_true] at hV_true
    cases hV_true

end Papers.arxiv_2301_09833
