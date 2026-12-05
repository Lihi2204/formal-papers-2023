module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Complexity
public import Papers.arxiv_2301_01696.GridMinor
import Papers.arxiv_2301_01696.GridMinorAPI

import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Grid-Minor Host Builder and `⊕W[1]`-Hardness Bridge

This module certifies polynomial-time computability of `gridMinorHost` and proves that any
computable family `certOf : ℕ → GridMinorCert` of valid `k × k` grid-minor certificates (for
`k ≥ 2`) inside a graph class `𝒬` yields a non-adaptive parameterised query-list reduction
`⊕Clique ≤^{fpt}_T ⊕cp-Hom(𝒬)`, establishing `⊕W[1]`-hardness of `⊕cp-Hom(𝒬)`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Polynomial-Time Certificate for `gridMinorHost` -/

section GridMinorHostPolyTime

private theorem computableInPolyTime_inBag :
    ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => inBag p.1 p.2)
      (encPair (encList (encPair encNat (encPair encNat encNat))) encNat) encBool := by
  let encE := encPair encNat (encPair encNat encNat)
  let encP := encPair (encList encE) encNat
  simp only [inBag_def]
  have hkeys : ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => p.1.map Prod.fst)
      encP (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encPair encNat encNat))).comp
      (ComputableInPolyTime.fst (encList encE) encNat)
  exact ComputableInPolyTime.decide_mem hkeys (ComputableInPolyTime.snd (encList encE) encNat)

private theorem computableInPolyTime_cellCoord :
    ComputableInPolyTime (fun p : List (ℕ × (ℕ × ℕ)) × ℕ => cellCoord p.1 p.2)
      (encPair (encList (encPair encNat (encPair encNat encNat))) encNat)
      (encPair encNat encNat) := by
  let encNN := encPair encNat encNat
  let encE := encPair encNat encNN
  let encP := encPair (encList encE) encNat
  simp only [cellCoord_def]
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
        if r.2.1 = r.1.1 then r.2.2 else r.1.2)
      (encPair (encPair encNat encNN) encE) encNN := by
    let encS := encPair (encPair encNat encNN) encE
    have hq : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => r.1.1) encS encNat :=
      (ComputableInPolyTime.fst encNat encNN).comp (ComputableInPolyTime.fst _ _)
    have hacc : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => r.1.2) encS encNN :=
      (ComputableInPolyTime.snd encNat encNN).comp (ComputableInPolyTime.fst _ _)
    have he1 : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => r.2.1) encS encNat :=
      (ComputableInPolyTime.fst encNat encNN).comp (ComputableInPolyTime.snd _ _)
    have he2 : ComputableInPolyTime (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => r.2.2) encS encNN :=
      (ComputableInPolyTime.snd encNat encNN).comp (ComputableInPolyTime.snd _ _)
    have hite : ComputableInPolyTime
        (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) =>
          if decide (r.2.1 = r.1.1) = true then r.2.2 else r.1.2) encS encNN :=
      ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' he1 hq) he2 hacc
    have heq : (fun r : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => if r.2.1 = r.1.1 then r.2.2 else r.1.2) =
        fun r => if decide (r.2.1 = r.1.1) = true then r.2.2 else r.1.2 := by
      funext r; simp
    rw [heq]; exact hite
  refine ComputableInPolyTime.foldlWith (encA := encE) (encL := encList encE) (encP := encNat)
    (encB := encNN) (par := Prod.snd) (list := Prod.fst) (init := fun _ => (0, 0))
    (step := fun q acc e => if e.1 = q then e.2 else acc)
    (ComputableInPolyTime.snd (encList encE) encNat)
    (ComputableInPolyTime.fst (encList encE) encNat)
    (ComputableInPolyTime.const (0, 0)) hstep
    (B := fun p => (encNN (0, 0)).length + (encP p).length)
    (PolyBounded.of_forall_le ((encNN (0, 0)).length + 1) 1 fun p => by
      dsimp only [encP, encE, encNN]
      simp only [pow_one, length_encPair]
      nlinarith)
    fun p i _ => ?_
  have hmem_or : ∀ (l : List (ℕ × (ℕ × ℕ))) (acc : ℕ × ℕ),
      (l.foldl (fun a e => if e.1 = p.2 then e.2 else a) acc) = acc ∨
      ∃ e ∈ l, l.foldl (fun a e => if e.1 = p.2 then e.2 else a) acc = e.2 := by
    intro l
    induction l with
    | nil => intro acc; exact Or.inl rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih (if x.1 = p.2 then x.2 else acc) with h | ⟨e, he, h⟩
      · rw [h]
        split_ifs
        · exact Or.inr ⟨x, List.mem_cons_self, rfl⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨e, List.mem_cons_of_mem x he, h⟩
  rcases hmem_or (p.1.take i) (0, 0) with h | ⟨e, he, h⟩
  · rw [h]; omega
  · rw [h]
    have he' : e ∈ p.1 := List.mem_of_mem_take he
    have h1 : (encNN e.2).length ≤ (encE e).length := length_le_encPair_right encNat encNN e
    have h2 : (encE e).length ≤ (encList encE p.1).length := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => 2 * (encE a).length + 1) he')
      rw [length_encList]
      omega
    have h3 : (encList encE p.1).length ≤ (encP p).length :=
      length_le_encPair_left (encList encE) encNat p
    omega

theorem computableInPolyTime_gridPairValid :
    ComputableInPolyTime
      (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) =>
        gridPairValid r.1.1.1.1 r.1.1.1.2 r.1.1.2.1 r.1.1.2.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat))
        encUnary) encUnary) encBool := by
  let encGL := encPair encGraph (encList encNat)
  let encNN := encPair encNat encNat
  let encA := encPair encGL encNN
  let encB := encPair encA encUnary
  let encR := encPair encB encUnary
  simp only [gridPairValid_def]
  have hGL : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.1)
      encR encGL :=
    (ComputableInPolyTime.fst encGL encNN).comp
      ((ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.fst encB encUnary))
  have hG : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.1.1)
      encR encGraph :=
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp hGL
  have hgs : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.1.2)
      encR (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp hGL
  have hIJ : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.2)
      encR encNN :=
    (ComputableInPolyTime.snd encGL encNN).comp
      ((ComputableInPolyTime.fst encA encUnary).comp (ComputableInPolyTime.fst encB encUnary))
  have hi : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.2.1)
      encR encNat := (ComputableInPolyTime.fst encNat encNat).comp hIJ
  have hj : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.1.2.2)
      encR encNat := (ComputableInPolyTime.snd encNat encNat).comp hIJ
  have hu : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.1.2)
      encR encUnary :=
    (ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.fst encB encUnary)
  have hv : ComputableInPolyTime (fun r : ((((Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) => r.2)
      encR encUnary :=
    ComputableInPolyTime.snd encB encUnary
  have huB := ComputableInPolyTime.unary_to_binary.comp hu
  have hvB := ComputableInPolyTime.unary_to_binary.comp hv
  have hgu := ComputableInPolyTime.listGetDWithInput hgs hu 0
  have hgv := ComputableInPolyTime.listGetDWithInput hgs hv 0
  have h1 := ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hi hj)
    (ComputableInPolyTime.decide_eq' huB hvB)
  have h2 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hi hj)
      (ComputableInPolyTime.binary_lt' huB hvB))
    (Graph.computableInPolyTime_adjBool_comp hG hgu hgv)
  have h3 := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hj hi)
      (ComputableInPolyTime.binary_lt' hvB huB))
    (Graph.computableInPolyTime_adjBool_comp hG hgv hgu)
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' h1 h2) h3

private theorem computableInPolyTime_gridEdgeCompat :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        gridEdgeCompat r.1.1.1 r.1.2.1 r.1.1.2 r.1.2.2 r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) encBool := by
  let encNN := encPair encNat encNat
  let encUU := encPair encUnary encUnary
  let encL := encPair encNN encNN
  let encR := encPair encUU encUU
  let encAll := encPair encL encR
  simp only [gridEdgeCompat_def]
  have hi1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.1.1)
      encAll encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.fst encNN encNN).comp (ComputableInPolyTime.fst encL encR))
  have hi2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.1.2)
      encAll encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.fst encNN encNN).comp (ComputableInPolyTime.fst encL encR))
  have hj1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.1)
      encAll encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNN encNN).comp (ComputableInPolyTime.fst encL encR))
  have hj2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2.2)
      encAll encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNN encNN).comp (ComputableInPolyTime.fst encL encR))
  have hu1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.1)
      encAll encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst encUU encUU).comp (ComputableInPolyTime.snd encL encR)))
  have hv1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1.2)
      encAll encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.fst encUU encUU).comp (ComputableInPolyTime.snd encL encR)))
  have hu2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.2.1)
      encAll encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd encUU encUU).comp (ComputableInPolyTime.snd encL encR)))
  have hv2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.2.2)
      encAll encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd encUnary encUnary).comp
        ((ComputableInPolyTime.snd encUU encUU).comp (ComputableInPolyTime.snd encL encR)))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hi1 hi2))
      (ComputableInPolyTime.decide_eq' hu1 hu2))
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hj1 hj2))
      (ComputableInPolyTime.decide_eq' hv1 hv2))

private theorem computableInPolyTime_gridMinorHostVertsWithCol :
    ComputableInPolyTime
      (fun p : GridMinorCert × Graph => gridMinorHostVertsWithCol p.1 p.2)
      (encPair encGridMinorCert encGraph) (encList (encPair encNat encNat)) := by
  let encP := encPair encGridMinorCert encGraph
  let encNN := encPair encNat encNat
  let encCell := encList (encPair encNat encNN)
  simp only [gridMinorHostVertsWithCol_def]
  have hQ : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern) encP encGraph :=
    encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hcell : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.cell) encP encCell :=
    encGridMinorCert_cell_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hG : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.2) encP encGraph :=
    ComputableInPolyTime.snd encGridMinorCert encGraph
  have hqs : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hQ
  have hgs : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.2.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hrq : ComputableInPolyTime
      (fun p : GridMinorCert × Graph => List.range p.1.pattern.distinctVertices.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length (enc := encNat)).comp hqs)
  refine ComputableInPolyTime.flatMapWithInput hrq ?_
  let encS := encPair encP encUnary
  have hp : ComputableInPolyTime (fun s : (GridMinorCert × Graph) × ℕ => s.1) encS encP :=
    ComputableInPolyTime.fst encP encUnary
  have hidx : ComputableInPolyTime (fun s : (GridMinorCert × Graph) × ℕ => s.2) encS encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hq : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ => s.1.1.pattern.distinctVertices.getD s.2 0)
      encS encNat :=
    ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hidx 0
  have hn : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ => s.1.2.distinctVertices.length) encS encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp (hgs.comp hp)
  have hstride : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ =>
        s.1.2.distinctVertices.length * s.1.2.distinctVertices.length + 2) encS encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hn hn)
      (ComputableInPolyTime.const 2)
  have hcond : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ =>
        inBag s.1.1.cell (s.1.1.pattern.distinctVertices.getD s.2 0)) encS encBool :=
    computableInPolyTime_inBag.comp ((hcell.comp hp).prod hq)
  have hthen : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ =>
        let q := s.1.1.pattern.distinctVertices.getD s.2 0
        let gs := s.1.2.distinctVertices
        let n := gs.length
        let stride := n * n + 2
        let ij := cellCoord s.1.1.cell q
        ((List.range n).flatMap fun u =>
          ((List.range n).filter fun v => gridPairValid s.1.2 gs ij.1 ij.2 u v).map fun v =>
            (s.2 * stride + u * n + v, q)) ++ [(s.2 * stride + n * n + 1, q)])
      encS (encList encNN) := by
    have hreg : ComputableInPolyTime
        (fun s : (GridMinorCert × Graph) × ℕ =>
          let q := s.1.1.pattern.distinctVertices.getD s.2 0
          let gs := s.1.2.distinctVertices
          let n := gs.length
          let stride := n * n + 2
          let ij := cellCoord s.1.1.cell q
          (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => gridPairValid s.1.2 gs ij.1 ij.2 u v).map fun v =>
              (s.2 * stride + u * n + v, q))
        encS (encList encNN) := by
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
      let encT := encPair encS encUnary
      have hs : ComputableInPolyTime (fun t : ((GridMinorCert × Graph) × ℕ) × ℕ => t.1) encT encS :=
        ComputableInPolyTime.fst encS encUnary
      have hu : ComputableInPolyTime (fun t : ((GridMinorCert × Graph) × ℕ) × ℕ => t.2) encT
          encUnary := ComputableInPolyTime.snd encS encUnary
      have hfilt : ComputableInPolyTime
          (fun t : ((GridMinorCert × Graph) × ℕ) × ℕ =>
            (List.range t.1.1.2.distinctVertices.length).filter fun v =>
              gridPairValid t.1.1.2 t.1.1.2.distinctVertices
                (cellCoord t.1.1.1.cell (t.1.1.1.pattern.distinctVertices.getD t.1.2 0)).1
                (cellCoord t.1.1.1.cell (t.1.1.1.pattern.distinctVertices.getD t.1.2 0)).2 t.2 v)
          encT (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput
          (ComputableInPolyTime.range.comp (hn.comp hs)) ?_
        let encU := encPair encT encUnary
        have ht : ComputableInPolyTime (fun x : (((GridMinorCert × Graph) × ℕ) × ℕ) × ℕ => x.1)
            encU encT := ComputableInPolyTime.fst encT encUnary
        have hv : ComputableInPolyTime (fun x : (((GridMinorCert × Graph) × ℕ) × ℕ) × ℕ => x.2)
            encU encUnary := ComputableInPolyTime.snd encT encUnary
        have hs' := hs.comp ht
        have hp' := hp.comp hs'
        have hij := computableInPolyTime_cellCoord.comp ((hcell.comp hp').prod (hq.comp hs'))
        have harg := ((((hG.comp hp').prod (hgs.comp hp')).prod hij).prod (hu.comp ht)).prod hv
        exact computableInPolyTime_gridPairValid.comp harg
      refine ComputableInPolyTime.mapWithInput hfilt ?_
      let encU := encPair encT encUnary
      have ht := ComputableInPolyTime.fst encT encUnary
      have hv := ComputableInPolyTime.snd encT encUnary
      have hs' := hs.comp ht
      have hvid := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (hidx.comp hs') (hstride.comp hs'))
            (ComputableInPolyTime.unary_mul' (hu.comp ht) (hn.comp hs')))
          hv)
      exact hvid.prod (hq.comp hs')
    have hdummy : ComputableInPolyTime
        (fun s : (GridMinorCert × Graph) × ℕ =>
          [(s.2 * (s.1.2.distinctVertices.length * s.1.2.distinctVertices.length + 2) +
            s.1.2.distinctVertices.length * s.1.2.distinctVertices.length + 1,
            s.1.1.pattern.distinctVertices.getD s.2 0)])
        encS (encList encNN) :=
      ComputableInPolyTime.cons'
        ((ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' hidx hstride)
              (ComputableInPolyTime.unary_mul' hn hn))
            (ComputableInPolyTime.const 1))).prod hq)
        (ComputableInPolyTime.const [])
    exact ComputableInPolyTime.listAppend' hreg hdummy
  have helse : ComputableInPolyTime
      (fun s : (GridMinorCert × Graph) × ℕ =>
        [(s.2 * (s.1.2.distinctVertices.length * s.1.2.distinctVertices.length + 2) +
          s.1.2.distinctVertices.length * s.1.2.distinctVertices.length,
          s.1.1.pattern.distinctVertices.getD s.2 0)])
      encS (encList encNN) :=
    ComputableInPolyTime.cons'
      ((ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' hidx hstride)
          (ComputableInPolyTime.unary_mul' hn hn))).prod hq)
      (ComputableInPolyTime.const [])
  exact ComputableInPolyTime.ite hcond hthen helse

private theorem gridMinorHost_proj_p :
    ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ => s.1.1)
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)
      (encPair encGridMinorCert encGraph) :=
  (ComputableInPolyTime.fst (encPair encGridMinorCert encGraph) encUnary).comp
    (ComputableInPolyTime.fst (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)

private theorem gridMinorHost_proj_i1 :
    ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ => s.1.2)
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary) encUnary :=
  (ComputableInPolyTime.snd (encPair encGridMinorCert encGraph) encUnary).comp
    (ComputableInPolyTime.fst (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)

private theorem gridMinorHost_proj_n :
    ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
      s.1.1.2.distinctVertices.length)
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary) encUnary :=
  (ComputableInPolyTime.length (enc := encNat)).comp
    ((Graph.computableInPolyTime_distinctVertices.comp
      (ComputableInPolyTime.snd encGridMinorCert encGraph)).comp gridMinorHost_proj_p)

private theorem gridMinorHost_proj_stride :
    ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
      s.1.1.2.distinctVertices.length * s.1.1.2.distinctVertices.length + 2)
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary) encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' gridMinorHost_proj_n gridMinorHost_proj_n)
    (ComputableInPolyTime.const 2)

private theorem gridMinorHost_proj_fv1 :
    ComputableInPolyTime
      (fun a : (((GridMinorCert × Graph) × ℕ) × ℕ) × ℕ =>
        (List.range a.1.1.1.2.distinctVertices.length).filter fun v =>
          gridPairValid a.1.1.1.2 a.1.1.1.2.distinctVertices
            (cellCoord a.1.1.1.1.cell (a.1.1.1.1.pattern.distinctVertices.getD a.1.1.2 0)).1
            (cellCoord a.1.1.1.1.cell (a.1.1.1.1.pattern.distinctVertices.getD a.1.1.2 0)).2
            a.2 v)
      (encPair (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary) encUnary)
      (encList encUnary) := by
  let encP := encPair encGridMinorCert encGraph
  let encS2 := encPair (encPair encP encUnary) encUnary
  let encA := encPair encS2 encUnary
  have hQ := encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hcell := encGridMinorCert_cell_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hG := ComputableInPolyTime.snd encGridMinorCert encGraph
  have hqs := Graph.computableInPolyTime_distinctVertices.comp hQ
  have hgs := Graph.computableInPolyTime_distinctVertices.comp hG
  have hp := gridMinorHost_proj_p
  have hq := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) gridMinorHost_proj_i1 0
  have hsA := ComputableInPolyTime.fst encS2 encUnary
  have hu := ComputableInPolyTime.snd encS2 encUnary
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp (gridMinorHost_proj_n.comp hsA)) ?_
  have ha := ComputableInPolyTime.fst encA encUnary
  have hv := ComputableInPolyTime.snd encA encUnary
  have hsB := hsA.comp ha
  have hij := computableInPolyTime_cellCoord.comp ((hcell.comp (hp.comp hsB)).prod (hq.comp hsB))
  exact computableInPolyTime_gridPairValid.comp
    (((((hG.comp (hp.comp hsB)).prod (hgs.comp (hp.comp hsB))).prod hij).prod
      (hu.comp ha)).prod hv)

private theorem gridMinorHost_proj_fv2 :
    ComputableInPolyTime
      (fun a : (((GridMinorCert × Graph) × ℕ) × ℕ) × ℕ =>
        (List.range a.1.1.1.2.distinctVertices.length).filter fun v =>
          gridPairValid a.1.1.1.2 a.1.1.1.2.distinctVertices
            (cellCoord a.1.1.1.1.cell (a.1.1.1.1.pattern.distinctVertices.getD a.1.2 0)).1
            (cellCoord a.1.1.1.1.cell (a.1.1.1.1.pattern.distinctVertices.getD a.1.2 0)).2
            a.2 v)
      (encPair (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary) encUnary)
      (encList encUnary) := by
  let encP := encPair encGridMinorCert encGraph
  let encS1 := encPair encP encUnary
  let encS2 := encPair encS1 encUnary
  let encA := encPair encS2 encUnary
  have hQ := encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hcell := encGridMinorCert_cell_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hG := ComputableInPolyTime.snd encGridMinorCert encGraph
  have hqs := Graph.computableInPolyTime_distinctVertices.comp hQ
  have hgs := Graph.computableInPolyTime_distinctVertices.comp hG
  have hp := gridMinorHost_proj_p
  have hi2 := ComputableInPolyTime.snd encS1 encUnary
  have hq := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hi2 0
  have hsA := ComputableInPolyTime.fst encS2 encUnary
  have hu := ComputableInPolyTime.snd encS2 encUnary
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp (gridMinorHost_proj_n.comp hsA)) ?_
  have ha := ComputableInPolyTime.fst encA encUnary
  have hv := ComputableInPolyTime.snd encA encUnary
  have hsB := hsA.comp ha
  have hij := computableInPolyTime_cellCoord.comp ((hcell.comp (hp.comp hsB)).prod (hq.comp hsB))
  exact computableInPolyTime_gridPairValid.comp
    (((((hG.comp (hp.comp hsB)).prod (hgs.comp (hp.comp hsB))).prod hij).prod
      (hu.comp ha)).prod hv)

private theorem computableInPolyTime_gridMinorHostEdges_bb :
    ComputableInPolyTime
      (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
        let q₁ := s.1.1.1.pattern.distinctVertices.getD s.1.2 0
        let q₂ := s.1.1.1.pattern.distinctVertices.getD s.2 0
        let gs := s.1.1.2.distinctVertices
        let n := gs.length
        let stride := n * n + 2
        let ij₁ := cellCoord s.1.1.1.cell q₁
        let ij₂ := cellCoord s.1.1.1.cell q₂
        (List.range n).flatMap fun u₁ =>
          ((List.range n).filter fun v₁ => gridPairValid s.1.1.2 gs ij₁.1 ij₁.2 u₁ v₁).flatMap
            fun v₁ =>
              (List.range n).flatMap fun u₂ =>
                ((List.range n).filter fun v₂ =>
                  gridPairValid s.1.1.2 gs ij₂.1 ij₂.2 u₂ v₂ &&
                    gridEdgeCompat ij₁.1 ij₁.2 ij₂.1 ij₂.2 u₁ v₁ u₂ v₂).map fun v₂ =>
                  (s.1.2 * stride + u₁ * n + v₁, s.2 * stride + u₂ * n + v₂))
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  let encP := encPair encGridMinorCert encGraph
  let encS1 := encPair encP encUnary
  let encS2 := encPair encS1 encUnary
  let encNN := encPair encNat encNat
  let encCell := encList (encPair encNat encNN)
  have hQ : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern) encP encGraph :=
    encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hcell : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.cell) encP encCell :=
    encGridMinorCert_cell_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hG : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.2) encP encGraph :=
    ComputableInPolyTime.snd encGridMinorCert encGraph
  have hqs : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hQ
  have hgs : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.2.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hp := gridMinorHost_proj_p
  have hi1 := gridMinorHost_proj_i1
  have hi2 := ComputableInPolyTime.snd encS1 encUnary
  have hq1 := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hi1 0
  have hq2 := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hi2 0
  have hn := gridMinorHost_proj_n
  have hstride := gridMinorHost_proj_stride
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  let encA := encPair encS2 encUnary
  have hsA := ComputableInPolyTime.fst encS2 encUnary
  have hu1 := ComputableInPolyTime.snd encS2 encUnary
  refine ComputableInPolyTime.flatMapWithInput gridMinorHost_proj_fv1 ?_
  let encB := encPair encA encUnary
  have haB := ComputableInPolyTime.fst encA encUnary
  have hv1 := ComputableInPolyTime.snd encA encUnary
  have hsB := hsA.comp haB
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hn.comp hsB)) ?_
  let encC := encPair encB encUnary
  have hbC := ComputableInPolyTime.fst encB encUnary
  have hu2 := ComputableInPolyTime.snd encB encUnary
  have hsC := hsB.comp hbC
  have hfv2 : ComputableInPolyTime
      (fun x : (((((GridMinorCert × Graph) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range x.1.1.1.1.1.2.distinctVertices.length).filter fun v₂ =>
          gridPairValid x.1.1.1.1.1.2 x.1.1.1.1.1.2.distinctVertices
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.2 0)).1
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.2 0)).2 x.2 v₂ &&
          gridEdgeCompat
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.1.2 0)).1
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.1.2 0)).2
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.2 0)).1
            (cellCoord x.1.1.1.1.1.1.cell
              (x.1.1.1.1.1.1.pattern.distinctVertices.getD x.1.1.1.2 0)).2
            x.1.1.2 x.1.2 x.2 v₂) encC (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (hn.comp hsC)) ?_
    have hcD := ComputableInPolyTime.fst encC encUnary
    have hv2 := ComputableInPolyTime.snd encC encUnary
    have hsD := hsC.comp hcD
    have hpD := hp.comp hsD
    have hij1 := computableInPolyTime_cellCoord.comp ((hcell.comp hpD).prod (hq1.comp hsD))
    have hij2 := computableInPolyTime_cellCoord.comp ((hcell.comp hpD).prod (hq2.comp hsD))
    have hgpv := computableInPolyTime_gridPairValid.comp
      (((((hG.comp hpD).prod (hgs.comp hpD)).prod hij2).prod (hu2.comp hcD)).prod hv2)
    have hcompat := computableInPolyTime_gridEdgeCompat.comp
      (((((ComputableInPolyTime.fst encNat encNat).comp hij1).prod
          ((ComputableInPolyTime.fst encNat encNat).comp hij2)).prod
        (((ComputableInPolyTime.snd encNat encNat).comp hij1).prod
          ((ComputableInPolyTime.snd encNat encNat).comp hij2))).prod
        (((hu1.comp (haB.comp (hbC.comp hcD))).prod (hv1.comp (hbC.comp hcD))).prod
          ((hu2.comp hcD).prod hv2)))
    exact ComputableInPolyTime.bool_and' hgpv hcompat
  refine ComputableInPolyTime.mapWithInput hfv2 ?_
  have hcD := ComputableInPolyTime.fst encC encUnary
  have hv2 := ComputableInPolyTime.snd encC encUnary
  have hsD := hsC.comp hcD
  have hvL := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hi1.comp hsD) (hstride.comp hsD))
        (ComputableInPolyTime.unary_mul' (hu1.comp (haB.comp (hbC.comp hcD))) (hn.comp hsD)))
      (hv1.comp (hbC.comp hcD)))
  have hvR := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hi2.comp hsD) (hstride.comp hsD))
        (ComputableInPolyTime.unary_mul' (hu2.comp hcD) (hn.comp hsD)))
      hv2)
  exact hvL.prod hvR

private theorem computableInPolyTime_gridMinorHostEdges_bo :
    ComputableInPolyTime
      (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
        let q₁ := s.1.1.1.pattern.distinctVertices.getD s.1.2 0
        let gs := s.1.1.2.distinctVertices
        let n := gs.length
        let stride := n * n + 2
        let ij₁ := cellCoord s.1.1.1.cell q₁
        (List.range n).flatMap fun u₁ =>
          ((List.range n).filter fun v₁ => gridPairValid s.1.1.2 gs ij₁.1 ij₁.2 u₁ v₁).map fun v₁ =>
            (s.1.2 * stride + u₁ * n + v₁, s.2 * stride + n * n))
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  let encS1 := encPair (encPair encGridMinorCert encGraph) encUnary
  let encS2 := encPair encS1 encUnary
  let encA := encPair encS2 encUnary
  have hi1 := gridMinorHost_proj_i1
  have hi2 := ComputableInPolyTime.snd encS1 encUnary
  have hn := gridMinorHost_proj_n
  have hstride := gridMinorHost_proj_stride
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hsA := ComputableInPolyTime.fst encS2 encUnary
  have hu1 := ComputableInPolyTime.snd encS2 encUnary
  refine ComputableInPolyTime.mapWithInput gridMinorHost_proj_fv1 ?_
  have ha := ComputableInPolyTime.fst encA encUnary
  have hv1 := ComputableInPolyTime.snd encA encUnary
  have hsB := hsA.comp ha
  have hvL := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hi1.comp hsB) (hstride.comp hsB))
        (ComputableInPolyTime.unary_mul' (hu1.comp ha) (hn.comp hsB)))
      hv1)
  have hvR := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (hi2.comp hsB) (hstride.comp hsB))
      (ComputableInPolyTime.unary_mul' (hn.comp hsB) (hn.comp hsB)))
  exact hvL.prod hvR

private theorem computableInPolyTime_gridMinorHostEdges_ob :
    ComputableInPolyTime
      (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
        let q₂ := s.1.1.1.pattern.distinctVertices.getD s.2 0
        let gs := s.1.1.2.distinctVertices
        let n := gs.length
        let stride := n * n + 2
        let ij₂ := cellCoord s.1.1.1.cell q₂
        (List.range n).flatMap fun u₂ =>
          ((List.range n).filter fun v₂ => gridPairValid s.1.1.2 gs ij₂.1 ij₂.2 u₂ v₂).map fun v₂ =>
            (s.1.2 * stride + n * n, s.2 * stride + u₂ * n + v₂))
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  let encS1 := encPair (encPair encGridMinorCert encGraph) encUnary
  let encS2 := encPair encS1 encUnary
  let encA := encPair encS2 encUnary
  have hi1 := gridMinorHost_proj_i1
  have hi2 := ComputableInPolyTime.snd encS1 encUnary
  have hn := gridMinorHost_proj_n
  have hstride := gridMinorHost_proj_stride
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
  have hsA := ComputableInPolyTime.fst encS2 encUnary
  have hu2 := ComputableInPolyTime.snd encS2 encUnary
  refine ComputableInPolyTime.mapWithInput gridMinorHost_proj_fv2 ?_
  have ha := ComputableInPolyTime.fst encA encUnary
  have hv2 := ComputableInPolyTime.snd encA encUnary
  have hsB := hsA.comp ha
  have hvL := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (hi1.comp hsB) (hstride.comp hsB))
      (ComputableInPolyTime.unary_mul' (hn.comp hsB) (hn.comp hsB)))
  have hvR := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (hi2.comp hsB) (hstride.comp hsB))
        (ComputableInPolyTime.unary_mul' (hu2.comp ha) (hn.comp hsB)))
      hv2)
  exact hvL.prod hvR

private theorem computableInPolyTime_gridMinorHostEdges_oo :
    ComputableInPolyTime
      (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ =>
        let n := s.1.1.2.distinctVertices.length
        let stride := n * n + 2
        [(s.1.2 * stride + n * n, s.2 * stride + n * n)])
      (encPair (encPair (encPair encGridMinorCert encGraph) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  let encP := encPair encGridMinorCert encGraph
  let encS1 := encPair encP encUnary
  let encS2 := encPair encS1 encUnary
  have hG := ComputableInPolyTime.snd encGridMinorCert encGraph
  have hgs := Graph.computableInPolyTime_distinctVertices.comp hG
  have hp := gridMinorHost_proj_p
  have hi1 := gridMinorHost_proj_i1
  have hi2 := ComputableInPolyTime.snd encS1 encUnary
  have hn := gridMinorHost_proj_n
  have hstride := gridMinorHost_proj_stride
  exact ComputableInPolyTime.cons'
    ((ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi1 hstride)
        (ComputableInPolyTime.unary_mul' hn hn))).prod
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi2 hstride)
          (ComputableInPolyTime.unary_mul' hn hn))))
    (ComputableInPolyTime.const [])

private theorem computableInPolyTime_gridMinorHostEdges :
    ComputableInPolyTime
      (fun p : GridMinorCert × Graph => gridMinorHostEdges p.1 p.2)
      (encPair encGridMinorCert encGraph) (encList (encPair encNat encNat)) := by
  let encP := encPair encGridMinorCert encGraph
  let encNN := encPair encNat encNat
  let encCell := encList (encPair encNat encNN)
  simp only [gridMinorHostEdges_def]
  have hQ : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern) encP encGraph :=
    encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hcell : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.cell) encP encCell :=
    encGridMinorCert_cell_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hqs : ComputableInPolyTime (fun p : GridMinorCert × Graph => p.1.pattern.distinctVertices)
      encP (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hQ
  have hrq : ComputableInPolyTime
      (fun p : GridMinorCert × Graph => List.range p.1.pattern.distinctVertices.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length (enc := encNat)).comp hqs)
  refine ComputableInPolyTime.flatMapWithInput hrq ?_
  let encS1 := encPair encP encUnary
  refine ComputableInPolyTime.flatMapWithInput
    (hrq.comp (ComputableInPolyTime.fst encP encUnary)) ?_
  let encS2 := encPair encS1 encUnary
  have hp : ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ => s.1.1) encS2 encP :=
    (ComputableInPolyTime.fst encP encUnary).comp (ComputableInPolyTime.fst encS1 encUnary)
  have hi1 : ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ => s.1.2)
      encS2 encUnary :=
    (ComputableInPolyTime.snd encP encUnary).comp (ComputableInPolyTime.fst encS1 encUnary)
  have hi2 : ComputableInPolyTime (fun s : ((GridMinorCert × Graph) × ℕ) × ℕ => s.2)
      encS2 encUnary := ComputableInPolyTime.snd encS1 encUnary
  have hq1 := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hi1 0
  have hq2 := ComputableInPolyTime.listGetDWithInput (hqs.comp hp) hi2 0
  have houterCond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hi1)
      (ComputableInPolyTime.unary_to_binary.comp hi2))
    (Graph.computableInPolyTime_adjBool_comp (hQ.comp hp) hq1 hq2)
  have hb1 := computableInPolyTime_inBag.comp ((hcell.comp hp).prod hq1)
  have hb2 := computableInPolyTime_inBag.comp ((hcell.comp hp).prod hq2)
  exact ComputableInPolyTime.ite houterCond
    (ComputableInPolyTime.ite hb1
      (ComputableInPolyTime.ite hb2 computableInPolyTime_gridMinorHostEdges_bb
        computableInPolyTime_gridMinorHostEdges_bo)
      (ComputableInPolyTime.ite hb2 computableInPolyTime_gridMinorHostEdges_ob
        computableInPolyTime_gridMinorHostEdges_oo))
    (ComputableInPolyTime.const [])

/-- `gridMinorHost` is computable in polynomial time. -/
theorem computableInPolyTime_gridMinorHost :
    ComputableInPolyTime (fun p : GridMinorCert × Graph => gridMinorHost p.1 p.2)
      (encPair encGridMinorCert encGraph) encCpHomInstance := by
  simp only [gridMinorHost_def]
  have hpat :=
    encGridMinorCert_pattern_polyTime (ComputableInPolyTime.fst encGridMinorCert encGraph)
  have hverts := (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp
    computableInPolyTime_gridMinorHostVertsWithCol
  have hcols := (ComputableInPolyTime.map (ComputableInPolyTime.snd encNat encNat)).comp
    computableInPolyTime_gridMinorHostVertsWithCol
  have hhost := encGraph_mk_polyTime hverts computableInPolyTime_gridMinorHostEdges
  exact encCpHomInstance_mk_polyTime hpat hhost hcols

private theorem computableInPolyTime_optGridMinorHost :
    ComputableInPolyTime
      (fun q : Option GridMinorCert × Graph => q.1.elim [] fun c => [gridMinorHost c q.2])
      (encPair (encOption encGridMinorCert) encGraph) (encList encCpHomInstance) := by
  have hgen : ∀ (f : GridMinorCert × Graph → CpHomInstance),
      ComputableInPolyTime f (encPair encGridMinorCert encGraph) encCpHomInstance →
      ComputableInPolyTime
        (fun q : Option GridMinorCert × Graph => q.1.elim [] fun c => [f (c, q.2)])
        (encPair (encOption encGridMinorCert) encGraph) (encList encCpHomInstance) := by
    intro f hf
    let encOG := encPair (encOption encGridMinorCert) encGraph
    refine (ComputableInPolyTime.fst (encOption encGridMinorCert) encGraph).optionElimWithInput
      (body := fun q c => [f (c, q.2)])
      (ComputableInPolyTime.const []) ?_
    exact ComputableInPolyTime.cons'
      (hf.comp ((ComputableInPolyTime.snd encOG encGridMinorCert).prod
        ((ComputableInPolyTime.snd (encOption encGridMinorCert) encGraph).comp
          (ComputableInPolyTime.fst encOG encGridMinorCert))))
      (ComputableInPolyTime.const [])
  exact hgen (fun p => gridMinorHost p.1 p.2) computableInPolyTime_gridMinorHost

end GridMinorHostPolyTime

/-! ### Computable Grid-Minor Families Yield `⊕W[1]`-Hardness of `⊕cp-Hom` -/

section ComputableFamilyBridge

/-- `ofBits : List Bool → ℕ` is primitive recursive. -/
theorem primrec_ofBits : Primrec ofBits := by
  have hbit : Primrec₂ (fun (b : Bool) (n : ℕ) => Nat.bit b n) := by
    have hcond : Primrec (fun p : Bool × ℕ => if p.1 then 2 * p.2 + 1 else 2 * p.2) :=
      Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
          (Primrec.const 1))
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    refine hcond.of_eq fun p => ?_
    cases p.1 <;> simp [Nat.bit]
  have hfold : Primrec (fun w : List Bool => w.foldr Nat.bit 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (hbit.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact hfold

/-- Computing `graphSize` is polynomial-time from `encGraph` to `encNat`. -/
theorem computableInPolyTime_graphSize :
    ComputableInPolyTime graphSize encGraph encNat := by
  rw [graphSize_eq_fun]
  have hv : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp Graph.computableInPolyTime_distinctVertices
  have he : ComputableInPolyTime (fun G : Graph => G.edgeList.length) encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encPair encNat encNat)).comp
      Graph.computableInPolyTime_edgeList
  exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hv he)

/-- Helper computing `encUnary (min k pad)` in polynomial time in `|encNat k| + pad`. -/
private def boundedUnaryWord (k pad : ℕ) : List Bool :=
  ((List.range pad).filter fun i => decide (i < k)).map fun _ => true

private theorem boundedUnaryWord_eq_encUnary {k pad : ℕ} (h : k ≤ pad) :
    boundedUnaryWord k pad = encUnary k := by
  unfold boundedUnaryWord
  have hfilt : ((List.range pad).filter fun i => decide (i < k)) = List.range k := by
    have hgen : ∀ m, ((List.range m).filter fun i => decide (i < k)) = List.range (min m k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, ih, List.filter_cons, List.filter_nil]
        by_cases hm : m < k
        · have hmin' : min m k = m := by omega
          simp [hm, hmin', List.range_succ]
        · have hmin : min (m + 1) k = k := by omega
          have hmin' : min m k = k := by omega
          simp [hm, hmin, hmin']
    rw [hgen pad, Nat.min_eq_right h]
  rw [hfilt]
  simp [encUnary]
  rfl

private theorem computableInPolyTime_boundedUnaryWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => boundedUnaryWord p.1 p.2)
      (encPair encNat encUnary) encBits := by
  let encP := encPair encNat encUnary
  unfold boundedUnaryWord
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).filter fun i => decide (i < p.1))
      encP (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encNat encUnary)) ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encP encUnary))
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst encP encUnary))
  have hlen : ComputableInPolyTime
      (fun p : ℕ × ℕ => ((List.range p.2).filter fun i => decide (i < p.1)).length)
      encP encUnary :=
    (ComputableInPolyTime.length (enc := encUnary)).comp hfilt
  have hrep : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate
        (((List.range p.2).filter fun i => decide (i < p.1)).length) true)
      encP encBits :=
    ComputableInPolyTime.of_enc_eq hlen fun _ => rfl
  have heq : (fun p : ℕ × ℕ =>
        ((List.range p.2).filter fun i => decide (i < p.1)).map fun _ => true) =
      fun p : ℕ × ℕ => List.replicate
        (((List.range p.2).filter fun i => decide (i < p.1)).length) true := by
    funext p
    induction ((List.range p.2).filter fun i => decide (i < p.1)) with
    | nil => rfl
    | cons _ xs ih => simp [List.replicate_succ, ih]
  rw [heq]; exact hrep

/-- Given a computable family `certOf : ℕ → GridMinorCert` (under unary input) of valid `k × k`
grid-minor certificates whose pattern graphs belong to `𝒬` for all `k ≥ 2`, there is a
parameterised non-adaptive query-list reduction from `⊕Clique` to `⊕cp-Hom(𝒬)`. -/
noncomputable def parityClique_fptQueryList_parityCpHom_of_gridMinorFamily
    {𝒬 : Set Graph} {certOf : ℕ → GridMinorCert}
    (hcomp : IsComputable certOf encUnary encGridMinorCert)
    (hvalid : ∀ k ≥ 2, (certOf k).IsValid ∧ (certOf k).k = k ∧ (certOf k).pattern ∈ 𝒬) :
    FPTQueryListReduction encCliqueInstance (encCpHomInstanceOn 𝒬)
      CliqueInstance.m (paramCpHom 𝒬) ParityClique (ParityCpHom 𝒬) := by
  classical
  have htmEx := isComputable_iff.mp hcomp
  let kTape := htmEx.choose
  let State := htmEx.choose_spec.choose
  have : Finite State := htmEx.choose_spec.choose_spec.choose
  let tm : Turing.MultiTapeTM kTape Bool State :=
    htmEx.choose_spec.choose_spec.choose_spec.choose
  have htm : ∀ k : ℕ, tm.Computes (encUnary k) (encGridMinorCert (certOf k)) :=
    htmEx.choose_spec.choose_spec.choose_spec.choose_spec
  -- Extract computable halting time `haltTime : ℕ → ℕ`.
  have hhalts : ∀ k : ℕ, ∃ t : ℕ, (tm.runFor (encUnary k) t).isSome = true := fun k => by
    rcases htm k with ⟨t, ht, hout⟩
    refine ⟨t, ?_⟩
    have hmem : encGridMinorCert (certOf k) ∈ tm.runFor (encUnary k) t :=
      tm.mem_runFor_iff.mpr ⟨ht, hout⟩
    rw [Option.mem_def] at hmem
    rw [hmem]; rfl
  let haltTime : ℕ → ℕ := fun k => Nat.find (hhalts k)
  have hhaltTime_comp : IsComputable haltTime encNat encNat := by
    have hpred : Primrec₂ (fun k t : ℕ => (tm.runFor (encUnary k) t).isSome) := by
      have hrf : Primrec (fun p : ℕ × ℕ => tm.runFor (encUnary p.1) p.2) :=
        tm.primrec_runFor.comp (primrec_encUnary.comp Primrec.fst) Primrec.snd
      exact Primrec.option_isSome.comp hrf
    have hpart : Partrec (fun k : ℕ =>
        Nat.rfind fun t => Part.some ((tm.runFor (encUnary k) t).isSome)) :=
      Partrec.rfind hpred.to_comp
    have hcomp_ht : Computable haltTime := by
      refine hpart.of_eq fun k => ?_
      change Nat.rfind (fun t => Part.some ((tm.runFor (encUnary k) t).isSome)) =
        Part.some (Nat.find (hhalts k))
      rw [Part.eq_some_iff]
      exact (Nat.mem_rfind (p := fun t => Part.some ((tm.runFor (encUnary k) t).isSome))).mpr
        ⟨Part.mem_some_iff.mpr (Nat.find_spec (hhalts k)).symm, fun {m} hm =>
          Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hhalts k) hm)).symm⟩
    exact isComputable_nat_of_computable hcomp_ht
  let f : ℕ → ℕ := fun k => max k (haltTime k)
  have hf_comp : IsComputable f encNat encNat :=
    isComputable_nat_max (isComputable_id encNat) hhaltTime_comp
  let g : ℕ → ℕ := fun k => graphSize (certOf k).pattern
  have hg_comp : IsComputable g encNat encNat := by
    have hsz : ComputableInPolyTime (fun c : GridMinorCert => graphSize c.pattern)
        encGridMinorCert encNat :=
      computableInPolyTime_graphSize.comp
        (encGridMinorCert_pattern_polyTime ComputableInPolyTime.id')
    have hg_unary : IsComputable g encUnary encNat := hsz.isComputable.comp hcomp
    have hg_c : Computable g :=
      hg_unary.computable computable_encUnary primrec_ofBits.to_comp Decoder.nat.decode_enc
    exact isComputable_nat_of_computable hg_c
  -- Raw query-list builder on `CliqueInstance × ℕ`.
  let runCfg (p : CliqueInstance × ℕ) :
      Turing.FiniteCfg kTape Bool State × (Fin kTape → ℤ) :=
    trackedRun tm (boundedUnaryWord p.1.m p.2, p.2)
  let rawOpt (p : CliqueInstance × ℕ) : Option GridMinorCert :=
    if decide (2 ≤ p.1.m) && decide (p.1.m ≤ p.2) && decide ((runCfg p).1.state = none) then
      gridMinorCertDecoder.decode (runCfg p).1.output
    else none
  have hrawOpt_spec : ∀ (p : CliqueInstance × ℕ) (c : GridMinorCert),
      rawOpt p = some c → 2 ≤ p.1.m ∧ c = certOf p.1.m := by
    intro p c hc
    dsimp only [rawOpt] at hc
    split_ifs at hc with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨hm2, hmpad⟩, hst⟩
    have hw : boundedUnaryWord p.1.m p.2 = encUnary p.1.m := boundedUnaryWord_eq_encUnary hmpad
    have hagr := trackedAgrees_trackedRun tm (boundedUnaryWord p.1.m p.2) p.2
    have hhalted : (tm.runFrom (tm.initCfg (encUnary p.1.m)) p.2).Halted := by
      rw [Turing.Cfg.Halted, ← hw, ← hagr.state]; exact hst
    have hout : (runCfg p).1.output = encGridMinorCert (certOf p.1.m) := by
      rw [hagr.output, hw]
      exact (htm p.1.m).output_eq_of_halted hhalted
    rw [hout, gridMinorCertDecoder.decode_enc] at hc
    exact ⟨hm2, (Option.some.inj hc).symm⟩
  have hrawOpt_some : ∀ (p : CliqueInstance × ℕ), 2 ≤ p.1.m → f p.1.m ≤ p.2 →
      rawOpt p = some (certOf p.1.m) := by
    intro p hm2 hpad
    have hmpad : p.1.m ≤ p.2 := (le_max_left _ _).trans hpad
    have hht : haltTime p.1.m ≤ p.2 := (le_max_right _ _).trans hpad
    have hspec_ht : (tm.runFor (encUnary p.1.m) (haltTime p.1.m)).isSome = true :=
      Nat.find_spec (hhalts p.1.m)
    rcases Option.isSome_iff_exists.mp hspec_ht with ⟨out0, hout0⟩
    have hmono : out0 ∈ tm.runFor (encUnary p.1.m) p.2 :=
      tm.runFor_mono (encUnary p.1.m) hht (by rw [Option.mem_def]; exact hout0)
    rcases tm.mem_runFor_iff.mp hmono with ⟨hhalted, _⟩
    have hw : boundedUnaryWord p.1.m p.2 = encUnary p.1.m := boundedUnaryWord_eq_encUnary hmpad
    have hagr := trackedAgrees_trackedRun tm (boundedUnaryWord p.1.m p.2) p.2
    have hst : (runCfg p).1.state = none := by
      rw [hagr.state, hw]; exact hhalted
    have hout : (runCfg p).1.output = encGridMinorCert (certOf p.1.m) := by
      rw [hagr.output, hw]
      exact (htm p.1.m).output_eq_of_halted hhalted
    dsimp only [rawOpt]
    have hcond : (decide (2 ≤ p.1.m) && decide (p.1.m ≤ p.2) &&
        decide ((runCfg p).1.state = none)) = true := by
      simp [hm2, hmpad, hst]
    simp only [hcond, ↓reduceIte, hout, gridMinorCertDecoder.decode_enc]
  let queries (p : CliqueInstance × ℕ) : List (CpHomInstanceOn 𝒬) :=
    match h : rawOpt p with
    | none => []
    | some c =>
      have ⟨hm2, hceq⟩ := hrawOpt_spec p c h
      [⟨gridMinorHost c p.1.graph,
        ⟨hceq ▸ (hvalid p.1.m hm2).2.2, gridMinorHost_validSurjective c p.1.graph⟩⟩]
  let post (q : (CliqueInstance × ℕ) × List Bool) : Bool :=
    if decide (q.1.1.m = 0) then true
    else if decide (q.1.1.m = 1) then
      boolListXor (List.replicate q.1.1.graph.distinctVertices.length true)
    else q.2.headD false
  refine
    { queries := queries
      post := post
      f := f
      g := g
      hf := hf_comp
      hg := hg_comp
      hqueries := ?_
      hpost := ?_
      hcorrect := ?_
      hparam := ?_ }
  · -- Polynomial-time certificate for `queries`
    let encP := encPair encCliqueInstance encUnary
    have hG : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1.graph) encP encGraph :=
      encCliqueInstance_graph_polyTime (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hm : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.1.m) encP encNat :=
      encCliqueInstance_m_polyTime (ComputableInPolyTime.fst encCliqueInstance encUnary)
    have hpad : ComputableInPolyTime (fun p : CliqueInstance × ℕ => p.2) encP encUnary :=
      ComputableInPolyTime.snd encCliqueInstance encUnary
    have hword : ComputableInPolyTime (fun p : CliqueInstance × ℕ => boundedUnaryWord p.1.m p.2)
        encP encBits :=
      computableInPolyTime_boundedUnaryWord.comp (hm.prod hpad)
    have hrun : ComputableInPolyTime runCfg encP encTrackedCfg :=
      (computableInPolyTime_trackedRun tm).comp (hword.prod hpad)
    have hcfg : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => (runCfg p).1) encP encFiniteCfg :=
      ComputableInPolyTime.fst' hrun
    have hst : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => decide ((runCfg p).1.state = none)) encP encBool :=
      (ComputableInPolyTime.of_finite fun s : Option State => decide (s = none)).comp
        (ComputableInPolyTime.finiteCfg_state.comp hcfg)
    have hout : ComputableInPolyTime (fun p : CliqueInstance × ℕ => (runCfg p).1.output)
        encP encBits :=
      ComputableInPolyTime.finiteCfg_output.comp hcfg
    have hm2 : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ => decide (2 ≤ p.1.m)) encP encBool := by
      have hlt := ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 2)
      have heq : (fun p : CliqueInstance × ℕ => decide (2 ≤ p.1.m)) =
          fun p => !(decide (p.1.m < 2)) := by
        funext p; by_cases h : p.1.m < 2 <;> simp [h]; omega
      rw [heq]; exact ComputableInPolyTime.bool_not.comp hlt
    have hmpad : ComputableInPolyTime (fun p : CliqueInstance × ℕ => decide (p.1.m ≤ p.2))
        encP encBool := by
      have hlt := ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hpad) hm
      have heq : (fun p : CliqueInstance × ℕ => decide (p.1.m ≤ p.2)) =
          fun p => !(decide (p.2 < p.1.m)) := by
        funext p; by_cases h : p.2 < p.1.m <;> simp [h]; omega
      rw [heq]; exact ComputableInPolyTime.bool_not.comp hlt
    have hrawOpt_pt : ComputableInPolyTime rawOpt encP (encOption encGridMinorCert) :=
      ComputableInPolyTime.ite
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hm2 hmpad) hst)
        (gridMinorCertDecoder.computable.comp hout)
        (ComputableInPolyTime.const none)
    have hrawList_pt : ComputableInPolyTime
        (fun p : CliqueInstance × ℕ =>
          (rawOpt p).elim [] fun c => [gridMinorHost c p.1.graph])
        encP (encList encCpHomInstance) :=
      computableInPolyTime_optGridMinorHost.comp (hrawOpt_pt.prod hG)
    refine ComputableInPolyTime.of_enc_eq hrawList_pt fun p => ?_
    dsimp only [queries]
    split
    · rename_i h; rw [h]; rfl
    · rename_i c h
      trans (encList encCpHomInstance [gridMinorHost c p.1.graph])
      · rfl
      · rw [h]; rfl
  · -- Polynomial-time certificate for `post`
    let encP := encPair encCliqueInstance encUnary
    let encQ := encPair encP encBits
    dsimp only [post]
    have hcli : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × List Bool => q.1.1)
        encQ encCliqueInstance :=
      (ComputableInPolyTime.fst encCliqueInstance encUnary).comp
        (ComputableInPolyTime.fst encP encBits)
    have hm : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × List Bool => q.1.1.m)
        encQ encNat := encCliqueInstance_m_polyTime hcli
    have hG : ComputableInPolyTime (fun q : (CliqueInstance × ℕ) × List Bool => q.1.1.graph)
        encQ encGraph := encCliqueInstance_graph_polyTime hcli
    have hn : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool => q.1.1.graph.distinctVertices.length)
        encQ encUnary :=
      (ComputableInPolyTime.length (enc := encNat)).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG)
    have hrep : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool =>
          List.replicate q.1.1.graph.distinctVertices.length true) encQ encBits :=
      ComputableInPolyTime.of_enc_eq hn fun _ => rfl
    have hodd : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool =>
          boolListXor (List.replicate q.1.1.graph.distinctVertices.length true)) encQ encBool :=
      computableInPolyTime_boolListXor.comp hrep
    have hhead : ComputableInPolyTime
        (fun q : (CliqueInstance × ℕ) × List Bool => q.2.headD false) encQ encBool :=
      Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.snd encP encBits)
    exact ComputableInPolyTime.ite
      (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite
        (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 1))
        hodd hhead)
  · -- Correctness for `pad ≥ f x.m`
    intro x pad hpad
    dsimp only [post]
    by_cases hm0 : x.m = 0
    · simp only [hm0, decide_true, ↓reduceIte]
      have hcnt : subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced = 1 := by
        rw [hm0]; exact subgraphCount_top_zero x.graph
      have hmem : x ∈ ParityClique := by
        change Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
        rw [hcnt]; exact odd_one
      simp [hmem]
    · by_cases hm1 : x.m = 1
      · simp only [hm1]
        have h10 : (decide (1 = 0) = true) ↔ False := by decide
        simp only [h10, ↓reduceIte, decide_true]
        have hrep_map : List.replicate x.graph.distinctVertices.length true =
            (List.replicate x.graph.distinctVertices.length true).map id := by
          simp
        rw [hrep_map, boolListXor_eq_decide_odd_countP]
        have hcp : (List.replicate x.graph.distinctVertices.length true).countP id =
            x.graph.distinctVertices.length := by
          induction x.graph.distinctVertices.length with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, ih]
        rw [hcp]
        have hcnt : subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced =
            x.graph.distinctVertices.length := by
          rw [hm1]; exact subgraphCount_top_one x.graph
        have hiff : Odd x.graph.distinctVertices.length ↔ x ∈ ParityClique := by
          change Odd x.graph.distinctVertices.length ↔
            Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
          rw [hcnt]
        simp [hiff]
      · have hm2 : 2 ≤ x.m := by omega
        simp only [hm0, hm1, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hopt := hrawOpt_some (x, pad) hm2 hpad
        have hq_eq : queries (x, pad) =
            [⟨gridMinorHost (certOf x.m) x.graph,
              ⟨(hvalid x.m hm2).2.2, gridMinorHost_validSurjective (certOf x.m) x.graph⟩⟩] := by
          dsimp only [queries]
          split
          · rename_i h; rw [hopt] at h; cases h
          · rename_i c h; rw [hopt] at h; cases Option.some.inj h; rfl
        rw [hq_eq, List.map_singleton, List.headD_cons]
        have hval := (hvalid x.m hm2).1
        have hk_eq := (hvalid x.m hm2).2.1
        have hcnt := colHomCount_gridMinorHost hval x.graph
        have hiff : (⟨gridMinorHost (certOf x.m) x.graph,
            ⟨(hvalid x.m hm2).2.2, gridMinorHost_validSurjective (certOf x.m) x.graph⟩⟩ :
              CpHomInstanceOn 𝒬) ∈ ParityCpHom 𝒬 ↔ x ∈ ParityClique := by
          change Odd (colHomCount (QColouredGraph.id (certOf x.m).pattern.induced)
              ((gridMinorHost (certOf x.m) x.graph).toQColoured _)) ↔
            Odd (subgraphCount (⊤ : SimpleGraph (Fin x.m)) x.graph.induced)
          rw [hcnt, hk_eq]
        simp [hiff]
  · -- Parameter bound for `pad ≥ f x.m`
    intro x pad _ b hb
    dsimp only [queries] at hb
    split at hb
    · cases hb
    · rename_i c hc
      rw [List.mem_singleton] at hb
      subst hb
      have hceq := (hrawOpt_spec (x, pad) c hc).2
      change graphSize c.pattern ≤ graphSize (certOf x.m).pattern
      rw [hceq]

/-- Any computable family `certOf : ℕ → GridMinorCert` (under unary input) of valid `k × k`
grid-minor certificates in `𝒬` for `k ≥ 2` establishes `⊕W[1]`-hardness of `⊕cp-Hom(𝒬)`. -/
theorem parityW1Hard_parityCpHom_of_gridMinorFamily
    {𝒬 : Set Graph} {certOf : ℕ → GridMinorCert}
    (hcomp : IsComputable certOf encUnary encGridMinorCert)
    (hvalid : ∀ k ≥ 2, (certOf k).IsValid ∧ (certOf k).k = k ∧ (certOf k).pattern ∈ 𝒬) :
    ParityW1Hard (encCpHomInstanceOn 𝒬) (paramCpHom 𝒬) (ParityCpHom 𝒬) :=
  (parityClique_fptQueryList_parityCpHom_of_gridMinorFamily hcomp hvalid).toFPTTuringReducible

end ComputableFamilyBridge

end Papers.arxiv_2301_01696
