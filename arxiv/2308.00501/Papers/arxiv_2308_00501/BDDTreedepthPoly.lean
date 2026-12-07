module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lito Goldmann, Leon Kellerhals, Tomohiro
   Koana, "Structural Parameterizations of the Biclique-Free Vertex Deletion Problem",
   arXiv:2308.00501v1, https://arxiv.org/abs/2308.00501, DOI:
   https://doi.org/10.46298/dmtcs.13018. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00501.BDDTreedepthCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Nat.Pairing

/-!
# Polynomial-Time Certificate for `cliqueToBDD` (`BDDTreedepthPoly`)

This module proves that `tdVid`, `cliqueDirEdges`, and the full \textsc{Clique}-to-\textsc{BDD}
reduction `cliqueToBDD` from `BDDTreedepthCore.lean` are computable in polynomial time.

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_natPair`: `Nat.pair` is computable in
  polynomial time on binary inputs.
* `Papers.«arxiv-2308.00501».computableInPolyTime_tdVid`: `tdVid` is computable in polynomial
  time on binary inputs.
* `Papers.«arxiv-2308.00501».computableInPolyTime_cliqueToBDD`: `cliqueToBDD` is computable in
  polynomial time.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-- `Nat.pair` is computable in polynomial time on binary inputs. -/
theorem computableInPolyTime_natPair :
    ComputableInPolyTime (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (encPair encNat encNat) encNat := by
  have ha := fst encNat encNat
  have hb := snd encNat encNat
  have hlt := binary_lt.comp (ha.prod hb)
  have h1 := binary_add.comp ((binary_mul.comp (hb.prod hb)).prod ha)
  have h2 := binary_add.comp ((binary_add.comp ((binary_mul.comp (ha.prod ha)).prod ha)).prod hb)
  exact (ComputableInPolyTime.ite hlt h1 h2).of_enc_eq fun p => by
    simp only [Function.comp_apply, Nat.pair, decide_eq_true_eq]

/-- `tdVid` is computable in polynomial time on binary inputs. -/
theorem computableInPolyTime_tdVid :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => tdVid q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encNat encNat)) encNat := by
  have ht := fst encNat (encPair encNat encNat)
  have hab := snd encNat (encPair encNat encNat)
  have hp := computableInPolyTime_natPair.comp hab
  exact (binary_add.comp
    (ht.prod (binary_mul.comp ((const (encOut := encNat) 10).prod hp)))).of_enc_eq fun q => by
      dsimp only [Function.comp_apply]
      rw [tdVid_eq]

/-- `cliqueDirEdges` is computable in polynomial time (with unary index pairs). -/
theorem computableInPolyTime_cliqueDirEdges :
    ComputableInPolyTime cliqueDirEdges encGraph (encList (encPair encUnary encUnary)) := by
  have hV : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hPairs : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.distinctVertices.length).flatMap fun u =>
          (List.range G.distinctVertices.length).map fun w => (u, w))
      encGraph (encList (encPair encUnary encUnary)) := by
    have hInner : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).map fun w => (p.2, w))
        (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) :=
      mapWith (encA := encUnary) (encB := encPair encUnary encUnary) (encP := encUnary)
        ((fst encUnary encUnary).prod (snd encUnary encUnary))
        (snd encUnary encUnary) (range.comp (fst encUnary encUnary))
    exact (flatMapWith (encA := encUnary) (encB := encPair encUnary encUnary) (encP := encUnary)
      hInner hn (range.comp hn)).of_enc_eq fun _ => rfl
  have hTest : ComputableInPolyTime
      (fun p : Graph × (ℕ × ℕ) =>
        p.1.adjBool (p.1.distinctVertices.getD p.2.1 0) (p.1.distinctVertices.getD p.2.2 0))
      (encPair encGraph (encPair encUnary encUnary)) encBool := by
    have hG := fst encGraph (encPair encUnary encUnary)
    have hE := snd encGraph (encPair encUnary encUnary)
    have hu := (fst encUnary encUnary).comp hE
    have hw := (snd encUnary encUnary).comp hE
    have hV' := hV.comp hG
    have hvu := listGetDWithInput hV' hu 0
    have hvw := listGetDWithInput hV' hw 0
    exact (Graph.computableInPolyTime_adjBool.comp ((hG.prod hvu).prod hvw)).of_enc_eq fun _ => rfl
  exact (filterWith (encA := encPair encUnary encUnary) (encP := encGraph)
    hTest id' hPairs).of_enc_eq fun G => by
    rw [cliqueDirEdges_eq]

private theorem computableInPolyTime_modPairsLt :
    ComputableInPolyTime modPairsLt encUnary (encList (encPair encUnary encUnary)) := by
  have hInner : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range p.1).filter (fun b => decide (p.2 < b))).map fun b => (p.2, b))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    have hm := fst encUnary encUnary
    have ha := snd encUnary encUnary
    have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
        (encPair encUnary encUnary) encBool := unary_lt
    have hfilt := filterWith (encA := encUnary) (encP := encUnary) hlt ha (range.comp hm)
    exact (mapWith (encA := encUnary) (encB := encPair encUnary encUnary) (encP := encUnary)
      ((fst encUnary encUnary).prod (snd encUnary encUnary)) ha hfilt).of_enc_eq fun _ => rfl
  exact (flatMapWith (encA := encUnary) (encB := encPair encUnary encUnary) (encP := encUnary)
    hInner id' range).of_enc_eq fun m => by
      dsimp only [Function.comp_apply]
      rw [modPairsLt_eq]

private theorem computableInPolyTime_modVert :
    ComputableInPolyTime (fun s : ℕ × ℕ × ℕ => modVert s.1 s.2.1 s.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encNat := by
  have ht := unary_to_binary.comp (fst encUnary (encPair encUnary encUnary))
  have ha := unary_to_binary.comp
    ((fst encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
  have hb := unary_to_binary.comp
    ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
  exact (computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 0).prod
      (ht.prod (computableInPolyTime_natPair.comp (ha.prod hb))))).of_enc_eq fun s => by
    dsimp only [Function.comp_apply]
    rw [modVert_eq]

private theorem computableInPolyTime_modVertSpecs :
    ComputableInPolyTime modVertSpecs encUnary
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  let encS := encPair encUnary (encPair encUnary encUnary)
  have h1 : ComputableInPolyTime
      (fun a : ℕ => ([(0, a, 0), (1, a, 0)] : List (ℕ × ℕ × ℕ))) encUnary (encList encS) := by
    have hc0 : ComputableInPolyTime (fun a : ℕ => (0, a, 0)) encUnary encS :=
      (const (encOut := encUnary) 0).prod (id'.prod (const (encOut := encUnary) 0))
    have hc1 : ComputableInPolyTime (fun a : ℕ => (1, a, 0)) encUnary encS :=
      (const (encOut := encUnary) 1).prod (id'.prod (const (encOut := encUnary) 0))
    exact ((cons encS).comp (hc0.prod ((cons encS).comp (hc1.prod (const []))))).of_enc_eq
      fun _ => rfl
  have h2 : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ([(2, p.1, p.2), (3, p.1, p.2), (4, p.1, p.2),
          (5, p.1, p.2), (6, p.1, p.2), (7, p.1, p.2)] : List (ℕ × ℕ × ℕ)))
      (encPair encUnary encUnary) (encList encS) := by
    have mkT : ∀ t : ℕ, ComputableInPolyTime (fun p : ℕ × ℕ => (t, p.1, p.2))
        (encPair encUnary encUnary) encS := fun t =>
      (const (encOut := encUnary) t).prod ((fst encUnary encUnary).prod (snd encUnary encUnary))
    exact ((cons encS).comp ((mkT 2).prod
      ((cons encS).comp ((mkT 3).prod
        ((cons encS).comp ((mkT 4).prod
          ((cons encS).comp ((mkT 5).prod
            ((cons encS).comp ((mkT 6).prod
              ((cons encS).comp ((mkT 7).prod (const []))))))))))))).of_enc_eq fun _ => rfl
  have hp1 := flatMapWith (encA := encUnary) (encB := encS) (encP := encUnary)
    (h1.comp (snd encUnary encUnary)) id' range
  have hp2 := flatMapWith (encA := encPair encUnary encUnary) (encB := encS) (encP := encUnary)
    (h2.comp (snd encUnary (encPair encUnary encUnary))) id' computableInPolyTime_modPairsLt
  exact ((listAppend encS).comp (hp1.prod hp2)).of_enc_eq fun m => by
    dsimp only [Function.comp_apply]
    rw [modVertSpecs_eq]

private theorem computableInPolyTime_vSwId :
    ComputableInPolyTime (fun p : ℕ × ℕ => vSwId p.1 p.2) (encPair encUnary encUnary) encNat := by
  have ha := unary_to_binary.comp (fst encUnary encUnary)
  have hv := unary_to_binary.comp (snd encUnary encUnary)
  exact (computableInPolyTime_natPair.comp
    ((const (encOut := encNat) 0).prod (computableInPolyTime_natPair.comp (ha.prod hv)))).of_enc_eq
    fun p => by
      dsimp only [Function.comp_apply]
      rw [vSwId_eq]

private theorem computableInPolyTime_eSwId :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => eSwId q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encNat := by
  have ha := unary_to_binary.comp
    ((fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
  have hb := unary_to_binary.comp
    ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))
  have he := unary_to_binary.comp (snd (encPair encUnary encUnary) encUnary)
  exact (computableInPolyTime_natPair.comp
    ((const (encOut := encNat) 1).prod
      (computableInPolyTime_natPair.comp
        ((computableInPolyTime_natPair.comp (ha.prod hb)).prod he)))).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [eSwId_eq]

private theorem computableInPolyTime_vSwModEdges :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => vSwModEdges q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
      (encList (encPair encNat encNat)) := by
  let encU2 := encPair encUnary encUnary
  let encQ := encPair encU2 encU2
  let encE := encPair encNat encNat
  have hm := (fst encUnary encUnary).comp (fst encU2 encU2)
  have hn := (snd encUnary encUnary).comp (fst encU2 encU2)
  have ha := (fst encUnary encUnary).comp (snd encU2 encU2)
  have hv := (snd encUnary encUnary).comp (snd encU2 encU2)
  have hsw := computableInPolyTime_vSwId.comp (snd encU2 encU2)
  have hp0 := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 7).prod (hsw.prod (const (encOut := encNat) 0)))
  have hq0 := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 8).prod (hsw.prod (const (encOut := encNat) 0)))
  have hm0 := computableInPolyTime_modVert.comp
    ((const (encOut := encUnary) 0).prod (ha.prod (const (encOut := encUnary) 0)))
  have hm1 := computableInPolyTime_modVert.comp
    ((const (encOut := encUnary) 1).prod (ha.prod (const (encOut := encUnary) 0)))
  have hHead := (cons encE).comp ((hm0.prod hp0).prod ((cons encE).comp ((hm1.prod hq0).prod
    (const []))))
  have hNe : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ≠ p.1))
      (encPair encUnary encUnary) encBool :=
    (bool_not.comp (ComputableInPolyTime.unary_beq (snd encUnary encUnary)
      (fst encUnary encUnary))).of_enc_eq fun p => by
        dsimp only [Function.comp_apply]
        by_cases h : p.2 = p.1 <;> simp [h]
  have hBs := filterWith (encA := encUnary) (encP := encUnary) hNe ha (range.comp hm)
  have hForB : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
        let n := r.1.1.2; let a := r.1.2.1; let v := r.1.2.2; let b := r.2
        let sw := vSwId a v
        let rk := if b < a then b else b - 1
        let lo := min a b
        let hi := max a b
        let posTag := if a < b then 4 else 6
        let negTag := if a < b then 5 else 7
        (List.range (n - 1)).map fun t =>
          let j := 1 + rk * (n - 1) + t
          let mc := if t < n - 1 - v then modVert posTag lo hi else modVert negTag lo hi
          (mc, swPortP sw j))
      (encPair encQ encUnary) (encList encE) := by
    have hrQ := fst encQ encUnary
    have hrB := snd encQ encUnary
    have hrN := hn.comp hrQ
    have hrA := ha.comp hrQ
    have hrV := hv.comp hrQ
    have hrSw := hsw.comp hrQ
    have hrN1 := unary_sub.comp (hrN.prod (const (encOut := encUnary) 1))
    have hrRk := ComputableInPolyTime.ite (unary_lt.comp (hrB.prod hrA)) hrB
      (unary_sub.comp (hrB.prod (const (encOut := encUnary) 1)))
    have hrLo := unary_min.comp (hrA.prod hrB)
    have hrHi := unary_max.comp (hrA.prod hrB)
    have hrPos := ComputableInPolyTime.ite (unary_lt.comp (hrA.prod hrB))
      (const (encOut := encUnary) 4) (const (encOut := encUnary) 6)
    have hrNeg := ComputableInPolyTime.ite (unary_lt.comp (hrA.prod hrB))
      (const (encOut := encUnary) 5) (const (encOut := encUnary) 7)
    have hrMcPos := computableInPolyTime_modVert.comp (hrPos.prod (hrLo.prod hrHi))
    have hrMcNeg := computableInPolyTime_modVert.comp (hrNeg.prod (hrLo.prod hrHi))
    have hrCut := unary_sub.comp (hrN1.prod hrV)
    have hrBase := unary_add.comp
      ((const (encOut := encUnary) 1).prod (unary_mul.comp (hrRk.prod hrN1)))
    let encP5 := encPair encNat (encPair encNat (encPair encNat (encPair encUnary encUnary)))
    have hPar := hrSw.prod (hrMcPos.prod (hrMcNeg.prod (hrCut.prod hrBase)))
    have hMapT : ComputableInPolyTime
        (fun s : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
          let sw := s.1.1; let mcP := s.1.2.1; let mcN := s.1.2.2.1
          let cut := s.1.2.2.2.1; let base := s.1.2.2.2.2; let t := s.2
          (if t < cut then mcP else mcN, swPortP sw (base + t)))
        (encPair encP5 encUnary) encE := by
      have hs1 := fst encP5 encUnary
      have hsT := snd encP5 encUnary
      have hsSw := (fst encNat _).comp hs1
      have hsP := (fst encNat _).comp ((snd encNat _).comp hs1)
      have hsN := (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1))
      have hsCut := (fst encUnary encUnary).comp
        ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1)))
      have hsBase := (snd encUnary encUnary).comp
        ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1)))
      have hMc := ComputableInPolyTime.ite (unary_lt.comp (hsT.prod hsCut)) hsP hsN
      have hJ := unary_to_binary.comp (unary_add.comp (hsBase.prod hsT))
      have hPort := computableInPolyTime_tdVid.comp
        ((const (encOut := encNat) 7).prod (hsSw.prod hJ))
      exact (hMc.prod hPort).of_enc_eq fun s => by
        dsimp only [encE, Function.comp_apply]
        simp only [decide_eq_true_eq, swPortP_eq]
    exact (mapWith (encA := encUnary) (encB := encE) (encP := encP5)
      hMapT hPar (range.comp hrN1)).of_enc_eq fun r => by
        dsimp only [Function.comp_apply]
        simp only [decide_eq_true_eq]
  have hTail := flatMapWith (encA := encUnary) (encB := encE) (encP := encQ) hForB id' hBs
  exact ((listAppend encE).comp (hHead.prod hTail)).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [vSwModEdges_eq, swPortP_eq, swPortQ_eq]

private theorem computableInPolyTime_eSwModEdges :
    ComputableInPolyTime
      (fun q : (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        eSwModEdges q.1.1 q.1.2.1 q.1.2.2 q.2.2 q.2.1.1 q.2.1.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encPair encUnary encUnary) encUnary))
      (encList (encPair encNat encNat)) := by
  let encU2 := encPair encUnary encUnary
  let encP1 := encPair encUnary encU2
  let encP2 := encPair encU2 encUnary
  let encE := encPair encNat encNat
  have h1 := fst encP1 encP2
  have h2 := snd encP1 encP2
  have hn := (fst encUnary encU2).comp h1
  have hab := (snd encUnary encU2).comp h1
  have huw := (fst encU2 encUnary).comp h2
  have hu := (fst encUnary encUnary).comp huw
  have hw := (snd encUnary encUnary).comp huw
  have heIdx := (snd encU2 encUnary).comp h2
  have hsw := computableInPolyTime_eSwId.comp (hab.prod heIdx)
  have hm2 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 2).prod hab)
  have hm3 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 3).prod hab)
  have hm4 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 4).prod hab)
  have hm5 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 5).prod hab)
  have hm6 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 6).prod hab)
  have hm7 := computableInPolyTime_modVert.comp ((const (encOut := encUnary) 7).prod hab)
  have hp0 := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 7).prod (hsw.prod (const (encOut := encNat) 0)))
  have hq0 := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 8).prod (hsw.prod (const (encOut := encNat) 0)))
  have hHead := (cons encE).comp ((hm2.prod hp0).prod ((cons encE).comp ((hm3.prod hq0).prod
    (const []))))
  have hn1 := unary_sub.comp (hn.prod (const (encOut := encUnary) 1))
  let encPar := encPair encNat (encPair encNat (encPair encNat (encPair encUnary encUnary)))
  have hMapT : ComputableInPolyTime
      (fun s : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
        (if s.2 < s.1.2.2.2.1 then s.1.2.1 else s.1.2.2.1,
         swPortP s.1.1 (s.1.2.2.2.2 + s.2)))
      (encPair encPar encUnary) encE := by
    have hs1 := fst encPar encUnary
    have hsT := snd encPar encUnary
    have hsSw := (fst encNat _).comp hs1
    have hsA := (fst encNat _).comp ((snd encNat _).comp hs1)
    have hsB := (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1))
    have hsCut := (fst encUnary encUnary).comp
      ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1)))
    have hsBase := (snd encUnary encUnary).comp
      ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hs1)))
    have hMc := ComputableInPolyTime.ite (unary_lt.comp (hsT.prod hsCut)) hsA hsB
    have hJ := unary_to_binary.comp (unary_add.comp (hsBase.prod hsT))
    have hPort := computableInPolyTime_tdVid.comp
      ((const (encOut := encNat) 7).prod (hsSw.prod hJ))
    exact (hMc.prod hPort).of_enc_eq fun s => by
      dsimp only [encE, Function.comp_apply]
      simp only [decide_eq_true_eq, swPortP_eq]
  have hPart1 := mapWith (encA := encUnary) (encB := encE) (encP := encPar)
    hMapT (hsw.prod (hm4.prod (hm5.prod (hu.prod (const (encOut := encUnary) 1)))))
    (range.comp hn1)
  have hBase2 := unary_add.comp ((const (encOut := encUnary) 1).prod hn1)
  have hPart2 := mapWith (encA := encUnary) (encB := encE) (encP := encPar)
    hMapT (hsw.prod (hm6.prod (hm7.prod (hw.prod hBase2)))) (range.comp hn1)
  exact ((listAppend encE).comp
    (((listAppend encE).comp (hHead.prod hPart1)).prod hPart2)).of_enc_eq
    fun q => by
      dsimp only [Function.comp_apply]
      rw [eSwModEdges_eq, swPortP_eq, swPortQ_eq]

private theorem computableInPolyTime_swModEdges :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => swModEdges q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
      (encList (encPair encNat encNat)) := by
  let encU2 := encPair encUnary encUnary
  let encD := encList encU2
  let encE := encPair encNat encNat
  have hMN := fst encU2 encD
  have hDir := snd encU2 encD
  have hm := (fst encUnary encUnary).comp hMN
  have hn := (snd encUnary encUnary).comp hMN
  have hVInner : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => (List.range r.1.2).flatMap fun v => vSwModEdges r.1.1 r.1.2 r.2 v)
      (encPair encU2 encUnary) (encList encE) := by
    have hrMN := fst encU2 encUnary
    have hrN := (snd encUnary encUnary).comp hrMN
    have hStep : ComputableInPolyTime
        (fun s : ((ℕ × ℕ) × ℕ) × ℕ => vSwModEdges s.1.1.1 s.1.1.2 s.1.2 s.2)
        (encPair (encPair encU2 encUnary) encUnary) (encList encE) :=
      (computableInPolyTime_vSwModEdges.comp
        (((fst encU2 encUnary).comp (fst (encPair encU2 encUnary) encUnary)).prod
          (((snd encU2 encUnary).comp (fst (encPair encU2 encUnary) encUnary)).prod
            (snd (encPair encU2 encUnary) encUnary)))).of_enc_eq fun _ => rfl
    exact (flatMapWith (encA := encUnary) (encB := encE) (encP := encPair encU2 encUnary)
      hStep id' (range.comp hrN)).of_enc_eq fun _ => rfl
  have hPartV := flatMapWith (encA := encUnary) (encB := encE) (encP := encU2)
    hVInner hMN (range.comp hm)
  have hZipped := (zipIdx encU2).comp hDir
  have hEInner : ComputableInPolyTime
      (fun r : (ℕ × List ((ℕ × ℕ) × ℕ)) × (ℕ × ℕ) =>
        r.1.2.flatMap fun ei => eSwModEdges r.1.1 r.2.1 r.2.2 ei.2 ei.1.1 ei.1.2)
      (encPair (encPair encUnary (encList (encPair encU2 encUnary))) encU2) (encList encE) := by
    let encZ := encList (encPair encU2 encUnary)
    have hr1 := fst (encPair encUnary encZ) encU2
    have hrP := snd (encPair encUnary encZ) encU2
    have hrN := (fst encUnary encZ).comp hr1
    have hrList := (snd encUnary encZ).comp hr1
    exact (flatMapWith (encA := encPair encU2 encUnary) (encB := encE)
      (encP := encPair encUnary encU2)
      computableInPolyTime_eSwModEdges (hrN.prod hrP) hrList).of_enc_eq fun _ => rfl
  have hPartE := flatMapWith (encA := encU2) (encB := encE)
    (encP := encPair encUnary (encList (encPair encU2 encUnary)))
    hEInner (hn.prod hZipped) (computableInPolyTime_modPairsLt.comp hm)
  exact ((listAppend encE).comp (hPartV.prod hPartE)).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [swModEdges_eq]

private theorem computableInPolyTime_switchVerts :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => switchVerts q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encUnary encUnary)) (encList encNat) := by
  have hSw := fst encNat (encPair encUnary encUnary)
  have hW := (fst encUnary encUnary).comp (snd encNat (encPair encUnary encUnary))
  have hR := (snd encUnary encUnary).comp (snd encNat (encPair encUnary encUnary))
  have hC := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 2).prod (hSw.prod (const (encOut := encNat) 0)))
  have hC' := computableInPolyTime_tdVid.comp
    ((const (encOut := encNat) 3).prod (hSw.prod (const (encOut := encNat) 0)))
  have hHead := (cons encNat).comp (hC.prod ((cons encNat).comp (hC'.prod (const []))))
  have hMapLeaf : ∀ tag : ℕ, ComputableInPolyTime
      (fun p : ℕ × ℕ => tdVid tag p.1 p.2) (encPair encNat encUnary) encNat := fun tag =>
    (computableInPolyTime_tdVid.comp ((const (encOut := encNat) tag).prod
      ((fst encNat encUnary).prod (unary_to_binary.comp (snd encNat encUnary))))).of_enc_eq
      fun _ => rfl
  have hLC := mapWith (encA := encUnary) (encB := encNat) (encP := encNat)
    (hMapLeaf 4) hSw (range.comp hR)
  have hLC' := mapWith (encA := encUnary) (encB := encNat) (encP := encNat)
    (hMapLeaf 5) hSw (range.comp hR)
  have hStar : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [swCenter p.1.1 p.2, swPortP p.1.1 p.2, swPortQ p.1.1 p.2] ++
        (List.range (p.1.2 - 1)).map (swLeafU p.1.1 p.2))
      (encPair (encPair encNat encUnary) encUnary) (encList encNat) := by
    have hp1 := fst (encPair encNat encUnary) encUnary
    have hpSw := (fst encNat encUnary).comp hp1
    have hpR := (snd encNat encUnary).comp hp1
    have hpJ := snd (encPair encNat encUnary) encUnary
    have hpJb := unary_to_binary.comp hpJ
    have hU := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 6).prod (hpSw.prod hpJb))
    have hP := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 7).prod (hpSw.prod hpJb))
    have hQ := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 8).prod (hpSw.prod hpJb))
    have hTrip := (cons encNat).comp (hU.prod ((cons encNat).comp (hP.prod
      ((cons encNat).comp (hQ.prod (const []))))))
    have hLeafU : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × ℕ => swLeafU s.1.1 s.1.2 s.2)
        (encPair (encPair encNat encNat) encUnary) encNat := by
      have hsSw := (fst encNat encNat).comp (fst (encPair encNat encNat) encUnary)
      have hsJ := (snd encNat encNat).comp (fst (encPair encNat encNat) encUnary)
      have hsL := unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
      exact (computableInPolyTime_tdVid.comp ((const (encOut := encNat) 9).prod
        (hsSw.prod (computableInPolyTime_natPair.comp (hsJ.prod hsL))))).of_enc_eq fun s => by
          dsimp only [Function.comp_apply]
          rw [swLeafU_eq]
    have hR1 := unary_sub.comp (hpR.prod (const (encOut := encUnary) 1))
    have hLU := mapWith (encA := encUnary) (encB := encNat) (encP := encPair encNat encNat)
      hLeafU (hpSw.prod hpJb) (range.comp hR1)
    exact ((listAppend encNat).comp (hTrip.prod hLU)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [swCenter_eq, swPortP_eq, swPortQ_eq]
  have hStars := flatMapWith (encA := encUnary) (encB := encNat) (encP := encPair encNat encUnary)
    hStar (hSw.prod hR) (range.comp hW)
  exact ((listAppend encNat).comp
    (((listAppend encNat).comp (((listAppend encNat).comp (hHead.prod hLC)).prod hLC')).prod
      hStars)).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [switchVerts_eq, swHubC_eq, swHubC'_eq]
    have h4 : swLeafC q.1 = tdVid 4 q.1 := funext (swLeafC_eq q.1)
    have h5 : swLeafC' q.1 = tdVid 5 q.1 := funext (swLeafC'_eq q.1)
    rw [h4, h5]

private theorem computableInPolyTime_switchEdges :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ => switchEdges q.1 q.2.1 q.2.2)
      (encPair encNat (encPair encUnary encUnary)) (encList (encPair encNat encNat)) := by
  let encE := encPair encNat encNat
  have hSw := fst encNat (encPair encUnary encUnary)
  have hW := (fst encUnary encUnary).comp (snd encNat (encPair encUnary encUnary))
  have hR := (snd encUnary encUnary).comp (snd encNat (encPair encUnary encUnary))
  have hHubEdge : ∀ t1 t2 : ℕ, ComputableInPolyTime
      (fun p : ℕ × ℕ => (tdVid t1 p.1 0, tdVid t2 p.1 p.2))
      (encPair encNat encUnary) encE := fun t1 t2 =>
    ((computableInPolyTime_tdVid.comp ((const (encOut := encNat) t1).prod
        ((fst encNat encUnary).prod (const (encOut := encNat) 0)))).prod
      (computableInPolyTime_tdVid.comp ((const (encOut := encNat) t2).prod
        ((fst encNat encUnary).prod (unary_to_binary.comp (snd encNat encUnary)))))).of_enc_eq
      fun _ => rfl
  have hEC := mapWith (encA := encUnary) (encB := encE) (encP := encNat)
    (hHubEdge 2 4) hSw (range.comp hR)
  have hEC' := mapWith (encA := encUnary) (encB := encE) (encP := encNat)
    (hHubEdge 3 5) hSw (range.comp hR)
  have hStarE : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        [(swHubC p.1.1, swPortP p.1.1 p.2), (swHubC' p.1.1, swPortQ p.1.1 p.2),
         (swCenter p.1.1 p.2, swPortP p.1.1 p.2), (swCenter p.1.1 p.2, swPortQ p.1.1 p.2)] ++
        ((List.range (p.1.2 - 1)).map fun ℓ => (swCenter p.1.1 p.2, swLeafU p.1.1 p.2 ℓ)))
      (encPair (encPair encNat encUnary) encUnary) (encList encE) := by
    have hp1 := fst (encPair encNat encUnary) encUnary
    have hpSw := (fst encNat encUnary).comp hp1
    have hpR := (snd encNat encUnary).comp hp1
    have hpJ := snd (encPair encNat encUnary) encUnary
    have hpJb := unary_to_binary.comp hpJ
    have hC := computableInPolyTime_tdVid.comp
      ((const (encOut := encNat) 2).prod (hpSw.prod (const (encOut := encNat) 0)))
    have hC' := computableInPolyTime_tdVid.comp
      ((const (encOut := encNat) 3).prod (hpSw.prod (const (encOut := encNat) 0)))
    have hU := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 6).prod (hpSw.prod hpJb))
    have hP := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 7).prod (hpSw.prod hpJb))
    have hQ := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 8).prod (hpSw.prod hpJb))
    have hQuad := (cons encE).comp ((hC.prod hP).prod ((cons encE).comp ((hC'.prod hQ).prod
      ((cons encE).comp ((hU.prod hP).prod ((cons encE).comp ((hU.prod hQ).prod (const []))))))))
    have hLeafUE : ComputableInPolyTime
        (fun s : (ℕ × ℕ) × ℕ => (swCenter s.1.1 s.1.2, swLeafU s.1.1 s.1.2 s.2))
        (encPair (encPair encNat encNat) encUnary) encE := by
      have hsSw := (fst encNat encNat).comp (fst (encPair encNat encNat) encUnary)
      have hsJ := (snd encNat encNat).comp (fst (encPair encNat encNat) encUnary)
      have hsL := unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
      have hU' := computableInPolyTime_tdVid.comp
        ((const (encOut := encNat) 6).prod (hsSw.prod hsJ))
      have hL' := computableInPolyTime_tdVid.comp ((const (encOut := encNat) 9).prod
        (hsSw.prod (computableInPolyTime_natPair.comp (hsJ.prod hsL))))
      exact (hU'.prod hL').of_enc_eq fun s => by
        dsimp only [Function.comp_apply]
        rw [swCenter_eq, swLeafU_eq]
    have hR1 := unary_sub.comp (hpR.prod (const (encOut := encUnary) 1))
    have hLU := mapWith (encA := encUnary) (encB := encE) (encP := encPair encNat encNat)
      hLeafUE (hpSw.prod hpJb) (range.comp hR1)
    exact ((listAppend encE).comp (hQuad.prod hLU)).of_enc_eq fun p => by
      dsimp only [Function.comp_apply]
      rw [swHubC_eq, swHubC'_eq, swCenter_eq, swPortP_eq, swPortQ_eq]
  have hStars := flatMapWith (encA := encUnary) (encB := encE) (encP := encPair encNat encUnary)
    hStarE (hSw.prod hR) (range.comp hW)
  exact ((listAppend encE).comp (((listAppend encE).comp (hEC.prod hEC')).prod hStars)).of_enc_eq
    fun q => by
      dsimp only [encE, Function.comp_apply]
      rw [switchEdges_eq]
      simp only [swHubC_eq, swHubC'_eq, swLeafC_eq, swLeafC'_eq]

private theorem computableInPolyTime_modLeafCount :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        modLeafCount q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
        (encPair encUnary (encPair encUnary encUnary)))
      encUnary := by
  let encU2 := encPair encUnary encUnary
  let encD := encList encU2
  let encP := encPair encU2 encD
  let encS := encPair encUnary encU2
  have hP := fst encP encS
  have hS := snd encP encS
  have hn := (snd encUnary encUnary).comp ((fst encU2 encD).comp hP)
  have hDir := (snd encU2 encD).comp hP
  have hE := (length_list encU2).comp hDir
  have hTag := (fst encUnary encU2).comp hS
  have hSwE := computableInPolyTime_swModEdges.comp hP
  have hR := unary_add.comp (((length_list (encPair encNat encNat)).comp hSwE).prod
    (const (encOut := encUnary) 3))
  have hNeed : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        modNeed q.1.1.2 q.1.2.length q.2.1) (encPair encP encS) encUnary := by
    have hn1 := unary_sub.comp (hn.prod (const (encOut := encUnary) 1))
    have hE1 := unary_sub.comp (hE.prod (const (encOut := encUnary) 1))
    have ht0 := ComputableInPolyTime.unary_beq hTag (const (encOut := encUnary) 0)
    have ht1 := ComputableInPolyTime.unary_beq hTag (const (encOut := encUnary) 1)
    have ht2 := ComputableInPolyTime.unary_beq hTag (const (encOut := encUnary) 2)
    have ht3 := ComputableInPolyTime.unary_beq hTag (const (encOut := encUnary) 3)
    exact (ComputableInPolyTime.ite ht0 (const (encOut := encUnary) 1)
      (ComputableInPolyTime.ite ht1 hn1
        (ComputableInPolyTime.ite ht2 (const (encOut := encUnary) 1)
          (ComputableInPolyTime.ite ht3 hE1 hn1)))).of_enc_eq fun q => by
        dsimp only [Function.comp_apply]
        rw [modNeed_eq]
  have hMc := computableInPolyTime_modVert.comp hS
  have hTest : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) => r.2.1 == r.1)
      (encPair encNat (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.beq ((fst encNat encNat).comp (snd encNat (encPair encNat encNat)))
      (fst encNat (encPair encNat encNat))
  have hCnt := countPWith (encA := encPair encNat encNat) (encL := encList (encPair encNat encNat))
    (encP := encNat) hTest hMc hSwE
  exact (unary_sub.comp ((unary_add.comp (hR.prod hNeed)).prod hCnt)).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [modLeafCount_eq, bddR_eq]

private theorem computableInPolyTime_cliqueToBDDGraphRaw :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (ℕ × ℕ) => cliqueToBDDGraphRaw q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary)))
      encGraph := by
  let encU2 := encPair encUnary encUnary
  let encD := encList encU2
  let encQ := encPair encU2 encD
  let encS := encPair encUnary encU2
  let encE := encPair encNat encNat
  have hMN := fst encU2 encD
  have hDir := snd encU2 encD
  have hm := (fst encUnary encUnary).comp hMN
  have hn := (snd encUnary encUnary).comp hMN
  have hE := (length_list encU2).comp hDir
  have hSwE := computableInPolyTime_swModEdges
  have hR := unary_add.comp (((length_list encE).comp hSwE).prod (const (encOut := encUnary) 3))
  have hm1 := unary_sub.comp (hm.prod (const (encOut := encUnary) 1))
  have hn1 := unary_sub.comp (hn.prod (const (encOut := encUnary) 1))
  have hwV := unary_add.comp ((const (encOut := encUnary) 1).prod (unary_mul.comp (hm1.prod hn1)))
  have hwE := unary_add.comp ((const (encOut := encUnary) 1).prod
    (unary_mul.comp ((const (encOut := encUnary) 2).prod hn1)))
  have hSpecs := computableInPolyTime_modVertSpecs.comp hm
  have hModV := mapWith (encA := encS) (encB := encNat) (encP := encUnary)
    (computableInPolyTime_modVert.comp (snd encUnary encS)) hm hSpecs
  have hLeafVOne : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        (List.range (modLeafCount r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2.1 r.2.2.2)).map fun ℓ =>
          tdVid 1 (modVert r.2.1 r.2.2.1 r.2.2.2) ℓ)
      (encPair encQ encS) (encList encNat) := by
    have hMc := computableInPolyTime_modVert.comp (snd encQ encS)
    have hMap : ComputableInPolyTime (fun s : ℕ × ℕ => tdVid 1 s.1 s.2)
        (encPair encNat encUnary) encNat :=
      (computableInPolyTime_tdVid.comp ((const (encOut := encNat) 1).prod
        ((fst encNat encUnary).prod (unary_to_binary.comp (snd encNat encUnary))))).of_enc_eq
        fun _ => rfl
    exact (mapWith (encA := encUnary) (encB := encNat) (encP := encNat)
      hMap hMc (range.comp computableInPolyTime_modLeafCount)).of_enc_eq fun _ => rfl
  have hModLV := flatMapWith (encA := encS) (encB := encNat) (encP := encQ) hLeafVOne id' hSpecs
  have hLeafEOne : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
        (List.range (modLeafCount r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2.1 r.2.2.2)).map fun ℓ =>
          (modVert r.2.1 r.2.2.1 r.2.2.2, tdVid 1 (modVert r.2.1 r.2.2.1 r.2.2.2) ℓ))
      (encPair encQ encS) (encList encE) := by
    have hMc := computableInPolyTime_modVert.comp (snd encQ encS)
    have hMap : ComputableInPolyTime (fun s : ℕ × ℕ => (s.1, tdVid 1 s.1 s.2))
        (encPair encNat encUnary) encE :=
      ((fst encNat encUnary).prod
        (computableInPolyTime_tdVid.comp ((const (encOut := encNat) 1).prod
          ((fst encNat encUnary).prod (unary_to_binary.comp (snd encNat encUnary)))))).of_enc_eq
        fun _ => rfl
    exact (mapWith (encA := encUnary) (encB := encE) (encP := encNat)
      hMap hMc (range.comp computableInPolyTime_modLeafCount)).of_enc_eq fun _ => rfl
  have hModLE := flatMapWith (encA := encS) (encB := encE) (encP := encQ) hLeafEOne id' hSpecs
  let encVP := encPair encUnary (encPair encUnary encUnary)
  have hVSwV : ComputableInPolyTime
      (fun r : (ℕ × ℕ × ℕ) × ℕ =>
        (List.range r.1.1).flatMap fun v => switchVerts (vSwId r.2 v) r.1.2.1 r.1.2.2)
      (encPair encVP encUnary) (encList encNat) := by
    have hr1 := fst encVP encUnary
    have hrN := (fst encUnary encU2).comp hr1
    have hStep : ComputableInPolyTime
        (fun s : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => switchVerts (vSwId s.1.2 s.2) s.1.1.2.1 s.1.1.2.2)
        (encPair (encPair encVP encUnary) encUnary) (encList encNat) := by
      have hs1 := fst (encPair encVP encUnary) encUnary
      have hsV := snd (encPair encVP encUnary) encUnary
      have hsA := (snd encVP encUnary).comp hs1
      have hsWR := (snd encUnary encU2).comp ((fst encVP encUnary).comp hs1)
      exact (computableInPolyTime_switchVerts.comp
        ((computableInPolyTime_vSwId.comp (hsA.prod hsV)).prod hsWR)).of_enc_eq fun _ => rfl
    exact (flatMapWith (encA := encUnary) (encB := encNat) (encP := encPair encVP encUnary)
      hStep id' (range.comp hrN)).of_enc_eq fun _ => rfl
  have hAllVV := flatMapWith (encA := encUnary) (encB := encNat) (encP := encVP)
    hVSwV (hn.prod (hwV.prod hR)) (range.comp hm)
  have hVSwE : ComputableInPolyTime
      (fun r : (ℕ × ℕ × ℕ) × ℕ =>
        (List.range r.1.1).flatMap fun v => switchEdges (vSwId r.2 v) r.1.2.1 r.1.2.2)
      (encPair encVP encUnary) (encList encE) := by
    have hr1 := fst encVP encUnary
    have hrN := (fst encUnary encU2).comp hr1
    have hStep : ComputableInPolyTime
        (fun s : ((ℕ × ℕ × ℕ) × ℕ) × ℕ => switchEdges (vSwId s.1.2 s.2) s.1.1.2.1 s.1.1.2.2)
        (encPair (encPair encVP encUnary) encUnary) (encList encE) := by
      have hs1 := fst (encPair encVP encUnary) encUnary
      have hsV := snd (encPair encVP encUnary) encUnary
      have hsA := (snd encVP encUnary).comp hs1
      have hsWR := (snd encUnary encU2).comp ((fst encVP encUnary).comp hs1)
      exact (computableInPolyTime_switchEdges.comp
        ((computableInPolyTime_vSwId.comp (hsA.prod hsV)).prod hsWR)).of_enc_eq fun _ => rfl
    exact (flatMapWith (encA := encUnary) (encB := encE) (encP := encPair encVP encUnary)
      hStep id' (range.comp hrN)).of_enc_eq fun _ => rfl
  have hAllVE := flatMapWith (encA := encUnary) (encB := encE) (encP := encVP)
    hVSwE (hn.prod (hwV.prod hR)) (range.comp hm)
  have hESwV : ComputableInPolyTime
      (fun r : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range r.1.1).flatMap fun eIdx => switchVerts (eSwId r.2.1 r.2.2 eIdx) r.1.2.1 r.1.2.2)
      (encPair encVP encU2) (encList encNat) := by
    have hr1 := fst encVP encU2
    have hrE := (fst encUnary encU2).comp hr1
    have hStep : ComputableInPolyTime
        (fun s : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
          switchVerts (eSwId s.1.2.1 s.1.2.2 s.2) s.1.1.2.1 s.1.1.2.2)
        (encPair (encPair encVP encU2) encUnary) (encList encNat) := by
      have hs1 := fst (encPair encVP encU2) encUnary
      have hsIdx := snd (encPair encVP encU2) encUnary
      have hsAB := (snd encVP encU2).comp hs1
      have hsWR := (snd encUnary encU2).comp ((fst encVP encU2).comp hs1)
      exact (computableInPolyTime_switchVerts.comp
        ((computableInPolyTime_eSwId.comp (hsAB.prod hsIdx)).prod hsWR)).of_enc_eq fun _ => rfl
    exact (flatMapWith (encA := encUnary) (encB := encNat) (encP := encPair encVP encU2)
      hStep id' (range.comp hrE)).of_enc_eq fun _ => rfl
  have hAllEV := flatMapWith (encA := encU2) (encB := encNat) (encP := encVP)
    hESwV (hE.prod (hwE.prod hR)) (computableInPolyTime_modPairsLt.comp hm)
  have hESwE : ComputableInPolyTime
      (fun r : (ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
        (List.range r.1.1).flatMap fun eIdx => switchEdges (eSwId r.2.1 r.2.2 eIdx) r.1.2.1 r.1.2.2)
      (encPair encVP encU2) (encList encE) := by
    have hr1 := fst encVP encU2
    have hrE := (fst encUnary encU2).comp hr1
    have hStep : ComputableInPolyTime
        (fun s : ((ℕ × ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
          switchEdges (eSwId s.1.2.1 s.1.2.2 s.2) s.1.1.2.1 s.1.1.2.2)
        (encPair (encPair encVP encU2) encUnary) (encList encE) := by
      have hs1 := fst (encPair encVP encU2) encUnary
      have hsIdx := snd (encPair encVP encU2) encUnary
      have hsAB := (snd encVP encU2).comp hs1
      have hsWR := (snd encUnary encU2).comp ((fst encVP encU2).comp hs1)
      exact (computableInPolyTime_switchEdges.comp
        ((computableInPolyTime_eSwId.comp (hsAB.prod hsIdx)).prod hsWR)).of_enc_eq fun _ => rfl
    exact (flatMapWith (encA := encUnary) (encB := encE) (encP := encPair encVP encU2)
      hStep id' (range.comp hrE)).of_enc_eq fun _ => rfl
  have hAllEE := flatMapWith (encA := encU2) (encB := encE) (encP := encVP)
    hESwE (hE.prod (hwE.prod hR)) (computableInPolyTime_modPairsLt.comp hm)
  have hVerts := (listAppend encNat).comp
    (((listAppend encNat).comp (((listAppend encNat).comp (hModV.prod hModLV)).prod hAllVV)).prod
      hAllEV)
  have hEdges := (listAppend encE).comp
    (((listAppend encE).comp (((listAppend encE).comp (hSwE.prod hModLE)).prod hAllVE)).prod
      hAllEE)
  have hMk : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) => Graph.mk p.1 p.2)
      (encPair (encList encNat) (encList encE)) encGraph := by fun_prop
  exact (hMk.comp (hVerts.prod hEdges)).of_enc_eq fun q => by
    dsimp only [Function.comp_apply]
    rw [cliqueToBDDGraphRaw_eq, modVerts_eq, modLeafVerts_eq, modLeafEdges_eq, bddR_eq,
      vSwWidth_eq, eSwWidth_eq]

/-- `cliqueToBDD` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToBDD :
    ComputableInPolyTime cliqueToBDD encCliqueInstance encBDD := by
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph := by fun_prop
  have hM : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat := by fun_prop
  have hV : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
      encCliqueInstance (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG)
  have hn_u := (length_list encNat).comp hV
  have hn_b := unary_to_binary.comp hn_u
  have hDir := computableInPolyTime_cliqueDirEdges.comp hG
  have hE_u := (length_list (encPair encUnary encUnary)).comp hDir
  have hmCap_u := binary_min_unary' hn_u hM
  have hRawG := computableInPolyTime_cliqueToBDDGraphRaw.comp ((hmCap_u.prod hn_u).prod hDir)
  have hR_u := unary_add.comp
    (((length_list (encPair encNat encNat)).comp
      (computableInPolyTime_swModEdges.comp ((hmCap_u.prod hn_u).prod hDir))).prod
      (const (encOut := encUnary) 3))
  have hR_b := unary_to_binary.comp hR_u
  have hm1 := unary_sub.comp (hmCap_u.prod (const (encOut := encUnary) 1))
  have hn1 := unary_sub.comp (hn_u.prod (const (encOut := encUnary) 1))
  have hwV1 := unary_add.comp
    ((unary_add.comp ((const (encOut := encUnary) 1).prod (unary_mul.comp (hm1.prod hn1)))).prod
      (const (encOut := encUnary) 1))
  have hwE1 := unary_add.comp
    ((unary_add.comp ((const (encOut := encUnary) 1).prod
      (unary_mul.comp ((const (encOut := encUnary) 2).prod hn1)))).prod
      (const (encOut := encUnary) 1))
  have hPairsLen := (length_list (encPair encUnary encUnary)).comp
    (computableInPolyTime_modPairsLt.comp hmCap_u)
  have hBud_u := unary_add.comp
    ((unary_mul.comp ((unary_mul.comp (hmCap_u.prod hn_u)).prod hwV1)).prod
      (unary_mul.comp ((unary_mul.comp (hPairsLen.prod hE_u)).prod hwE1)))
  have hBud_b := unary_to_binary.comp hBud_u
  have hMk : ComputableInPolyTime (fun q : Graph × ℕ × ℕ => BDDInstance.mk q.1 q.2.1 q.2.2)
      (encPair encGraph (encPair encNat encNat)) encBDD := by fun_prop
  have hMain := hMk.comp (hRawG.prod (hBud_b.prod hR_b))
  have hM0 := ComputableInPolyTime.beq hM (const (encOut := encNat) 0)
  have hM1 := ComputableInPolyTime.beq hM (const (encOut := encNat) 1)
  have hN1 := unary_le.comp ((const (encOut := encUnary) 1).prod hn_u)
  have hBad := bool_or.comp ((binary_lt.comp (hn_b.prod hM)).prod
    (ComputableInPolyTime.unary_beq hE_u (const (encOut := encUnary) 0)))
  exact (ComputableInPolyTime.ite hM0 (const (encOut := encBDD) trivYesBDD)
    (ComputableInPolyTime.ite hM1
      (ComputableInPolyTime.ite hN1 (const (encOut := encBDD) trivYesBDD)
        (const (encOut := encBDD) trivNoBDD))
      (ComputableInPolyTime.ite hBad (const (encOut := encBDD) trivNoBDD) hMain))).of_enc_eq
    fun x => by
      dsimp only [Function.comp_apply]
      rw [cliqueToBDD_eq]
      simp only [decide_eq_true_eq, cliqueToBDDBudget_eq, bddR_eq, vSwWidth_eq, eSwWidth_eq]

end Papers.arxiv_2308_00501
