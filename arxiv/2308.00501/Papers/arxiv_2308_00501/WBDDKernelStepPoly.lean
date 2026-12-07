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

public import Papers.arxiv_2308_00501.WBDDKernelStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Section 6: Polynomial-Time Certificates for `wbddInit` and `wbddReduceStep` (`WBDDKernelStepPoly`)

Proves polynomial-time computability (`ComputableInPolyTime`) for `wbddInit` and `wbddReduceStep`
defined in `WBDDKernelStep.lean`.

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_wbddInit`
* `Papers.«arxiv-2308.00501».computableInPolyTime_wbddReduceStep`
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

private theorem ofFunEqP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, g x = f x) :
    ComputableInPolyTime g encA encB :=
  hf.of_enc_eq fun x => congrArg encB (h x)

private theorem consNatP {γ : Type} {enc : γ ↪ List Bool} {a : γ → ℕ} {l : γ → List ℕ}
    (ha : ComputableInPolyTime a enc encNat)
    (hl : ComputableInPolyTime l enc (encList encNat)) :
    ComputableInPolyTime (fun x => a x :: l x) enc (encList encNat) :=
  ofFunEqP ((cons encNat).comp (ha.prod hl)) fun _ => rfl

/-- `wbddInit` is computable in polynomial time. -/
theorem computableInPolyTime_wbddInit :
    ComputableInPolyTime wbddInit encWBDD encWBDDState := by
  have hG := encWBDD_graph_polyTime id'
  have hk := encWBDD_k_polyTime id'
  have hr := encWBDD_r_polyTime id'
  have hvs : ComputableInPolyTime (fun x : WBDDInstance => x.graph.distinctVertices)
      encWBDD (encList encNat) :=
    ofFunEqP (Graph.computableInPolyTime_distinctVertices.comp hG) fun _ => rfl
  have hws' : ComputableInPolyTime
      (fun x : WBDDInstance => x.graph.distinctVertices.map (colorOf x.graph x.weights))
      encWBDD (encList encNat) :=
    mapWithInput hvs (computableInPolyTime_colorOf_comp
      (encWBDD_graph_polyTime (fst _ _)) (encWBDD_weights_polyTime (fst _ _)) (snd _ _))
  have hG' := encGraph_mk_polyTime hvs (encGraph_edges_polyTime hG)
  exact ofFunEqP (encWBDDState_mk_polyTime hG' hk hr hws' (const true)) fun x => wbddInit_eq x

/-- `wbddBatchRule2` is computable in polynomial time. -/
theorem computableInPolyTime_wbddBatchRule2 :
    ComputableInPolyTime wbddBatchRule2 encWBDDState encWBDDState := by
  have hG := encWBDDState_graph_polyTime id'
  have hk := encWBDDState_k_polyTime id'
  have hr := encWBDDState_r_polyTime id'
  have hok := encWBDDState_ok_polyTime id'
  have hws' : ComputableInPolyTime
      (fun st : WBDDState =>
        st.graph.vertices.map fun v =>
          let d := vertDeg st.graph v
          let w := colorOf st.graph st.weights v
          if d + w < st.r then st.r - d else w)
      encWBDDState (encList encNat) := by
    refine mapWithInput (encGraph_vertices_polyTime hG) ?_
    have hG' := encWBDDState_graph_polyTime (fst encWBDDState encNat)
    have hr' := encWBDDState_r_polyTime (fst encWBDDState encNat)
    have hwsP := encWBDDState_weights_polyTime (fst encWBDDState encNat)
    have hv := snd encWBDDState encNat
    have hdU : ComputableInPolyTime (fun p : WBDDState × ℕ => vertDeg p.1.graph p.2)
        (encPair encWBDDState encNat) encUnary :=
      ofFunEqP (computableInPolyTime_vertDeg.comp (hG'.prod hv)) fun _ => rfl
    have hd : ComputableInPolyTime (fun p : WBDDState × ℕ => vertDeg p.1.graph p.2)
        (encPair encWBDDState encNat) encNat :=
      ofFunEqP (unary_to_binary.comp hdU) fun _ => rfl
    have hw := computableInPolyTime_colorOf_comp hG' hwsP hv
    have hlt := binary_lt' (binary_add' hd hw) hr'
    exact ofFunEqP (ComputableInPolyTime.ite hlt (binary_sub' hr' hd) hw) fun _ => by simp
  exact ofFunEqP (encWBDDState_mk_polyTime hG hk hr hws' hok) fun st => wbddBatchRule2_eq st

private theorem wbddPair_fst :
    ComputableInPolyTime (fun p : WBDDState × ℕ => p.1)
      (encPair encWBDDState encNat) encWBDDState := fst _ _

private theorem wbddPair_snd :
    ComputableInPolyTime (fun p : WBDDState × ℕ => p.2)
      (encPair encWBDDState encNat) encNat := snd _ _

private theorem wbddPair_filterNe :
    ComputableInPolyTime
      (fun p : WBDDState × ℕ => p.1.graph.vertices.filter fun u => decide (u ≠ p.2))
      (encPair encWBDDState encNat) (encList encNat) := by
  refine filterWithInput (encGraph_vertices_polyTime (encWBDDState_graph_polyTime wbddPair_fst)) ?_
  exact ofFunEqP (bool_not.comp (ComputableInPolyTime.beq (snd _ _) (wbddPair_snd.comp (fst _ _))))
    fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem wbddPair_filterNe_weights :
    ComputableInPolyTime
      (fun p : WBDDState × ℕ =>
        (p.1.graph.vertices.filter fun u => decide (u ≠ p.2)).map (colorOf p.1.graph p.1.weights))
      (encPair encWBDDState encNat) (encList encNat) :=
  mapWithInput wbddPair_filterNe (computableInPolyTime_colorOf_comp
    (encWBDDState_graph_polyTime (wbddPair_fst.comp (fst _ _)))
    (encWBDDState_weights_polyTime (wbddPair_fst.comp (fst _ _))) (snd _ _))

/-- `wbddApplyRule3` is computable in polynomial time. -/
theorem computableInPolyTime_wbddApplyRule3 :
    ComputableInPolyTime (fun p : WBDDState × ℕ => wbddApplyRule3 p.1 p.2)
      (encPair encWBDDState encNat) encWBDDState := by
  have hG := encWBDDState_graph_polyTime wbddPair_fst
  have hk := encWBDDState_k_polyTime wbddPair_fst
  have hr := encWBDDState_r_polyTime wbddPair_fst
  have hws := encWBDDState_weights_polyTime wbddPair_fst
  have hk0 : ComputableInPolyTime (fun p : WBDDState × ℕ => decide (p.1.k = 0))
      (encPair encWBDDState encNat) encBool :=
    ofFunEqP (ComputableInPolyTime.beq hk (const (encOut := encNat) 0)) fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  have hfalse := encWBDDState_mk_polyTime hG hk hr hws (const false)
  have hG' := encGraph_mk_polyTime wbddPair_filterNe (encGraph_edges_polyTime hG)
  have htrue := encWBDDState_mk_polyTime hG' (binary_sub' hk (const (encOut := encNat) 1)) hr
    wbddPair_filterNe_weights (const true)
  exact ofFunEqP (ComputableInPolyTime.ite hk0 hfalse htrue) fun p => by
    rw [wbddApplyRule3_eq]; simp

/-- `wbddApplyRule4` is computable in polynomial time. -/
theorem computableInPolyTime_wbddApplyRule4 :
    ComputableInPolyTime (fun p : WBDDState × ℕ => wbddApplyRule4 p.1 p.2)
      (encPair encWBDDState encNat) encWBDDState := by
  have hG := encWBDDState_graph_polyTime wbddPair_fst
  have hG' := encGraph_mk_polyTime wbddPair_filterNe (encGraph_edges_polyTime hG)
  exact ofFunEqP (encWBDDState_mk_polyTime hG' (encWBDDState_k_polyTime wbddPair_fst)
    (encWBDDState_r_polyTime wbddPair_fst) wbddPair_filterNe_weights (const true)) fun p =>
    wbddApplyRule4_eq p.1 p.2

/-- `wbddApplyRule5` is computable in polynomial time. -/
theorem computableInPolyTime_wbddApplyRule5 :
    ComputableInPolyTime (fun p : WBDDState × ℕ => wbddApplyRule5 p.1 p.2)
      (encPair encWBDDState encNat) encWBDDState := by
  have hst := wbddPair_fst
  have hv := wbddPair_snd
  have hG := encWBDDState_graph_polyTime hst
  have hk := encWBDDState_k_polyTime hst
  have hr := encWBDDState_r_polyTime hst
  have hws := encWBDDState_weights_polyTime hst
  have hnbrs : ComputableInPolyTime
      (fun p : WBDDState × ℕ => p.1.graph.vertices.filter (p.1.graph.adjBool p.2))
      (encPair encWBDDState encNat) (encList encNat) :=
    filterWithInput (encGraph_vertices_polyTime hG)
      (Graph.computableInPolyTime_adjBool.comp
        (((encWBDDState_graph_polyTime (hst.comp (fst _ _))).prod (hv.comp (fst _ _))).prod
          (snd _ _)))
  have hu := listGetDWithInput hnbrs (const (encOut := encUnary) 0) 0
  have hwv := computableInPolyTime_colorOf_comp hG hws hv
  have hwr : ComputableInPolyTime
      (fun p : WBDDState × ℕ => decide (colorOf p.1.graph p.1.weights p.2 = p.1.r))
      (encPair encWBDDState encNat) encBool :=
    ofFunEqP (ComputableInPolyTime.beq hwv hr) fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hk0 : ComputableInPolyTime (fun p : WBDDState × ℕ => decide (p.1.k = 0))
      (encPair encWBDDState encNat) encBool :=
    ofFunEqP (ComputableInPolyTime.beq hk (const (encOut := encNat) 0)) fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  have hfalse := encWBDDState_mk_polyTime hG hk hr hws (const false)
  have hvs2 : ComputableInPolyTime
      (fun p : WBDDState × ℕ =>
        p.1.graph.vertices.filter fun x =>
          decide (x ≠ p.2) &&
            decide (x ≠ (p.1.graph.vertices.filter (p.1.graph.adjBool p.2)).getD 0 0))
      (encPair encWBDDState encNat) (encList encNat) := by
    refine filterWithInput (encGraph_vertices_polyTime hG) ?_
    have h1 : ComputableInPolyTime
        (fun q : (WBDDState × ℕ) × ℕ => decide (q.2 ≠ q.1.2))
        (encPair (encPair encWBDDState encNat) encNat) encBool :=
      ofFunEqP (bool_not.comp (ComputableInPolyTime.beq (snd _ _) (hv.comp (fst _ _))))
        fun _ => Bool.eq_iff_iff.mpr (by simp)
    have h2 : ComputableInPolyTime
        (fun q : (WBDDState × ℕ) × ℕ =>
          decide (q.2 ≠ (q.1.1.graph.vertices.filter (q.1.1.graph.adjBool q.1.2)).getD 0 0))
        (encPair (encPair encWBDDState encNat) encNat) encBool :=
      ofFunEqP (bool_not.comp (ComputableInPolyTime.beq (snd _ _) (hu.comp (fst _ _))))
        fun _ => Bool.eq_iff_iff.mpr (by simp)
    exact ofFunEqP (ComputableInPolyTime.ite h1 h2 (const false)) fun x => by
      cases decide (x.2 ≠ x.1.2) <;> rfl
  have hws2 : ComputableInPolyTime
      (fun p : WBDDState × ℕ =>
        (p.1.graph.vertices.filter fun x =>
          decide (x ≠ p.2) &&
            decide (x ≠ (p.1.graph.vertices.filter (p.1.graph.adjBool p.2)).getD 0 0)).map
          (colorOf p.1.graph p.1.weights))
      (encPair encWBDDState encNat) (encList encNat) :=
    mapWithInput hvs2 (computableInPolyTime_colorOf_comp
      (encWBDDState_graph_polyTime (hst.comp (fst _ _)))
      (encWBDDState_weights_polyTime (hst.comp (fst _ _))) (snd _ _))
  have hbr1 := ComputableInPolyTime.ite hk0 hfalse
    (encWBDDState_mk_polyTime (encGraph_mk_polyTime hvs2 (encGraph_edges_polyTime hG))
      (binary_sub' hk (const (encOut := encNat) 1)) hr hws2 (const true))
  have hvs1 : ComputableInPolyTime
      (fun p : WBDDState × ℕ => p.1.graph.vertices.filter fun x => decide (x ≠ p.2))
      (encPair encWBDDState encNat) (encList encNat) := by
    refine filterWithInput (encGraph_vertices_polyTime hG) ?_
    exact ofFunEqP (bool_not.comp (ComputableInPolyTime.beq (snd _ _) (hv.comp (fst _ _))))
      fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hws1 : ComputableInPolyTime
      (fun p : WBDDState × ℕ =>
        (p.1.graph.vertices.filter fun x => decide (x ≠ p.2)).map fun x =>
          if x = (p.1.graph.vertices.filter (p.1.graph.adjBool p.2)).getD 0 0 then
            colorOf p.1.graph p.1.weights x + 1
          else colorOf p.1.graph p.1.weights x)
      (encPair encWBDDState encNat) (encList encNat) := by
    refine mapWithInput hvs1 ?_
    have hcond : ComputableInPolyTime
        (fun q : (WBDDState × ℕ) × ℕ =>
          decide (q.2 = (q.1.1.graph.vertices.filter (q.1.1.graph.adjBool q.1.2)).getD 0 0))
        (encPair (encPair encWBDDState encNat) encNat) encBool :=
      ofFunEqP (ComputableInPolyTime.beq (snd _ _) (hu.comp (fst _ _))) fun _ =>
        Bool.eq_iff_iff.mpr (by simp)
    have hcol := computableInPolyTime_colorOf_comp
      (encWBDDState_graph_polyTime (hst.comp (fst _ _)))
      (encWBDDState_weights_polyTime (hst.comp (fst _ _))) (snd _ _)
    exact ofFunEqP (ComputableInPolyTime.ite hcond
      (binary_add' hcol (const (encOut := encNat) 1)) hcol) fun _ => by simp
  have hbr2 := encWBDDState_mk_polyTime (encGraph_mk_polyTime hvs1 (encGraph_edges_polyTime hG))
    hk hr hws1 (const true)
  exact ofFunEqP (ComputableInPolyTime.ite hwr hbr1 hbr2) fun p => by
    rw [wbddApplyRule5_eq]; simp

private theorem computableInPolyTime_wbddApplyRule6 :
    ComputableInPolyTime (fun p : WBDDState × List ℕ => wbddApplyRule6 p.1 p.2)
      (encPair encWBDDState (encList encNat)) encWBDDState := by
  have hst : ComputableInPolyTime (fun p : WBDDState × List ℕ => p.1)
      (encPair encWBDDState (encList encNat)) encWBDDState := fst _ _
  have hP : ComputableInPolyTime (fun p : WBDDState × List ℕ => p.2)
      (encPair encWBDDState (encList encNat)) (encList encNat) := snd _ _
  have hG := encWBDDState_graph_polyTime hst
  have hk := encWBDDState_k_polyTime hst
  have hr := encWBDDState_r_polyTime hst
  have hws := encWBDDState_weights_polyTime hst
  have hPg : ∀ k : ℕ, ComputableInPolyTime (fun p : WBDDState × List ℕ => p.2.getD k 0)
      (encPair encWBDDState (encList encNat)) encNat := fun k =>
    listGetDWithInput hP (const (encOut := encUnary) k) 0
  have hinner9 : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        [p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
         p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0])
      (encPair encWBDDState (encList encNat)) (encList encNat) :=
    consNatP (hPg 1) (consNatP (hPg 2) (consNatP (hPg 3) (consNatP (hPg 4)
      (consNatP (hPg 5) (consNatP (hPg 6) (consNatP (hPg 7) (consNatP (hPg 8)
        (consNatP (hPg 9) (const [])))))))))
  have hcs : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        [p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
         p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
          fun v => p.1.r - colorOf p.1.graph p.1.weights v)
      (encPair encWBDDState (encList encNat)) (encList encNat) :=
    mapWithInput hinner9 (binary_sub' (encWBDDState_r_polyTime (hst.comp (fst _ _)))
      (computableInPolyTime_colorOf_comp
        (encWBDDState_graph_polyTime (hst.comp (fst _ _)))
        (encWBDDState_weights_polyTime (hst.comp (fst _ _))) (snd _ _)))
  have hres := ofFunEqP (computableInPolyTime_shortenPath9.comp (hr.prod hcs)) fun _ => rfl
  have hrep := ofFunEqP ((fst (encList encNat) encNat).comp hres) fun _ => rfl
  have hΔ := ofFunEqP ((snd (encList encNat) encNat).comp hres) fun _ => rfl
  have hmU := ofFunEqP ((length_list encNat).comp hrep) fun _ => rfl
  have hlt := binary_lt' hk hΔ
  have hfalse := encWBDDState_mk_polyTime hG hk hr hws (const false)
  have hkeptInner := listTakeWithInput hinner9 hmU
  have hdropped := listDropWithInput hinner9 hmU
  have hvs' : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        p.1.graph.vertices.filter fun x =>
          !([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
             p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].drop
            (shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
              p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
              fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.length).any
            fun d => decide (d = x))
      (encPair encWBDDState (encList encNat)) (encList encNat) := by
    refine filterWithInput (encGraph_vertices_polyTime hG) ?_
    refine bool_not.comp (anyWithInput (hdropped.comp (fst _ _)) ?_)
    exact ofFunEqP (ComputableInPolyTime.beq (snd _ _) ((snd _ _).comp (fst _ _))) fun _ =>
      Bool.eq_iff_iff.mpr (by simp)
  have hkeptEdges : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        p.1.graph.edges.filter fun e =>
          !([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
             p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].any
            fun d => decide (d = e.1)) &&
          !([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
             p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].any
            fun d => decide (d = e.2)))
      (encPair encWBDDState (encList encNat)) (encList (encPair encNat encNat)) := by
    refine filterWithInput (encGraph_edges_polyTime hG) ?_
    have he1 := (fst encNat encNat).comp (snd (encPair encWBDDState (encList encNat))
      (encPair encNat encNat))
    have he2 := (snd encNat encNat).comp (snd (encPair encWBDDState (encList encNat))
      (encPair encNat encNat))
    have h1 : ComputableInPolyTime
        (fun q : (WBDDState × List ℕ) × (ℕ × ℕ) =>
          !([q.1.2.getD 1 0, q.1.2.getD 2 0, q.1.2.getD 3 0, q.1.2.getD 4 0, q.1.2.getD 5 0,
             q.1.2.getD 6 0, q.1.2.getD 7 0, q.1.2.getD 8 0, q.1.2.getD 9 0].any
            fun d => decide (d = q.2.1)))
        (encPair (encPair encWBDDState (encList encNat)) (encPair encNat encNat)) encBool :=
      bool_not.comp (anyWithInput (hinner9.comp (fst _ _))
        (ofFunEqP (ComputableInPolyTime.beq (snd _ _) (he1.comp (fst _ _))) fun _ =>
          Bool.eq_iff_iff.mpr (by simp)))
    have h2 : ComputableInPolyTime
        (fun q : (WBDDState × List ℕ) × (ℕ × ℕ) =>
          !([q.1.2.getD 1 0, q.1.2.getD 2 0, q.1.2.getD 3 0, q.1.2.getD 4 0, q.1.2.getD 5 0,
             q.1.2.getD 6 0, q.1.2.getD 7 0, q.1.2.getD 8 0, q.1.2.getD 9 0].any
            fun d => decide (d = q.2.2)))
        (encPair (encPair encWBDDState (encList encNat)) (encPair encNat encNat)) encBool :=
      bool_not.comp (anyWithInput (hinner9.comp (fst _ _))
        (ofFunEqP (ComputableInPolyTime.beq (snd _ _) (he2.comp (fst _ _))) fun _ =>
          Bool.eq_iff_iff.mpr (by simp)))
    exact ofFunEqP (ComputableInPolyTime.ite h1 h2 (const false)) fun x => by
      cases (!([x.1.2.getD 1 0, x.1.2.getD 2 0, x.1.2.getD 3 0, x.1.2.getD 4 0, x.1.2.getD 5 0,
        x.1.2.getD 6 0, x.1.2.getD 7 0, x.1.2.getD 8 0, x.1.2.getD 9 0].any
          fun d => decide (d = x.2.1))) <;> rfl
  have hnew1 : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        (List.range ((shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
          p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
          fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.length - 1)).map fun t =>
          (p.2.getD (t + 1) 0, p.2.getD (t + 2) 0))
      (encPair encWBDDState (encList encNat)) (encList (encPair encNat encNat)) := by
    refine mapWithInput (range.comp (unary_sub' hmU (const (encOut := encUnary) 1))) ?_
    have hP' := hP.comp (fst (encPair encWBDDState (encList encNat)) encUnary)
    have ht := snd (encPair encWBDDState (encList encNat)) encUnary
    have ht1 := unary_add' ht (const (encOut := encUnary) 1)
    have ht2 := unary_add' ht (const (encOut := encUnary) 2)
    exact (listGetDWithInput hP' ht1 0).prod (listGetDWithInput hP' ht2 0)
  have he01 := (hPg 0).prod (hPg 1)
  have hem10 := (listGetDWithInput hP hmU 0).prod (hPg 10)
  have hnew2 := (cons (encPair encNat encNat)).comp
    (he01.prod ((cons (encPair encNat encNat)).comp (hem10.prod (const []))))
  have hnewEdges := (listAppend (encPair encNat encNat)).comp (hnew1.prod hnew2)
  have hedges' := (listAppend (encPair encNat encNat)).comp (hkeptEdges.prod hnewEdges)
  have hws' : ComputableInPolyTime
      (fun p : WBDDState × List ℕ =>
        (p.1.graph.vertices.filter fun x =>
          !([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
             p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].drop
            (shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
              p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
              fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.length).any
            fun d => decide (d = x)).map fun x =>
          let idx := ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0, p.2.getD 5 0,
            p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].take
            (shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
              p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
              fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.length).idxOf x
          if idx < (shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
              p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
              fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.length then
            p.1.r - (shortenPath9 p.1.r ([p.2.getD 1 0, p.2.getD 2 0, p.2.getD 3 0, p.2.getD 4 0,
              p.2.getD 5 0, p.2.getD 6 0, p.2.getD 7 0, p.2.getD 8 0, p.2.getD 9 0].map
              fun v => p.1.r - colorOf p.1.graph p.1.weights v)).1.getD idx 0
          else colorOf p.1.graph p.1.weights x)
      (encPair encWBDDState (encList encNat)) (encList encNat) := by
    refine mapWithInput hvs' ?_
    have hfst := fst (encPair encWBDDState (encList encNat)) encNat
    have hsnd := snd (encPair encWBDDState (encList encNat)) encNat
    have hki' := hkeptInner.comp hfst
    have hidx := idxOfWithInput hki' hsnd
    have hmU' := hmU.comp hfst
    have hrep' := hrep.comp hfst
    have hr' := encWBDDState_r_polyTime (hst.comp hfst)
    have hcond := unary_lt' hidx hmU'
    have hsub := binary_sub' hr' (listGetDWithInput hrep' hidx 0)
    have hcol := computableInPolyTime_colorOf_comp
      (encWBDDState_graph_polyTime (hst.comp hfst))
      (encWBDDState_weights_polyTime (hst.comp hfst)) hsnd
    exact ofFunEqP (ComputableInPolyTime.ite hcond hsub hcol) fun _ => by simp
  have htrue := encWBDDState_mk_polyTime (encGraph_mk_polyTime hvs' hedges')
    (binary_sub' hk hΔ) hr hws' (const true)
  exact ofFunEqP (ComputableInPolyTime.ite hlt hfalse htrue) fun p => by
    rw [wbddApplyRule6_eq]; simp

/-- `wbddReduceStep` is computable in polynomial time. -/
theorem computableInPolyTime_wbddReduceStep :
    ComputableInPolyTime wbddReduceStep encWBDDState encWBDDState := by
  have hG := encWBDDState_graph_polyTime id'
  have hok := encWBDDState_ok_polyTime id'
  have hf3 : ComputableInPolyTime
      (fun st : WBDDState =>
        st.graph.vertices.find? fun v => decide (st.r < colorOf st.graph st.weights v))
      encWBDDState (encOption encNat) :=
    findWithInput (encGraph_vertices_polyTime hG)
      (binary_lt' (encWBDDState_r_polyTime (fst _ _))
        (computableInPolyTime_colorOf_comp
          (encWBDDState_graph_polyTime (fst _ _))
          (encWBDDState_weights_polyTime (fst _ _)) (snd _ _)))
  have hf4 : ComputableInPolyTime
      (fun st : WBDDState => st.graph.vertices.find? fun v => decide (vertDeg st.graph v = 0))
      encWBDDState (encOption encNat) :=
    findWithInput (encGraph_vertices_polyTime hG)
      (ofFunEqP (unary_beq (ofFunEqP (computableInPolyTime_vertDeg.comp
        ((encWBDDState_graph_polyTime (fst _ _)).prod (snd _ _))) fun _ => rfl)
        (const (encOut := encUnary) 0))
        fun _ => Bool.eq_iff_iff.mpr (by simp))
  have hf5 : ComputableInPolyTime
      (fun st : WBDDState => st.graph.vertices.find? fun v => decide (vertDeg st.graph v = 1))
      encWBDDState (encOption encNat) :=
    findWithInput (encGraph_vertices_polyTime hG)
      (ofFunEqP (unary_beq (ofFunEqP (computableInPolyTime_vertDeg.comp
        ((encWBDDState_graph_polyTime (fst _ _)).prod (snd _ _))) fun _ => rfl)
        (const (encOut := encUnary) 1))
        fun _ => Bool.eq_iff_iff.mpr (by simp))
  have hf6 : ComputableInPolyTime (fun st : WBDDState => findDeg2Path11 st.graph)
      encWBDDState (encOption (encList encNat)) :=
    ofFunEqP (computableInPolyTime_findDeg2Path11.comp hG) fun _ => rfl
  have ha6 := optionElimWithInput hf6 id' computableInPolyTime_wbddApplyRule6
  have ha5 := optionElimWithInput hf5 ha6 computableInPolyTime_wbddApplyRule5
  have ha4 := optionElimWithInput hf4 ha5 computableInPolyTime_wbddApplyRule4
  have ha3 : ComputableInPolyTime wbddReduceStepAfter2 encWBDDState encWBDDState :=
    ofFunEqP (optionElimWithInput hf3 ha4 computableInPolyTime_wbddApplyRule3)
      fun st => wbddReduceStepAfter2_eq st
  have hcomp := ofFunEqP (ha3.comp computableInPolyTime_wbddBatchRule2) fun _ => rfl
  exact ofFunEqP (ComputableInPolyTime.ite hok hcomp id') fun st => wbddReduceStep_eq st

end Papers.arxiv_2308_00501
