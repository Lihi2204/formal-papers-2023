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

public import Papers.arxiv_2308_00501.FVSApproxCore

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Certificate for `fvsApprox`

This module proves that the 7-approximation Feedback Vertex Set algorithm `fvsApprox` defined in
`FVSApproxCore.lean` runs in polynomial time (`ComputableInPolyTime fvsApprox encGraph
(encList encNat)`).

## Main results

* `Papers.«arxiv-2308.00501».computableInPolyTime_isAcyclicBool`: polynomial-time acyclicity test.
* `Papers.«arxiv-2308.00501».computableInPolyTime_fvsApprox`: `fvsApprox` is computable in
  polynomial time.
-/

public section

namespace Papers.arxiv_2308_00501

open Cslib.Complexity SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding helpers for sublists and pairs -/

/-- `encList` length is monotone under `List.Sublist`. -/
private theorem length_encList_sublist_le {α : Type} {encA : α ↪ List Bool}
    {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    (encList encA l₁).length ≤ (encList encA l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih =>
    rw [encList_cons, List.length_append]
    omega
  | cons_cons _ _ ih =>
    rw [encList_cons, encList_cons, List.length_append, List.length_append]
    omega

/-- `encList` length of `l₁ ++ l₂` is the sum of the `encList` lengths. -/
private theorem length_encList_append {α : Type} {encA : α ↪ List Bool}
    (l₁ l₂ : List α) :
    (encList encA (l₁ ++ l₂)).length = (encList encA l₁).length + (encList encA l₂).length := by
  induction l₁ with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    rw [List.cons_append, encList_cons, encList_cons, List.length_append, List.length_append, ih]
    omega

/-- `encList` length of a list whose elements each have encoding length `≤ B`. -/
private theorem length_encList_le_mul {α : Type} {encA : α ↪ List Bool}
    {l : List α} {B : ℕ} (hB : ∀ a ∈ l, (encA a).length ≤ B) :
    (encList encA l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a rest ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have ha := hB a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    have hmul : (rest.length + 1) * (2 * B + 1) = rest.length * (2 * B + 1) + (2 * B + 1) :=
      Nat.succ_mul ..
    omega

/-- Encoding length of any vertex `v ∈ G.vertices` is bounded by `(encGraph G).length`. -/
private theorem length_encNat_mem_vertices_le {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    (encNat v).length ≤ (encGraph G).length := by
  have h1 : (encList encNat [v]).length ≤ (encGraph G).length :=
    length_encList_nodup_subset_vertices_le (List.nodup_singleton v)
      (fun u hu => (List.mem_singleton.mp hu) ▸ hv)
  rw [encList_cons, encList_nil, List.append_nil, length_frame] at h1
  omega

/-- Number of distinct vertices of `G` is bounded by `(encGraph G).length`. -/
private theorem length_distinctVertices_le_encGraph (G : Graph) :
    G.distinctVertices.length ≤ (encGraph G).length := by
  have h1 := length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices G)
    (fun _ hv => Graph.mem_distinctVertices.mp hv)
  exact (SizedListEncoding.length_le (encA := encNat) (encL := encList encNat)
    G.distinctVertices).trans h1

/-- Polynomial-time equality on `ℕ × ℕ` encoded with `encNat`. -/
private theorem computableInPolyTime_nat_beq :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 == p.2) (encPair encNat encNat) encBool :=
  ComputableInPolyTime.beq (fst encNat encNat) (snd encNat encNat)

/-- Polynomial-time membership test `q.1.any (· == q.2)` on `List ℕ × ℕ`. -/
private theorem computableInPolyTime_list_any_beq :
    ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.any (· == q.2))
      (encPair (encList encNat) encNat) encBool := by
  have hany := anyWith (encA := encNat) (encP := encNat)
    (ComputableInPolyTime.beq (snd encNat encNat) (fst encNat encNat))
    (snd (encList encNat) encNat) (fst (encList encNat) encNat)
  exact hany.of_enc_eq fun _ => rfl

/-! ### Polynomial-time certificates for leaf stripping, 2-core, and acyclicity -/

/-- `stripLeavesOnce` is computable in polynomial time. -/
theorem computableInPolyTime_stripLeavesOnce :
    ComputableInPolyTime (fun p : Graph × List ℕ => stripLeavesOnce p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  let encIn := encPair encGraph (encList encNat)
  have hvs : ComputableInPolyTime (fun p : Graph × List ℕ => p.2) encIn (encList encNat) :=
    snd encGraph (encList encNat)
  have htest : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        decide (2 ≤ (q.1.2.filter (fun w => q.1.1.adjBool q.2 w)).length))
      (encPair encIn encNat) encBool := by
    let encQ := encPair encIn encNat
    have hqG : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.1) encQ encGraph :=
      (fst encGraph (encList encNat)).comp (fst encIn encNat)
    have hqVs : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2)
        encQ (encList encNat) :=
      (snd encGraph (encList encNat)).comp (fst encIn encNat)
    have hqV : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.2) encQ encNat :=
      snd encIn encNat
    have hAdj : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.1.2 r.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      ((by fun_prop : ComputableInPolyTime (fun t : Graph × ℕ × ℕ => t.1.adjBool t.2.1 t.2.2)
          (encPair encGraph (encPair encNat encNat)) encBool).comp
        (((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
          (((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
            (snd (encPair encGraph encNat) encNat)))).of_enc_eq fun _ => rfl
    have hfilt := filterWith (encA := encNat) (encP := encPair encGraph encNat)
      hAdj (hqG.prod hqV) hqVs
    have hlen := (length_list encNat).comp hfilt
    exact (unary_le.comp ((const (encOut := encUnary) 2).prod hlen)).of_enc_eq fun _ => rfl
  exact (filterWith (encA := encNat) (encP := encIn) htest id' hvs).of_enc_eq fun p => by
    rw [stripLeavesOnce_eq]

/-- `coreVertsFrom` is computable in polynomial time. -/
theorem computableInPolyTime_coreVertsFrom :
    ComputableInPolyTime (fun p : Graph × List ℕ => coreVertsFrom p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  let encIn := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1) encIn encGraph :=
    fst encGraph (encList encNat)
  have hvs : ComputableInPolyTime (fun p : Graph × List ℕ => p.2) encIn (encList encNat) :=
    snd encGraph (encList encNat)
  have hcnt : ComputableInPolyTime (fun p : Graph × List ℕ => p.2.length) encIn encUnary :=
    (length_list encNat).comp hvs
  have hB : PolyBounded (fun p : Graph × List ℕ => (encIn p).length)
      (fun p => (encIn p).length) :=
    PolyBounded.of_forall_le 1 1 (fun p => by simp)
  have hbound : ∀ p : Graph × List ℕ, ∀ t ≤ p.2.length,
      (encList encNat ((stripLeavesOnce p.1)^[t] p.2)).length ≤ (encIn p).length := by
    intro p t _
    have hsub : ∀ k, List.Sublist ((stripLeavesOnce p.1)^[k] p.2) p.2 := by
      intro k
      induction k with
      | zero => exact List.Sublist.refl _
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (stripLeavesOnce_sublist p.1 _).trans ih
    have hle1 : (encList encNat ((stripLeavesOnce p.1)^[t] p.2)).length ≤
        (encList encNat p.2).length := length_encList_sublist_le (hsub t)
    have hle2 : (encList encNat p.2).length ≤ (encIn p).length := by
      dsimp only [encIn]; rw [length_encPair]; omega
    exact hle1.trans hle2
  exact (ComputableInPolyTime.iterateWith hG hcnt hvs computableInPolyTime_stripLeavesOnce
    hB hbound).of_enc_eq fun p => by rw [coreVertsFrom_eq]

/-- `coreVerts` is computable in polynomial time. -/
theorem computableInPolyTime_coreVerts :
    ComputableInPolyTime coreVerts encGraph (encList encNat) := by
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  exact (computableInPolyTime_coreVertsFrom.comp
    ((id' (encIn := encGraph)).prod hdv)).of_enc_eq fun G => by rw [coreVerts_eq]; rfl

/-- `isAcyclicBool` is computable in polynomial time. -/
theorem computableInPolyTime_isAcyclicBool :
    ComputableInPolyTime isAcyclicBool encGraph encBool :=
  ((listIsEmpty' encNat).comp computableInPolyTime_coreVerts).of_enc_eq fun G => by
    rw [isAcyclicBool_eq]; rfl

/-- `restrictToCore` is computable in polynomial time. -/
theorem computableInPolyTime_restrictToCore :
    ComputableInPolyTime restrictToCore encGraph encGraph := by
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hcore := computableInPolyTime_coreVerts
  have htest : ComputableInPolyTime (fun q : List ℕ × ℕ => !q.1.any (· == q.2))
      (encPair (encList encNat) encNat) encBool :=
    (bool_not.comp computableInPolyTime_list_any_beq).of_enc_eq fun _ => rfl
  have hout := filterWith (encA := encNat) (encP := encList encNat) htest hcore hdv
  exact (computableInPolyTime_deleteVerts.comp
    ((id' (encIn := encGraph)).prod hout)).of_enc_eq fun G => by rw [restrictToCore_eq]; rfl

/-! ### Polynomial-time certificates for BFS components and isolated cycles -/

/-- `bfsStep` is computable in polynomial time. -/
private theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime (fun p : Graph × List ℕ => bfsStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  let encIn := encPair encGraph (encList encNat)
  have hG : ComputableInPolyTime (fun p : Graph × List ℕ => p.1) encIn encGraph :=
    fst encGraph (encList encNat)
  have hdv : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      encIn (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG)
  have htest : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        q.1.2.any (· == q.2) || q.1.2.any (fun u => q.1.1.adjBool u q.2))
      (encPair encIn encNat) encBool := by
    let encQ := encPair encIn encNat
    have hqG : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.1) encQ encGraph :=
      (fst encGraph (encList encNat)).comp (fst encIn encNat)
    have hqS : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2)
        encQ (encList encNat) :=
      (snd encGraph (encList encNat)).comp (fst encIn encNat)
    have hqV : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.2) encQ encNat :=
      snd encIn encNat
    have h1 := computableInPolyTime_list_any_beq.comp (hqS.prod hqV)
    have hAdj : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.2 r.1.2)
        (encPair (encPair encGraph encNat) encNat) encBool :=
      ((by fun_prop : ComputableInPolyTime (fun t : Graph × ℕ × ℕ => t.1.adjBool t.2.1 t.2.2)
          (encPair encGraph (encPair encNat encNat)) encBool).comp
        (((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
          ((snd (encPair encGraph encNat) encNat).prod
            ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))))).of_enc_eq
        fun _ => rfl
    have h2 := anyWith (encA := encNat) (encP := encPair encGraph encNat)
      hAdj (hqG.prod hqV) hqS
    exact (bool_or.comp (h1.prod h2)).of_enc_eq fun _ => rfl
  exact (filterWith (encA := encNat) (encP := encIn) htest id' hdv).of_enc_eq fun p => by
    rw [bfsStep_eq]

/-- `compOf` is computable in polynomial time. -/
private theorem computableInPolyTime_compOf :
    ComputableInPolyTime (fun p : Graph × ℕ => compOf p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  let encIn := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encIn encGraph := fst encGraph encNat
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encIn encNat := snd encGraph encNat
  have hcnt : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      encIn encUnary :=
    ((length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
        hG)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun p : Graph × ℕ => [p.2]) encIn (encList encNat) :=
    ((cons encNat).comp (hv.prod (const (encOut := encList encNat) []))).of_enc_eq fun _ => rfl
  have hB : PolyBounded (fun p : Graph × ℕ => (encIn p).length)
      (fun p => 4 * (encIn p).length + 4) :=
    PolyBounded.of_forall_le 8 1 (fun p => by
      have : 1 ≤ (encIn p).length + 1 := Nat.succ_pos _
      nlinarith)
  have hbound : ∀ p : Graph × ℕ, ∀ t ≤ p.1.distinctVertices.length,
      (encList encNat ((bfsStep p.1)^[t] [p.2])).length ≤ 4 * (encIn p).length + 4 := by
    intro p t _
    cases t with
    | zero =>
      rw [Function.iterate_zero_apply, encList_cons, encList_nil, List.append_nil, length_frame]
      dsimp only [encIn]; rw [length_encPair]; omega
    | succ t' =>
      rw [Function.iterate_succ_apply']
      have hsub : List.Sublist (bfsStep p.1 ((bfsStep p.1)^[t'] [p.2])) p.1.distinctVertices := by
        rw [bfsStep_eq]; exact List.filter_sublist
      have hle1 : (encList encNat (bfsStep p.1 ((bfsStep p.1)^[t'] [p.2]))).length ≤
          (encList encNat p.1.distinctVertices).length := length_encList_sublist_le hsub
      have hle2 : (encList encNat p.1.distinctVertices).length ≤ (encGraph p.1).length :=
        length_encList_nodup_subset_vertices_le (Graph.nodup_distinctVertices p.1)
          (fun _ hu => Graph.mem_distinctVertices.mp hu)
      dsimp only [encIn]; rw [length_encPair]; omega
  exact (ComputableInPolyTime.iterateWith hG hcnt hinit computableInPolyTime_bfsStep
    hB hbound).of_enc_eq fun p => by rw [compOf_eq]

/-- `degInGraph` is computable in polynomial time (unary output). -/
private theorem computableInPolyTime_degInGraph_unary :
    ComputableInPolyTime (fun p : Graph × ℕ => degInGraph p.1 p.2)
      (encPair encGraph encNat) encUnary := by
  let encIn := encPair encGraph encNat
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encIn encGraph := fst encGraph encNat
  have hdv := ((by fun_prop :
    ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp hG)
  have hAdj : ComputableInPolyTime
      (fun r : (Graph × ℕ) × ℕ => r.1.1.adjBool r.1.2 r.2)
      (encPair (encPair encGraph encNat) encNat) encBool :=
    ((by fun_prop : ComputableInPolyTime (fun t : Graph × ℕ × ℕ => t.1.adjBool t.2.1 t.2.2)
        (encPair encGraph (encPair encNat encNat)) encBool).comp
      (((fst encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
        (((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat)).prod
          (snd (encPair encGraph encNat) encNat)))).of_enc_eq fun _ => rfl
  have hfilt := filterWith (encA := encNat) (encP := encIn) hAdj id' hdv
  exact ((length_list encNat).comp hfilt).of_enc_eq fun p => by rw [degInGraph_eq]; rfl

/-- `degInGraph` is computable in polynomial time (binary output). -/
private theorem computableInPolyTime_degInGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => degInGraph p.1 p.2)
      (encPair encGraph encNat) encNat :=
  (unary_to_binary.comp computableInPolyTime_degInGraph_unary).of_enc_eq fun _ => rfl

/-- `isIsoCycleComp` is computable in polynomial time. -/
private theorem computableInPolyTime_isIsoCycleComp :
    ComputableInPolyTime (fun p : Graph × ℕ => isIsoCycleComp p.1 p.2)
      (encPair encGraph encNat) encBool := by
  have hG := fst encGraph encNat
  have hcomp := computableInPolyTime_compOf
  have hne := bool_not.comp ((listIsEmpty' encNat).comp hcomp)
  have hdeg2 : ComputableInPolyTime
      (fun q : Graph × ℕ => (q.1.distinctVertices.filter (fun w => q.1.adjBool q.2 w)).length == 2)
      (encPair encGraph encNat) encBool :=
    (ComputableInPolyTime.unary_beq computableInPolyTime_degInGraph_unary
      (const (encOut := encUnary) 2)).of_enc_eq fun q => by rw [degInGraph_eq]
  have hall := allWith (encA := encNat) (encP := encGraph) hdeg2 hG hcomp
  exact (bool_and.comp (hne.prod hall)).of_enc_eq fun p => by rw [isIsoCycleComp_eq]; rfl

/-- `findIsoCycle` is computable in polynomial time. -/
private theorem computableInPolyTime_findIsoCycle :
    ComputableInPolyTime findIsoCycle encGraph (encOption (encList encNat)) := by
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hfind := findWith (encA := encNat) (encP := encGraph)
    computableInPolyTime_isIsoCycleComp (id' (encIn := encGraph)) hdv
  exact (optionMapWithInput hfind computableInPolyTime_compOf).of_enc_eq fun G => by
    rw [findIsoCycle_eq]
    cases G.distinctVertices.find? (fun v => isIsoCycleComp G v) <;> rfl

/-! ### Polynomial-time certificates for `lookupW`, `fvsForwardStep`, and `fvsPruneBatch` -/

/-- `lookupW` is computable in polynomial time. -/
private theorem computableInPolyTime_lookupW :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => lookupW p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  let encW := encList (encPair encNat encNat)
  let encIn := encPair encW encNat
  have hw := fst encW encNat
  have hv := snd encW encNat
  have htest : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.2.1 == q.1)
      (encPair encNat (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.beq
      ((fst encNat encNat).comp (snd encNat (encPair encNat encNat)))
      (fst encNat (encPair encNat encNat))
  have hfind := findWith (encA := encPair encNat encNat) (encP := encNat) htest hv hw
  have hsome : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => p.2.2)
      (encPair encIn (encPair encNat encNat)) encNat :=
    ((snd encNat encNat).comp (snd encIn (encPair encNat encNat))).of_enc_eq fun _ => rfl
  have helim := optionElimWithInput (body := fun (_ : List (ℕ × ℕ) × ℕ) (q : ℕ × ℕ) => q.2)
    hfind (const (encOut := encNat) 0) hsome
  exact helim.of_enc_eq fun p => by
    rw [lookupW_eq]
    cases p.1.find? (fun q => q.1 == p.2) <;> rfl

/-- Encoding for the forward-pass state `(curG, w, trace)`. -/
private abbrev encFVSState :=
  encPair encGraph
    (encPair (encList (encPair encNat encNat)) (encList (encPair encGraph (encList encNat))))

/-- Isolated-cycle branch of `fvsForwardStep`. -/
private def fvsForwardSome
    (p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ) :
    Graph × List (ℕ × ℕ) × List (Graph × List ℕ) :=
  let curG := restrictToCore p.1.1
  let w := p.1.2.1
  let trace := p.1.2.2
  let vs := curG.distinctVertices
  let cyc := p.2
  let minW := cyc.foldl (fun acc v => min acc (lookupW w v)) (lookupW w (cyc.getD 0 0))
  let w' := vs.map (fun v =>
    (v, if cyc.any (· == v) then lookupW w v - minW else lookupW w v))
  let Z := vs.filter (fun v => lookupW w' v == 0)
  (deleteVerts curG Z, w', (curG, Z) :: trace)

/-- Minimizer `uStar` selection for the non-isolated-cycle branch of `fvsForwardStep`. -/
private def fvsUStar (s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) : ℕ :=
  let curG := restrictToCore s.1
  let w := s.2.1
  let vs := curG.distinctVertices
  vs.foldl (fun best v =>
    if lookupW w v * (degInGraph curG best - 1) <
        lookupW w best * (degInGraph curG v - 1) then v else best) (vs.getD 0 0)

/-- Non-isolated-cycle branch of `fvsForwardStep`. -/
private def fvsForwardNone
    (s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) :
    Graph × List (ℕ × ℕ) × List (Graph × List ℕ) :=
  let curG := restrictToCore s.1
  let w := s.2.1
  let trace := s.2.2
  let vs := curG.distinctVertices
  let uStar := fvsUStar s
  let wu := lookupW w uStar
  let du := degInGraph curG uStar - 1
  let w' := vs.map (fun v => (v, lookupW w v * du - wu * (degInGraph curG v - 1)))
  let Z := vs.filter (fun v => lookupW w' v == 0)
  (deleteVerts curG Z, w', (curG, Z) :: trace)

/-- Isolated-cycle branch of `fvsForwardStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvsForwardStep_some :
    ComputableInPolyTime fvsForwardSome (encPair encFVSState (encList encNat)) encFVSState := by
  let encW := encList (encPair encNat encNat)
  let encTr := encList (encPair encGraph (encList encNat))
  let encP := encPair encFVSState (encList encNat)
  have hpS := fst encFVSState (encList encNat)
  have hpCyc := snd encFVSState (encList encNat)
  have hpCurG : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ => restrictToCore p.1.1)
      encP encGraph :=
    (computableInPolyTime_restrictToCore.comp
      ((fst encGraph (encPair encW encTr)).comp hpS)).of_enc_eq fun _ => rfl
  have hpW : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ => p.1.2.1) encP encW :=
    (((fst encW encTr).comp (snd encGraph (encPair encW encTr))).comp hpS).of_enc_eq fun _ => rfl
  have hpTr : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ => p.1.2.2) encP encTr :=
    (((snd encW encTr).comp (snd encGraph (encPair encW encTr))).comp hpS).of_enc_eq fun _ => rfl
  have hpVs : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ =>
        (restrictToCore p.1.1).distinctVertices) encP (encList encNat) :=
    ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
      hpCurG).of_enc_eq fun _ => rfl
  have hcyc0 : ComputableInPolyTime (fun p : _ × List ℕ => p.2.getD 0 0) encP encNat :=
    listGetDWithInput hpCyc (const (encOut := encUnary) 0) 0
  have hminInit : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ =>
        lookupW p.1.2.1 (p.2.getD 0 0)) encP encNat :=
    (computableInPolyTime_lookupW.comp (hpW.prod hcyc0)).of_enc_eq fun _ => rfl
  have hminStep : ComputableInPolyTime
      (fun q : (List (ℕ × ℕ) × ℕ) × ℕ => min q.1.2 (lookupW q.1.1 q.2))
      (encPair (encPair encW encNat) encNat) encNat := by
    have hqW := (fst encW encNat).comp (fst (encPair encW encNat) encNat)
    have hqAcc := (snd encW encNat).comp (fst (encPair encW encNat) encNat)
    have hqV := snd (encPair encW encNat) encNat
    have hqLv := computableInPolyTime_lookupW.comp (hqW.prod hqV)
    exact (ComputableInPolyTime.ite (binary_le.comp (hqAcc.prod hqLv)) hqAcc hqLv).of_enc_eq
      fun q => by
        dsimp only [Function.comp_apply]
        by_cases h : q.1.2 ≤ lookupW q.1.1 q.2
        · simp [h]
        · have h2 : lookupW q.1.1 q.2 ≤ q.1.2 := by omega
          simp [h, Nat.min_eq_right h2]
  have hminW : ComputableInPolyTime
      (fun p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ =>
        p.2.foldl (fun acc v => min acc (lookupW p.1.2.1 v)) (lookupW p.1.2.1 (p.2.getD 0 0)))
      encP encNat := by
    have hB : PolyBounded (fun p : _ × List ℕ => (encP p).length) (fun p => (encP p).length) :=
      PolyBounded.of_forall_le 1 1 (fun _ => by simp)
    have hbound : ∀ p : (Graph × List (ℕ × ℕ) × List (Graph × List ℕ)) × List ℕ,
        ∀ k ≤ p.2.length,
          (encNat ((p.2.take k).foldl (fun acc v => min acc (lookupW p.1.2.1 v))
            (lookupW p.1.2.1 (p.2.getD 0 0)))).length ≤ (encP p).length := by
      intro p k _
      have hle_init : ∀ (xs : List ℕ) (a : ℕ),
          xs.foldl (fun acc v => min acc (lookupW p.1.2.1 v)) a ≤ a := by
        intro xs
        induction xs with
        | nil => intro a; exact le_rfl
        | cons x xs ih =>
          intro a; dsimp only [List.foldl_cons]
          exact (ih _).trans (min_le_left _ _)
      have hle1 : (encNat ((p.2.take k).foldl (fun acc v => min acc (lookupW p.1.2.1 v))
          (lookupW p.1.2.1 (p.2.getD 0 0)))).length ≤
          (encNat (lookupW p.1.2.1 (p.2.getD 0 0))).length :=
        length_encNat_mono (hle_init _ _)
      have hle2 : (encNat (lookupW p.1.2.1 (p.2.getD 0 0))).length ≤
          (encW p.1.2.1).length := by
        rw [lookupW_eq]
        cases hf : p.1.2.1.find? (fun q => q.1 == p.2.getD 0 0) with
        | none => change (0 : ℕ).bits.length ≤ _; simp
        | some q =>
          dsimp only [encW]
          have hmem : q ∈ p.1.2.1 := List.mem_of_find?_eq_some hf
          have hsub : List.Sublist [q] p.1.2.1 := List.singleton_sublist.mpr hmem
          have h1 := length_encList_sublist_le (encA := encPair encNat encNat) hsub
          rw [encList_cons, encList_nil, List.append_nil, length_frame, length_encPair] at h1
          omega
      have hle3 : (encW p.1.2.1).length ≤ (encP p).length := by
        dsimp only [encP, encFVSState, encW]
        simp only [length_encPair]; omega
      exact hle1.trans (hle2.trans hle3)
    exact (ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
      (encP := encW) (encB := encNat) (step := fun w acc v => min acc (lookupW w v))
      hpW hpCyc hminInit hminStep hB hbound).of_enc_eq fun _ => rfl
  have hwMapFn : ComputableInPolyTime
      (fun q : ((List (ℕ × ℕ) × List ℕ) × ℕ) × ℕ =>
        (q.2, if q.1.1.2.any (· == q.2) then lookupW q.1.1.1 q.2 - q.1.2
              else lookupW q.1.1.1 q.2))
      (encPair (encPair (encPair encW (encList encNat)) encNat) encNat)
      (encPair encNat encNat) := by
    let encPar := encPair (encPair encW (encList encNat)) encNat
    have hqW := (fst encW (encList encNat)).comp
      ((fst (encPair encW (encList encNat)) encNat).comp (fst encPar encNat))
    have hqCyc := (snd encW (encList encNat)).comp
      ((fst (encPair encW (encList encNat)) encNat).comp (fst encPar encNat))
    have hqMin := (snd (encPair encW (encList encNat)) encNat).comp (fst encPar encNat)
    have hqV := snd encPar encNat
    have hqLv := computableInPolyTime_lookupW.comp (hqW.prod hqV)
    have hqIn := computableInPolyTime_list_any_beq.comp (hqCyc.prod hqV)
    have hqSub := binary_sub.comp (hqLv.prod hqMin)
    have hqVal := ComputableInPolyTime.ite hqIn hqSub hqLv
    exact (hqV.prod hqVal).of_enc_eq fun _ => rfl
  have hw' := mapWith (encA := encNat) (encB := encPair encNat encNat)
    hwMapFn ((hpW.prod hpCyc).prod hminW) hpVs
  have hZtest : ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ => lookupW q.1 q.2 == 0)
      (encPair encW encNat) encBool :=
    ComputableInPolyTime.beq computableInPolyTime_lookupW (const (encOut := encNat) 0)
  have hZ := filterWith (encA := encNat) (encP := encW) hZtest hw' hpVs
  have hG' := computableInPolyTime_deleteVerts.comp (hpCurG.prod hZ)
  have hTr' := (cons (encPair encGraph (encList encNat))).comp ((hpCurG.prod hZ).prod hpTr)
  exact (hG'.prod (hw'.prod hTr')).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fvsCurG :
    ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) => restrictToCore s.1)
      encFVSState encGraph :=
  (computableInPolyTime_restrictToCore.comp
    (fst encGraph (encPair (encList (encPair encNat encNat))
      (encList (encPair encGraph (encList encNat)))))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fvsCurVerts :
    ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) =>
        (restrictToCore s.1).distinctVertices)
      encFVSState (encList encNat) :=
  ((by fun_prop : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat)).comp
    computableInPolyTime_fvsCurG).of_enc_eq fun _ => rfl

/-- Minimizer `uStar` selection step in `fvsForwardStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvsUStar :
    ComputableInPolyTime fvsUStar encFVSState encNat := by
  let encW := encList (encPair encNat encNat)
  let encTr := encList (encPair encGraph (encList encNat))
  have hcurG := computableInPolyTime_fvsCurG
  have hw : ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) => s.2.1) encFVSState encW :=
    ((fst encW encTr).comp (snd encGraph (encPair encW encTr))).of_enc_eq fun _ => rfl
  have hvs := computableInPolyTime_fvsCurVerts
  have hu0 : ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) =>
        (restrictToCore s.1).distinctVertices.getD 0 0) encFVSState encNat :=
    listGetDWithInput hvs (const (encOut := encUnary) 0) 0
  have huStep : ComputableInPolyTime
      (fun q : ((Graph × List (ℕ × ℕ)) × ℕ) × ℕ =>
        if lookupW q.1.1.2 q.2 * (degInGraph q.1.1.1 q.1.2 - 1) <
            lookupW q.1.1.2 q.1.2 * (degInGraph q.1.1.1 q.2 - 1) then q.2 else q.1.2)
      (encPair (encPair (encPair encGraph encW) encNat) encNat) encNat := by
    let encPar := encPair encGraph encW
    have hqG := (fst encGraph encW).comp
      ((fst encPar encNat).comp (fst (encPair encPar encNat) encNat))
    have hqW := (snd encGraph encW).comp
      ((fst encPar encNat).comp (fst (encPair encPar encNat) encNat))
    have hqB := (snd encPar encNat).comp (fst (encPair encPar encNat) encNat)
    have hqV := snd (encPair encPar encNat) encNat
    have hwb := computableInPolyTime_lookupW.comp (hqW.prod hqB)
    have hdb := binary_sub.comp ((computableInPolyTime_degInGraph.comp (hqG.prod hqB)).prod
      (const 1))
    have hwv := computableInPolyTime_lookupW.comp (hqW.prod hqV)
    have hdv := binary_sub.comp ((computableInPolyTime_degInGraph.comp (hqG.prod hqV)).prod
      (const 1))
    have hlt := binary_lt.comp ((binary_mul.comp (hwv.prod hdb)).prod
      (binary_mul.comp (hwb.prod hdv)))
    exact (ComputableInPolyTime.ite hlt hqV hqB).of_enc_eq fun q => by
      simp only [Function.comp_apply, decide_eq_true_eq]
  have hB : PolyBounded (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) =>
      (encFVSState s).length) (fun s => (encFVSState s).length) :=
    PolyBounded.of_forall_le 1 1 (fun _ => by simp)
  have hbound : ∀ s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ),
      ∀ k ≤ (restrictToCore s.1).distinctVertices.length,
        (encNat ((((restrictToCore s.1).distinctVertices.take k).foldl (fun best v =>
          if lookupW s.2.1 v * (degInGraph (restrictToCore s.1) best - 1) <
              lookupW s.2.1 best * (degInGraph (restrictToCore s.1) v - 1) then v else best)
          ((restrictToCore s.1).distinctVertices.getD 0 0)))).length ≤
          (encFVSState s).length := by
    intro s k _
    set curG := restrictToCore s.1
    set vs := curG.distinctVertices
    have hmem_or0 : ∀ (xs : List ℕ) (a : ℕ),
        (∀ x ∈ xs, x ∈ vs) → (a = 0 ∨ a ∈ vs) →
        let r := xs.foldl (fun best v =>
          if lookupW s.2.1 v * (degInGraph curG best - 1) <
              lookupW s.2.1 best * (degInGraph curG v - 1) then v else best) a
        r = 0 ∨ r ∈ vs := by
      intro xs
      induction xs with
      | nil => intro a _ ha; exact ha
      | cons x xs ih =>
        intro a hxs ha
        dsimp only [List.foldl_cons]
        split_ifs
        · exact ih x (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
            (Or.inr (hxs x (List.mem_cons_self ..)))
        · exact ih a (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) ha
    have ha0 : vs.getD 0 0 = 0 ∨ vs.getD 0 0 ∈ vs := by
      cases hvs0 : vs with
      | nil => exact Or.inl rfl
      | cons a rest => exact Or.inr (List.mem_cons_self ..)
    have hres := hmem_or0 (vs.take k) (vs.getD 0 0) (fun x hx => List.mem_of_mem_take hx) ha0
    rcases hres with h0 | hmem
    · rw [h0]; change (0 : ℕ).bits.length ≤ _; simp
    · have hmem' : _ ∈ (restrictToCore s.1).vertices := Graph.mem_distinctVertices.mp hmem
      rw [restrictToCore_eq] at hmem'
      have hvG : _ ∈ s.1.vertices := (mem_deleteVerts_vertices.mp hmem').1
      have h1 := length_encNat_mem_vertices_le hvG
      dsimp only [encFVSState]; rw [length_encPair]; omega
  exact (ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encP := encPair encGraph encW) (encB := encNat)
    (step := fun par best v =>
      if lookupW par.2 v * (degInGraph par.1 best - 1) <
          lookupW par.2 best * (degInGraph par.1 v - 1) then v else best)
    (hcurG.prod hw) hvs hu0 huStep hB hbound).of_enc_eq fun _ => rfl

/-- Non-isolated-cycle branch of `fvsForwardStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvsForwardStep_none :
    ComputableInPolyTime fvsForwardNone encFVSState encFVSState := by
  let encW := encList (encPair encNat encNat)
  let encTr := encList (encPair encGraph (encList encNat))
  have hcurG := computableInPolyTime_fvsCurG
  have hw : ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) => s.2.1) encFVSState encW :=
    ((fst encW encTr).comp (snd encGraph (encPair encW encTr))).of_enc_eq fun _ => rfl
  have htr : ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) => s.2.2) encFVSState encTr :=
    ((snd encW encTr).comp (snd encGraph (encPair encW encTr))).of_enc_eq fun _ => rfl
  have hvs := computableInPolyTime_fvsCurVerts
  have huStar := computableInPolyTime_fvsUStar
  have hwu := computableInPolyTime_lookupW.comp (hw.prod huStar)
  have hdu := binary_sub.comp ((computableInPolyTime_degInGraph.comp (hcurG.prod huStar)).prod
    (const 1))
  have hwMapFn : ComputableInPolyTime
      (fun q : ((Graph × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        (q.2, lookupW q.1.1.2 q.2 * q.1.2.2 - q.1.2.1 * (degInGraph q.1.1.1 q.2 - 1)))
      (encPair (encPair (encPair encGraph encW) (encPair encNat encNat)) encNat)
      (encPair encNat encNat) := by
    let encPar := encPair (encPair encGraph encW) (encPair encNat encNat)
    have hqG := (fst encGraph encW).comp
      ((fst (encPair encGraph encW) (encPair encNat encNat)).comp (fst encPar encNat))
    have hqW := (snd encGraph encW).comp
      ((fst (encPair encGraph encW) (encPair encNat encNat)).comp (fst encPar encNat))
    have hqWu := (fst encNat encNat).comp
      ((snd (encPair encGraph encW) (encPair encNat encNat)).comp (fst encPar encNat))
    have hqDu := (snd encNat encNat).comp
      ((snd (encPair encGraph encW) (encPair encNat encNat)).comp (fst encPar encNat))
    have hqV := snd encPar encNat
    have hterm1 := binary_mul.comp ((computableInPolyTime_lookupW.comp (hqW.prod hqV)).prod hqDu)
    have hdv := binary_sub.comp ((computableInPolyTime_degInGraph.comp (hqG.prod hqV)).prod
      (const 1))
    have hterm2 := binary_mul.comp (hqWu.prod hdv)
    exact (hqV.prod (binary_sub.comp (hterm1.prod hterm2))).of_enc_eq fun _ => rfl
  have hw' := mapWith (encA := encNat) (encB := encPair encNat encNat)
    hwMapFn ((hcurG.prod hw).prod (hwu.prod hdu)) hvs
  have hZtest : ComputableInPolyTime (fun q : List (ℕ × ℕ) × ℕ => lookupW q.1 q.2 == 0)
      (encPair encW encNat) encBool :=
    ComputableInPolyTime.beq computableInPolyTime_lookupW (const (encOut := encNat) 0)
  have hZ := filterWith (encA := encNat) (encP := encW) hZtest hw' hvs
  have hG' := computableInPolyTime_deleteVerts.comp (hcurG.prod hZ)
  have hTr' := (cons (encPair encGraph (encList encNat))).comp ((hcurG.prod hZ).prod htr)
  exact (hG'.prod (hw'.prod hTr')).of_enc_eq fun _ => rfl

/-- `fvsForwardStep` is computable in polynomial time. -/
private theorem computableInPolyTime_fvsForwardStep :
    ComputableInPolyTime fvsForwardStep encFVSState encFVSState := by
  let encW := encList (encPair encNat encNat)
  let encTr := encList (encPair encGraph (encList encNat))
  have hG0 := fst encGraph (encPair encW encTr)
  have hw := (fst encW encTr).comp (snd encGraph (encPair encW encTr))
  have htr := (snd encW encTr).comp (snd encGraph (encPair encW encTr))
  have hcurG := computableInPolyTime_fvsCurG
  have hvs := computableInPolyTime_fvsCurVerts
  have hisEmpty := (listIsEmpty' encNat).comp hvs
  have hbrEmpty : ComputableInPolyTime
      (fun s : Graph × List (ℕ × ℕ) × List (Graph × List ℕ) => (restrictToCore s.1, s.2.1, s.2.2))
      encFVSState encFVSState :=
    (hcurG.prod (hw.prod htr)).of_enc_eq fun _ => rfl
  have hfindIso := computableInPolyTime_findIsoCycle.comp hcurG
  have hnonEmpty := optionElimWithInput
    (body := fun s cyc => fvsForwardSome (s, cyc)) hfindIso
    computableInPolyTime_fvsForwardStep_none computableInPolyTime_fvsForwardStep_some
  exact (ComputableInPolyTime.ite hisEmpty hbrEmpty hnonEmpty).of_enc_eq fun s => by
    rw [fvsForwardStep_eq]
    dsimp only [Function.comp_apply]
    by_cases h : (restrictToCore s.1).distinctVertices.isEmpty = true
    · simp only [h, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true, ↓reduceIte]
      cases findIsoCycle (restrictToCore s.1) with
      | none => rfl
      | some cyc => rfl

/-- `fvsPruneBatch` is computable in polynomial time. -/
private theorem computableInPolyTime_fvsPruneBatch :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => fvsPruneBatch p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  let encGL := encPair encGraph (encList encNat)
  let encIn := encPair encGL (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.1) encIn encGraph :=
    (fst encGraph (encList encNat)).comp (fst encGL (encList encNat))
  have hDsub : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2)
      encIn (encList encNat) :=
    (snd encGraph (encList encNat)).comp (fst encGL (encList encNat))
  have hZ : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.2)
      encIn (encList encNat) :=
    snd encGL (encList encNat)
  have hinit : ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => p.1.2 ++ p.2)
      encIn (encList encNat) :=
    ((listAppend encNat).comp (hDsub.prod hZ)).of_enc_eq fun _ => rfl
  let pruneStepFn : Graph → List ℕ → ℕ → List ℕ := fun G acc z =>
    if isAcyclicBool (deleteVerts G (acc.filter (fun u => decide (u ≠ z)))) then
      acc.filter (fun u => decide (u ≠ z))
    else acc
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => pruneStepFn q.1.1 q.1.2 q.2)
      (encPair encGL encNat) (encList encNat) := by
    have hqG := (fst encGraph (encList encNat)).comp (fst encGL encNat)
    have hqAcc := (snd encGraph (encList encNat)).comp (fst encGL encNat)
    have hqZ := snd encGL encNat
    have hne : ComputableInPolyTime (fun r : ℕ × ℕ => decide (r.2 ≠ r.1))
        (encPair encNat encNat) encBool :=
      decide_ne (snd encNat encNat) (fst encNat encNat)
    have hrest := filterWith (encA := encNat) (encP := encNat) hne hqZ hqAcc
    have hok := computableInPolyTime_isAcyclicBool.comp
      (computableInPolyTime_deleteVerts.comp (hqG.prod hrest))
    exact (ComputableInPolyTime.ite hok hrest hqAcc).of_enc_eq fun _ => rfl
  have hB : PolyBounded (fun p : (Graph × List ℕ) × List ℕ => (encIn p).length)
      (fun p => (encIn p).length) :=
    PolyBounded.of_forall_le 1 1 (fun _ => by simp)
  have hbound : ∀ p : (Graph × List ℕ) × List ℕ, ∀ k ≤ p.2.length,
      (encList encNat ((p.2.take k).foldl (pruneStepFn p.1.1) (p.1.2 ++ p.2))).length ≤
        (encIn p).length := by
    intro p k _
    have hsub : ∀ (zs acc : List ℕ), List.Sublist (zs.foldl (pruneStepFn p.1.1) acc) acc := by
      intro zs
      induction zs with
      | nil => intro acc; exact List.Sublist.refl _
      | cons z zs ih =>
        intro acc; rw [List.foldl_cons]
        dsimp only [pruneStepFn]
        split_ifs
        · exact (ih _).trans List.filter_sublist
        · exact ih acc
    have hle1 := length_encList_sublist_le (encA := encNat) (hsub (p.2.take k) (p.1.2 ++ p.2))
    rw [length_encList_append] at hle1
    dsimp only [encIn, encGL]
    simp only [length_encPair]
    omega
  exact (ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encP := encGraph) (encB := encList encNat) (step := pruneStepFn)
    hG hZ hinit hstep hB hbound).of_enc_eq fun p => by
      rw [fvsPruneBatch_eq]

/-! ### Forward-pass invariant and `computableInPolyTime_fvsApprox` -/

/-- Structural and weight-growth invariant maintained by `fvsForwardStep` for `t` iterations. -/
private theorem fvsForwardStep_inv (G : Graph) :
    ∀ t : ℕ,
      let st := (fvsForwardStep)^[t] (G, G.distinctVertices.map (fun v => (v, 1)), [])
      let n := G.distinctVertices.length
      (encGraph st.1).length ≤ 3 * (encGraph G).length + 1 ∧
      (∀ v ∈ st.1.vertices, v ∈ G.vertices) ∧
      st.1.edges = G.edges ∧
      st.2.1.length ≤ n ∧
      (∀ p ∈ st.2.1, p.1 ∈ G.vertices ∧ p.2 ≤ n ^ t) ∧
      st.2.2.length ≤ t ∧
      (∀ entry ∈ st.2.2,
        (encGraph entry.1).length ≤ 3 * (encGraph G).length + 1 ∧
        entry.2.Nodup ∧ (∀ v ∈ entry.2, v ∈ G.vertices)) := by
  intro t
  set n := G.distinctVertices.length
  induction t with
  | zero =>
    refine ⟨by simp; omega, (fun _ h => h), rfl, by simp [n], ?_, by simp, (fun _ h => by cases h)⟩
    intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    exact ⟨Graph.mem_distinctVertices.mp hv, by simp⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (fvsForwardStep)^[t] (G, G.distinctVertices.map (fun v => (v, 1)), [])
    obtain ⟨_, hG_sub, hG_edges, hw_len, hw_inv, htr_len, htr_inv⟩ := ih
    set curG := restrictToCore st.1
    set vs := curG.distinctVertices
    have hcur_nd : curG.vertices.Nodup := by
      dsimp only [curG]; rw [restrictToCore_eq]; exact nodup_deleteVerts_vertices st.1 _
    have hcur_sub : ∀ v ∈ curG.vertices, v ∈ G.vertices := fun v hv => by
      dsimp only [curG] at hv; rw [restrictToCore_eq] at hv
      exact hG_sub v (mem_deleteVerts_vertices.mp hv).1
    have hcur_edges : curG.edges = G.edges := by
      dsimp only [curG]; rw [restrictToCore_eq, deleteVerts_edges, hG_edges]
    have hcur_len : (encGraph curG).length ≤ 3 * (encGraph G).length + 1 :=
      length_encGraph_of_nodup_subset_edges hcur_nd hcur_sub hcur_edges
    have hvs_len : vs.length ≤ n := by
      have hsub : vs.toFinset ⊆ G.distinctVertices.toFinset := fun v hv =>
        List.mem_toFinset.mpr (Graph.mem_distinctVertices.mpr
          (hcur_sub v (Graph.mem_distinctVertices.mp (List.mem_toFinset.mp hv))))
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup (Graph.nodup_distinctVertices curG),
        List.toFinset_card_of_nodup (Graph.nodup_distinctVertices G)] at hc
    have hlookup_le : ∀ v : ℕ, lookupW st.2.1 v ≤ n ^ t := by
      intro v
      rw [lookupW_eq]
      cases hf : st.2.1.find? (fun p => p.1 == v) with
      | none => exact Nat.zero_le _
      | some p => exact (hw_inv p (List.mem_of_find?_eq_some hf)).2
    rw [fvsForwardStep_eq]
    dsimp only
    by_cases hempty : vs.isEmpty = true
    · simp only [curG, vs, hempty, ↓reduceIte]
      have hpow_le : ∀ p ∈ st.2.1, p.1 ∈ G.vertices ∧ p.2 ≤ n ^ (t + 1) := by
        intro p hp
        obtain ⟨hmem, hle⟩ := hw_inv p hp
        have hn_pos : 1 ≤ n := by
          have : p.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hmem
          exact List.length_pos_of_mem this
        exact ⟨hmem, hle.trans (Nat.pow_le_pow_right hn_pos (Nat.le_succ t))⟩
      exact ⟨hcur_len, hcur_sub, hcur_edges, hw_len, hpow_le, by omega, htr_inv⟩
    · have hempty_f := Bool.eq_false_iff.mpr hempty
      simp only [curG, vs, hempty_f, Bool.false_eq_true, ↓reduceIte]
      have hvs_ne : vs ≠ [] := List.isEmpty_eq_false_iff.mp hempty_f
      have hn_pos : 1 ≤ n := by
        have hpos : 0 < vs.length := List.length_pos_of_ne_nil hvs_ne
        omega
      have hdel_sub : ∀ (Z : List ℕ) (v : ℕ), v ∈ (deleteVerts curG Z).vertices → v ∈ G.vertices :=
        fun _ v hv => hcur_sub v (mem_deleteVerts_vertices.mp hv).1
      have hdel_edges : ∀ (Z : List ℕ), (deleteVerts curG Z).edges = G.edges := fun Z => by
        rw [deleteVerts_edges, hcur_edges]
      cases findIsoCycle curG with
      | some cyc =>
        dsimp only
        refine ⟨length_encGraph_of_nodup_subset_edges (nodup_deleteVerts_vertices curG _)
            (hdel_sub _) (hdel_edges _),
          hdel_sub _, hdel_edges _, by simpa using hvs_len, ?_, by simp; omega, ?_⟩
        · intro p hp
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
          refine ⟨hcur_sub v (Graph.mem_distinctVertices.mp hv), ?_⟩
          have h1 : ∀ a : ℕ,
              (if cyc.any (· == v) then lookupW st.2.1 v - a else lookupW st.2.1 v) ≤
                lookupW st.2.1 v := fun _ => by split_ifs <;> omega
          exact (h1 _).trans ((hlookup_le v).trans (Nat.pow_le_pow_right hn_pos (Nat.le_succ t)))
        · intro entry he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hcur_len, (Graph.nodup_distinctVertices curG).filter _,
              fun v hv => hcur_sub v (Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1)⟩
          · exact htr_inv entry he'
      | none =>
        dsimp only
        refine ⟨length_encGraph_of_nodup_subset_edges (nodup_deleteVerts_vertices curG _)
            (hdel_sub _) (hdel_edges _),
          hdel_sub _, hdel_edges _, by simpa using hvs_len, ?_, by simp; omega, ?_⟩
        · intro p hp
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
          refine ⟨hcur_sub v (Graph.mem_distinctVertices.mp hv), ?_⟩
          have hdu_le : ∀ u : ℕ, degInGraph curG u - 1 ≤ n := fun u => by
            rw [degInGraph_eq]
            have h1 : (curG.distinctVertices.filter (fun w => curG.adjBool u w)).length ≤
                vs.length := List.length_filter_le ..
            omega
          have hsub_le : ∀ a b : ℕ, lookupW st.2.1 v * a - b ≤ lookupW st.2.1 v * a :=
            fun _ _ => Nat.sub_le ..
          exact (hsub_le _ _).trans
            ((Nat.mul_le_mul (hlookup_le v) (hdu_le _)).trans_eq (pow_succ n t).symm)
        · intro entry he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hcur_len, (Graph.nodup_distinctVertices curG).filter _,
              fun v hv => hcur_sub v (Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1)⟩
          · exact htr_inv entry he'

/-- **Polynomial-time certificate for `fvsApprox`**. -/
theorem computableInPolyTime_fvsApprox :
    ComputableInPolyTime fvsApprox encGraph (encList encNat) := by
  let encW := encList (encPair encNat encNat)
  let encTr := encList (encPair encGraph (encList encNat))
  have hdv : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) := by fun_prop
  have hcnt : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hdv
  have hw0 : ComputableInPolyTime (fun G : Graph => G.distinctVertices.map (fun v => (v, 1)))
      encGraph encW :=
    mapWith (encA := encNat) (encB := encPair encNat encNat)
      ((snd encBool encNat).prod (const 1)) (const (encOut := encBool) true) hdv
  have hinit : ComputableInPolyTime
      (fun G : Graph => (G, G.distinctVertices.map (fun v => (v, 1)), ([] : List (Graph × List ℕ))))
      encGraph encFVSState :=
    ((id' (encIn := encGraph)).prod
      (hw0.prod (const (encOut := encTr) []))).of_enc_eq fun _ => rfl
  have hB1 : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => 128 * ((encGraph G).length + 1) ^ 3 + 128) :=
    PolyBounded.of_forall_le 256 3 (fun G => by
      have h1 : 1 ≤ ((encGraph G).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
      nlinarith)
  have hbound1 : ∀ G : Graph, ∀ t ≤ G.distinctVertices.length,
      (encFVSState ((fvsForwardStep)^[t]
        (G, G.distinctVertices.map (fun v => (v, 1)), []))).length ≤
        128 * ((encGraph G).length + 1) ^ 3 + 128 := by
    intro G t ht
    set L := (encGraph G).length
    set n := G.distinctVertices.length
    have hn_le : n ≤ L := length_distinctVertices_le_encGraph G
    obtain ⟨hG_len, _, _, hw_len, hw_inv, htr_len, htr_inv⟩ := fvsForwardStep_inv G t
    set st := (fvsForwardStep)^[t] (G, G.distinctVertices.map (fun v => (v, 1)), [])
    have hw_enc : (encW st.2.1).length ≤ L * (2 * (2 * L + 1 + L * (L + 1)) + 1) := by
      have hel : ∀ p ∈ st.2.1, (encPair encNat encNat p).length ≤ 2 * L + 1 + L * (L + 1) := by
        intro p hp
        obtain ⟨hvG, hwt⟩ := hw_inv p hp
        have h1 : (encNat p.1).length ≤ L := length_encNat_mem_vertices_le hvG
        have h2 : (encNat p.2).length ≤ L * (L + 1) := by
          change p.2.bits.length ≤ L * (L + 1)
          rw [Nat.size_eq_bits_len]
          apply Nat.size_le.mpr
          have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
          have hpow1 : n ^ t ≤ (2 ^ n) ^ t := Nat.pow_le_pow_left hn2.le t
          have hpow2 : (2 ^ n) ^ t = 2 ^ (n * t) := (pow_mul 2 n t).symm
          by_cases hn0 : n = 0
          · have hemp : st.2.1 = [] := List.length_eq_zero_iff.mp (by omega)
            rw [hemp] at hp; cases hp
          · have hlt : n * t < L * (L + 1) := by
              have hle : n * t ≤ L * L := Nat.mul_le_mul hn_le (ht.trans hn_le)
              have hLpos : 1 ≤ L := by omega
              nlinarith
            exact Nat.lt_of_le_of_lt hwt
              ((hpow1.trans_eq hpow2).trans_lt (Nat.pow_lt_pow_right (by omega) hlt))
        rw [length_encPair]; omega
      exact (length_encList_le_mul hel).trans (Nat.mul_le_mul (hw_len.trans hn_le) le_rfl)
    have htr_enc : (encTr st.2.2).length ≤ L * (2 * (7 * L + 3) + 1) := by
      have hel : ∀ e ∈ st.2.2, (encPair encGraph (encList encNat) e).length ≤ 7 * L + 3 := by
        intro e he
        obtain ⟨hH, hZnd, hZmem⟩ := htr_inv e he
        have hZlen : (encList encNat e.2).length ≤ L :=
          length_encList_nodup_subset_vertices_le hZnd hZmem
        rw [length_encPair]; omega
      exact (length_encList_le_mul hel).trans
        (Nat.mul_le_mul (htr_len.trans (ht.trans hn_le)) le_rfl)
    dsimp only [encFVSState]
    simp only [length_encPair]
    nlinarith
  have hiter := ComputableInPolyTime.iterate hcnt hinit computableInPolyTime_fvsForwardStep
    hB1 hbound1
  have htrace : ComputableInPolyTime
      (fun G : Graph => ((fvsForwardStep)^[G.distinctVertices.length]
        (G, G.distinctVertices.map (fun v => (v, 1)), [])).2.2)
      encGraph encTr :=
    ((snd encW encTr).comp ((snd encGraph (encPair encW encTr)).comp hiter)).of_enc_eq fun _ => rfl
  -- Final backward fold `trace.foldl (fun D_sub step => fvsPruneBatch step.1 D_sub step.2) []`
  have hpruneStep : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × (Graph × List ℕ) => fvsPruneBatch p.2.1 p.1.2 p.2.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encGraph (encList encNat)))
      (encList encNat) := by
    let encGL := encPair encGraph (encList encNat)
    exact (computableInPolyTime_fvsPruneBatch.comp
      ((((fst encGraph (encList encNat)).comp (snd encGL encGL)).prod
        ((snd encGraph (encList encNat)).comp (fst encGL encGL))).prod
        ((snd encGraph (encList encNat)).comp (snd encGL encGL)))).of_enc_eq fun _ => rfl
  have hgrowth_poly : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => (encGraph G).length) :=
    PolyBounded.of_forall_le 1 1 (fun _ => by simp)
  have hgrowth : ∀ G : Graph, ∀ state : List ℕ, ∀ step : Graph × List ℕ,
      step ∈ ((fvsForwardStep)^[G.distinctVertices.length]
        (G, G.distinctVertices.map (fun v => (v, 1)), [])).2.2 →
      (encList encNat (fvsPruneBatch step.1 state step.2)).length ≤
        (encList encNat state).length + (encGraph G).length := by
    intro G state step hmem
    obtain ⟨_, _, _, _, _, _, htr_inv⟩ := fvsForwardStep_inv G G.distinctVertices.length
    obtain ⟨_, hZnd, hZmem⟩ := htr_inv step hmem
    have hsub : ∀ (zs acc : List ℕ),
        List.Sublist (zs.foldl (fun a z =>
          let rest := a.filter (fun u => decide (u ≠ z))
          if isAcyclicBool (deleteVerts step.1 rest) then rest else a) acc) acc := by
      intro zs
      induction zs with
      | nil => intro acc; exact List.Sublist.refl _
      | cons z zs ih =>
        intro acc; rw [List.foldl_cons]
        set rest := acc.filter (fun u => decide (u ≠ z))
        by_cases h : isAcyclicBool (deleteVerts step.1 rest) = true
        · have hst : (let rest := acc.filter (fun u => decide (u ≠ z))
              if isAcyclicBool (deleteVerts step.1 rest) then rest else acc) = rest := by
            simp only [rest, h, ↓reduceIte]
          rw [hst]; exact (ih rest).trans List.filter_sublist
        · have hf := Bool.eq_false_iff.mpr h
          have hst : (let rest := acc.filter (fun u => decide (u ≠ z))
              if isAcyclicBool (deleteVerts step.1 rest) then rest else acc) = acc := by
            simp only [rest, hf, Bool.false_eq_true, ↓reduceIte]
          rw [hst]; exact ih acc
    have hle1 : (encList encNat (fvsPruneBatch step.1 state step.2)).length ≤
        (encList encNat (state ++ step.2)).length := by
      rw [fvsPruneBatch_eq]
      exact length_encList_sublist_le (hsub step.2 (state ++ step.2))
    rw [length_encList_append] at hle1
    have hZlen : (encList encNat step.2).length ≤ (encGraph G).length :=
      length_encList_nodup_subset_vertices_le hZnd hZmem
    omega
  exact (ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encPair encGraph (encList encNat))
    (encL := encTr) (encP := encGraph) (encB := encList encNat)
    (par := fun G => G) (step := fun _ D_sub step => fvsPruneBatch step.1 D_sub step.2)
    (id' (encIn := encGraph)) htrace (const (encOut := encList encNat) [])
    hpruneStep hgrowth_poly hgrowth).of_enc_eq fun G => by rw [fvsApprox_eq]

end Papers.arxiv_2308_00501
