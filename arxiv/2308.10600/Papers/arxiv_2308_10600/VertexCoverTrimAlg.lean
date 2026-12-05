module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import Papers.arxiv_2308_10600.KernelCommon
public import Papers.arxiv_2308_10600.VertexCoverKernel

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Polynomial-Time Vertex-Cover Type-Trimming Kernel Engine

Implements the shared polynomial-time 2-core type-trimming reduction `vcTrimInstance inst C` used
by both the vertex-cover kernel (`vcKernel`, Corollary 2) and the neighborhood-diversity kernel
(`ndKernel`, Corollary 3) of Sections 5–6 (`main.tex:719-818`) of arXiv:2308.10600:

* Given any vertex cover list `C` of `inst.graph.induced`, passes to the 2-core `V2 := twoCoreList`,
  splits into `C2 := V2 ∩ C` and `I2 := V2 \ C`, checks whether any type of size `≥ 3` exceeds
  `max 2 (7 - d) + b` (rejecting via `noInstanceBRAC`), and otherwise caps every degree-`2` type
  class at its first `4 * |C2| + 10 + 5 * b` members.

## Main definitions

* `vcBendParam`, `ndBendParam`: parameterized complexity parameters `vcn + b` and `nd + b`.
* `listMemNat`, `vcTypeList`, `sameVcTypeBool`, `vcTrimOverflow`, `vcTrimKeptVerts`,
  `vcTrimInstance`: polynomial-time type-trimming kernel engine.

## Main results

* `vcTrimInstance_polyTime`: `vcTrimInstance` is computable in polynomial time.
* `vcTrimInstance_spec`: exact `BRAC` equivalence and explicit vertex/edge bounds in terms of
  `|C2|`, the number of distinct degree-`≥ 3` and degree-`2` types in `I2`, and `b`.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Complexity Cslib.Polygonal Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Parameter Definitions and Executable Type-Trimming Reduction -/

/-- Parameter `vcn(G) + b` for Section 5 (`main.tex:735`). -/
@[expose] noncomputable def vcBendParam (inst : BRACInstance) : ℕ :=
  vcn inst.graph.induced + inst.b

/-- Formula for `vcBendParam`. -/
theorem vcBendParam_eq (inst : BRACInstance) :
    vcBendParam inst = vcn inst.graph.induced + inst.b := by rfl

/-- Parameter `nd(G) + b` for Section 6 (`main.tex:816`). -/
@[expose] noncomputable def ndBendParam (inst : BRACInstance) : ℕ :=
  inst.graph.induced.neighborhoodDiversity + inst.b

/-- Formula for `ndBendParam`. -/
theorem ndBendParam_eq (inst : BRACInstance) :
    ndBendParam inst = inst.graph.induced.neighborhoodDiversity + inst.b := by rfl

/-- Boolean membership test in a list of natural numbers. -/
@[expose] def listMemNat (L : List ℕ) (x : ℕ) : Bool :=
  L.any fun y => decide (y = x)

/-- Characterization of `listMemNat L x = true`. -/
theorem listMemNat_eq_true_iff (L : List ℕ) (x : ℕ) :
    listMemNat L x = true ↔ x ∈ L := by
  simp [listMemNat]

/-- Neighborhood of `v` inside the 2-core cover list `C2`. -/
@[expose] def vcTypeList (G : Cslib.Complexity.Graph) (C2 : List ℕ) (v : ℕ) : List ℕ :=
  C2.filter fun c => G.adjBool v c

/-- Boolean test whether `u` and `v` have the same neighborhood in `C2`. -/
@[expose] def sameVcTypeBool (G : Cslib.Complexity.Graph) (C2 : List ℕ) (u v : ℕ) : Bool :=
  C2.all fun c => G.adjBool u c == G.adjBool v c

/-- Overflow test (Lemma 4, `main.tex:609`): detects any type of size `≥ 3` exceeding
`max 2 (7 - d) + b`. -/
@[expose] def vcTrimOverflow (inst : BRACInstance) (C : List ℕ) : Bool :=
  let G := inst.graph
  let V2 := twoCoreList G
  let C2 := V2.filter (listMemNat C)
  let I2 := V2.filter fun v => !(listMemNat C v)
  let bCap := min (I2.length + 1) inst.b
  I2.any fun v =>
    let d := (vcTypeList G C2 v).length
    decide (3 ≤ d) &&
      decide (max 2 (7 - d) + bCap < I2.countP (sameVcTypeBool G C2 v))

/-- Kept 2-core vertices after capping every degree-`2` type class at `4 * |C2| + 10 + 5 * b`. -/
@[expose] def vcTrimKeptVerts (inst : BRACInstance) (C : List ℕ) : List ℕ :=
  let G := inst.graph
  let V2 := twoCoreList G
  let C2 := V2.filter (listMemNat C)
  let I2 := V2.filter fun v => !(listMemNat C v)
  let bCap := min (I2.length + 1) inst.b
  let keptI := ((List.range I2.length).filter fun idx =>
    let v := I2.getD idx 0
    decide (3 ≤ (vcTypeList G C2 v).length) ||
      decide ((I2.take idx).countP (sameVcTypeBool G C2 v) <
        4 * C2.length + 10 + 5 * bCap)).map fun idx => I2.getD idx 0
  C2 ++ keptI

/-- Unified polynomial-time vertex-cover type-trimming kernel instance. -/
@[expose] def vcTrimInstance (inst : BRACInstance) (C : List ℕ) : BRACInstance :=
  if vcTrimOverflow inst C then noInstanceBRAC
  else rebuildKernelInstance inst (vcTrimKeptVerts inst C)

/-- `vcTrimInstance` equals `rebuildKernelInstance` when overflow does not occur. -/
theorem vcTrimInstance_of_overflow_false {inst : BRACInstance} {C : List ℕ}
    (h : vcTrimOverflow inst C = false) :
    vcTrimInstance inst C = rebuildKernelInstance inst (vcTrimKeptVerts inst C) := by
  unfold vcTrimInstance; simp [h]

/-- The bend budget of `vcTrimInstance inst C` is at most `3 * numEdges (vcTrimInstance inst C)`. -/
theorem vcTrimInstance_b_le (inst : BRACInstance) (C : List ℕ) :
    (vcTrimInstance inst C).b ≤ 3 * numEdges (vcTrimInstance inst C) := by
  unfold vcTrimInstance
  split_ifs
  · rw [noInstanceBRAC_b]; exact Nat.zero_le _
  · generalize vcTrimKeptVerts inst C = kept
    rw [rebuildKernelInstance_b, numEdges_rebuildKernelInstance]
    exact Nat.min_le_left _ _

section TrimPolyTime

attribute [local fun_prop] listGetD_comp

/-- `listMemNat` is computable in polynomial time. -/
theorem listMemNat_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {L : γ → List ℕ} {x : γ → ℕ}
    (hL : ComputableInPolyTime L enc (encList encNat))
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => listMemNat (L a) (x a)) enc encBool := by
  unfold listMemNat
  refine anyWithInput hL ?_
  have hx' := hx.comp (ComputableInPolyTime.fst enc encNat)
  have hy' : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair enc encNat) encNat :=
    ComputableInPolyTime.snd enc encNat
  polytime

private theorem vcTypeList_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {C2 : γ → List ℕ} {v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hC2 : ComputableInPolyTime C2 enc (encList encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => vcTypeList (G a) (C2 a) (v a)) enc (encList encNat) := by
  unfold vcTypeList
  refine filterWithInput hC2 ?_
  polytime

private theorem sameVcTypeBool_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {C2 : γ → List ℕ} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hC2 : ComputableInPolyTime C2 enc (encList encNat))
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => sameVcTypeBool (G a) (C2 a) (u a) (v a)) enc encBool := by
  unfold sameVcTypeBool
  refine allWithInput hC2 ?_
  polytime

private theorem vcTrimOverflow_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BRACInstance} {C : γ → List ℕ}
    (hf : ComputableInPolyTime f enc encBRAC)
    (hC : ComputableInPolyTime C enc (encList encNat)) :
    ComputableInPolyTime (fun x => vcTrimOverflow (f x) (C x)) enc encBool := by
  unfold vcTrimOverflow
  have hG : ComputableInPolyTime (fun x => (f x).graph) enc encGraph :=
    encBRAC_graph_polyTime hf
  have hV2 : ComputableInPolyTime (fun x => twoCoreList (f x).graph) enc (encList encNat) :=
    twoCoreList_polyTime hG
  have hC2 : ComputableInPolyTime
      (fun x => (twoCoreList (f x).graph).filter (listMemNat (C x))) enc (encList encNat) :=
    filterWithInput hV2 (listMemNat_polyTime (hC.comp (ComputableInPolyTime.fst enc encNat))
      (ComputableInPolyTime.snd enc encNat))
  have hI2 : ComputableInPolyTime
      (fun x => (twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v))
      enc (encList encNat) :=
    filterWithInput hV2 (bool_not.comp (listMemNat_polyTime
      (hC.comp (ComputableInPolyTime.fst enc encNat)) (ComputableInPolyTime.snd enc encNat)))
  have hbCap : ComputableInPolyTime
      (fun x => min (((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).length + 1)
        (f x).b) enc encUnary :=
    binary_min_unary' (by polytime) (encBRAC_b_polyTime hf)
  refine anyWithInput hI2 ?_
  have hd : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (vcTypeList (f p.1).graph ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1)))
          p.2).length)
      (encPair enc encNat) encUnary := by
    have ht := vcTypeList_polyTime (hG.comp (ComputableInPolyTime.fst enc encNat))
      (hC2.comp (ComputableInPolyTime.fst enc encNat)) (ComputableInPolyTime.snd enc encNat)
    polytime
  have hcnt : ComputableInPolyTime
      (fun p : γ × ℕ =>
        ((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).countP
          (sameVcTypeBool (f p.1).graph
            ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1))) p.2))
      (encPair enc encNat) encUnary := by
    have htest : ComputableInPolyTime
        (fun q : (γ × ℕ) × ℕ =>
          sameVcTypeBool (f q.1.1).graph
            ((twoCoreList (f q.1.1).graph).filter (listMemNat (C q.1.1))) q.1.2 q.2)
        (encPair (encPair enc encNat) encNat) encBool :=
      (sameVcTypeBool_polyTime
        (hG.comp ((ComputableInPolyTime.fst enc encNat).comp
          (ComputableInPolyTime.fst (encPair enc encNat) encNat)))
        (hC2.comp ((ComputableInPolyTime.fst enc encNat).comp
          (ComputableInPolyTime.fst (encPair enc encNat) encNat)))
        ((ComputableInPolyTime.snd enc encNat).comp
          (ComputableInPolyTime.fst (encPair enc encNat) encNat))
        (ComputableInPolyTime.snd (encPair enc encNat) encNat)).of_enc_eq fun _ => rfl
    have hfilt := filterWithInput
      (test := fun (a : γ × ℕ) (b : ℕ) =>
        sameVcTypeBool (f a.1).graph
          ((twoCoreList (f a.1).graph).filter (listMemNat (C a.1))) a.2 b)
      (hI2.comp (ComputableInPolyTime.fst enc encNat)) htest
    have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encNat) encUnary := by
      polytime
    exact (hlen.comp hfilt).of_enc_eq fun p => by
      congr 1; exact List.countP_eq_length_filter
  have hbCap' : ComputableInPolyTime
      (fun p : γ × ℕ =>
        min (((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).length + 1)
          (f p.1).b)
      (encPair enc encNat) encUnary :=
    (hbCap.comp (ComputableInPolyTime.fst enc encNat)).of_enc_eq fun _ => rfl
  have hmax2 : ComputableInPolyTime (fun d : ℕ => max 2 (7 - d)) encUnary encUnary :=
    (ComputableInPolyTime.ite
      (by polytime : ComputableInPolyTime (fun d : ℕ => decide (2 ≤ 7 - d)) encUnary encBool)
      (by polytime : ComputableInPolyTime (fun d : ℕ => 7 - d) encUnary encUnary)
      (const 2)).of_enc_eq fun d => by
        congr 1
        by_cases h : 2 ≤ 7 - d
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Nat.max_eq_left (a := 2) (b := 7 - d) (by omega)
  have hmaxd : ComputableInPolyTime
      (fun p : γ × ℕ =>
        max 2 (7 - (vcTypeList (f p.1).graph
          ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1))) p.2).length))
      (encPair enc encNat) encUnary :=
    (hmax2.comp hd).of_enc_eq fun _ => rfl
  have hcomb : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => decide (3 ≤ q.1.1) && decide (q.1.2 + q.2.1 < q.2.2))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encBool := by
    polytime
  exact (hcomb.comp ((hd.prod hmaxd).prod (hbCap'.prod hcnt))).of_enc_eq fun _ => rfl

private theorem vcTrimKeptVerts_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BRACInstance} {C : γ → List ℕ}
    (hf : ComputableInPolyTime f enc encBRAC)
    (hC : ComputableInPolyTime C enc (encList encNat)) :
    ComputableInPolyTime (fun x => vcTrimKeptVerts (f x) (C x)) enc (encList encNat) := by
  unfold vcTrimKeptVerts
  have hG : ComputableInPolyTime (fun x => (f x).graph) enc encGraph :=
    encBRAC_graph_polyTime hf
  have hV2 : ComputableInPolyTime (fun x => twoCoreList (f x).graph) enc (encList encNat) :=
    twoCoreList_polyTime hG
  have hC2 : ComputableInPolyTime
      (fun x => (twoCoreList (f x).graph).filter (listMemNat (C x))) enc (encList encNat) :=
    filterWithInput hV2 (listMemNat_polyTime (hC.comp (ComputableInPolyTime.fst enc encNat))
      (ComputableInPolyTime.snd enc encNat))
  have hI2 : ComputableInPolyTime
      (fun x => (twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v))
      enc (encList encNat) :=
    filterWithInput hV2 (bool_not.comp (listMemNat_polyTime
      (hC.comp (ComputableInPolyTime.fst enc encNat)) (ComputableInPolyTime.snd enc encNat)))
  have hbCap : ComputableInPolyTime
      (fun x => min (((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).length + 1)
        (f x).b) enc encUnary :=
    binary_min_unary' (by polytime) (encBRAC_b_polyTime hf)
  have hkeptIdx : ComputableInPolyTime
      (fun x =>
        (List.range ((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).length).filter
          fun idx =>
            let v := ((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).getD idx 0
            decide (3 ≤ (vcTypeList (f x).graph
              ((twoCoreList (f x).graph).filter (listMemNat (C x))) v).length) ||
              decide ((((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).take
                idx).countP
                (sameVcTypeBool (f x).graph
                  ((twoCoreList (f x).graph).filter (listMemNat (C x))) v) <
                4 * ((twoCoreList (f x).graph).filter (listMemNat (C x))).length + 10 +
                  5 * min (((twoCoreList (f x).graph).filter fun v =>
                    !(listMemNat (C x) v)).length + 1) (f x).b))
      enc (encList encUnary) := by
    refine filterWithInput (by polytime) ?_
    have hv : ComputableInPolyTime
        (fun p : γ × ℕ =>
          ((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).getD p.2 0)
        (encPair enc encUnary) encNat :=
      listGetDWithInput (hI2.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary) 0
    have hd : ComputableInPolyTime
        (fun p : γ × ℕ =>
          (vcTypeList (f p.1).graph
            ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1)))
            (((twoCoreList (f p.1).graph).filter fun v =>
              !(listMemNat (C p.1) v)).getD p.2 0)).length)
        (encPair enc encUnary) encUnary := by
      have ht := vcTypeList_polyTime (hG.comp (ComputableInPolyTime.fst enc encUnary))
        (hC2.comp (ComputableInPolyTime.fst enc encUnary)) hv
      polytime
    have htake : ComputableInPolyTime
        (fun p : γ × ℕ =>
          ((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).take p.2)
        (encPair enc encUnary) (encList encNat) :=
      listTakeWithInput (hI2.comp (ComputableInPolyTime.fst enc encUnary))
        (ComputableInPolyTime.snd enc encUnary)
    have hcnt : ComputableInPolyTime
        (fun p : γ × ℕ =>
          (((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).take p.2).countP
            (sameVcTypeBool (f p.1).graph
              ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1)))
              (((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).getD p.2 0)))
        (encPair enc encUnary) encUnary := by
      have htest : ComputableInPolyTime
          (fun q : (γ × ℕ) × ℕ =>
            sameVcTypeBool (f q.1.1).graph
              ((twoCoreList (f q.1.1).graph).filter (listMemNat (C q.1.1)))
              (((twoCoreList (f q.1.1).graph).filter fun v =>
                !(listMemNat (C q.1.1) v)).getD q.1.2 0) q.2)
          (encPair (encPair enc encUnary) encNat) encBool :=
        (sameVcTypeBool_polyTime
          (hG.comp ((ComputableInPolyTime.fst enc encUnary).comp
            (ComputableInPolyTime.fst (encPair enc encUnary) encNat)))
          (hC2.comp ((ComputableInPolyTime.fst enc encUnary).comp
            (ComputableInPolyTime.fst (encPair enc encUnary) encNat)))
          (hv.comp (ComputableInPolyTime.fst (encPair enc encUnary) encNat))
          (ComputableInPolyTime.snd (encPair enc encUnary) encNat)).of_enc_eq fun _ => rfl
      have hfilt := filterWithInput
        (test := fun (a : γ × ℕ) (b : ℕ) =>
          sameVcTypeBool (f a.1).graph
            ((twoCoreList (f a.1).graph).filter (listMemNat (C a.1)))
            (((twoCoreList (f a.1).graph).filter fun v =>
              !(listMemNat (C a.1) v)).getD a.2 0) b)
        htake htest
      have hlen : ComputableInPolyTime (fun L : List ℕ => L.length) (encList encNat) encUnary := by
        polytime
      exact (hlen.comp hfilt).of_enc_eq fun p => by
        congr 1; exact List.countP_eq_length_filter
    have hC2len : ComputableInPolyTime
        (fun p : γ × ℕ => ((twoCoreList (f p.1).graph).filter (listMemNat (C p.1))).length)
        (encPair enc encUnary) encUnary := by
      have h := hC2.comp (ComputableInPolyTime.fst enc encUnary); polytime
    have hbCap' : ComputableInPolyTime
        (fun p : γ × ℕ =>
          min (((twoCoreList (f p.1).graph).filter fun v => !(listMemNat (C p.1) v)).length + 1)
            (f p.1).b)
        (encPair enc encUnary) encUnary :=
      (hbCap.comp (ComputableInPolyTime.fst enc encUnary)).of_enc_eq fun _ => rfl
    have hcomb : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
          decide (3 ≤ q.1.1) || decide (q.1.2 < 4 * q.2.1 + 10 + 5 * q.2.2))
        (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encBool := by
      polytime
    exact (hcomb.comp ((hd.prod hcnt).prod (hC2len.prod hbCap'))).of_enc_eq fun _ => rfl
  have hkeptI : ComputableInPolyTime
      (fun x =>
        ((List.range ((twoCoreList (f x).graph).filter fun v =>
          !(listMemNat (C x) v)).length).filter
          fun idx =>
            let v := ((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).getD idx 0
            decide (3 ≤ (vcTypeList (f x).graph
              ((twoCoreList (f x).graph).filter (listMemNat (C x))) v).length) ||
              decide ((((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).take
                idx).countP
                (sameVcTypeBool (f x).graph
                  ((twoCoreList (f x).graph).filter (listMemNat (C x))) v) <
                4 * ((twoCoreList (f x).graph).filter (listMemNat (C x))).length + 10 +
                  5 * min (((twoCoreList (f x).graph).filter fun v =>
                    !(listMemNat (C x) v)).length + 1) (f x).b)).map fun idx =>
          ((twoCoreList (f x).graph).filter fun v => !(listMemNat (C x) v)).getD idx 0)
      enc (encList encNat) :=
    mapWithInput hkeptIdx (listGetDWithInput (hI2.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary) 0)
  exact (listAppend encNat).comp (hC2.prod hkeptI)

/-- `vcTrimInstance` is computable in polynomial time. -/
theorem vcTrimInstance_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → BRACInstance} {C : γ → List ℕ}
    (hf : ComputableInPolyTime f enc encBRAC)
    (hC : ComputableInPolyTime C enc (encList encNat)) :
    ComputableInPolyTime (fun x => vcTrimInstance (f x) (C x)) enc encBRAC := by
  unfold vcTrimInstance
  exact ComputableInPolyTime.ite (vcTrimOverflow_polyTime hf hC) (const noInstanceBRAC)
    (rebuildKernelInstance_polyTime hf (vcTrimKeptVerts_polyTime hf hC))

end TrimPolyTime

/-! ### 2. Backward Equivalence and List-Trimming Combinatorics -/

/-- Graph isomorphism inserting a degree-`2` vertex `w' ∉ S` with neighborhood `{u, v} ⊆ S`
into `G.induce S`. -/
private noncomputable def isoAddType2Induce' {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {S : Finset V} {u v w' : V} (hu : u ∈ S) (hv : v ∈ S) (hw' : w' ∉ S)
    (hnbr : ∀ x : V, G.Adj w' x ↔ x = u ∨ x = v) :
    addType2Vertex (G.induce (S : Set V)) ⟨u, hu⟩ ⟨v, hv⟩ ≃g
      G.induce ((insert w' S : Finset V) : Set V) where
  toFun := Option.elim' ⟨w', Finset.mem_insert_self _ _⟩
    fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  invFun := fun x =>
    if h : x.1 = w' then none
    else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv := fun a => by
    cases a with
    | none => simp
    | some x =>
      have hne : x.1 ≠ w' := fun h => hw' (h ▸ x.2)
      simp [hne]
  right_inv := fun x => by
    by_cases h : x.1 = w'
    · simp only [h, ↓reduceDIte, Option.elim']; exact Subtype.ext h.symm
    · simp [h]
  map_rel_iff' := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp only [Option.elim', Equiv.coe_fn_mk, SimpleGraph.irrefl]
      | some y =>
        rw [addType2Vertex_adj_none_some]
        change G.Adj w' y.1 ↔ y = ⟨u, hu⟩ ∨ y = ⟨v, hv⟩
        simp only [Subtype.ext_iff]; exact hnbr y.1
    | some x =>
      cases b with
      | none =>
        rw [addType2Vertex_adj_some_none]
        change G.Adj x.1 w' ↔ x = ⟨u, hu⟩ ∨ x = ⟨v, hv⟩
        simp only [Subtype.ext_iff]; rw [G.adj_comm]; exact hnbr x.1
      | some y =>
        rw [addType2Vertex_adj_some_some]; rfl

/-- Backward RAC equivalence for ANY kept subset `V_keep ⊇ C2` of a 2-core graph `G2` in which
every dropped vertex has degree-`2` type with at least `4 * C2.card + 10 + 5 * b` kept twins. -/
private theorem hasBRACDrawing_of_vcTrim {V2 : Type*} [Fintype V2] [DecidableEq V2]
    (G2 : SimpleGraph V2) [DecidableRel G2.Adj]
    (C2 : Finset V2) (hC2 : G2.IsVertexCover (C2 : Set V2))
    (b : ℕ) (β2 : Sym2 V2 → Fin 4)
    (V_keep : Finset V2) (hC2_sub : C2 ⊆ V_keep)
    (hout : ∀ w : V2, w ∉ V_keep →
      (vcType G2 C2 w).card = 2 ∧
      4 * C2.card + 10 + 5 * b ≤ (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w)).card)
    (hdraw : HasBRACDrawing (G2.induce (V_keep : Set V2)) b
      (fun e => β2 (Sym2.map Subtype.val e))) :
    HasBRACDrawing G2 b β2 := by
  classical
  let M : ℕ := 4 * C2.card + 10 + 5 * b
  suffices hback : ∀ n : ℕ, ∀ A : Finset V2, V_keep ⊆ A → (Finset.univ \ A).card = n →
      HasBRACDrawing (G2.induce (A : Set V2)) b (fun e => β2 (Sym2.map Subtype.val e)) →
      HasBRACDrawing G2 b β2 from
    hback (Finset.univ \ V_keep).card V_keep Finset.Subset.rfl rfl hdraw
  intro n
  induction n with
  | zero =>
    intro A _ hzero hA
    have hA_univ : A = Finset.univ := by
      have hemp := Finset.card_eq_zero.mp hzero
      ext x; simp only [Finset.mem_univ, iff_true]
      by_contra hx
      exact Finset.notMem_empty x (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩)
    let e : G2.induce (A : Set V2) ≃g G2 :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, hA_univ ▸ Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hβ_eq : (fun e' => β2 (Sym2.map Subtype.val e')) =
        (fun e' => β2 (Sym2.map e e')) := rfl
    rw [hβ_eq] at hA
    exact (hasBRACDrawing_iso_iff e).mp hA
  | succ n ih =>
    intro A hsub hcard hA
    have hne : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w', hw'_mem⟩ := hne
    have hw'A : w' ∉ A := (Finset.mem_sdiff.mp hw'_mem).2
    have hw'K : w' ∉ V_keep := fun h => hw'A (hsub h)
    obtain ⟨hS2, hMcard⟩ := hout w' hw'K
    obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp hS2
    have huC : u ∈ C2 := vcType_subset G2 C2 w' (hSuv.symm ▸ Finset.mem_insert_self u {v})
    have hvC : v ∈ C2 := vcType_subset G2 C2 w'
      (hSuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have huA : u ∈ A := hsub (hC2_sub huC)
    have hvA : v ∈ A := hsub (hC2_sub hvC)
    let GA := G2.induce (A : Set V2)
    let βA : Sym2 (A : Set V2) → Fin 4 := fun e => β2 (Sym2.map Subtype.val e)
    let CA : Finset (A : Set V2) := Finset.univ.filter fun x => x.1 ∈ C2
    have hCA_vc : GA.IsVertexCover (CA : Set (A : Set V2)) := fun x y hxy => by
      rcases hC2 hxy with hx | hy
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    have hCA_card : CA.card = C2.card := by
      have : CA.image Subtype.val = C2 := by
        ext x; simp only [CA, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists]
        exact ⟨fun ⟨_, _, hxC, h⟩ => h ▸ hxC, fun hxC => ⟨x, hsub (hC2_sub hxC), hxC, rfl⟩⟩
      rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
    let uA : (A : Set V2) := ⟨u, huA⟩
    let vA : (A : Set V2) := ⟨v, hvA⟩
    have huA_mem : uA ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huC⟩
    have hvA_mem : vA ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩
    have huvA : uA ≠ vA := fun h => huv (congrArg Subtype.val h)
    have htype_card : M ≤ (vcTypeClass GA CA {uA, vA}).card := by
      let img : Finset (A : Set V2) :=
        (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w')).attach.image
          fun x => ⟨x.1, hsub (Finset.mem_inter.mp x.2).1⟩
      have hsub_t : img ⊆ vcTypeClass GA CA {uA, vA} := by
        intro x hx
        obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hyC, hyType⟩ := (mem_vcTypeClass_iff G2 C2 _ y).mp (Finset.mem_inter.mp hy).2
        rw [mem_vcTypeClass_iff]
        refine ⟨fun h => hyC (Finset.mem_filter.mp h).2, ?_⟩
        ext c
        simp only [mem_vcType_iff, CA, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, uA, vA]
        have hmem_s : c.1 ∈ vcType G2 C2 y ↔ c.1 = u ∨ c.1 = v := by rw [hyType, hSuv]; simp
        rw [mem_vcType_iff] at hmem_s
        exact hmem_s
      have himg_card : img.card = (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w')).card := by
        dsimp only [img]
        have hinj : Function.Injective
            (fun x : {y // y ∈ V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w')} =>
              (⟨x.1, hsub (Finset.mem_inter.mp x.2).1⟩ : (A : Set V2))) :=
          fun _ _ h => Subtype.ext (congrArg (fun z : (A : Set V2) => z.1) h)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      exact hMcard.trans (himg_card ▸ Finset.card_le_card hsub_t)
    obtain ⟨DA, hDA⟩ := (hasBRACDrawing_iff GA b βA).mp hA
    let Bad := (vcTypeClass GA CA {uA, vA}).filter fun x =>
      MemberInvolvedInCrossing DA x ∨ ¬ MemberBendFree DA x
    have hBad_le : Bad.card ≤ 4 * CA.card + 9 + 5 * b := by
      convert card_type2_crossing_or_bent_le hCA_vc huA_mem hvA_mem huvA hDA
    have hgood_ne : ((vcTypeClass GA CA {uA, vA}) \ Bad).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hsdiff := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun x => MemberInvolvedInCrossing DA x ∨ ¬ MemberBendFree DA x)
          (vcTypeClass GA CA {uA, vA}))
      change (vcTypeClass GA CA {uA, vA} \ Bad).card + Bad.card =
        (vcTypeClass GA CA {uA, vA}).card at hsdiff
      rw [hCA_card] at hBad_le
      dsimp only [M] at htype_card
      omega
    obtain ⟨w, hw_mem⟩ := hgood_ne
    have hw_T : w ∈ vcTypeClass GA CA {uA, vA} := (Finset.mem_sdiff.mp hw_mem).1
    have hw_not_bad : w ∉ Bad := (Finset.mem_sdiff.mp hw_mem).2
    have hw_free : ¬ MemberInvolvedInCrossing DA w ∧ MemberBendFree DA w := by
      by_contra hbad
      apply hw_not_bad
      refine Finset.mem_filter.mpr ⟨hw_T, ?_⟩
      tauto
    have hnbr : ∀ x : V2, G2.Adj w' x ↔ x = u ∨ x = v := by
      intro x
      have hmem : w' ∈ vcTypeClass G2 C2 {u, v} :=
        (mem_vcTypeClass_iff G2 C2 _ w').mpr ⟨fun h => hw'K (hC2_sub h), hSuv⟩
      simpa using adj_iff_mem_of_mem_vcTypeClass hC2 hmem x
    let isoIns := isoAddType2Induce' G2 huA hvA hw'A hnbr
    let βAdd : Sym2 (Option (A : Set V2)) → Fin 4 :=
      fun e => β2 (Sym2.map Subtype.val (Sym2.map isoIns e))
    have hβAdd_some : ∀ x y : (A : Set V2), βAdd s(some x, some y) = βA s(x, y) := fun _ _ => rfl
    have hadd : HasBRACDrawing (addType2Vertex GA uA vA) b βAdd :=
      hasBRACDrawing_addType2Vertex hCA_vc huA_mem hvA_mem huvA hDA hw_T
        hw_free.2 hw_free.1 hβAdd_some
    have hdraw' : HasBRACDrawing (G2.induce ((insert w' A : Finset V2) : Set V2)) b
        (fun e => β2 (Sym2.map Subtype.val e)) :=
      (hasBRACDrawing_iso_iff isoIns (b := b)
        (β := fun e => β2 (Sym2.map Subtype.val e))).mp hadd
    have hcard' : (Finset.univ \ insert w' A).card = n := by
      have hsub_s : Finset.univ \ insert w' A = (Finset.univ \ A).erase w' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      rw [hsub_s, Finset.card_erase_of_mem hw'_mem, hcard]; rfl
    exact ih (insert w' A) (hsub.trans (Finset.subset_insert w' A)) hcard' hdraw'

/-- Exact counting lemma for prefix-threshold filtering on a list of indices `0..n-1`:
for any boolean predicate `Q : ℕ → Bool` and cap `M`, the elements of `S = (range n).filter Q`
having fewer than `M` strictly smaller elements in `S` are precisely `S.take M`. -/
private theorem filter_range_prefix_count_eq_take (n : ℕ) (Q : ℕ → Bool) (M : ℕ) :
    ((List.range n).filter fun idx =>
      Q idx && decide (((List.range idx).filter Q).length < M)) =
    ((List.range n).filter Q).take M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, List.filter_cons,
      List.filter_cons, List.filter_nil, List.filter_nil, ih]
    cases hQ : Q n
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      by_cases hlt : ((List.range n).filter Q).length < M
      · simp only [hlt, decide_true, ↓reduceIte]
        have hlen1 : ((List.range n).filter Q ++ [n]).length ≤ M := by simp; omega
        rw [List.take_of_length_le hlen1, List.take_of_length_le (by omega)]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        rw [List.take_append_of_le_length (by omega)]

/-- List-to-range count identity for `(I.take idx).countP P` (`idx ≤ I.length`). -/
private theorem countP_take_eq_length_filter_range (I : List ℕ) (P : ℕ → Bool)
    {idx : ℕ} (hidx : idx ≤ I.length) :
    (I.take idx).countP P = ((List.range idx).filter fun j => P (I.getD j 0)).length := by
  induction idx with
  | zero => simp
  | succ idx ih =>
    have hlt : idx < I.length := by omega
    rw [List.take_succ_eq_append_getElem hlt, List.countP_append, List.countP_singleton,
      ih (by omega), List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      List.length_append, List.getD_eq_getElem I 0 hlt]
    cases P I[idx] <;> simp

/-- Full correctness and explicit vertex/edge bounds for `vcTrimInstance inst C` on any vertex
cover list `C` of `inst.graph.induced`. -/
theorem vcTrimInstance_spec (inst : BRACInstance) (C : List ℕ)
    (hC_vc : ∀ u v : {w // w ∈ inst.graph.vertices},
      inst.graph.induced.Adj u v → u.1 ∈ C ∨ v.1 ∈ C) :
    (vcTrimInstance inst C ∈ BRAC ↔ inst ∈ BRAC) ∧
    (vcTrimOverflow inst C = true →
      vcTrimInstance inst C = noInstanceBRAC) ∧
    (vcTrimOverflow inst C = false →
      let V2S : Set {w // w ∈ inst.graph.vertices} := (twoCoreVerts inst.graph.induced : Set _)
      let G2 := inst.graph.induced.induce V2S
      let C2 : Finset V2S := Finset.univ.filter fun v => v.1.1 ∈ C
      let T_used := (Finset.univ \ C2).image (vcType G2 C2)
      let N := (vcTrimKeptVerts inst C).length
      N ≤ C2.card +
        (T_used.filter fun S => 3 ≤ S.card).card * (4 + inst.b) +
        (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * inst.b) ∧
      numEdges (vcTrimInstance inst C) ≤ C2.card * N ∧
      (encBRAC (vcTrimInstance inst C)).length ≤ 100 * (N + C2.card * N + 1) ^ 2) := by
  classical
  set G := inst.graph
  set V2 := twoCoreList G
  set C2L := V2.filter (listMemNat C)
  set I2L := V2.filter fun v => !(listMemNat C v)
  set bCap := min (I2L.length + 1) inst.b
  have hV2_nd : V2.Nodup := nodup_twoCoreList G
  have hV2_sub : ∀ u ∈ V2, u ∈ G.vertices := fun _ h => mem_twoCoreList_subset_vertices G h
  have hC2L_nd : C2L.Nodup := hV2_nd.filter _
  have hI2L_nd : I2L.Nodup := hV2_nd.filter _
  have hmem_nat : ∀ L x, listMemNat L x = true ↔ x ∈ L := by
    intro L x; simp [listMemNat]
  let V2S : Set {w // w ∈ G.vertices} := (twoCoreVerts G.induced : Set _)
  let G2 := G.induced.induce V2S
  let C2 : Finset V2S := Finset.univ.filter fun v => v.1.1 ∈ C
  have hC2_vc : G2.IsVertexCover (C2 : Set _) := fun x y hxy => by
    rcases hC_vc x.1 y.1 hxy with hx | hy
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
  have hC2L_mem : ∀ v : V2S, v.1.1 ∈ C2L ↔ v ∈ C2 := fun v => by
    simp only [C2L, C2, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and, hmem_nat]
    exact ⟨fun h => h.2, fun h => ⟨(mem_twoCoreList_iff G v.1).mpr v.2, h⟩⟩
  have hI2L_mem : ∀ v : V2S, v.1.1 ∈ I2L ↔ v ∉ C2 := fun v => by
    simp only [I2L, C2, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_true', Bool.eq_false_iff]
    exact ⟨fun h => fun hm => h.2 ((hmem_nat C v.1.1).mpr hm),
      fun h => ⟨(mem_twoCoreList_iff G v.1).mpr v.2, fun hm => h ((hmem_nat C v.1.1).mp hm)⟩⟩
  have hC2L_len : C2L.length = C2.card := by
    rw [← List.toFinset_card_of_nodup hC2L_nd]
    refine Finset.card_bij
      (fun u hu =>
        have huV : u ∈ V2 := List.mem_of_mem_filter (List.mem_toFinset.mp hu)
        ⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmem_nat C u).mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).2⟩)
      (fun _ _ _ _ h => congrArg (fun z : V2S => z.1.1) h)
      (fun v hv => ⟨v.1.1, List.mem_toFinset.mpr ((hC2L_mem v).mpr hv), rfl⟩)
  -- Exact correspondence between `vcTypeList`, `sameVcTypeBool`, and `vcType G2 C2`.
  have htype_len : ∀ v : V2S,
      (vcTypeList G C2L v.1.1).length = (vcType G2 C2 v).card := by
    intro v
    have hnd : (vcTypeList G C2L v.1.1).Nodup := hC2L_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_bij
      (fun u hu =>
        have huC2L : u ∈ C2L := List.mem_of_mem_filter (List.mem_toFinset.mp hu)
        have huV : u ∈ V2 := List.mem_of_mem_filter huC2L
        ⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩)
      (fun u hu => by
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hu)
        have huV : u ∈ V2 := List.mem_of_mem_filter h1.1
        rw [mem_vcType_iff]
        refine ⟨(hC2L_mem ⟨⟨u, hV2_sub u huV⟩, _⟩).mp h1.1,
          (Graph.adjBool_eq_true_iff G _ _).mp h1.2⟩)
      (fun _ _ _ _ h => congrArg (fun z : V2S => z.1.1) h)
      (fun c hc => by
        obtain ⟨hcC, hadj⟩ := (mem_vcType_iff G2 C2 v c).mp hc
        exact ⟨c.1.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(hC2L_mem c).mpr hcC, (Graph.adjBool_eq_true_iff G _ _).mpr hadj⟩), rfl⟩)
  have hsame_iff : ∀ u v : V2S,
      sameVcTypeBool G C2L u.1.1 v.1.1 = true ↔ vcType G2 C2 u = vcType G2 C2 v := by
    intro u v
    simp only [sameVcTypeBool, List.all_eq_true, beq_iff_eq]
    constructor
    · intro hall
      ext c
      simp only [mem_vcType_iff]
      constructor <;> rintro ⟨hcC, hadj⟩
      · refine ⟨hcC, (Graph.adjBool_eq_true_iff G _ _).mp ?_⟩
        change G.adjBool v.1.1 c.1.1 = true
        rw [← hall c.1.1 ((hC2L_mem c).mpr hcC)]
        exact (Graph.adjBool_eq_true_iff G _ _).mpr hadj
      · refine ⟨hcC, (Graph.adjBool_eq_true_iff G _ _).mp ?_⟩
        change G.adjBool u.1.1 c.1.1 = true
        rw [hall c.1.1 ((hC2L_mem c).mpr hcC)]
        exact (Graph.adjBool_eq_true_iff G _ _).mpr hadj
    · intro heq c hc
      have hcV : c ∈ V2 := List.mem_of_mem_filter hc
      let c' : V2S :=
        ⟨⟨c, hV2_sub c hcV⟩, (mem_twoCoreList_iff G ⟨c, hV2_sub c hcV⟩).mp hcV⟩
      have hcC : c' ∈ C2 := (hC2L_mem c').mp hc
      have hiff : G2.Adj u c' ↔ G2.Adj v c' := by
        have h1 : c' ∈ vcType G2 C2 u ↔ c' ∈ vcType G2 C2 v := by rw [heq]
        simp only [mem_vcType_iff, hcC, true_and] at h1
        exact h1
      cases hu : G.adjBool u.1.1 c <;> cases hv : G.adjBool v.1.1 c
      · rfl
      · exfalso
        have : G.adjBool u.1.1 c = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr
            (hiff.mpr ((Graph.adjBool_eq_true_iff G _ _).mp hv))
        rw [hu] at this; exact Bool.false_ne_true this
      · exfalso
        have : G.adjBool v.1.1 c = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr
            (hiff.mp ((Graph.adjBool_eq_true_iff G _ _).mp hu))
        rw [hv] at this; exact Bool.false_ne_true this
      · rfl
  have hcount_eq : ∀ v : V2S,
      I2L.countP (sameVcTypeBool G C2L v.1.1) = (vcTypeClass G2 C2 (vcType G2 C2 v)).card := by
    intro v
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hI2L_nd.filter _)]
    refine Finset.card_bij
      (fun u hu =>
        have huI : u ∈ I2L := List.mem_of_mem_filter (List.mem_toFinset.mp hu)
        have huV : u ∈ V2 := List.mem_of_mem_filter huI
        ⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩)
      (fun u hu => by
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hu)
        have huV : u ∈ V2 := List.mem_of_mem_filter h1.1
        let u' : V2S :=
          ⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩
        exact (mem_vcTypeClass_iff G2 C2 _ u').mpr
          ⟨(hI2L_mem u').mp h1.1, ((hsame_iff v u').mp h1.2).symm⟩)
      (fun _ _ _ _ h => congrArg (fun z : V2S => z.1.1) h)
      (fun w hw => by
        obtain ⟨hwC, hwT⟩ := (mem_vcTypeClass_iff G2 C2 _ w).mp hw
        exact ⟨w.1.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨(hI2L_mem w).mpr hwC, (hsame_iff v w).mpr hwT.symm⟩), rfl⟩)
  have htype_ge2 : ∀ w : V2S, w ∉ C2 → 2 ≤ (vcType G2 C2 w).card := by
    intro w hwC
    have hsub : G2.neighborFinset w ⊆ vcType G2 C2 w := fun x hx => by
      have hadj := (SimpleGraph.mem_neighborFinset G2 w x).mp hx
      exact (mem_vcType_iff G2 C2 w x).mpr ⟨(hC2_vc hadj).resolve_left hwC, hadj⟩
    have h2 := two_le_degree_twoCore G.induced w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
    exact h2.trans (Finset.card_le_card hsub)
  have hover_iff : vcTrimOverflow inst C = true ↔
      ∃ v : V2S, v ∉ C2 ∧ 3 ≤ (vcType G2 C2 v).card ∧
        max 2 (7 - (vcType G2 C2 v).card) + inst.b <
          (vcTypeClass G2 C2 (vcType G2 C2 v)).card := by
    unfold vcTrimOverflow
    change (I2L.any fun v =>
      decide (3 ≤ (vcTypeList G C2L v).length) &&
        decide (max 2 (7 - (vcTypeList G C2L v).length) + bCap <
          I2L.countP (sameVcTypeBool G C2L v))) = true ↔ _
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, huI, hd3, hlt⟩
      have huV : u ∈ V2 := List.mem_of_mem_filter huI
      let v : V2S :=
        ⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩
      have hcnt_le : I2L.countP (sameVcTypeBool G C2L u) ≤ I2L.length := List.countP_le_length
      have hb_eq : bCap = inst.b := by
        dsimp only [bCap]; exact Nat.min_eq_right (by omega)
      rw [hb_eq] at hlt
      rw [show u = v.1.1 from rfl, htype_len v] at hd3 hlt
      rw [hcount_eq v] at hlt
      exact ⟨v, (hI2L_mem v).mp huI, hd3, hlt⟩
    · rintro ⟨v, hvC, hd3, hlt⟩
      have hcnt_le : I2L.countP (sameVcTypeBool G C2L v.1.1) ≤ I2L.length := List.countP_le_length
      rw [← hcount_eq v] at hlt
      have hb_eq : bCap = inst.b := by
        dsimp only [bCap]; exact Nat.min_eq_right (by omega)
      refine ⟨v.1.1, (hI2L_mem v).mpr hvC, ?_, ?_⟩
      · rwa [htype_len v]
      · rwa [hb_eq, htype_len v]
  by_cases hover : vcTrimOverflow inst C = true
  · have hK_eq : vcTrimInstance inst C = noInstanceBRAC := by
      unfold vcTrimInstance; simp [hover]
    refine ⟨?_, fun _ => hK_eq, fun h => absurd hover (by simp [h])⟩
    rw [hK_eq]
    refine iff_of_false not_mem_BRAC_noInstanceBRAC fun hmem => ?_
    rw [mem_BRAC_iff, ← hasBRACDrawing_twoCore_iff (G := G.induced)] at hmem
    obtain ⟨v, _, hd3, hlt⟩ := hover_iff.mp hover
    have hle : (vcTypeClass G2 C2 (vcType G2 C2 v)).card ≤
        max 2 (7 - (vcType G2 C2 v).card) + inst.b :=
      card_vcTypeClass_le_of_three_le (vcType_subset G2 C2 v) hd3 hmem
    omega
  · have hnot_over : vcTrimOverflow inst C = false := Bool.eq_false_iff.mpr hover
    have hK_eq : vcTrimInstance inst C = rebuildKernelInstance inst (vcTrimKeptVerts inst C) := by
      unfold vcTrimInstance; simp [hnot_over]
    -- Establish `Nodup`, `⊆ V2`, and exact per-type counts of `vcTrimKeptVerts inst C`.
    set M : ℕ := 4 * C2L.length + 10 + 5 * bCap
    set keptIdx := (List.range I2L.length).filter fun idx =>
      let v := I2L.getD idx 0
      decide (3 ≤ (vcTypeList G C2L v).length) ||
        decide ((I2L.take idx).countP (sameVcTypeBool G C2L v) < M)
    set keptI := keptIdx.map fun idx => I2L.getD idx 0
    have hKV_eq : vcTrimKeptVerts inst C = C2L ++ keptI := rfl
    have hkeptI_nd : keptI.Nodup := by
      refine List.Nodup.map_on (fun a ha b hb heq => ?_) (List.nodup_range.filter _)
      have ha_lt : a < I2L.length := List.mem_range.mp (List.mem_of_mem_filter ha)
      have hb_lt : b < I2L.length := List.mem_range.mp (List.mem_of_mem_filter hb)
      rw [List.getD_eq_getElem I2L 0 ha_lt, List.getD_eq_getElem I2L 0 hb_lt] at heq
      exact (List.Nodup.getElem_inj_iff hI2L_nd).mp heq
    have hkeptI_sub_I2 : ∀ u ∈ keptI, u ∈ I2L := by
      intro u hu
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hu
      have hlt : idx < I2L.length := List.mem_range.mp (List.mem_of_mem_filter hidx)
      rw [List.getD_eq_getElem I2L 0 hlt]
      exact List.getElem_mem hlt
    have hKV_nd : (vcTrimKeptVerts inst C).Nodup := by
      rw [hKV_eq, List.nodup_append]
      refine ⟨hC2L_nd, hkeptI_nd, fun a ha b hb heq => ?_⟩
      subst heq
      have h1 := (List.mem_filter.mp ha).2
      have h2 := (List.mem_filter.mp (hkeptI_sub_I2 a hb)).2
      simp [h1] at h2
    have hKV_sub_V2 : ∀ u ∈ vcTrimKeptVerts inst C, u ∈ V2 := by
      intro u hu
      rw [hKV_eq, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact List.mem_of_mem_filter h1
      · exact List.mem_of_mem_filter (hkeptI_sub_I2 u h2)
    have hKV_sub : ∀ u ∈ vcTrimKeptVerts inst C, u ∈ G.vertices := fun u hu =>
      hV2_sub u (hKV_sub_V2 u hu)
    let V_keep : Finset V2S :=
      Finset.univ.filter fun v => v.1.1 ∈ vcTrimKeptVerts inst C
    have hC2_sub : C2 ⊆ V_keep := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hKV_eq]; exact List.mem_append_left _ ((hC2L_mem v).mpr hv)⟩
    have hV_keep_card : V_keep.card = (vcTrimKeptVerts inst C).length := by
      rw [← List.toFinset_card_of_nodup hKV_nd]
      refine (Finset.card_bij (s := (vcTrimKeptVerts inst C).toFinset) (t := V_keep)
        (fun u hu =>
          have huV := hKV_sub_V2 u (List.mem_toFinset.mp hu)
          (⟨⟨u, hV2_sub u huV⟩, (mem_twoCoreList_iff G ⟨u, hV2_sub u huV⟩).mp huV⟩ : V2S))
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hu⟩)
        (fun _ _ _ _ h => congrArg (fun z : V2S => z.1.1) h)
        (fun v hv => by
          have hv' : v.1.1 ∈ vcTrimKeptVerts inst C := (Finset.mem_filter.mp hv).2
          exact ⟨v.1.1, List.mem_toFinset.mpr hv', rfl⟩)).symm
    -- Exact cardinality of `V_keep ∩ vcTypeClass G2 C2 S` for every `S`.
    have hM_equiv : ∀ k < I2L.length, k < M ↔ k < 4 * C2.card + 10 + 5 * inst.b := by
      intro k hk
      dsimp only [M, bCap]
      rw [hC2L_len]
      rcases le_total (I2L.length + 1) inst.b with hle | hle
      · rw [Nat.min_eq_left hle]; omega
      · rw [Nat.min_eq_right hle]
    have hinter_ge3 : ∀ S : Finset V2S, 3 ≤ S.card →
        V_keep ∩ vcTypeClass G2 C2 S = vcTypeClass G2 C2 S ∧
        (vcTypeClass G2 C2 S).card ≤ 4 + inst.b := by
      intro S hS3
      have hsub_all : vcTypeClass G2 C2 S ⊆ V_keep := by
        intro v hv
        obtain ⟨hvC, hvT⟩ := (mem_vcTypeClass_iff G2 C2 S v).mp hv
        have hvI : v.1.1 ∈ I2L := (hI2L_mem v).mpr hvC
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hvI
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hKV_eq]
        refine List.mem_append_right _ (List.mem_map.mpr ⟨idx, ?_, by
          rw [List.getD_eq_getElem I2L 0 hidx, hget]⟩)
        refine List.mem_filter.mpr ⟨List.mem_range.mpr hidx, ?_⟩
        dsimp only
        rw [List.getD_eq_getElem I2L 0 hidx, hget, htype_len v, hvT]
        simp [hS3]
      refine ⟨Finset.inter_eq_right.mpr hsub_all, ?_⟩
      by_cases hne : (vcTypeClass G2 C2 S).Nonempty
      · obtain ⟨v, hv⟩ := hne
        obtain ⟨hvC, hvT⟩ := (mem_vcTypeClass_iff G2 C2 S v).mp hv
        have hno := mt hover_iff.mpr hover
        push Not at hno
        have hle := hno v hvC (hvT ▸ hS3)
        rw [hvT] at hle
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hinter_eq2 : ∀ v : V2S,
        v ∉ C2 → (vcType G2 C2 v).card = 2 →
        (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 v)).card =
          min (vcTypeClass G2 C2 (vcType G2 C2 v)).card (4 * C2.card + 10 + 5 * inst.b) := by
      intro v hvC hv2
      let Q : ℕ → Bool := fun idx => sameVcTypeBool G C2L v.1.1 (I2L.getD idx 0)
      have hQ_same : ∀ idx < I2L.length, Q idx = true →
          (I2L.take idx).countP (sameVcTypeBool G C2L (I2L.getD idx 0)) =
            ((List.range idx).filter Q).length := by
        intro idx hidx hQi
        rw [countP_take_eq_length_filter_range I2L _ hidx.le]
        congr 1
        refine List.filter_congr fun j hj => ?_
        have hj_lt : j < I2L.length := lt_trans (List.mem_range.mp hj) hidx
        have hui : I2L[idx] ∈ V2 := List.mem_of_mem_filter (List.getElem_mem hidx)
        have huj : I2L[j] ∈ V2 := List.mem_of_mem_filter (List.getElem_mem hj_lt)
        let ui : V2S :=
          ⟨⟨I2L[idx], hV2_sub _ hui⟩, (mem_twoCoreList_iff G ⟨I2L[idx], hV2_sub _ hui⟩).mp hui⟩
        let uj : V2S :=
          ⟨⟨I2L[j], hV2_sub _ huj⟩, (mem_twoCoreList_iff G ⟨I2L[j], hV2_sub _ huj⟩).mp huj⟩
        dsimp only [Q] at hQi ⊢
        rw [List.getD_eq_getElem I2L 0 hidx] at hQi ⊢
        rw [List.getD_eq_getElem I2L 0 hj_lt]
        have hti : vcType G2 C2 v = vcType G2 C2 ui := (hsame_iff v ui).mp hQi
        cases h1 : sameVcTypeBool G C2L ui.1.1 uj.1.1 <;>
        cases h2 : sameVcTypeBool G C2L v.1.1 uj.1.1
        · rfl
        · exfalso
          have := (hsame_iff ui uj).mpr (hti.symm.trans ((hsame_iff v uj).mp h2))
          rw [h1] at this; exact Bool.false_ne_true this
        · exfalso
          have := (hsame_iff v uj).mpr (hti.trans ((hsame_iff ui uj).mp h1))
          rw [h2] at this; exact Bool.false_ne_true this
        · rfl
      have hcard_S : ((List.range I2L.length).filter Q).length =
          (vcTypeClass G2 C2 (vcType G2 C2 v)).card := by
        have hc := countP_take_eq_length_filter_range I2L (sameVcTypeBool G C2L v.1.1) le_rfl
        rw [List.take_length] at hc
        exact hc.symm.trans (hcount_eq v)
      have hcard_kept : (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 v)).card =
          ((List.range I2L.length).filter fun idx =>
            Q idx && decide (((List.range idx).filter Q).length < M)).length := by
        have hndF : ((List.range I2L.length).filter fun idx =>
            Q idx && decide (((List.range idx).filter Q).length < M)).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hndF]
        refine (Finset.card_bij
          (s := ((List.range I2L.length).filter fun idx =>
            Q idx && decide (((List.range idx).filter Q).length < M)).toFinset)
          (t := V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 v))
          (fun idx hidx =>
            have hlt : idx < I2L.length :=
              List.mem_range.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hidx))
            have huV : I2L[idx] ∈ V2 := List.mem_of_mem_filter (List.getElem_mem hlt)
            (⟨⟨I2L[idx], hV2_sub _ huV⟩,
              (mem_twoCoreList_iff G ⟨I2L[idx], hV2_sub _ huV⟩).mp huV⟩ : V2S))
          (fun idx hidx => by
            have h1 := List.mem_filter.mp (List.mem_toFinset.mp hidx)
            have hlt : idx < I2L.length := List.mem_range.mp h1.1
            obtain ⟨hQi, hcntM⟩ := Bool.and_eq_true_iff.mp h1.2
            have huV : I2L[idx] ∈ V2 := List.mem_of_mem_filter (List.getElem_mem hlt)
            let u : V2S :=
              ⟨⟨I2L[idx], hV2_sub _ huV⟩, (mem_twoCoreList_iff G ⟨I2L[idx], hV2_sub _ huV⟩).mp huV⟩
            have hu_type : vcType G2 C2 u = vcType G2 C2 v := by
              dsimp only [Q] at hQi
              rw [List.getD_eq_getElem I2L 0 hlt] at hQi
              exact ((hsame_iff v u).mp hQi).symm
            change u ∈ V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 v)
            refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              (mem_vcTypeClass_iff G2 C2 _ u).mpr ⟨(hI2L_mem u).mp (List.getElem_mem hlt), hu_type⟩⟩
            rw [hKV_eq]
            refine List.mem_append_right _ (List.mem_map.mpr ⟨idx, ?_,
              List.getD_eq_getElem I2L 0 hlt⟩)
            refine List.mem_filter.mpr ⟨List.mem_range.mpr hlt, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
            rw [hQ_same idx hlt hQi]; exact hcntM)
          (fun i1 hi1 i2 hi2 heq => by
            have h1 : i1 < I2L.length :=
              List.mem_range.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hi1))
            have h2 : i2 < I2L.length :=
              List.mem_range.mp (List.mem_of_mem_filter (List.mem_toFinset.mp hi2))
            have hval : I2L[i1] = I2L[i2] :=
              congrArg (fun z : V2S => z.1.1) heq
            exact (List.Nodup.getElem_inj_iff hI2L_nd).mp hval)
          (fun u hu => by
            obtain ⟨huK, huT⟩ := Finset.mem_inter.mp hu
            obtain ⟨huC, huType⟩ := (mem_vcTypeClass_iff G2 C2 _ u).mp huT
            have huI : u.1.1 ∈ I2L := (hI2L_mem u).mpr huC
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem huI
            have hQi : Q idx = true := by
              dsimp only [Q]; rw [List.getD_eq_getElem I2L 0 hidx, hget]
              exact (hsame_iff v u).mpr huType.symm
            have hu_in_keptI : u.1.1 ∈ keptI := by
              have hmemKV := (Finset.mem_filter.mp huK).2
              rw [hKV_eq, List.mem_append] at hmemKV
              exact hmemKV.resolve_left fun hC' => huC ((hC2L_mem u).mp hC')
            obtain ⟨idx', hidx'_mem, hget'⟩ := List.mem_map.mp hu_in_keptI
            have hidx'_lt : idx' < I2L.length :=
              List.mem_range.mp (List.mem_of_mem_filter hidx'_mem)
            rw [List.getD_eq_getElem I2L 0 hidx'_lt] at hget'
            have heq_idx : idx' = idx :=
              (List.Nodup.getElem_inj_iff hI2L_nd).mp (hget'.trans hget.symm)
            subst heq_idx
            have hpred := (List.mem_filter.mp hidx'_mem).2
            rw [Bool.or_eq_true_iff] at hpred
            have hnot3 : ¬ (3 ≤ (vcTypeList G C2L (I2L.getD idx' 0)).length) := by
              rw [List.getD_eq_getElem I2L 0 hidx'_lt, hget, htype_len u, huType]; omega
            have hcntM : decide (((List.range idx').filter Q).length < M) = true := by
              rcases hpred with h3 | hm
              · exact absurd (of_decide_eq_true h3) hnot3
              · rwa [hQ_same idx' hidx'_lt hQi] at hm
            exact ⟨idx', List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_range.mpr hidx'_lt, Bool.and_eq_true_iff.mpr ⟨hQi, hcntM⟩⟩),
              Subtype.ext (Subtype.ext hget)⟩)).symm
      rw [hcard_kept, filter_range_prefix_count_eq_take, List.length_take, hcard_S]
      have hcard_le_I2 : (vcTypeClass G2 C2 (vcType G2 C2 v)).card ≤ I2L.length := by
        rw [← hcount_eq v]; exact List.countP_le_length
      dsimp only [M, bCap]
      rw [hC2L_len]
      rcases le_total (I2L.length + 1) inst.b with hle | hle
      · rw [Nat.min_eq_left hle, Nat.min_eq_right (by omega), Nat.min_eq_left (by omega)]
      · rw [Nat.min_eq_right hle, Nat.min_comm]
    -- Backward equivalence via `hasBRACDrawing_of_vcTrim`!
    have hmem_iff : vcTrimInstance inst C ∈ BRAC ↔ inst ∈ BRAC := by
      rw [hK_eq, rebuildKernelInstance_mem_iff inst hKV_nd hKV_sub]
      let isoKeep : G.induced.induce {v | v.1 ∈ vcTrimKeptVerts inst C} ≃g
          G2.induce (V_keep : Set _) :=
        { toFun := fun x =>
            have hxV : x.1.1 ∈ V2 := hKV_sub_V2 x.1.1 x.2
            ⟨⟨x.1, (mem_twoCoreList_iff G x.1).mp hxV⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun y => ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := by intro _ _; rfl }
      constructor
      · intro hK
        have hVk : HasBRACDrawing (G2.induce (V_keep : Set _)) inst.b
            (fun e => inst.betaFn (Sym2.map Subtype.val (Sym2.map Subtype.val e))) := by
          have h1 := (hasBRACDrawing_iso_iff isoKeep (b := inst.b)
            (β := fun e => inst.betaFn (Sym2.map Subtype.val (Sym2.map Subtype.val e)))).mp
          apply h1
          convert hK using 1
          funext e; induction e using Sym2.ind with | _ x y => rfl
        have hG2 : HasBRACDrawing G2 inst.b (fun e => inst.betaFn (Sym2.map Subtype.val e)) := by
          refine hasBRACDrawing_of_vcTrim G2 C2 hC2_vc inst.b _ V_keep hC2_sub (fun w hwK => ?_) hVk
          have hwC : w ∉ C2 := fun h => hwK (hC2_sub h)
          have hge2 := htype_ge2 w hwC
          have hw2 : (vcType G2 C2 w).card = 2 := by
            by_contra hne2
            have hge3 : 3 ≤ (vcType G2 C2 w).card := by omega
            have hmemT : w ∈ vcTypeClass G2 C2 (vcType G2 C2 w) :=
              (mem_vcTypeClass_iff G2 C2 _ w).mpr ⟨hwC, rfl⟩
            have hEq := (hinter_ge3 (vcType G2 C2 w) hge3).1
            exact hwK (Finset.mem_inter.mp (hEq.symm ▸ hmemT)).1
          refine ⟨hw2, ?_⟩
          rw [hinter_eq2 w hwC hw2]
          by_contra hlt
          have hcard_lt : (vcTypeClass G2 C2 (vcType G2 C2 w)).card <
              4 * C2.card + 10 + 5 * inst.b := by omega
          have hEq_card : (V_keep ∩ vcTypeClass G2 C2 (vcType G2 C2 w)).card =
              (vcTypeClass G2 C2 (vcType G2 C2 w)).card := by
            rw [hinter_eq2 w hwC hw2, Nat.min_eq_left hcard_lt.le]
          have hEq_set := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hEq_card.ge
          have hmemT : w ∈ vcTypeClass G2 C2 (vcType G2 C2 w) :=
            (mem_vcTypeClass_iff G2 C2 _ w).mpr ⟨hwC, rfl⟩
          exact hwK (Finset.mem_inter.mp (hEq_set.symm ▸ hmemT)).1
        rw [mem_BRAC_iff]
        exact (hasBRACDrawing_twoCore_iff (G := G.induced)).mp hG2
      · intro hinst
        rw [mem_BRAC_iff] at hinst
        exact hasBRACDrawing_induce hinst
    -- Explicit vertex, edge, and encoding size bounds.
    refine ⟨hmem_iff, fun h => absurd h (by simp [hnot_over]), fun _ => ?_⟩
    set T_used := (Finset.univ \ C2).image (vcType G2 C2)
    set N := (vcTrimKeptVerts inst C).length
    have hV_sub : V_keep ⊆ C2 ∪
        ((T_used.filter fun S => 3 ≤ S.card).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S) ∪
        ((T_used.filter fun S => S.card = 2).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S) := by
      intro x hx
      by_cases hxC : x ∈ C2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxC)
      · have hx2 := htype_ge2 x hxC
        have hxU : vcType G2 C2 x ∈ T_used :=
          Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
        have hxT : x ∈ vcTypeClass G2 C2 (vcType G2 C2 x) :=
          (mem_vcTypeClass_iff G2 C2 _ x).mpr ⟨hxC, rfl⟩
        rcases eq_or_lt_of_le hx2 with h2 | hgt2
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨vcType G2 C2 x, Finset.mem_filter.mpr ⟨hxU, h2.symm⟩, Finset.mem_inter.mpr ⟨hx, hxT⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨vcType G2 C2 x, Finset.mem_filter.mpr ⟨hxU, hgt2⟩, Finset.mem_inter.mpr ⟨hx, hxT⟩⟩))
    have hN_le : N ≤ C2.card +
        (T_used.filter fun S => 3 ≤ S.card).card * (4 + inst.b) +
        (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * inst.b) := by
      have hge3_sum : ((T_used.filter fun S => 3 ≤ S.card).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S).card ≤
          (T_used.filter fun S => 3 ≤ S.card).card * (4 + inst.b) := by
        calc _ ≤ ∑ S ∈ T_used.filter (fun S => 3 ≤ S.card),
                (V_keep ∩ vcTypeClass G2 C2 S).card := Finset.card_biUnion_le
          _ ≤ ∑ _S ∈ T_used.filter (fun S => 3 ≤ S.card), (4 + inst.b) :=
              Finset.sum_le_sum fun S hS => by
                have h := hinter_ge3 S (Finset.mem_filter.mp hS).2
                rw [h.1]; exact h.2
          _ = (T_used.filter fun S => 3 ≤ S.card).card * (4 + inst.b) := by simp
      have heq2_sum : ((T_used.filter fun S => S.card = 2).biUnion
          fun S => V_keep ∩ vcTypeClass G2 C2 S).card ≤
          (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * inst.b) := by
        calc _ ≤ ∑ S ∈ T_used.filter (fun S => S.card = 2),
                (V_keep ∩ vcTypeClass G2 C2 S).card := Finset.card_biUnion_le
          _ ≤ ∑ _S ∈ T_used.filter (fun S => S.card = 2), (4 * C2.card + 10 + 5 * inst.b) :=
              Finset.sum_le_sum fun S hS => by
                obtain ⟨hSu, hS2⟩ := Finset.mem_filter.mp hS
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hSu
                rw [hinter_eq2 v (Finset.mem_sdiff.mp hv).2 hS2]
                exact Nat.min_le_right _ _
          _ = (T_used.filter fun S => S.card = 2).card * (4 * C2.card + 10 + 5 * inst.b) := by simp
      have h1 := Finset.card_le_card hV_sub
      have h2 := Finset.card_union_le
        (C2 ∪ (T_used.filter fun S => 3 ≤ S.card).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S)
        ((T_used.filter fun S => S.card = 2).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S)
      have h3 := Finset.card_union_le C2
        ((T_used.filter fun S => 3 ≤ S.card).biUnion fun S => V_keep ∩ vcTypeClass G2 C2 S)
      omega
    have hE_le : numEdges (vcTrimInstance inst C) ≤ C2.card * N := by
      rw [hK_eq, numEdges_rebuildKernelInstance,
        ← List.toFinset_card_of_nodup (nodup_kernelEdges G (vcTrimKeptVerts inst C))]
      have hsub_e : (kernelEdges G (vcTrimKeptVerts inst C)).toFinset ⊆
          Finset.range C2L.length ×ˢ Finset.range N := by
        intro p hp
        obtain ⟨hij, hjN, hadj⟩ := (mem_kernelEdges_iff G (vcTrimKeptVerts inst C) p.1 p.2).mp
          (List.mem_toFinset.mp hp)
        have hiN : p.1 < N := lt_trans hij hjN
        rw [List.getD_eq_getElem _ 0 hiN, List.getD_eq_getElem _ 0 hjN] at hadj
        have hui := hKV_sub _ (List.getElem_mem hiN)
        have huj := hKV_sub _ (List.getElem_mem hjN)
        have hcov := hC_vc ⟨(vcTrimKeptVerts inst C)[p.1], hui⟩
          ⟨(vcTrimKeptVerts inst C)[p.2], huj⟩ hadj
        have hnotC : ∀ idx (hidx : idx < N), C2L.length ≤ idx →
            (vcTrimKeptVerts inst C)[idx] ∉ C := by
          intro idx hidx hge hmemC
          have hlen_eq : N = C2L.length + keptI.length := by
            dsimp only [N]; rw [hKV_eq, List.length_append]
          have hltI : idx - C2L.length < keptI.length := by omega
          have hget : (vcTrimKeptVerts inst C)[idx] = keptI[idx - C2L.length] := by
            simp only [hKV_eq, List.getElem_append_right hge]
          have hmemI := hkeptI_sub_I2 _ (hget ▸ List.getElem_mem hltI)
          have hf := (List.mem_filter.mp hmemI).2
          have ht : listMemNat C (vcTrimKeptVerts inst C)[idx] = true := (hmem_nat C _).mpr hmemC
          simp [ht] at hf
        have hi_lt : p.1 < C2L.length := by
          by_contra hge
          push Not at hge
          rcases hcov with h1 | h2
          · exact hnotC p.1 hiN hge h1
          · exact hnotC p.2 hjN (by omega) h2
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hjN⟩
      calc (kernelEdges G (vcTrimKeptVerts inst C)).toFinset.card
          ≤ (Finset.range C2L.length ×ˢ Finset.range N).card := Finset.card_le_card hsub_e
        _ = C2L.length * N := by simp
        _ = C2.card * N := by rw [hC2L_len]
    have hlen_le : (encBRAC (vcTrimInstance inst C)).length ≤ 100 * (N + C2.card * N + 1) ^ 2 := by
      rw [hK_eq]
      have h1 := length_encBRAC_rebuildKernelInstance_le inst (vcTrimKeptVerts inst C)
      have h2 : (kernelEdges inst.graph (vcTrimKeptVerts inst C)).length ≤ C2.card * N := by
        have h3 := hE_le
        rw [hK_eq, numEdges_rebuildKernelInstance] at h3
        exact h3
      exact h1.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 2))
    exact ⟨hN_le, hE_le, hlen_le⟩

end Papers.arxiv_2308_10600
