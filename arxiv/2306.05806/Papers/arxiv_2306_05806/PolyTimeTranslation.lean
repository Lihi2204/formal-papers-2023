module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Zimmermann, "Robust Probabilistic
   Temporal Logics", arXiv:2306.05806, https://arxiv.org/abs/2306.05806. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05806/README.md.
-/

public import Papers.arxiv_2306_05806.StarDAGTranslations
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Polynomial-Time Translations Between `PCTL*(◇,□)` and `rPCTL*` (Theorem 2)

This module completes **Theorem 2** (`thm:rpctlstarexpressiveness`, `main.tex:587-590`) by proving
that the linear-size forward (`pctlStarElimImpDAG`) and backward (`rpctlStarToPCTLStarDAG`) formula
DAG translations from `Papers.arxiv_2306_05806.StarDAGTranslations` are computable in polynomial
time (`ComputableInPolyTime`) on multi-tape Turing machines.

## Main results

* `Papers.arxiv_2306_05806.pctlStarElimImpDAG_computableInPolyTime`
* `Papers.arxiv_2306_05806.rpctlStarToPCTLStarDAG_computableInPolyTime`
* `Papers.arxiv_2306_05806.theorem2_rpctlStar_expressiveness_polyTime`
-/

public section

namespace Papers.arxiv_2306_05806

open Turing.MultiTapeTM ComputableInPolyTime

section PolyTimeTranslations

open scoped Papers.arxiv_2306_05806

@[local fun_prop]
private theorem starDAGNode_toFields_poly :
    ComputableInPolyTime StarDAGNode.toFields encStarDAGNode encStarDAGNodeFields :=
  of_eq fun _ => rfl

@[local fun_prop]
private theorem starDAGNode_ofFields_poly :
    ComputableInPolyTime StarDAGNode.ofFields encStarDAGNodeFields encStarDAGNode := by
  let br : StarDAGNodeKind → StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ →
      StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ := fun k p =>
    match k with
    | .stateAtom => (.stateAtom, p.2.1, 0, .ge, 0)
    | .stateNeg => (.stateNeg, p.2.1, 0, .ge, 0)
    | .stateAnd => (.stateAnd, p.2.1, p.2.2.1, .ge, 0)
    | .stateOr => (.stateOr, p.2.1, p.2.2.1, .ge, 0)
    | .stateImp => (.stateImp, p.2.1, p.2.2.1, .ge, 0)
    | .stateProb => (.stateProb, p.2.1, 0, p.2.2.2.1, p.2.2.2.2)
    | .pathOfState => (.pathOfState, p.2.1, 0, .ge, 0)
    | .pathNeg => (.pathNeg, p.2.1, 0, .ge, 0)
    | .pathAnd => (.pathAnd, p.2.1, p.2.2.1, .ge, 0)
    | .pathOr => (.pathOr, p.2.1, p.2.2.1, .ge, 0)
    | .pathImp => (.pathImp, p.2.1, p.2.2.1, .ge, 0)
    | .pathNext => (.pathNext, p.2.1, 0, .ge, 0)
    | .pathEventually => (.pathEventually, p.2.1, 0, .ge, 0)
    | .pathAlways => (.pathAlways, p.2.1, 0, .ge, 0)
  have h : ComputableInPolyTime (fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => br p.1 p)
      encStarDAGNodeFields encStarDAGNodeFields := by
    refine finite_cases (input := encStarDAGNodeFields) (output := encStarDAGNodeFields)
      (tag := fun p : StarDAGNodeKind × ℕ × ℕ × CompOp × ℚ => p.1) (branch := br)
      (fst _ _) fun k => ?_
    cases k <;> dsimp only [br] <;> fun_prop
  exact h.of_enc_eq fun p => congrArg encStarDAGNodeFields (by
    rcases p with ⟨k, a, b, op, q⟩
    cases k <;> rfl)

attribute [local irreducible] encRat encUnary encStarDAGNode encPCTLStarDAG

private theorem mkNode_poly {α : Type} {encIn : α ↪ List Bool}
    (k : StarDAGNodeKind) {a b : α → ℕ} {op : α → CompOp} {lam : α → ℚ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hop : ComputableInPolyTime op encIn encCompOp)
    (hlam : ComputableInPolyTime lam encIn encRat) :
    ComputableInPolyTime (fun x => StarDAGNode.ofFields (k, a x, b x, op x, lam x))
      encIn encStarDAGNode :=
  starDAGNode_ofFields_poly.comp ((const k).prod (ha.prod (hb.prod (hop.prod hlam))))

private theorem elimImpNodeAt_poly :
    ComputableInPolyTime (fun p : List StarDAGNode × ℕ => elimImpNodeAt p.1 p.2)
      (encPair (encList encStarDAGNode) encUnary) encStarDAGNode := by
  let encS := encPair (encList encStarDAGNode) encUnary
  let getNd : List StarDAGNode × ℕ → StarDAGNode := fun p => p.1.getD (p.2 / 2) (.stateAtom 0)
  have hdiv : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => p.2 / 2) encS encUnary := by
    fun_prop
  have hmod : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => p.2 % 2) encS encUnary := by
    fun_prop
  have hnd : ComputableInPolyTime getNd encS encStarDAGNode :=
    listGetDWithInput (fst _ _) hdiv (.stateAtom 0)
  have hf : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields)
      encS encStarDAGNodeFields :=
    starDAGNode_toFields_poly.comp hnd
  have hkind : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields.1)
      encS encStarDAGNodeKind :=
    (fst _ _).comp hf
  have harg1 : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields.2.1)
      encS encUnary :=
    (fst _ _).comp ((snd _ _).comp hf)
  have harg2 : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields.2.2.1)
      encS encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
  have hop : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields.2.2.2.1)
      encS encCompOp :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hlam : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => (getNd p).toFields.2.2.2.2)
      encS encRat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have h2a1 : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => 2 * (getNd p).toFields.2.1 + 1)
      encS encUnary :=
    unary_add' (unary_mul' (.const 2) harg1) (.const 1)
  have h2a2 : ComputableInPolyTime
      (fun p : List StarDAGNode × ℕ => 2 * (getNd p).toFields.2.2.1 + 1) encS encUnary :=
    unary_add' (unary_mul' (.const 2) harg2) (.const 1)
  have h2k : ComputableInPolyTime (fun p : List StarDAGNode × ℕ => 2 * (p.2 / 2)) encS encUnary :=
    unary_mul' (.const 2) hdiv
  let brEven : StarDAGNodeKind → List StarDAGNode × ℕ → StarDAGNode := fun k q =>
    let f := (getNd q).toFields
    match k with
    | .stateImp => StarDAGNode.ofFields (.stateNeg, 2 * f.2.1 + 1, 0, .ge, 0)
    | .pathImp => StarDAGNode.ofFields (.pathNeg, 2 * f.2.1 + 1, 0, .ge, 0)
    | _ => StarDAGNode.ofFields (.stateAtom, 0, 0, .ge, 0)
  let brOdd : StarDAGNodeKind → List StarDAGNode × ℕ → StarDAGNode := fun k q =>
    let f := (getNd q).toFields
    let kIdx := q.2 / 2
    match k with
    | .stateAtom => StarDAGNode.ofFields (.stateAtom, f.2.1, 0, .ge, 0)
    | .stateNeg => StarDAGNode.ofFields (.stateNeg, 2 * f.2.1 + 1, 0, .ge, 0)
    | .stateAnd =>
        StarDAGNode.ofFields (.stateAnd, 2 * f.2.1 + 1, 2 * f.2.2.1 + 1, .ge, 0)
    | .stateOr =>
        StarDAGNode.ofFields (.stateOr, 2 * f.2.1 + 1, 2 * f.2.2.1 + 1, .ge, 0)
    | .stateImp =>
        StarDAGNode.ofFields (.stateOr, 2 * kIdx, 2 * f.2.2.1 + 1, .ge, 0)
    | .stateProb =>
        StarDAGNode.ofFields (.stateProb, 2 * f.2.1 + 1, 0, f.2.2.2.1, f.2.2.2.2)
    | .pathOfState => StarDAGNode.ofFields (.pathOfState, 2 * f.2.1 + 1, 0, .ge, 0)
    | .pathNeg => StarDAGNode.ofFields (.pathNeg, 2 * f.2.1 + 1, 0, .ge, 0)
    | .pathAnd =>
        StarDAGNode.ofFields (.pathAnd, 2 * f.2.1 + 1, 2 * f.2.2.1 + 1, .ge, 0)
    | .pathOr =>
        StarDAGNode.ofFields (.pathOr, 2 * f.2.1 + 1, 2 * f.2.2.1 + 1, .ge, 0)
    | .pathImp =>
        StarDAGNode.ofFields (.pathOr, 2 * kIdx, 2 * f.2.2.1 + 1, .ge, 0)
    | .pathNext => StarDAGNode.ofFields (.pathNext, 2 * f.2.1 + 1, 0, .ge, 0)
    | .pathEventually => StarDAGNode.ofFields (.pathEventually, 2 * f.2.1 + 1, 0, .ge, 0)
    | .pathAlways => StarDAGNode.ofFields (.pathAlways, 2 * f.2.1 + 1, 0, .ge, 0)
  have hEven : ComputableInPolyTime
      (fun p : List StarDAGNode × ℕ => brEven (getNd p).toFields.1 p) encS encStarDAGNode := by
    refine finite_cases (input := encS) (output := encStarDAGNode)
      (tag := fun p : List StarDAGNode × ℕ => (getNd p).toFields.1) (branch := brEven)
      hkind fun k => ?_
    cases k <;> dsimp only [brEven]
    all_goals first
      | exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
      | exact mkNode_poly _ (.const 0) (.const 0) (.const CompOp.ge) (.const 0)
  have hOdd : ComputableInPolyTime
      (fun p : List StarDAGNode × ℕ => brOdd (getNd p).toFields.1 p) encS encStarDAGNode := by
    refine finite_cases (input := encS) (output := encStarDAGNode)
      (tag := fun p : List StarDAGNode × ℕ => (getNd p).toFields.1) (branch := brOdd)
      hkind fun k => ?_
    cases k <;> dsimp only [brOdd]
    · exact mkNode_poly _ harg1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2k h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) hop hlam
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2k h2a2 (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
    · exact mkNode_poly _ h2a1 (.const 0) (.const CompOp.ge) (.const 0)
  have hstep := (unary_eq' hmod (.const 0)).ite hEven hOdd
  exact hstep.of_enc_eq fun p => congrArg encStarDAGNode (by
    by_cases hm : p.2 % 2 = 0
    · rw [elimImpNodeAt_of_even p.1 hm]
      simp only [hm, decide_true, ↓reduceIte, brEven, getNd]
      cases p.1.getD (p.2 / 2) (.stateAtom 0) <;> rfl
    · rw [elimImpNodeAt_of_odd p.1 hm]
      simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, brOdd, getNd]
      cases p.1.getD (p.2 / 2) (.stateAtom 0) <;> rfl)

/-- Forward DAG translation `PCTL*(◇,□) → rPCTL*` is computable in polynomial time. -/
theorem pctlStarElimImpDAG_computableInPolyTime :
    ComputableInPolyTime pctlStarElimImpDAG encPCTLStarDAG encPCTLStarDAG := by
  have hnodes := encPCTLStarDAG_nodes_polyTime .id'
  have hroot := encPCTLStarDAG_root_polyTime .id'
  have houtNodes : ComputableInPolyTime
      (fun D : PCTLStarDAG => (List.range (2 * D.nodes.length)).map (elimImpNodeAt D.nodes))
      encPCTLStarDAG (encList encStarDAGNode) :=
    mapWithInput (unary_range' (by fun_prop))
      (elimImpNodeAt_poly.comp ((hnodes.comp (fst _ _)).prod (snd _ _)))
  exact encPCTLStarDAG_mk_polyTime houtNodes (by fun_prop)

private theorem backNodeAt_poly :
    ComputableInPolyTime (fun p : (ℕ × List StarDAGNode) × ℕ => backNodeAt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encStarDAGNode)) encUnary) encStarDAGNode := by
  let encS := encPair (encPair encUnary (encList encStarDAGNode)) encUnary
  let T := (ℕ × List StarDAGNode) × ℕ
  have hp0 : ComputableInPolyTime (fun p : T => p.1.1) encS encUnary :=
    (fst _ _).comp (fst _ _)
  have hlist : ComputableInPolyTime (fun p : T => p.1.2) encS (encList encStarDAGNode) :=
    (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun p : T => p.2) encS encUnary := snd _ _
  have hsub : ComputableInPolyTime (fun p : T => p.2 - 4) encS encUnary :=
    unary_sub' hidx (.const 4)
  have hk : ComputableInPolyTime (fun p : T => (p.2 - 4) / 10) encS encUnary :=
    unary_div' hsub (.const 10)
  have hoff : ComputableInPolyTime (fun p : T => (p.2 - 4) % 10) encS encUnary :=
    unary_mod' hsub (.const 10)
  have hb : ComputableInPolyTime (fun p : T => 4 + 10 * ((p.2 - 4) / 10)) encS encUnary :=
    unary_add' (.const 4) (unary_mul' (.const 10) hk)
  let getNd : T → StarDAGNode := fun p => p.1.2.getD ((p.2 - 4) / 10) (.stateAtom 0)
  have hnd : ComputableInPolyTime getNd encS encStarDAGNode :=
    listGetDWithInput hlist hk (.stateAtom 0)
  have hf : ComputableInPolyTime (fun p : T => (getNd p).toFields) encS encStarDAGNodeFields :=
    starDAGNode_toFields_poly.comp hnd
  have hkind : ComputableInPolyTime (fun p : T => (getNd p).toFields.1) encS encStarDAGNodeKind :=
    (fst _ _).comp hf
  have harg1 : ComputableInPolyTime (fun p : T => (getNd p).toFields.2.1) encS encUnary :=
    (fst _ _).comp ((snd _ _).comp hf)
  have harg2 : ComputableInPolyTime (fun p : T => (getNd p).toFields.2.2.1) encS encUnary :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hf))
  have hop : ComputableInPolyTime (fun p : T => (getNd p).toFields.2.2.2.1) encS encCompOp :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hlam : ComputableInPolyTime (fun p : T => (getNd p).toFields.2.2.2.2) encS encRat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hf)))
  have hsi : ∀ c : ℕ, ComputableInPolyTime
      (fun p : T => 4 + 10 * (getNd p).toFields.2.1 + c) encS encUnary := fun c =>
    unary_add' (unary_add' (.const 4) (unary_mul' (.const 10) harg1)) (.const c)
  have hsj : ∀ c : ℕ, ComputableInPolyTime
      (fun p : T => 4 + 10 * (getNd p).toFields.2.2.1 + c) encS encUnary := fun c =>
    unary_add' (unary_add' (.const 4) (unary_mul' (.const 10) harg2)) (.const c)
  have hsiOff : ComputableInPolyTime
      (fun p : T => 4 + 10 * (getNd p).toFields.2.1 + (p.2 - 4) % 10) encS encUnary :=
    unary_add' (unary_add' (.const 4) (unary_mul' (.const 10) harg1)) hoff
  have hsjOff : ComputableInPolyTime
      (fun p : T => 4 + 10 * (getNd p).toFields.2.2.1 + (p.2 - 4) % 10) encS encUnary :=
    unary_add' (unary_add' (.const 4) (unary_mul' (.const 10) harg2)) hoff
  have hbc : ∀ c : ℕ, ComputableInPolyTime
      (fun p : T => 4 + 10 * ((p.2 - 4) / 10) + c) encS encUnary := fun c =>
    unary_add' hb (.const c)
  have hpad : ComputableInPolyTime
      (fun p : T => StarDAGNode.ofFields (.stateAtom, p.1.1, 0, .ge, 0)) encS encStarDAGNode :=
    mkNode_poly .stateAtom hp0 (.const 0) (.const CompOp.ge) (.const 0)
  have hge6 : ComputableInPolyTime (fun p : T => decide (6 ≤ (p.2 - 4) % 10)) encS encBool :=
    unary_le' (.const 6) hoff
  have hoffEq : ∀ c : ℕ, ComputableInPolyTime
      (fun p : T => decide ((p.2 - 4) % 10 = c)) encS encBool := fun c =>
    unary_eq' hoff (.const c)
  let byOff (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : T → StarDAGNode) (q : T) : StarDAGNode :=
    let o := (q.2 - 4) % 10
    if decide (o = 0) = true then f0 q
    else if decide (o = 1) = true then f1 q
    else if decide (o = 2) = true then f2 q
    else if decide (o = 3) = true then f3 q
    else if decide (o = 4) = true then f4 q
    else if decide (o = 5) = true then f5 q
    else if decide (o = 6) = true then f6 q
    else if decide (o = 7) = true then f7 q
    else if decide (o = 8) = true then f8 q
    else f9 q
  have hbyOff : ∀ {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : T → StarDAGNode},
      ComputableInPolyTime f0 encS encStarDAGNode →
      ComputableInPolyTime f1 encS encStarDAGNode →
      ComputableInPolyTime f2 encS encStarDAGNode →
      ComputableInPolyTime f3 encS encStarDAGNode →
      ComputableInPolyTime f4 encS encStarDAGNode →
      ComputableInPolyTime f5 encS encStarDAGNode →
      ComputableInPolyTime f6 encS encStarDAGNode →
      ComputableInPolyTime f7 encS encStarDAGNode →
      ComputableInPolyTime f8 encS encStarDAGNode →
      ComputableInPolyTime f9 encS encStarDAGNode →
      ComputableInPolyTime (byOff f0 f1 f2 f3 f4 f5 f6 f7 f8 f9) encS encStarDAGNode :=
    fun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      (hoffEq 0).ite h0 ((hoffEq 1).ite h1 ((hoffEq 2).ite h2 ((hoffEq 3).ite h3
        ((hoffEq 4).ite h4 ((hoffEq 5).ite h5 ((hoffEq 6).ite h6 ((hoffEq 7).ite h7
          ((hoffEq 8).ite h8 h9))))))))
  let branch : StarDAGNodeKind → T → StarDAGNode := fun k q =>
    let f := (getNd q).toFields
    let b := 4 + 10 * ((q.2 - 4) / 10)
    let o := (q.2 - 4) % 10
    let i := f.2.1
    let j := f.2.2.1
    let op := f.2.2.2.1
    let lam := f.2.2.2.2
    let p0 := q.1.1
    let pad := StarDAGNode.ofFields (.stateAtom, p0, 0, .ge, 0)
    match k with
    | .stateAtom =>
        if decide (6 ≤ o) = true then StarDAGNode.ofFields (.stateAtom, i, 0, .ge, 0) else pad
    | .stateNeg =>
        if decide (6 ≤ o) = true then StarDAGNode.ofFields (.stateNeg, 4 + 10 * i + 6, 0, .ge, 0)
        else pad
    | .stateAnd =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.stateAnd, 4 + 10 * i + o, 4 + 10 * j + o, .ge, 0)
        else pad
    | .stateOr =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.stateOr, 4 + 10 * i + o, 4 + 10 * j + o, .ge, 0)
        else pad
    | .stateImp =>
        byOff
          (fun _ => StarDAGNode.ofFields (.stateImp, 4 + 10 * i + 6, 4 + 10 * j + 6, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateImp, 4 + 10 * i + 7, 4 + 10 * j + 7, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateImp, 4 + 10 * i + 8, 4 + 10 * j + 8, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateImp, 4 + 10 * i + 9, 4 + 10 * j + 9, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateAnd, b + 0, b + 1, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateAnd, b + 2, b + 3, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateAnd, b + 4, b + 5, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 6, 4 + 10 * j + 7, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 6, 4 + 10 * j + 8, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 6, 4 + 10 * j + 9, .ge, 0)) q
    | .stateProb =>
        byOff
          (fun _ => StarDAGNode.ofFields (.stateProb, 4 + 10 * i + 6, 0, op, lam))
          (fun _ => StarDAGNode.ofFields (.stateProb, 4 + 10 * i + 7, 0, op, lam))
          (fun _ => StarDAGNode.ofFields (.stateProb, 4 + 10 * i + 8, 0, op, lam))
          (fun _ => StarDAGNode.ofFields (.stateProb, 4 + 10 * i + 9, 0, op, lam))
          (fun _ => pad) (fun _ => pad)
          (fun _ => StarDAGNode.ofFields (.stateProb, 4 + 10 * i + 6, 0, op, lam))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 0, b + 1, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 7, b + 2, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.stateOr, b + 8, b + 3, .ge, 0)) q
    | .pathOfState =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.pathOfState, 4 + 10 * i + o, 0, .ge, 0)
        else pad
    | .pathNeg =>
        if decide (6 ≤ o) = true then StarDAGNode.ofFields (.pathNeg, 4 + 10 * i + 6, 0, .ge, 0)
        else pad
    | .pathAnd =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.pathAnd, 4 + 10 * i + o, 4 + 10 * j + o, .ge, 0)
        else pad
    | .pathOr =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.pathOr, 4 + 10 * i + o, 4 + 10 * j + o, .ge, 0)
        else pad
    | .pathImp =>
        byOff
          (fun _ => StarDAGNode.ofFields (.pathImp, 4 + 10 * i + 6, 4 + 10 * j + 6, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathImp, 4 + 10 * i + 7, 4 + 10 * j + 7, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathImp, 4 + 10 * i + 8, 4 + 10 * j + 8, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathImp, 4 + 10 * i + 9, 4 + 10 * j + 9, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathAnd, b + 0, b + 1, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathAnd, b + 2, b + 3, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathAnd, b + 4, b + 5, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathOr, b + 6, 4 + 10 * j + 7, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathOr, b + 6, 4 + 10 * j + 8, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathOr, b + 6, 4 + 10 * j + 9, .ge, 0)) q
    | .pathNext =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.pathNext, 4 + 10 * i + o, 0, .ge, 0)
        else pad
    | .pathEventually =>
        if decide (6 ≤ o) = true then
          StarDAGNode.ofFields (.pathEventually, 4 + 10 * i + o, 0, .ge, 0)
        else pad
    | .pathAlways =>
        byOff
          (fun _ => StarDAGNode.ofFields (.pathAlways, 4 + 10 * i + 7, 0, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathEventually, 4 + 10 * i + 8, 0, .ge, 0))
          (fun _ => pad) (fun _ => pad) (fun _ => pad) (fun _ => pad)
          (fun _ => StarDAGNode.ofFields (.pathAlways, 4 + 10 * i + 6, 0, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathEventually, b + 0, 0, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathAlways, b + 1, 0, .ge, 0))
          (fun _ => StarDAGNode.ofFields (.pathEventually, 4 + 10 * i + 9, 0, .ge, 0)) q
  have hfin : ComputableInPolyTime (fun p : T => branch (getNd p).toFields.1 p)
      encS encStarDAGNode := by
    refine finite_cases (input := encS) (output := encStarDAGNode)
      (tag := fun p : T => (getNd p).toFields.1) (branch := branch) hkind fun k => ?_
    cases k <;> dsimp only [branch]
    · exact hge6.ite (mkNode_poly .stateAtom harg1 (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .stateNeg (hsi 6) (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .stateAnd hsiOff hsjOff (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .stateOr hsiOff hsjOff (.const CompOp.ge) (.const 0)) hpad
    · exact hbyOff
        (mkNode_poly .stateImp (hsi 6) (hsj 6) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateImp (hsi 7) (hsj 7) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateImp (hsi 8) (hsj 8) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateImp (hsi 9) (hsj 9) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateAnd (hbc 0) (hbc 1) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateAnd (hbc 2) (hbc 3) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateAnd (hbc 4) (hbc 5) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateOr (hbc 6) (hsj 7) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateOr (hbc 6) (hsj 8) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateOr (hbc 6) (hsj 9) (.const CompOp.ge) (.const 0))
    · exact hbyOff
        (mkNode_poly .stateProb (hsi 6) (.const 0) hop hlam)
        (mkNode_poly .stateProb (hsi 7) (.const 0) hop hlam)
        (mkNode_poly .stateProb (hsi 8) (.const 0) hop hlam)
        (mkNode_poly .stateProb (hsi 9) (.const 0) hop hlam)
        hpad hpad
        (mkNode_poly .stateProb (hsi 6) (.const 0) hop hlam)
        (mkNode_poly .stateOr (hbc 0) (hbc 1) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateOr (hbc 7) (hbc 2) (.const CompOp.ge) (.const 0))
        (mkNode_poly .stateOr (hbc 8) (hbc 3) (.const CompOp.ge) (.const 0))
    · exact hge6.ite (mkNode_poly .pathOfState hsiOff (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .pathNeg (hsi 6) (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .pathAnd hsiOff hsjOff (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite (mkNode_poly .pathOr hsiOff hsjOff (.const CompOp.ge) (.const 0)) hpad
    · exact hbyOff
        (mkNode_poly .pathImp (hsi 6) (hsj 6) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathImp (hsi 7) (hsj 7) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathImp (hsi 8) (hsj 8) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathImp (hsi 9) (hsj 9) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathAnd (hbc 0) (hbc 1) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathAnd (hbc 2) (hbc 3) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathAnd (hbc 4) (hbc 5) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathOr (hbc 6) (hsj 7) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathOr (hbc 6) (hsj 8) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathOr (hbc 6) (hsj 9) (.const CompOp.ge) (.const 0))
    · exact hge6.ite (mkNode_poly .pathNext hsiOff (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hge6.ite
        (mkNode_poly .pathEventually hsiOff (.const 0) (.const CompOp.ge) (.const 0)) hpad
    · exact hbyOff
        (mkNode_poly .pathAlways (hsi 7) (.const 0) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathEventually (hsi 8) (.const 0) (.const CompOp.ge) (.const 0))
        hpad hpad hpad hpad
        (mkNode_poly .pathAlways (hsi 6) (.const 0) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathEventually (hbc 0) (.const 0) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathAlways (hbc 1) (.const 0) (.const CompOp.ge) (.const 0))
        (mkNode_poly .pathEventually (hsi 9) (.const 0) (.const CompOp.ge) (.const 0))
  have hall :=
    (unary_eq' hidx (.const 0)).ite hpad
      ((unary_eq' hidx (.const 1)).ite (.const (.stateNeg 0))
        ((unary_eq' hidx (.const 2)).ite (.const (.stateOr 0 1))
          ((unary_eq' hidx (.const 3)).ite (.const (.pathOfState 2)) hfin)))
  exact hall.of_enc_eq fun p => congrArg encStarDAGNode (by
    rcases p with ⟨⟨p0, nodes⟩, idx⟩
    match idx with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | idx + 4 =>
      have hne0 : idx + 4 ≠ 0 := by omega
      have hne1 : idx + 4 ≠ 1 := by omega
      have hne2 : idx + 4 ≠ 2 := by omega
      have hne3 : idx + 4 ≠ 3 := by omega
      rw [backNodeAt_add_four]
      simp only [hne0, hne1, hne2, hne3, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hm : idx % 10 < 10 := Nat.mod_lt _ (by omega)
      have hsub4 : idx + 4 - 4 = idx := by omega
      simp only [branch, byOff, getNd, hsub4]
      set r := idx % 10
      cases nodes.getD (idx / 10) (.stateAtom 0) <;>
        interval_cases r <;> rfl)

/-- Backward DAG translation `rPCTL* → PCTL*(◇,□)` is computable in polynomial time. -/
theorem rpctlStarToPCTLStarDAG_computableInPolyTime :
    ComputableInPolyTime
      (fun p : (ℕ × RPCTLStarDAG) × TruthVal => rpctlStarToPCTLStarDAG p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPCTLStarDAG) encTruthVal) encPCTLStarDAG := by
  let encS := encPair (encPair encUnary encPCTLStarDAG) encTruthVal
  have hp0 : ComputableInPolyTime (fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.1.1)
      encS encUnary :=
    (fst _ _).comp (fst _ _)
  have hD : ComputableInPolyTime (fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.1.2)
      encS encPCTLStarDAG :=
    (snd _ _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.2)
      encS encTruthVal :=
    snd _ _
  have hnodes : ComputableInPolyTime (fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.1.2.nodes)
      encS (encList encStarDAGNode) :=
    encPCTLStarDAG_nodes_polyTime hD
  have hroot : ComputableInPolyTime (fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.1.2.root)
      encS encUnary :=
    encPCTLStarDAG_root_polyTime hD
  have houtNodes : ComputableInPolyTime
      (fun p : (ℕ × RPCTLStarDAG) × TruthVal =>
        (List.range (4 + 10 * p.1.2.nodes.length)).map (backNodeAt p.1.1 p.1.2.nodes))
      encS (encList encStarDAGNode) :=
    mapWithInput (unary_range' (by fun_prop))
      (backNodeAt_poly.comp (((hp0.comp (fst _ _)).prod (hnodes.comp (fst _ _))).prod (snd _ _)))
  have houtRoot : ComputableInPolyTime
      (fun p : (ℕ × RPCTLStarDAG) × TruthVal => backSlot p.1.2.root p.2) encS encUnary := by
    refine finite_cases (input := encS) (output := encUnary)
      (tag := fun p : (ℕ × RPCTLStarDAG) × TruthVal => p.2)
      (branch := fun t (p : (ℕ × RPCTLStarDAG) × TruthVal) => backSlot p.1.2.root t)
      ht fun t => ?_
    cases t <;> simp only [backSlot_v0000, backSlot_v0001, backSlot_v0011, backSlot_v0111,
      backSlot_v1111] <;> fun_prop
  exact encPCTLStarDAG_mk_polyTime houtNodes houtRoot

end PolyTimeTranslations

/-! ### Theorem 2: Full Statement (Semantic Expressiveness + PolyTime Translations) -/

/-- **Theorem 2** (`thm:rpctlstarexpressiveness`, `main.tex:587-590`):
`rPCTL*` is as expressive as `PCTL*(◇,□)`, and both translations (`PCTL*(◇,□) → rPCTL*` and
`rPCTL* → PCTL*(◇,□)`) on subformula-shared formula DAGs are computable in polynomial time. -/
theorem theorem2_rpctlStar_expressiveness_polyTime :
    ComputableInPolyTime pctlStarElimImpDAG encPCTLStarDAG encPCTLStarDAG ∧
    ComputableInPolyTime
      (fun p : (ℕ × RPCTLStarDAG) × TruthVal => rpctlStarToPCTLStarDAG p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encPCTLStarDAG) encTruthVal) encPCTLStarDAG ∧
    (∀ {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
      {numAP : ℕ} (D : PCTLStarDAG), D.Valid numAP → ∀ (M : DTMC S ℕ) (s : S),
        D.toFormula.Sat M s ↔ (pctlStarElimImpDAG D).toFormula.rEval M s = TruthVal.v1111) ∧
    (∀ {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
      {numAP : ℕ} (p₀ : ℕ) (D : RPCTLStarDAG), D.Valid numAP →
        ∀ (t : TruthVal) (M : DTMC S ℕ) (s : S),
          t ≤ D.toFormula.rEval M s ↔ (rpctlStarToPCTLStarDAG p₀ D t).toFormula.Sat M s) :=
  ⟨pctlStarElimImpDAG_computableInPolyTime,
   rpctlStarToPCTLStarDAG_computableInPolyTime,
   fun D hD M s => pctlStarElimImpDAG_sem D hD M s,
   fun p₀ D hD t M s => rpctlStarToPCTLStarDAG_sem p₀ D hD t M s⟩

end Papers.arxiv_2306_05806
