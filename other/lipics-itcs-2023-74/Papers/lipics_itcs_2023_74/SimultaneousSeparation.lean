module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ikenmeyer, Balagopal Komarath, and
   Nitin Saurabh, "Karchmer-Wigderson Games for Hazard-Free Computation", lipics-itcs-2023-74,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.74. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_74.AltDepthTwoBase
import Mathlib.Tactic.FinCases

/-!
# Simultaneous Optimality Separation Witness (`k = 0`) for Theorem 34

This module gives an explicit witness showing that Theorem 34 cannot be sharpened to attain
`depth(f)` and `size(f)` simultaneously in a single De Morgan formula even at `k = 0`:
on `5` variables, `f5Witness x = x₀ ∧ (x₁ ∨ (x₂ ∧ (x₃ ∨ x₄)))` satisfies `depth(f) ≤ 3`
and `size(f) ≤ 5`, yet no single De Morgan formula computes `f5Witness` with both
`deMorganDepth F ≤ 3` and `deMorganLeafCount F ≤ 5`.
-/

public section

namespace Papers.lipics_itcs_2023_74

open Cslib Cslib.Circuits

/-- Witness function `f5(x₀, x₁, x₂, x₃, x₄) = x₀ ∧ (x₁ ∨ (x₂ ∧ (x₃ ∨ x₄)))` separating
`depth(f)` and `size(f)` simultaneously (relevant to Theorem 34 at `k = 0`). -/
@[expose] public def f5Witness (x : BitString 5) : Bool :=
  x 0 && (x 1 || (x 2 && (x 3 || x 4)))

private theorem f5Witness_depth_le_3 : deMorganFormulaDepth f5Witness ≤ 3 := by
  let F : Formula Boolean.signature 5 :=
    ((Formula.input 0).and (Formula.input 1)).or
      (((Formula.input 0).and (Formula.input 2)).and ((Formula.input 3).or (Formula.input 4)))
  have hcomp : F.Computes Boolean.interpretation f5Witness := fun x => by
    simp only [F, f5Witness, Formula.eval_or, Formula.eval_and, Formula.eval_input]
    revert x
    decide
  exact (deMorganFormulaDepth_le hcomp).trans (by decide)

private theorem f5Witness_size_le_5 : deMorganFormulaSize f5Witness ≤ 5 := by
  let F : Formula Boolean.signature 5 :=
    (Formula.input 0).and ((Formula.input 1).or
      ((Formula.input 2).and ((Formula.input 3).or (Formula.input 4))))
  have hcomp : F.Computes Boolean.interpretation f5Witness := fun x => by
    simp only [F, f5Witness, Formula.eval_or, Formula.eval_and, Formula.eval_input]
  exact (deMorganFormulaSize_le hcomp).trans (by decide)

private inductive IsNNF {m : ℕ} : Formula Boolean.signature m → Prop
  | input (i : Fin m) : IsNNF (Formula.input i)
  | notInput (i : Fin m) : IsNNF (Formula.input i).not
  | const (c : Bool) : IsNNF (Formula.const c)
  | and {F G : Formula Boolean.signature m} : IsNNF F → IsNNF G → IsNNF (F.and G)
  | or {F G : Formula Boolean.signature m} : IsNNF F → IsNNF G → IsNNF (F.or G)

private theorem isNNF_pushNot {m : ℕ} (F : Formula Boolean.signature m) (b : Bool) :
    IsNNF (pushNot F b) := by
  induction F generalizing b with
  | input i =>
    cases b
    · exact IsNNF.input i
    · exact IsNNF.notInput i
  | gate op args ih =>
    cases op with
    | const c => exact IsNNF.const _
    | not => exact ih 0 (!b)
    | and =>
      cases b
      · exact IsNNF.and (ih 0 false) (ih 1 false)
      · exact IsNNF.or (ih 0 true) (ih 1 true)
    | or =>
      cases b
      · exact IsNNF.or (ih 0 false) (ih 1 false)
      · exact IsNNF.and (ih 0 true) (ih 1 true)

private theorem eval_bool_pushNot {m : ℕ} (F : Formula Boolean.signature m) (b : Bool)
    (x : BitString m) :
    (pushNot F b).eval Boolean.interpretation x =
      xor (F.eval Boolean.interpretation x) b := by
  induction F generalizing b with
  | input i =>
    cases b
    · rw [pushNot_input_false, Formula.eval_input, Bool.xor_false]
    · rw [pushNot_input_true, Formula.eval_not, Formula.eval_input, Bool.xor_true]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [pushNot_gate_const, Formula.eval_const, Formula.eval_gate]
      cases c <;> cases b <;> rfl
    | not =>
      rw [pushNot_gate_not, ih 0 (!b)]
      have hev : (Formula.gate Boolean.Op.not args).eval Boolean.interpretation x =
          !(args 0).eval Boolean.interpretation x := by
        simp [Formula.eval_gate, Boolean.interpretation]
      rw [hev]
      cases b <;> cases (args 0).eval Boolean.interpretation x <;> rfl
    | and =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      have hev : (Formula.gate Boolean.Op.and args).eval Boolean.interpretation x =
          ((args 0).eval Boolean.interpretation x && (args 1).eval Boolean.interpretation x) := by
        simp [Formula.eval_gate, Boolean.interpretation]
      rw [hev]
      cases b
      · rw [pushNot_gate_and_false, Formula.eval_and, h0, h1]
        cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl
      · rw [pushNot_gate_and_true, Formula.eval_or, h0, h1]
        cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl
    | or =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      have hev : (Formula.gate Boolean.Op.or args).eval Boolean.interpretation x =
          ((args 0).eval Boolean.interpretation x || (args 1).eval Boolean.interpretation x) := by
        simp [Formula.eval_gate, Boolean.interpretation]
      rw [hev]
      cases b
      · rw [pushNot_gate_or_false, Formula.eval_or, h0, h1]
        cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl
      · rw [pushNot_gate_or_true, Formula.eval_and, h0, h1]
        cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl

private theorem deMorganLeafCount_pushNot {m : ℕ} (F : Formula Boolean.signature m) (b : Bool) :
    deMorganLeafCount (pushNot F b) = deMorganLeafCount F := by
  induction F generalizing b with
  | input i =>
    cases b
    · rw [pushNot_input_false]
    · rw [pushNot_input_true, deMorganLeafCount_not]
  | gate op args ih =>
    cases op with
    | const c => rw [pushNot_gate_const, deMorganLeafCount_const, deMorganLeafCount_gate_const]
    | not => rw [pushNot_gate_not, ih 0 (!b), deMorganLeafCount_gate_not]
    | and =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [deMorganLeafCount_gate_and]
      cases b
      · rw [pushNot_gate_and_false, deMorganLeafCount_and, h0, h1]
      · rw [pushNot_gate_and_true, deMorganLeafCount_or, h0, h1]
    | or =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [deMorganLeafCount_gate_or]
      cases b
      · rw [pushNot_gate_or_false, deMorganLeafCount_or, h0, h1]
      · rw [pushNot_gate_or_true, deMorganLeafCount_and, h0, h1]

private theorem deMorganDepth_pushNot_le {m : ℕ} (F : Formula Boolean.signature m) (b : Bool) :
    deMorganDepth (pushNot F b) ≤ deMorganDepth F := by
  induction F generalizing b with
  | input i =>
    cases b
    · rw [pushNot_input_false]
    · rw [pushNot_input_true, deMorganDepth_not]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [pushNot_gate_const, deMorganDepth_const, deMorganDepth_gate_const]
    | not =>
      rw [pushNot_gate_not, deMorganDepth_gate_not]
      exact ih 0 (!b)
    | and =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [deMorganDepth_gate_and]
      cases b
      · rw [pushNot_gate_and_false, deMorganDepth_and]
        omega
      · rw [pushNot_gate_and_true, deMorganDepth_or]
        omega
    | or =>
      have h0 := ih 0 b
      have h1 := ih 1 b
      rw [deMorganDepth_gate_or]
      cases b
      · rw [pushNot_gate_or_false, deMorganDepth_or]
        omega
      · rw [pushNot_gate_or_true, deMorganDepth_and]
        omega

private def varsOf {m : ℕ} : Formula Boolean.signature m → Finset (Fin m)
  | .input i => {i}
  | .gate op args =>
    match op with
    | .const _ => ∅
    | .not => varsOf (args 0)
    | .and => varsOf (args 0) ∪ varsOf (args 1)
    | .or => varsOf (args 0) ∪ varsOf (args 1)

private theorem card_varsOf_le {m : ℕ} (F : Formula Boolean.signature m) :
    (varsOf F).card ≤ deMorganLeafCount F := by
  induction F with
  | input i => simp [varsOf]
  | gate op args ih =>
    cases op with
    | const c =>
      have hlc : deMorganLeafCount (Formula.gate (Boolean.Op.const c) args) = 1 := rfl
      rw [hlc]
      simp [varsOf]
    | not =>
      have hlc : deMorganLeafCount (Formula.gate Boolean.Op.not args) =
          deMorganLeafCount (args 0) := rfl
      rw [hlc]
      simpa [varsOf] using ih 0
    | and =>
      have hlc : deMorganLeafCount (Formula.gate Boolean.Op.and args) =
          deMorganLeafCount (args 0) + deMorganLeafCount (args 1) := rfl
      rw [hlc]
      have h0 := ih 0
      have h1 := ih 1
      have hu := Finset.card_union_le (varsOf (args 0)) (varsOf (args 1))
      simpa [varsOf] using hu.trans (Nat.add_le_add h0 h1)
    | or =>
      have hlc : deMorganLeafCount (Formula.gate Boolean.Op.or args) =
          deMorganLeafCount (args 0) + deMorganLeafCount (args 1) := rfl
      rw [hlc]
      have h0 := ih 0
      have h1 := ih 1
      have hu := Finset.card_union_le (varsOf (args 0)) (varsOf (args 1))
      simpa [varsOf] using hu.trans (Nat.add_le_add h0 h1)

private theorem eval_eq_of_eqOn_varsOf {m : ℕ} (F : Formula Boolean.signature m)
    {x y : BitString m} (hxy : ∀ i ∈ varsOf F, x i = y i) :
    F.eval Boolean.interpretation x = F.eval Boolean.interpretation y := by
  induction F with
  | input i => exact hxy i (by simp [varsOf])
  | gate op args ih =>
    cases op with
    | const c => rfl
    | not =>
      simp only [Formula.eval_gate, Boolean.interpretation]
      congr 1
      exact ih 0 (fun i hi => hxy i (by simpa [varsOf] using hi))
    | and =>
      have h0 := ih 0 (fun i hi => hxy i (Finset.mem_union_left _ hi))
      have h1 := ih 1 (fun i hi => hxy i (Finset.mem_union_right _ hi))
      simp [Formula.eval_gate, Boolean.interpretation, h0, h1]
    | or =>
      have h0 := ih 0 (fun i hi => hxy i (Finset.mem_union_left _ hi))
      have h1 := ih 1 (fun i hi => hxy i (Finset.mem_union_right _ hi))
      simp [Formula.eval_gate, Boolean.interpretation, h0, h1]

private theorem varsOf_f5_univ {F : Formula Boolean.signature 5}
    (hF : F.Computes Boolean.interpretation f5Witness) : varsOf F = Finset.univ := by
  ext i
  refine ⟨fun _ => Finset.mem_univ i, fun _ => ?_⟩
  by_contra hni
  have hflip : ∃ x : BitString 5, f5Witness x ≠ f5Witness (Function.update x i (!(x i))) := by
    fin_cases i
    · exact ⟨![false, true, false, false, false], by decide⟩
    · exact ⟨![true, false, false, false, false], by decide⟩
    · exact ⟨![true, false, false, true, false], by decide⟩
    · exact ⟨![true, false, true, false, false], by decide⟩
    · exact ⟨![true, false, true, false, false], by decide⟩
  obtain ⟨x, hne⟩ := hflip
  have heq : F.eval Boolean.interpretation x =
      F.eval Boolean.interpretation (Function.update x i (!(x i))) :=
    eval_eq_of_eqOn_varsOf F fun j hj => by
      have hji : j ≠ i := fun h => hni (h ▸ hj)
      simp [Function.update_of_ne hji]
  rw [hF x, hF (Function.update x i (!(x i)))] at heq
  exact hne heq

private def mix5 (S : Finset (Fin 5)) (v₁ v₂ : BitString 5) : BitString 5 :=
  fun i => if i ∈ S then v₁ i else v₂ i

private theorem eval_bool_mix5 {F G : Formula Boolean.signature 5}
    (hdisj : Disjoint (varsOf F) (varsOf G)) (v₁ v₂ : BitString 5) :
    F.eval Boolean.interpretation (mix5 (varsOf F) v₁ v₂) = F.eval Boolean.interpretation v₁ ∧
    G.eval Boolean.interpretation (mix5 (varsOf F) v₁ v₂) = G.eval Boolean.interpretation v₂ := by
  refine ⟨eval_eq_of_eqOn_varsOf F fun i hi => by simp [mix5, hi],
    eval_eq_of_eqOn_varsOf G fun i hi => ?_⟩
  have hni : i ∉ varsOf F := Finset.disjoint_right.mp hdisj hi
  simp [mix5, hni]

private def f5B (a0 a1 a2 a3 a4 : Bool) : Bool :=
  a0 && (a1 || (a2 && (a3 || a4)))

private def mixF5B (b0 b1 b2 b3 b4 : Bool)
    (v₁ v₂ : Bool × Bool × Bool × Bool × Bool) : Bool :=
  f5B (if b0 then v₁.1 else v₂.1) (if b1 then v₁.2.1 else v₂.2.1)
    (if b2 then v₁.2.2.1 else v₂.2.2.1) (if b3 then v₁.2.2.2.1 else v₂.2.2.2.1)
    (if b4 then v₁.2.2.2.2 else v₂.2.2.2.2)

private theorem mixF5B_eq (S : Finset (Fin 5)) (u0 u1 u2 u3 u4 w0 w1 w2 w3 w4 : Bool) :
    f5Witness (mix5 S ![u0, u1, u2, u3, u4] ![w0, w1, w2, w3, w4]) =
      mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (u0, u1, u2, u3, u4) (w0, w1, w2, w3, w4) := by
  simp only [f5Witness, mix5, f5B, mixF5B, decide_eq_true_eq]
  rfl

private theorem mem5_or_of_card_pos {S : Finset (Fin 5)} (h : 1 ≤ S.card) :
    (decide ((0 : Fin 5) ∈ S) || decide ((1 : Fin 5) ∈ S) || decide ((2 : Fin 5) ∈ S) ||
      decide ((3 : Fin 5) ∈ S) || decide ((4 : Fin 5) ∈ S)) = true := by
  by_contra hf
  have he : S = ∅ := by
    ext i; fin_cases i <;> simp_all
  rw [he, Finset.card_empty] at h
  omega

private theorem mem5_and_of_card_le_4 {S : Finset (Fin 5)} (h : S.card ≤ 4) :
    (decide ((0 : Fin 5) ∈ S) && decide ((1 : Fin 5) ∈ S) && decide ((2 : Fin 5) ∈ S) &&
      decide ((3 : Fin 5) ∈ S) && decide ((4 : Fin 5) ∈ S)) = false := by
  by_contra ht
  have hu : S = Finset.univ := by
    ext i; fin_cases i <;> simp_all
  rw [hu, Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem f5_and_bool_check : ∀ b0 b1 b2 b3 b4 : Bool,
    (b0 || b1 || b2 || b3 || b4) = true →
    (b0 && b1 && b2 && b3 && b4) = false →
    mixF5B b0 b1 b2 b3 b4 (true, false, true, false, true) (true, true, false, false, false) =
      true →
    mixF5B b0 b1 b2 b3 b4 (true, true, false, false, false) (true, false, true, false, true) =
      true →
    mixF5B b0 b1 b2 b3 b4 (true, false, true, true, false) (true, false, true, false, true) =
      true →
    mixF5B b0 b1 b2 b3 b4 (true, false, true, false, true) (true, false, true, true, false) =
      true →
    ((b0 && !b1 && !b2 && !b3 && !b4) || (!b0 && b1 && b2 && b3 && b4)) = true := by
  decide

private theorem f5_or_bool_check : ∀ b0 b1 b2 b3 b4 : Bool,
    (b0 || b1 || b2 || b3 || b4) = true →
    (b0 && b1 && b2 && b3 && b4) = false →
    (mixF5B b0 b1 b2 b3 b4 (true, false, false, false, false) (false, true, false, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (false, true, false, false, false) (true, false, false, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (false, false, false, true, false) (true, false, true, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (true, false, true, false, false) (false, false, false, true, false) ||
     mixF5B b0 b1 b2 b3 b4 (true, false, false, false, true) (false, false, true, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (false, false, true, false, true) (true, false, false, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (false, false, true, false, false) (true, false, false, false, true) ||
     mixF5B b0 b1 b2 b3 b4 (true, false, false, false, false) (false, false, true, false, true) ||
     mixF5B b0 b1 b2 b3 b4 (false, false, false, false, true) (true, false, true, false, false) ||
     mixF5B b0 b1 b2 b3 b4 (true, false, true, false, false) (false, false, false, false, true)) =
      true := by
  decide

private theorem f5_and_rect_split {S : Finset (Fin 5)}
    (h1 : 1 ≤ S.card) (h4 : S.card ≤ 4)
    (hrect : ∀ v₁ v₂ : BitString 5, f5Witness v₁ = true → f5Witness v₂ = true →
      f5Witness (mix5 S v₁ v₂) = true) :
    S = {0} ∨ S = {1, 2, 3, 4} := by
  have hc := f5_and_bool_check (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
    (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
    (mem5_or_of_card_pos h1) (mem5_and_of_card_le_4 h4)
    (by rw [← mixF5B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF5B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF5B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF5B_eq]; exact hrect _ _ (by decide) (by decide))
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hc
  rcases hc with hL | hR
  · left; ext i; fin_cases i <;> simp_all
  · right; ext i; fin_cases i <;> simp_all

private theorem f5_or_rect_impossible {S : Finset (Fin 5)}
    (h1 : 1 ≤ S.card) (h4 : S.card ≤ 4) :
    ¬ ∀ v₁ v₂ : BitString 5, f5Witness v₁ = false → f5Witness v₂ = false →
      f5Witness (mix5 S v₁ v₂) = false := by
  intro hrect
  have hc := f5_or_bool_check (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S))
    (decide ((2 : Fin 5) ∈ S)) (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
    (mem5_or_of_card_pos h1) (mem5_and_of_card_le_4 h4)
  have hall :
      (mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, false, false, false) (false, true, false, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, true, false, false, false) (true, false, false, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, false, false, true, false) (true, false, true, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, true, false, false) (false, false, false, true, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, false, false, true) (false, false, true, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, false, true, false, true) (true, false, false, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, false, true, false, false) (true, false, false, false, true) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, false, false, false) (false, false, true, false, true) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, false, false, false, true) (true, false, true, false, false) ||
       mixF5B (decide ((0 : Fin 5) ∈ S)) (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, true, false, false) (false, false, false, false, true)) = false := by
    simp only [Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      · rw [← mixF5B_eq]; exact hrect _ _ (by decide) (by decide)
  rw [hall] at hc
  cases hc

private def f4Witness (x : BitString 5) : Bool :=
  x 1 || (x 2 && (x 3 || x 4))

private def f4B (a1 a2 a3 a4 : Bool) : Bool :=
  a1 || (a2 && (a3 || a4))

private def mixF4B (b1 b2 b3 b4 : Bool)
    (v₁ v₂ : Bool × Bool × Bool × Bool) : Bool :=
  f4B (if b1 then v₁.1 else v₂.1) (if b2 then v₁.2.1 else v₂.2.1)
    (if b3 then v₁.2.2.1 else v₂.2.2.1) (if b4 then v₁.2.2.2 else v₂.2.2.2)

private theorem mixF4B_eq (S : Finset (Fin 5)) (u1 u2 u3 u4 w1 w2 w3 w4 : Bool) :
    f4Witness (mix5 S ![true, u1, u2, u3, u4] ![true, w1, w2, w3, w4]) =
      mixF4B (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (u1, u2, u3, u4) (w1, w2, w3, w4) := by
  simp only [f4Witness, mix5, f4B, mixF4B, decide_eq_true_eq]
  rfl

private theorem mem4_or_of_card_pos {S : Finset (Fin 5)} (hsub : S ⊆ {1, 2, 3, 4})
    (h : 1 ≤ S.card) :
    (decide ((1 : Fin 5) ∈ S) || decide ((2 : Fin 5) ∈ S) ||
      decide ((3 : Fin 5) ∈ S) || decide ((4 : Fin 5) ∈ S)) = true := by
  by_contra hf
  have h0 : (0 : Fin 5) ∉ S := fun hmem => by have := hsub hmem; simp at this
  have he : S = ∅ := by
    ext i; fin_cases i <;> simp_all
  rw [he, Finset.card_empty] at h
  omega

private theorem mem4_and_of_card_le_3 {S : Finset (Fin 5)} (h : S.card ≤ 3) :
    (decide ((1 : Fin 5) ∈ S) && decide ((2 : Fin 5) ∈ S) &&
      decide ((3 : Fin 5) ∈ S) && decide ((4 : Fin 5) ∈ S)) = false := by
  by_contra ht
  have hsub : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ S := by
    intro i hi; fin_cases i <;> simp_all
  have hc := Finset.card_le_card hsub
  have hc4 : ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
  omega

private theorem f4_and_bool_check : ∀ b1 b2 b3 b4 : Bool,
    (b1 || b2 || b3 || b4) = true →
    (b1 && b2 && b3 && b4) = false →
    (mixF4B b1 b2 b3 b4 (false, true, false, true) (true, false, false, false) &&
     mixF4B b1 b2 b3 b4 (true, false, false, false) (false, true, false, true) &&
     mixF4B b1 b2 b3 b4 (false, true, true, false) (false, true, false, true) &&
     mixF4B b1 b2 b3 b4 (false, true, false, true) (false, true, true, false)) = false := by
  decide

private theorem f4_or_bool_check : ∀ b1 b2 b3 b4 : Bool,
    (b1 || b2 || b3 || b4) = true →
    (b1 && b2 && b3 && b4) = false →
    mixF4B b1 b2 b3 b4 (false, false, true, false) (false, true, false, false) = false →
    mixF4B b1 b2 b3 b4 (false, true, false, false) (false, false, false, true) = false →
    mixF4B b1 b2 b3 b4 (false, true, false, false) (false, false, true, false) = false →
    mixF4B b1 b2 b3 b4 (false, false, false, true) (false, true, false, false) = false →
    ((b1 && !b2 && !b3 && !b4) || (!b1 && b2 && b3 && b4)) = true := by
  decide

private theorem f4_and_rect_impossible {S : Finset (Fin 5)}
    (hsub : S ⊆ {1, 2, 3, 4}) (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    ¬ ∀ v₁ v₂ : BitString 5, f4Witness v₁ = true → f4Witness v₂ = true →
      f4Witness (mix5 S v₁ v₂) = true := by
  intro hrect
  have hc := f4_and_bool_check (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
    (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
    (mem4_or_of_card_pos hsub h1) (mem4_and_of_card_le_3 h3)
  have hall :
      (mixF4B (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, true, false, true) (true, false, false, false) &&
       mixF4B (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (true, false, false, false) (false, true, false, true) &&
       mixF4B (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, true, true, false) (false, true, false, true) &&
       mixF4B (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
        (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
        (false, true, false, true) (false, true, true, false)) = true := by
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      · rw [← mixF4B_eq]; exact hrect _ _ (by decide) (by decide)
  rw [hall] at hc
  cases hc

private theorem f4_or_rect_split {S : Finset (Fin 5)}
    (hsub : S ⊆ {1, 2, 3, 4}) (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3)
    (hrect : ∀ v₁ v₂ : BitString 5, f4Witness v₁ = false → f4Witness v₂ = false →
      f4Witness (mix5 S v₁ v₂) = false) :
    S = {1} ∨ S = {2, 3, 4} := by
  have hc := f4_or_bool_check (decide ((1 : Fin 5) ∈ S)) (decide ((2 : Fin 5) ∈ S))
    (decide ((3 : Fin 5) ∈ S)) (decide ((4 : Fin 5) ∈ S))
    (mem4_or_of_card_pos hsub h1) (mem4_and_of_card_le_3 h3)
    (by rw [← mixF4B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF4B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF4B_eq]; exact hrect _ _ (by decide) (by decide))
    (by rw [← mixF4B_eq]; exact hrect _ _ (by decide) (by decide))
  have h0 : (0 : Fin 5) ∉ S := fun h => by have := hsub h; simp at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hc
  rcases hc with hL | hR
  · left; ext i; fin_cases i <;> simp_all
  · right; ext i; fin_cases i <;> simp_all

private theorem leaf_split_of_card_eq {F G : Formula Boolean.signature 5}
    (hcard : (varsOf F ∪ varsOf G).card = deMorganLeafCount F + deMorganLeafCount G) :
    Disjoint (varsOf F) (varsOf G) ∧
      (varsOf F).card = deMorganLeafCount F ∧
      (varsOf G).card = deMorganLeafCount G := by
  have hF := card_varsOf_le F
  have hG := card_varsOf_le G
  have hinter := Finset.card_union_add_card_inter (varsOf F) (varsOf G)
  have h0 : (varsOf F ∩ varsOf G).card = 0 := by omega
  exact ⟨Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0), by omega, by omega⟩

private theorem not_depth3_size5_f4 {H : Formula Boolean.signature 5}
    (hnnf : IsNNF H) (hvars : varsOf H = {1, 2, 3, 4}) (hsize : deMorganLeafCount H = 4)
    (hdepth : deMorganDepth H ≤ 2)
    (heval : ∀ x : BitString 5, x 0 = true → H.eval Boolean.interpretation x = f4Witness x) :
    False := by
  cases hnnf with
  | input _ | notInput _ | const _ =>
    simp [deMorganLeafCount_input, deMorganLeafCount_not, deMorganLeafCount_const] at hsize
  | @and H1 H2 _ _ =>
    have hvu : (varsOf H1 ∪ varsOf H2).card = 4 := by
      have hv : varsOf (H1.and H2) = varsOf H1 ∪ varsOf H2 := rfl
      rw [← hv, hvars]; decide
    rw [deMorganLeafCount_and] at hsize
    rcases leaf_split_of_card_eq (hvu.trans hsize.symm) with ⟨hdisj, hcard1, hcard2⟩
    have hp1 := deMorganLeafCount_pos H1
    have hp2 := deMorganLeafCount_pos H2
    have hsub : varsOf H1 ⊆ {1, 2, 3, 4} := by
      rw [← hvars]; exact Finset.subset_union_left
    refine f4_and_rect_impossible hsub (by omega)
      (by omega) fun v₁ v₂ hv₁ hv₂ => ?_
    let w₁ : BitString 5 := fun i => if i = 0 then true else v₁ i
    let w₂ : BitString 5 := fun i => if i = 0 then true else v₂ i
    have hf1 : H1.eval Boolean.interpretation w₁ = true := by
      have h := heval w₁ rfl
      have hf4 : f4Witness w₁ = true := by simpa [f4Witness, w₁] using hv₁
      rw [hf4, Formula.eval_and, Bool.and_eq_true] at h
      exact h.1
    have hf2 : H2.eval Boolean.interpretation w₂ = true := by
      have h := heval w₂ rfl
      have hf4 : f4Witness w₂ = true := by simpa [f4Witness, w₂] using hv₂
      rw [hf4, Formula.eval_and, Bool.and_eq_true] at h
      exact h.2
    let wm := mix5 (varsOf H1) w₁ w₂
    have hmix_eq : ∀ i : Fin 5, i ≠ 0 → wm i = mix5 (varsOf H1) v₁ v₂ i := fun i hi => by
      simp [wm, mix5, w₁, w₂, hi]
    have hwm0 : wm 0 = true := by simp [wm, mix5, w₁, w₂]
    have hm := eval_bool_mix5 hdisj w₁ w₂
    have hev_m : (H1.and H2).eval Boolean.interpretation wm = true := by
      rw [Formula.eval_and, hm.1, hm.2, hf1, hf2]; rfl
    have hf4m := (heval wm hwm0).symm.trans hev_m
    simpa [f4Witness, hmix_eq 1 (by decide), hmix_eq 2 (by decide),
      hmix_eq 3 (by decide), hmix_eq 4 (by decide)] using hf4m
  | @or H1 H2 _ _ =>
    have hvu : (varsOf H1 ∪ varsOf H2).card = 4 := by
      have hv : varsOf (H1.or H2) = varsOf H1 ∪ varsOf H2 := rfl
      rw [← hv, hvars]; decide
    rw [deMorganLeafCount_or] at hsize
    rcases leaf_split_of_card_eq (hvu.trans hsize.symm) with ⟨hdisj, hcard1, hcard2⟩
    have hp1 := deMorganLeafCount_pos H1
    have hp2 := deMorganLeafCount_pos H2
    have hsub : varsOf H1 ⊆ {1, 2, 3, 4} := by
      rw [← hvars]; exact Finset.subset_union_left
    have hsplit : varsOf H1 = {1} ∨ varsOf H1 = {2, 3, 4} := by
      refine f4_or_rect_split hsub (by omega)
        (by omega) fun v₁ v₂ hv₁ hv₂ => ?_
      let w₁ : BitString 5 := fun i => if i = 0 then true else v₁ i
      let w₂ : BitString 5 := fun i => if i = 0 then true else v₂ i
      have hf1 : H1.eval Boolean.interpretation w₁ = false := by
        have h := heval w₁ rfl
        have hf4 : f4Witness w₁ = false := by simpa [f4Witness, w₁] using hv₁
        rw [hf4, Formula.eval_or, Bool.or_eq_false_iff] at h
        exact h.1
      have hf2 : H2.eval Boolean.interpretation w₂ = false := by
        have h := heval w₂ rfl
        have hf4 : f4Witness w₂ = false := by simpa [f4Witness, w₂] using hv₂
        rw [hf4, Formula.eval_or, Bool.or_eq_false_iff] at h
        exact h.2
      let wm := mix5 (varsOf H1) w₁ w₂
      have hmix_eq : ∀ i : Fin 5, i ≠ 0 → wm i = mix5 (varsOf H1) v₁ v₂ i := fun i hi => by
        simp [wm, mix5, w₁, w₂, hi]
      have hwm0 : wm 0 = true := by simp [wm, mix5, w₁, w₂]
      have hm := eval_bool_mix5 hdisj w₁ w₂
      have hev_m : (H1.or H2).eval Boolean.interpretation wm = false := by
        rw [Formula.eval_or, hm.1, hm.2, hf1, hf2]; rfl
      have hf4m := (heval wm hwm0).symm.trans hev_m
      simpa [f4Witness, hmix_eq 1 (by decide), hmix_eq 2 (by decide),
        hmix_eq 3 (by decide), hmix_eq 4 (by decide)] using hf4m
    rw [deMorganDepth_or] at hdepth
    rcases hsplit with h1 | h1
    · have hc1 : (varsOf H1).card = 1 := by rw [h1]; decide
      have hlc2 : deMorganLeafCount H2 = 3 := by omega
      have hle2 := deMorganLeafCount_le_two_pow_depth H2
      have hpow : 2 ^ deMorganDepth H2 ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hc1 : (varsOf H1).card = 3 := by rw [h1]; decide
      have hlc1 : deMorganLeafCount H1 = 3 := by omega
      have hle1 := deMorganLeafCount_le_two_pow_depth H1
      have hpow : 2 ^ deMorganDepth H1 ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

/-- **Simultaneous optimality separation witness (`k = 0`)**: On 5 variables, `f5Witness` admits
De Morgan depth `3` (`f5Witness_depth_le_3`) and De Morgan leaf size `5` (`f5Witness_size_le_5`),
yet NO single De Morgan formula computes `f5Witness` with both `depth ≤ 3` and `leafCount ≤ 5`. -/
public theorem thm34_k0_simultaneous_separation :
    deMorganFormulaDepth f5Witness ≤ 3 ∧ deMorganFormulaSize f5Witness ≤ 5 ∧
      ¬ ∃ F : Formula Boolean.signature 5,
        F.Computes Boolean.interpretation f5Witness ∧
        deMorganDepth F ≤ 3 ∧ deMorganLeafCount F ≤ 5 := by
  refine ⟨f5Witness_depth_le_3, f5Witness_size_le_5, ?_⟩
  rintro ⟨F0, hcomp0, hd0, hs0⟩
  set F := pushNot F0 false
  have hnnf : IsNNF F := isNNF_pushNot F0 false
  have hcomp : F.Computes Boolean.interpretation f5Witness := fun x => by
    have h := eval_bool_pushNot F0 false x
    simpa [F, hcomp0 x] using h
  have hd : deMorganDepth F ≤ 3 := (deMorganDepth_pushNot_le F0 false).trans hd0
  have hs : deMorganLeafCount F ≤ 5 := (deMorganLeafCount_pushNot F0 false).le.trans hs0
  have hvars : varsOf F = Finset.univ := varsOf_f5_univ hcomp
  have hcard5 : (varsOf F).card = 5 := by rw [hvars]; decide
  have hsize5 : deMorganLeafCount F = 5 := by
    have := card_varsOf_le F; omega
  generalize hFdef : F = F' at hnnf hcomp hd hvars hcard5 hsize5
  cases hnnf with
  | input _ | notInput _ | const _ =>
    simp [deMorganLeafCount_input, deMorganLeafCount_not, deMorganLeafCount_const] at hsize5
  | @or F1 F2 _ _ =>
    have hvu : (varsOf F1 ∪ varsOf F2).card = 5 := by
      have hv : varsOf (F1.or F2) = varsOf F1 ∪ varsOf F2 := rfl
      rw [← hv]; exact hcard5
    rw [deMorganLeafCount_or] at hsize5
    rcases leaf_split_of_card_eq (hvu.trans hsize5.symm) with ⟨hdisj, hcard1, hcard2⟩
    have hp1 := deMorganLeafCount_pos F1
    have hp2 := deMorganLeafCount_pos F2
    refine f5_or_rect_impossible (S := varsOf F1) (by omega) (by omega)
      fun v₁ v₂ hv₁ hv₂ => ?_
    have hf1 : F1.eval Boolean.interpretation v₁ = false := by
      have h := (hcomp v₁).trans hv₁
      rw [Formula.eval_or, Bool.or_eq_false_iff] at h
      exact h.1
    have hf2 : F2.eval Boolean.interpretation v₂ = false := by
      have h := (hcomp v₂).trans hv₂
      rw [Formula.eval_or, Bool.or_eq_false_iff] at h
      exact h.2
    have hm := eval_bool_mix5 hdisj v₁ v₂
    have hev_m : (F1.or F2).eval Boolean.interpretation (mix5 (varsOf F1) v₁ v₂) = false := by
      rw [Formula.eval_or, hm.1, hm.2, hf1, hf2]; rfl
    exact (hcomp _).symm.trans hev_m
  | @and F1 F2 h1_nnf h2_nnf =>
    have hvu : (varsOf F1 ∪ varsOf F2).card = 5 := by
      have hv : varsOf (F1.and F2) = varsOf F1 ∪ varsOf F2 := rfl
      rw [← hv]; exact hcard5
    rw [deMorganLeafCount_and] at hsize5
    rcases leaf_split_of_card_eq (hvu.trans hsize5.symm) with ⟨hdisj, hcard1, hcard2⟩
    have hp1 := deMorganLeafCount_pos F1
    have hp2 := deMorganLeafCount_pos F2
    have hsplit : varsOf F1 = {0} ∨ varsOf F1 = {1, 2, 3, 4} := by
      refine f5_and_rect_split (by omega) (by omega)
        fun v₁ v₂ hv₁ hv₂ => ?_
      have hf1 : F1.eval Boolean.interpretation v₁ = true := by
        have h := (hcomp v₁).trans hv₁
        rw [Formula.eval_and, Bool.and_eq_true] at h
        exact h.1
      have hf2 : F2.eval Boolean.interpretation v₂ = true := by
        have h := (hcomp v₂).trans hv₂
        rw [Formula.eval_and, Bool.and_eq_true] at h
        exact h.2
      have hm := eval_bool_mix5 hdisj v₁ v₂
      have hev_m : (F1.and F2).eval Boolean.interpretation (mix5 (varsOf F1) v₁ v₂) = true := by
        rw [Formula.eval_and, hm.1, hm.2, hf1, hf2]; rfl
      exact (hcomp _).symm.trans hev_m
    rw [deMorganDepth_and] at hd
    rcases hsplit with hv1 | hv1
    · have hv2 : varsOf F2 = {1, 2, 3, 4} := by
        ext i
        have hi : i ∈ varsOf F1 ∪ varsOf F2 := by
          change varsOf F1 ∪ varsOf F2 = Finset.univ at hvars
          rw [hvars]; exact Finset.mem_univ i
        have hdisj_i : i ∈ varsOf F1 → i ∉ varsOf F2 := fun h => Finset.disjoint_left.mp hdisj h
        rw [Finset.mem_union, hv1] at hi
        rw [hv1] at hdisj_i
        revert hi hdisj_i
        fin_cases i <;> simp
      have hc2 : (varsOf F2).card = 4 := by rw [hv2]; decide
      refine not_depth3_size5_f4 h2_nnf hv2 (by omega) (by omega) fun x hx0 => ?_
      have hF1 : F1.eval Boolean.interpretation x = true := by
        let w : BitString 5 := ![true, true, false, false, false]
        have hfw : (F1.and F2).eval Boolean.interpretation w = true :=
          (hcomp w).trans (by decide)
        rw [Formula.eval_and, Bool.and_eq_true] at hfw
        have heqx : F1.eval Boolean.interpretation x = F1.eval Boolean.interpretation w :=
          eval_eq_of_eqOn_varsOf F1 fun i hi => by
            rw [hv1, Finset.mem_singleton] at hi
            subst hi; exact hx0
        exact heqx.trans hfw.1
      have hF := hcomp x
      rw [Formula.eval_and, hF1, Bool.true_and] at hF
      simpa [f5Witness, f4Witness, hx0] using hF
    · have hv2 : varsOf F2 = {0} := by
        ext i
        have hi : i ∈ varsOf F1 ∪ varsOf F2 := by
          change varsOf F1 ∪ varsOf F2 = Finset.univ at hvars
          rw [hvars]; exact Finset.mem_univ i
        have hdisj_i : i ∈ varsOf F1 → i ∉ varsOf F2 := fun h => Finset.disjoint_left.mp hdisj h
        rw [Finset.mem_union, hv1] at hi
        rw [hv1] at hdisj_i
        revert hi hdisj_i
        fin_cases i <;> simp
      have hc1 : (varsOf F1).card = 4 := by rw [hv1]; decide
      refine not_depth3_size5_f4 h1_nnf hv1 (by omega) (by omega) fun x hx0 => ?_
      have hF2 : F2.eval Boolean.interpretation x = true := by
        let w : BitString 5 := ![true, true, false, false, false]
        have hfw : (F1.and F2).eval Boolean.interpretation w = true :=
          (hcomp w).trans (by decide)
        rw [Formula.eval_and, Bool.and_eq_true] at hfw
        have heqx : F2.eval Boolean.interpretation x = F2.eval Boolean.interpretation w :=
          eval_eq_of_eqOn_varsOf F2 fun i hi => by
            rw [hv2, Finset.mem_singleton] at hi
            subst hi; exact hx0
        exact heqx.trans hfw.2
      have hF := hcomp x
      rw [Formula.eval_and, hF2, Bool.and_true] at hF
      simpa [f5Witness, f4Witness, hx0] using hF

end Papers.lipics_itcs_2023_74

end
