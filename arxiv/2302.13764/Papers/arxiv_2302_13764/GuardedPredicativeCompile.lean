module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.GuardedPredicativeDefs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# Corollary 4.19 (Compilation Direction): `GPR^i ⊆ AC^i` and `GPR^i_bound ⊆ NC^i`

This module compiles discrete `FO[Arb] + GPR^i` sentences into `Cslib.Circuits.Boolean.AC i`
circuits (for all `i : ℕ`) and `FO[Arb] + GPR^i_bound` sentences into `Cslib.Circuits.Boolean.NC i`
circuits (for all `i ≥ 1`), proving the logic-to-circuit inclusions of Corollary 4.19
(`arxiv_ringcircs.tex:1657-1663`):

* `gpr_subset_boolean_ac`: `GPRClass i false ⊆ Boolean.AC i` for all `i : ℕ`.
* `gpr_bound_subset_boolean_nc`: `GPRClass i true ⊆ Boolean.NC i` for all `i ≥ 1`.
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits

public section

/-! ## Boolean Circuit Combinators (Unbounded Fan-In and Fan-In 2) -/

private abbrev boolSig : Bool → Signature
  | true => Boolean.signature
  | false => Boolean.Unbounded.signature

private abbrev boolInterp : (bounded : Bool) → Interpretation (boolSig bounded) Bool
  | true => Boolean.interpretation
  | false => Boolean.Unbounded.interpretation

private def bApplyGate {σ : Signature} {W : ℕ} (op : σ.Op)
    (cs : Fin (σ.Arity op) → Circuit σ W 1) : Circuit σ W 1 :=
  (Circuit.oneGate (σ := σ) op id).comp (Circuit.pi cs)

private theorem eval_bApplyGate {σ : Signature} {W : ℕ} (I : Interpretation σ Bool)
    (op : σ.Op) (cs : Fin (σ.Arity op) → Circuit σ W 1) (x : Fin W → Bool) :
    (bApplyGate op cs).eval I x 0 = I op (fun a => (cs a).eval I x 0) := by
  simp [bApplyGate, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi]

private theorem depth_bApplyGate_le {σ : Signature} {W D : ℕ} (op : σ.Op)
    (cs : Fin (σ.Arity op) → Circuit σ W 1) (hD : ∀ a, (cs a).depth ≤ D) :
    (bApplyGate op cs).depth ≤ D + 1 := by
  calc (bApplyGate op cs).depth
      ≤ (Circuit.oneGate (σ := σ) op id).depth + (Circuit.pi cs).depth :=
        Circuit.depth_comp_le _ _
    _ = 1 + (Circuit.pi cs).depth := by rw [Circuit.depth_oneGate]
    _ ≤ 1 + D := Nat.add_le_add_left (Circuit.depth_pi_le cs hD) 1
    _ = D + 1 := Nat.add_comm 1 D

private theorem size_bApplyGate {σ : Signature} {W : ℕ} (op : σ.Op)
    (cs : Fin (σ.Arity op) → Circuit σ W 1) :
    (bApplyGate op cs).size = 1 + ∑ a, (cs a).size := by
  simp [bApplyGate, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi, add_comm]

private def bConst (bounded : Bool) (W : ℕ) (b : Bool) : Circuit (boolSig bounded) W 1 :=
  match bounded with
  | true => bApplyGate (Boolean.Op.const b) Fin.elim0
  | false =>
    if b then bApplyGate (Boolean.Unbounded.Op.and 0) Fin.elim0
    else bApplyGate (Boolean.Unbounded.Op.or 0) Fin.elim0

private theorem eval_bConst (bounded : Bool) (W : ℕ) (b : Bool) (x : Fin W → Bool) :
    (bConst bounded W b).eval (boolInterp bounded) x 0 = b := by
  cases bounded <;> cases b <;>
    simp [bConst, eval_bApplyGate, Boolean.interpretation]

private theorem depth_bConst_le (bounded : Bool) (W : ℕ) (b : Bool) :
    (bConst bounded W b).depth ≤ 1 := by
  cases bounded <;> cases b
  · exact depth_bApplyGate_le (σ := Boolean.Unbounded.signature) (D := 0)
      (Boolean.Unbounded.Op.or 0) Fin.elim0 (fun a => a.elim0)
  · exact depth_bApplyGate_le (σ := Boolean.Unbounded.signature) (D := 0)
      (Boolean.Unbounded.Op.and 0) Fin.elim0 (fun a => a.elim0)
  · exact depth_bApplyGate_le (σ := Boolean.signature) (D := 0)
      (Boolean.Op.const false) Fin.elim0 (fun a => a.elim0)
  · exact depth_bApplyGate_le (σ := Boolean.signature) (D := 0)
      (Boolean.Op.const true) Fin.elim0 (fun a => a.elim0)

private theorem size_bConst (bounded : Bool) (W : ℕ) (b : Bool) :
    (bConst bounded W b).size = 1 := by
  cases bounded <;> cases b <;> simp [bConst, size_bApplyGate]

private def bInput (bounded : Bool) (W : ℕ) (j : Fin W) : Circuit (boolSig bounded) W 1 :=
  Circuit.wiring (boolSig bounded) (fun _ => j)

private theorem eval_bInput (bounded : Bool) (W : ℕ) (j : Fin W) (x : Fin W → Bool) :
    (bInput bounded W j).eval (boolInterp bounded) x 0 = x j := by
  simp [bInput, Circuit.eval_wiring]

private theorem depth_bInput (bounded : Bool) (W : ℕ) (j : Fin W) :
    (bInput bounded W j).depth = 0 :=
  Circuit.depth_wiring _

private theorem size_bInput (bounded : Bool) (W : ℕ) (j : Fin W) :
    (bInput bounded W j).size = 0 :=
  Circuit.size_wiring _

private def bNot (bounded : Bool) {W : ℕ} (c : Circuit (boolSig bounded) W 1) :
    Circuit (boolSig bounded) W 1 :=
  match bounded with
  | true => bApplyGate Boolean.Op.not (fun _ => c)
  | false => bApplyGate Boolean.Unbounded.Op.not (fun _ => c)

private theorem eval_bNot (bounded : Bool) {W : ℕ} (c : Circuit (boolSig bounded) W 1)
    (x : Fin W → Bool) :
    (bNot bounded c).eval (boolInterp bounded) x 0 = !(c.eval (boolInterp bounded) x 0) := by
  cases bounded <;>
    simp [bNot, eval_bApplyGate, Boolean.interpretation]

private theorem depth_bNot_le (bounded : Bool) {W D : ℕ} (c : Circuit (boolSig bounded) W 1)
    (hD : c.depth ≤ D) : (bNot bounded c).depth ≤ D + 1 := by
  cases bounded <;> exact depth_bApplyGate_le _ _ (fun _ => hD)

private theorem size_bNot (bounded : Bool) {W : ℕ} (c : Circuit (boolSig bounded) W 1) :
    (bNot bounded c).size = c.size + 1 := by
  cases bounded <;> simp [bNot, size_bApplyGate, add_comm]

private def bAnd2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1) :
    Circuit (boolSig bounded) W 1 :=
  match bounded with
  | true => bApplyGate Boolean.Op.and ![c₁, c₂]
  | false => bApplyGate (Boolean.Unbounded.Op.and 2) ![c₁, c₂]

private theorem eval_bAnd2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1)
    (x : Fin W → Bool) :
    (bAnd2 bounded c₁ c₂).eval (boolInterp bounded) x 0 =
      (c₁.eval (boolInterp bounded) x 0 && c₂.eval (boolInterp bounded) x 0) := by
  cases bounded
  · simp [bAnd2, eval_bApplyGate, Fin.forall_fin_two]
  · simp [bAnd2, eval_bApplyGate, Boolean.interpretation]

private theorem depth_bAnd2_le (bounded : Bool) {W D : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1)
    (h₁ : c₁.depth ≤ D) (h₂ : c₂.depth ≤ D) : (bAnd2 bounded c₁ c₂).depth ≤ D + 1 := by
  cases bounded <;> exact depth_bApplyGate_le _ _ (fun a => by fin_cases a <;> assumption)

private theorem size_bAnd2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1) :
    (bAnd2 bounded c₁ c₂).size = c₁.size + c₂.size + 1 := by
  cases bounded <;> simp [bAnd2, size_bApplyGate, Fin.sum_univ_two] <;> omega

private def bOr2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1) :
    Circuit (boolSig bounded) W 1 :=
  match bounded with
  | true => bApplyGate Boolean.Op.or ![c₁, c₂]
  | false => bApplyGate (Boolean.Unbounded.Op.or 2) ![c₁, c₂]

private theorem eval_bOr2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1)
    (x : Fin W → Bool) :
    (bOr2 bounded c₁ c₂).eval (boolInterp bounded) x 0 =
      (c₁.eval (boolInterp bounded) x 0 || c₂.eval (boolInterp bounded) x 0) := by
  cases bounded
  · simp [bOr2, eval_bApplyGate, Fin.exists_fin_two]
  · simp [bOr2, eval_bApplyGate, Boolean.interpretation]

private theorem depth_bOr2_le (bounded : Bool) {W D : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1)
    (h₁ : c₁.depth ≤ D) (h₂ : c₂.depth ≤ D) : (bOr2 bounded c₁ c₂).depth ≤ D + 1 := by
  cases bounded <;> exact depth_bApplyGate_le _ _ (fun a => by fin_cases a <;> assumption)

private theorem size_bOr2 (bounded : Bool) {W : ℕ} (c₁ c₂ : Circuit (boolSig bounded) W 1) :
    (bOr2 bounded c₁ c₂).size = c₁.size + c₂.size + 1 := by
  cases bounded <;> simp [bOr2, size_bApplyGate, Fin.sum_univ_two] <;> omega

/-- Balanced binary tree fold for Boolean fan-in-2 circuits (depth `≤ D + k + 1`). -/
private def bTreeReduce {W : ℕ}
    (comb : Circuit Boolean.signature W 1 → Circuit Boolean.signature W 1 →
      Circuit Boolean.signature W 1)
    (empty : Circuit Boolean.signature W 1) :
    ℕ → List (Circuit Boolean.signature W 1) → Circuit Boolean.signature W 1
  | 0, [] => empty
  | 0, c :: _ => c
  | k + 1, l =>
    if l.length ≤ 1 then
      match l with | [] => empty | c :: _ => c
    else
      comb (bTreeReduce comb empty k (l.take (l.length / 2)))
        (bTreeReduce comb empty k (l.drop (l.length / 2)))

private theorem eval_bTreeReduce_and {W : ℕ} (x : Fin W → Bool) :
    ∀ (k : ℕ) (l : List (Circuit Boolean.signature W 1)),
      l.length ≤ 2 ^ k →
      (bTreeReduce (bAnd2 true) (bConst true W true) k l).eval Boolean.interpretation x 0 =
        l.all (fun c => c.eval Boolean.interpretation x 0)
  | 0, [], _ => by simpa [bTreeReduce] using eval_bConst true W true x
  | 0, [c], _ => by simp [bTreeReduce]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | k + 1, l, hlen => by
    simp only [bTreeReduce]
    split_ifs with h1
    · cases l with
      | nil => simpa using eval_bConst true W true x
      | cons c rest =>
        cases rest with
        | nil => simp
        | cons _ _ => simp at h1
    · have htake : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; simp only [Nat.pow_succ] at hlen; omega
      have hdrop : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; simp only [Nat.pow_succ] at hlen; omega
      have hev := eval_bAnd2 true
        (bTreeReduce (bAnd2 true) (bConst true W true) k (l.take (l.length / 2)))
        (bTreeReduce (bAnd2 true) (bConst true W true) k (l.drop (l.length / 2))) x
      dsimp only [boolInterp] at hev
      rw [hev, eval_bTreeReduce_and x k _ htake, eval_bTreeReduce_and x k _ hdrop,
        ← List.all_append, List.take_append_drop]

private theorem eval_bTreeReduce_or {W : ℕ} (x : Fin W → Bool) :
    ∀ (k : ℕ) (l : List (Circuit Boolean.signature W 1)),
      l.length ≤ 2 ^ k →
      (bTreeReduce (bOr2 true) (bConst true W false) k l).eval Boolean.interpretation x 0 =
        l.any (fun c => c.eval Boolean.interpretation x 0)
  | 0, [], _ => by simpa [bTreeReduce] using eval_bConst true W false x
  | 0, [c], _ => by simp [bTreeReduce]
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | k + 1, l, hlen => by
    simp only [bTreeReduce]
    split_ifs with h1
    · cases l with
      | nil => simpa using eval_bConst true W false x
      | cons c rest =>
        cases rest with
        | nil => simp
        | cons _ _ => simp at h1
    · have htake : (l.take (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_take]; simp only [Nat.pow_succ] at hlen; omega
      have hdrop : (l.drop (l.length / 2)).length ≤ 2 ^ k := by
        rw [List.length_drop]; simp only [Nat.pow_succ] at hlen; omega
      have hev := eval_bOr2 true
        (bTreeReduce (bOr2 true) (bConst true W false) k (l.take (l.length / 2)))
        (bTreeReduce (bOr2 true) (bConst true W false) k (l.drop (l.length / 2))) x
      dsimp only [boolInterp] at hev
      rw [hev, eval_bTreeReduce_or x k _ htake, eval_bTreeReduce_or x k _ hdrop,
        ← List.any_append, List.take_append_drop]

private theorem depth_bTreeReduce_le {W D : ℕ}
    {comb : Circuit Boolean.signature W 1 → Circuit Boolean.signature W 1 →
      Circuit Boolean.signature W 1}
    {empty : Circuit Boolean.signature W 1}
    (hcomb : ∀ {d} c₁ c₂, c₁.depth ≤ d → c₂.depth ≤ d → (comb c₁ c₂).depth ≤ d + 1)
    (hempty : empty.depth ≤ 1) :
    ∀ (k : ℕ) (l : List (Circuit Boolean.signature W 1)),
      (∀ c ∈ l, c.depth ≤ D) → (bTreeReduce comb empty k l).depth ≤ D + k + 1
  | 0, [], _ => hempty.trans (by omega)
  | 0, c :: _, hD => (hD c (by simp)).trans (by omega)
  | k + 1, l, hD => by
    simp only [bTreeReduce]
    split_ifs with h1
    · cases l with
      | nil => exact hempty.trans (by omega)
      | cons c _ => exact (hD c (by simp)).trans (by omega)
    · have hl := depth_bTreeReduce_le hcomb hempty k (l.take (l.length / 2))
        (fun c hc => hD c (List.mem_of_mem_take hc))
      have hr := depth_bTreeReduce_le hcomb hempty k (l.drop (l.length / 2))
        (fun c hc => hD c (List.mem_of_mem_drop hc))
      exact (hcomb _ _ hl hr).trans (by omega)

private theorem size_bTreeReduce_le {W s : ℕ}
    {comb : Circuit Boolean.signature W 1 → Circuit Boolean.signature W 1 →
      Circuit Boolean.signature W 1}
    {empty : Circuit Boolean.signature W 1}
    (hcomb : ∀ c₁ c₂, (comb c₁ c₂).size = c₁.size + c₂.size + 1)
    (hempty : empty.size = 1) :
    ∀ (k : ℕ) (l : List (Circuit Boolean.signature W 1)),
      (∀ c ∈ l, c.size ≤ s) →
      (bTreeReduce comb empty k l).size ≤ l.length * (s + 1) + 1 := by
  have hpos : ∀ (k : ℕ) (l : List (Circuit Boolean.signature W 1)),
      0 < l.length → (∀ c ∈ l, c.size ≤ s) →
      (bTreeReduce comb empty k l).size + 1 ≤ l.length * (s + 1) := by
    intro k
    induction k with
    | zero =>
      intro l hlen hS
      cases l with
      | nil => simp at hlen
      | cons c rest =>
        simp only [bTreeReduce]
        have hc := hS c (by simp)
        have h1 : 1 * (s + 1) ≤ (rest.length + 1) * (s + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [List.length_cons]
        omega
    | succ k ih =>
      intro l hlen hS
      simp only [bTreeReduce]
      split_ifs with h1
      · cases l with
        | nil => simp at hlen
        | cons c rest =>
          have hc := hS c (by simp)
          have h1' : 1 * (s + 1) ≤ (rest.length + 1) * (s + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          simp only [List.length_cons]
          omega
      · rw [hcomb]
        have hlt1 : 0 < (l.take (l.length / 2)).length := by rw [List.length_take]; omega
        have hlt2 : 0 < (l.drop (l.length / 2)).length := by rw [List.length_drop]; omega
        have hl := ih _ hlt1 (fun c hc => hS c (List.mem_of_mem_take hc))
        have hr := ih _ hlt2 (fun c hc => hS c (List.mem_of_mem_drop hc))
        have hsum : (l.take (l.length / 2)).length + (l.drop (l.length / 2)).length = l.length := by
          rw [List.length_take, List.length_drop]; omega
        calc (bTreeReduce comb empty k (l.take (l.length / 2))).size +
              (bTreeReduce comb empty k (l.drop (l.length / 2))).size + 1 + 1
            ≤ (l.take (l.length / 2)).length * (s + 1) +
              (l.drop (l.length / 2)).length * (s + 1) := by omega
          _ = ((l.take (l.length / 2)).length + (l.drop (l.length / 2)).length) * (s + 1) :=
              (add_mul _ _ _).symm
          _ = l.length * (s + 1) := by rw [hsum]
  intro k l hS
  cases l with
  | nil => cases k <;> simp [bTreeReduce, hempty]
  | cons c rest =>
    have hp := hpos k (c :: rest) (by simp) hS
    omega

/-- Big conjunction over a `Finset α`: single unbounded `and` gate for `bounded = false`,
balanced binary tree for `bounded = true`. -/
private noncomputable def bBigAnd (bounded : Bool) {W : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1) :
    Circuit (boolSig bounded) W 1 :=
  match bounded with
  | false =>
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    bApplyGate (Boolean.Unbounded.Op.and S.card) (fun j => cs (e j).1)
  | true =>
    let l := S.toList.map cs
    bTreeReduce (bAnd2 true) (bConst true W true) (Nat.log 2 l.length + 1) l

private theorem eval_bBigAnd (bounded : Bool) {W : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1) (x : Fin W → Bool) :
    (bBigAnd bounded S cs).eval (boolInterp bounded) x 0 = true ↔
      ∀ a ∈ S, (cs a).eval (boolInterp bounded) x 0 = true := by
  cases bounded
  · simp only [bBigAnd, eval_bApplyGate, Boolean.Unbounded.interpretation, decide_eq_true_eq]
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    constructor
    · intro h a ha
      simpa [e] using h (e.symm ⟨a, ha⟩)
    · intro h j
      exact h (e j).1 (e j).2
  · simp only [bBigAnd]
    let l := S.toList.map cs
    have hpow : l.length ≤ 2 ^ (Nat.log 2 l.length + 1) := by
      by_cases h0 : l.length = 0
      · simp [h0]
      · exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) l.length)
    change (bTreeReduce _ _ _ l).eval Boolean.interpretation x 0 = true ↔ _
    rw [eval_bTreeReduce_and x (Nat.log 2 l.length + 1) l hpow]
    simp [l]

private theorem depth_bBigAnd_le (bounded : Bool) {W D : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1)
    (hD : ∀ a ∈ S, (cs a).depth ≤ D) :
    (bBigAnd bounded S cs).depth ≤
      if bounded then D + Nat.log 2 S.card + 2 else D + 1 := by
  cases bounded
  · exact depth_bApplyGate_le _ _ fun j =>
      hD ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).1
        ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).2
  · simp only [bBigAnd, ↓reduceIte]
    have hlen : (S.toList.map cs).length = S.card := by simp
    have h := depth_bTreeReduce_le (D := D) (fun c₁ c₂ h₁ h₂ => depth_bAnd2_le true c₁ c₂ h₁ h₂)
      (depth_bConst_le true W true) (Nat.log 2 (S.toList.map cs).length + 1) (S.toList.map cs)
      (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hD a (Finset.mem_toList.mp ha))
    rw [hlen] at h ⊢
    omega

private theorem size_bBigAnd_le (bounded : Bool) {W s : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1)
    (hS : ∀ a ∈ S, (cs a).size ≤ s) :
    (bBigAnd bounded S cs).size ≤ S.card * (s + 1) + 1 := by
  cases bounded
  · simp only [bBigAnd, size_bApplyGate]
    have hle : (∑ j : Fin S.card,
        (cs (((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j : S).1)).size)
        ≤ S.card * (s + 1) := by
      calc (∑ j : Fin S.card,
              (cs (((Fintype.equivFinOfCardEq
                (by simp : Fintype.card S = S.card)).symm j : S).1)).size)
          ≤ ∑ _ : Fin S.card, s := Finset.sum_le_sum fun j _ =>
            hS _ ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).2
        _ = S.card * s := by simp
        _ ≤ S.card * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.add_le_add_left hle 1).trans (by omega)
  · simp only [bBigAnd]
    have h := size_bTreeReduce_le (s := s) (fun c₁ c₂ => size_bAnd2 true c₁ c₂)
      (size_bConst true W true) (Nat.log 2 (S.toList.map cs).length + 1) (S.toList.map cs)
      (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hS a (Finset.mem_toList.mp ha))
    simpa using h

/-- Big disjunction over a `Finset α`: single unbounded `or` gate for `bounded = false`,
balanced binary tree for `bounded = true`. -/
private noncomputable def bBigOr (bounded : Bool) {W : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1) :
    Circuit (boolSig bounded) W 1 :=
  match bounded with
  | false =>
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    bApplyGate (Boolean.Unbounded.Op.or S.card) (fun j => cs (e j).1)
  | true =>
    let l := S.toList.map cs
    bTreeReduce (bOr2 true) (bConst true W false) (Nat.log 2 l.length + 1) l

private theorem eval_bBigOr (bounded : Bool) {W : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1) (x : Fin W → Bool) :
    (bBigOr bounded S cs).eval (boolInterp bounded) x 0 = true ↔
      ∃ a ∈ S, (cs a).eval (boolInterp bounded) x 0 = true := by
  cases bounded
  · simp only [bBigOr, eval_bApplyGate, Boolean.Unbounded.interpretation, decide_eq_true_eq]
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    constructor
    · rintro ⟨j, hj⟩; exact ⟨(e j).1, (e j).2, hj⟩
    · rintro ⟨a, ha, h⟩; exact ⟨e.symm ⟨a, ha⟩, by simpa [e] using h⟩
  · simp only [bBigOr]
    let l := S.toList.map cs
    have hpow : l.length ≤ 2 ^ (Nat.log 2 l.length + 1) := by
      by_cases h0 : l.length = 0
      · simp [h0]
      · exact le_of_lt (Nat.lt_pow_succ_log_self (by omega) l.length)
    change (bTreeReduce _ _ _ l).eval Boolean.interpretation x 0 = true ↔ _
    rw [eval_bTreeReduce_or x (Nat.log 2 l.length + 1) l hpow]
    simp [l]

private theorem depth_bBigOr_le (bounded : Bool) {W D : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1)
    (hD : ∀ a ∈ S, (cs a).depth ≤ D) :
    (bBigOr bounded S cs).depth ≤
      if bounded then D + Nat.log 2 S.card + 2 else D + 1 := by
  cases bounded
  · exact depth_bApplyGate_le _ _ fun j =>
      hD ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).1
        ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).2
  · simp only [bBigOr, ↓reduceIte]
    have hlen : (S.toList.map cs).length = S.card := by simp
    have h := depth_bTreeReduce_le (D := D) (fun c₁ c₂ h₁ h₂ => depth_bOr2_le true c₁ c₂ h₁ h₂)
      (depth_bConst_le true W false) (Nat.log 2 (S.toList.map cs).length + 1) (S.toList.map cs)
      (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hD a (Finset.mem_toList.mp ha))
    rw [hlen] at h ⊢
    omega

private theorem size_bBigOr_le (bounded : Bool) {W s : ℕ} {α : Type}
    (S : Finset α) (cs : α → Circuit (boolSig bounded) W 1)
    (hS : ∀ a ∈ S, (cs a).size ≤ s) :
    (bBigOr bounded S cs).size ≤ S.card * (s + 1) + 1 := by
  cases bounded
  · simp only [bBigOr, size_bApplyGate]
    have hle : (∑ j : Fin S.card,
        (cs (((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j : S).1)).size)
        ≤ S.card * (s + 1) := by
      calc (∑ j : Fin S.card,
              (cs (((Fintype.equivFinOfCardEq
                (by simp : Fintype.card S = S.card)).symm j : S).1)).size)
          ≤ ∑ _ : Fin S.card, s := Finset.sum_le_sum fun j _ =>
            hS _ ((Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm j).2
        _ = S.card * s := by simp
        _ ≤ S.card * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.add_le_add_left hle 1).trans (by omega)
  · simp only [bBigOr]
    have h := size_bTreeReduce_le (s := s) (fun c₁ c₂ => size_bOr2 true c₁ c₂)
      (size_bConst true W false) (Nat.log 2 (S.toList.map cs).length + 1) (S.toList.map cs)
      (fun c hc => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact hS a (Finset.mem_toList.mp ha))
    simpa using h

/-! ## Compilation of `GPR^i` into `Boolean.AC i` and `GPR^i_bound` into `Boolean.NC i` -/

private abbrev BoolDynSpec (n extra : ℕ) (ars : List ℕ) : Type :=
  ∀ {k : ℕ}, DynAux ars k → (Fin k → Fin n) → Fin extra

private noncomputable def compileBoolFO {L_static : ℕ → Type} {ars : List ℕ} {n extra : ℕ}
    (bounded : Bool) (auxS : BoolRelInterp (Fin n) L_static)
    (spec : BoolDynSpec n extra ars) :
    ∀ {v : ℕ}, BoolFOFormula true L_static ars v → (Fin v → Fin n) →
      Circuit (boolSig bounded) (n + extra) 1
  | _, .tt, _ => bConst bounded (n + extra) true
  | _, .ff, _ => bConst bounded (n + extra) false
  | _, .inputAt _ x, env => bInput bounded (n + extra) (Fin.castAdd extra (env x))
  | _, .idxEq x y, env => bConst bounded (n + extra) (decide (env x = env y))
  | _, .idxLt x y, env => bConst bounded (n + extra) (decide (env x < env y))
  | _, .staticRel R args, env =>
    bConst bounded (n + extra) (@decide (auxS R fun j => env (args j)) (Classical.propDecidable _))
  | _, .dynRel P args, env =>
    bInput bounded (n + extra) (Fin.natAdd n (spec P fun j => env (args j)))
  | _, .not φ, env => bNot bounded (compileBoolFO bounded auxS spec φ env)
  | _, .and φ ψ, env =>
    bAnd2 bounded (compileBoolFO bounded auxS spec φ env) (compileBoolFO bounded auxS spec ψ env)
  | _, .or φ ψ, env =>
    bOr2 bounded (compileBoolFO bounded auxS spec φ env) (compileBoolFO bounded auxS spec ψ env)
  | _, .imp φ ψ, env =>
    bOr2 bounded (bNot bounded (compileBoolFO bounded auxS spec φ env))
      (compileBoolFO bounded auxS spec ψ env)
  | _, .iff φ ψ, env =>
    bAnd2 bounded
      (bOr2 bounded (bNot bounded (compileBoolFO bounded auxS spec φ env))
        (compileBoolFO bounded auxS spec ψ env))
      (bOr2 bounded (bNot bounded (compileBoolFO bounded auxS spec ψ env))
        (compileBoolFO bounded auxS spec φ env))
  | _, .ex φ, env =>
    bBigOr bounded Finset.univ fun a => compileBoolFO bounded auxS spec φ (Fin.snoc env a)
  | _, .all φ, env =>
    bBigAnd bounded Finset.univ fun a => compileBoolFO bounded auxS spec φ (Fin.snoc env a)

private theorem eval_compileBoolFO {L_static : ℕ → Type} {ars : List ℕ} {n extra : ℕ}
    (bounded : Bool) (w : Fin n → Bool) (ext : Fin extra → Bool)
    (auxS : BoolRelInterp (Fin n) L_static) (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (spec : BoolDynSpec n extra ars)
    (hspec : ∀ {k} (P : DynAux ars k) (args : Fin k → Fin n),
      ext (spec P args) = true ↔ auxD P args) :
    ∀ {v : ℕ} (φ : BoolFOFormula true L_static ars v) (env : Fin v → Fin n),
      (compileBoolFO bounded auxS spec φ env).eval (boolInterp bounded) (Fin.append w ext) 0 = true
        ↔ φ.Realize w auxS auxD env
  | _, .tt, _ => by simp [compileBoolFO, eval_bConst]
  | _, .ff, _ => by simp [compileBoolFO, eval_bConst]
  | _, .inputAt _ x, env => by simp [compileBoolFO, eval_bInput]
  | _, .idxEq x y, env => by simp [compileBoolFO, eval_bConst]
  | _, .idxLt x y, env => by simp [compileBoolFO, eval_bConst]
  | _, .staticRel R args, env => by simp [compileBoolFO, eval_bConst]
  | _, .dynRel P args, env => by
    simp only [compileBoolFO, eval_bInput, Fin.append_right, BoolFOFormula.realize_dynRel]
    exact hspec P (fun j => env (args j))
  | _, .not φ, env => by
    simp only [compileBoolFO, eval_bNot, Bool.not_eq_true', BoolFOFormula.realize_not]
    rw [← Bool.not_eq_true, eval_compileBoolFO bounded w ext auxS auxD spec hspec φ env]
  | _, .and φ ψ, env => by
    simp [compileBoolFO, eval_bAnd2,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec φ env,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec ψ env]
  | _, .or φ ψ, env => by
    simp [compileBoolFO, eval_bOr2,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec φ env,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec ψ env]
  | _, .imp φ ψ, env => by
    simp only [compileBoolFO, eval_bOr2, eval_bNot, Bool.or_eq_true, Bool.not_eq_true',
      BoolFOFormula.realize_imp]
    rw [← Bool.not_eq_true, eval_compileBoolFO bounded w ext auxS auxD spec hspec φ env,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec ψ env]
    tauto
  | _, .iff φ ψ, env => by
    simp only [compileBoolFO, eval_bAnd2, eval_bOr2, eval_bNot, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', BoolFOFormula.realize_iff]
    rw [← Bool.not_eq_true, ← Bool.not_eq_true,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec φ env,
      eval_compileBoolFO bounded w ext auxS auxD spec hspec ψ env]
    tauto
  | _, .ex φ, env => by
    simp only [compileBoolFO, eval_bBigOr, Finset.mem_univ, true_and, BoolFOFormula.realize_ex]
    exact exists_congr fun a =>
      eval_compileBoolFO bounded w ext auxS auxD spec hspec φ (Fin.snoc env a)
  | _, .all φ, env => by
    simp only [compileBoolFO, eval_bBigAnd, Finset.mem_univ, true_implies,
      BoolFOFormula.realize_all]
    exact forall_congr' fun a =>
      eval_compileBoolFO bounded w ext auxS auxD spec hspec φ (Fin.snoc env a)

private theorem compileBoolFO_bounds {L_static : ℕ → Type} {ars : List ℕ} (bounded : Bool) :
    ∀ {v : ℕ} (φ : BoolFOFormula true L_static ars v),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n extra : ℕ) (auxS : BoolRelInterp (Fin n) L_static)
          (spec : BoolDynSpec n extra ars) (env : Fin v → Fin n),
          (compileBoolFO bounded auxS spec φ env).depth ≤
            (if bounded then D * (Nat.log 2 n + 1) else D) ∧
          (compileBoolFO bounded auxS spec φ env).size ≤ s n
  | _, .tt => ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ =>
      ⟨(depth_bConst_le bounded _ true).trans (by cases bounded <;> simp),
        by simp [compileBoolFO, size_bConst]⟩⟩
  | _, .ff => ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ =>
      ⟨(depth_bConst_le bounded _ false).trans (by cases bounded <;> simp),
        by simp [compileBoolFO, size_bConst]⟩⟩
  | _, .inputAt _ _ => ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ _ =>
      by simp [compileBoolFO, depth_bInput, size_bInput]⟩
  | _, .idxEq _ _ => ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ =>
      ⟨(depth_bConst_le bounded _ _).trans (by cases bounded <;> simp),
        by simp [compileBoolFO, size_bConst]⟩⟩
  | _, .idxLt _ _ => ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ =>
      ⟨(depth_bConst_le bounded _ _).trans (by cases bounded <;> simp),
        by simp [compileBoolFO, size_bConst]⟩⟩
  | _, .staticRel _ _ => ⟨1, fun _ => 1, by fun_prop, fun n _ _ _ _ =>
      ⟨(depth_bConst_le bounded _ _).trans (by cases bounded <;> simp),
        by simp [compileBoolFO, size_bConst]⟩⟩
  | _, .dynRel _ _ => ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ _ =>
      by simp [compileBoolFO, depth_bInput, size_bInput]⟩
  | _, .not φ => by
    obtain ⟨D, s, _, ih⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    refine ⟨D + 1, fun n => s n + 1, by fun_prop, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd, hsz⟩ := ih n extra auxS spec env
    refine ⟨(depth_bNot_le bounded _ hd).trans ?_,
      by rw [compileBoolFO, size_bNot]; dsimp only; omega⟩
    cases bounded <;> simp [add_mul]
  | _, .and φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := ih₁ n extra auxS spec env
    obtain ⟨hd₂, hsz₂⟩ := ih₂ n extra auxS spec env
    have hm₁ : (compileBoolFO bounded auxS spec φ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₁.trans (le_max_left D₁ D₂)
      · simpa using hd₁.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    have hm₂ : (compileBoolFO bounded auxS spec ψ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₂.trans (le_max_right D₁ D₂)
      · simpa using hd₂.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
    refine ⟨(depth_bAnd2_le bounded _ _ hm₁ hm₂).trans ?_,
      by rw [compileBoolFO, size_bAnd2]; dsimp only; omega⟩
    cases bounded <;> simp [add_mul]
  | _, .or φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded ψ
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := ih₁ n extra auxS spec env
    obtain ⟨hd₂, hsz₂⟩ := ih₂ n extra auxS spec env
    have hm₁ : (compileBoolFO bounded auxS spec φ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₁.trans (le_max_left D₁ D₂)
      · simpa using hd₁.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    have hm₂ : (compileBoolFO bounded auxS spec ψ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₂.trans (le_max_right D₁ D₂)
      · simpa using hd₂.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
    refine ⟨(depth_bOr2_le bounded _ _ hm₁ hm₂).trans ?_,
      by rw [compileBoolFO, size_bOr2]; dsimp only; omega⟩
    cases bounded <;> simp [add_mul]
  | _, .imp φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded ψ
    refine ⟨max D₁ D₂ + 2, fun n => s₁ n + s₂ n + 2, by fun_prop, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := ih₁ n extra auxS spec env
    obtain ⟨hd₂, hsz₂⟩ := ih₂ n extra auxS spec env
    have hm₁ : (bNot bounded (compileBoolFO bounded auxS spec φ env)).depth ≤
        (if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂) + 1 := by
      apply depth_bNot_le
      cases bounded
      · simpa using hd₁.trans (le_max_left D₁ D₂)
      · simpa using hd₁.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    have hm₂ : (compileBoolFO bounded auxS spec ψ env).depth ≤
        (if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂) + 1 := by
      cases bounded
      · simpa using hd₂.trans ((le_max_right D₁ D₂).trans (Nat.le_succ _))
      · simpa using hd₂.trans ((Nat.mul_le_mul_right _ (le_max_right D₁ D₂)).trans (Nat.le_succ _))
    refine ⟨(depth_bOr2_le bounded _ _ hm₁ hm₂).trans ?_,
      by simp only [compileBoolFO, size_bOr2, size_bNot]; omega⟩
    cases bounded <;> simp [add_mul]; omega
  | _, .iff φ ψ => by
    obtain ⟨D₁, s₁, _, ih₁⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    obtain ⟨D₂, s₂, _, ih₂⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded ψ
    refine ⟨max D₁ D₂ + 3, fun n => 2 * (s₁ n + s₂ n) + 5, by fun_prop,
      fun n extra auxS spec env => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := ih₁ n extra auxS spec env
    obtain ⟨hd₂, hsz₂⟩ := ih₂ n extra auxS spec env
    have hm₁ : (compileBoolFO bounded auxS spec φ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₁.trans (le_max_left D₁ D₂)
      · simpa using hd₁.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    have hm₂ : (compileBoolFO bounded auxS spec ψ env).depth ≤
        if bounded then max D₁ D₂ * (Nat.log 2 n + 1) else max D₁ D₂ := by
      cases bounded
      · simpa using hd₂.trans (le_max_right D₁ D₂)
      · simpa using hd₂.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
    have ha := depth_bOr2_le bounded _ _ (depth_bNot_le bounded _ hm₁) (hm₂.trans (Nat.le_succ _))
    have hb := depth_bOr2_le bounded _ _ (depth_bNot_le bounded _ hm₂) (hm₁.trans (Nat.le_succ _))
    refine ⟨(depth_bAnd2_le bounded _ _ ha hb).trans ?_,
      by simp only [compileBoolFO, size_bAnd2, size_bOr2, size_bNot]; omega⟩
    cases bounded <;> simp [add_mul]; omega
  | _, .ex φ => by
    obtain ⟨D, s, _, ih⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    refine ⟨D + 3, fun n => n * (s n + 1) + 1, by fun_prop, fun n extra auxS spec env => ?_⟩
    have hd := depth_bBigOr_le bounded Finset.univ
      (fun a : Fin n => compileBoolFO bounded auxS spec φ (Fin.snoc env a))
      (fun a _ => (ih n extra auxS spec (Fin.snoc env a)).1)
    have hsz := size_bBigOr_le bounded Finset.univ
      (fun a : Fin n => compileBoolFO bounded auxS spec φ (Fin.snoc env a))
      (fun a _ => (ih n extra auxS spec (Fin.snoc env a)).2)
    simp only [Finset.card_univ, Fintype.card_fin] at hd hsz
    refine ⟨hd.trans ?_, hsz⟩
    cases bounded <;> simp [add_mul]; omega
  | _, .all φ => by
    obtain ⟨D, s, _, ih⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    refine ⟨D + 3, fun n => n * (s n + 1) + 1, by fun_prop, fun n extra auxS spec env => ?_⟩
    have hd := depth_bBigAnd_le bounded Finset.univ
      (fun a : Fin n => compileBoolFO bounded auxS spec φ (Fin.snoc env a))
      (fun a _ => (ih n extra auxS spec (Fin.snoc env a)).1)
    have hsz := size_bBigAnd_le bounded Finset.univ
      (fun a : Fin n => compileBoolFO bounded auxS spec φ (Fin.snoc env a))
      (fun a _ => (ih n extra auxS spec (Fin.snoc env a)).2)
    simp only [Finset.card_univ, Fintype.card_fin] at hd hsz
    refine ⟨hd.trans ?_, hsz⟩
    cases bounded <;> simp [add_mul]; omega

/-- Syntactic key indexing all `.base` leaves inside a `GPRBodyFormula`. -/
private def GPRBaseKey (n i c kExtra : ℕ) {L_static : ℕ → Type} {ars : List ℕ}
    {bounded : Bool} {kFix : ℕ} :
    ∀ {m : ℕ}, GPRBodyFormula L_static ars i bounded kFix c kExtra m → Type
  | _, .base _ => Unit
  | _, .recCall _ => Empty
  | _, .and θ₁ θ₂ => GPRBaseKey n i c kExtra θ₁ ⊕ GPRBaseKey n i c kExtra θ₂
  | _, .or θ₁ θ₂ => GPRBaseKey n i c kExtra θ₁ ⊕ GPRBaseKey n i c kExtra θ₂
  | _, .guardedEx _ body => RecCoord n i c kExtra × GPRBaseKey n i c kExtra body
  | _, .guardedAll _ body => RecCoord n i c kExtra × GPRBaseKey n i c kExtra body

@[instance_reducible]
private def instFintypeGPRBaseKey (n i c kExtra : ℕ) {L_static : ℕ → Type} {ars : List ℕ}
    {bounded : Bool} {kFix : ℕ} :
    ∀ {m : ℕ} (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m),
      Fintype (GPRBaseKey n i c kExtra θ)
  | _, .base _ => inferInstanceAs (Fintype Unit)
  | _, .recCall _ => inferInstanceAs (Fintype Empty)
  | _, .and θ₁ θ₂ =>
    let _ := instFintypeGPRBaseKey n i c kExtra θ₁
    let _ := instFintypeGPRBaseKey n i c kExtra θ₂
    inferInstanceAs (Fintype (_ ⊕ _))
  | _, .or θ₁ θ₂ =>
    let _ := instFintypeGPRBaseKey n i c kExtra θ₁
    let _ := instFintypeGPRBaseKey n i c kExtra θ₂
    inferInstanceAs (Fintype (_ ⊕ _))
  | _, .guardedEx _ body =>
    let _ := instFintypeGPRBaseKey n i c kExtra body
    inferInstanceAs (Fintype (RecCoord n i c kExtra × _))
  | _, .guardedAll _ body =>
    let _ := instFintypeGPRBaseKey n i c kExtra body
    inferInstanceAs (Fintype (RecCoord n i c kExtra × _))

private theorem gprBaseKey_card_poly {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m),
      ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
        ∀ n : ℕ, @Fintype.card (GPRBaseKey n i c kExtra θ)
          (instFintypeGPRBaseKey n i c kExtra θ) ≤ s n
  | _, .base _ => ⟨fun _ => 1, by fun_prop, fun _ => le_rfl⟩
  | _, .recCall _ => ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩
  | _, .and θ₁ θ₂ => by
    obtain ⟨s₁, _, h₁⟩ := gprBaseKey_card_poly θ₁
    obtain ⟨s₂, _, h₂⟩ := gprBaseKey_card_poly θ₂
    refine ⟨fun n => s₁ n + s₂ n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeGPRBaseKey n i c kExtra θ₁
    let _ := instFintypeGPRBaseKey n i c kExtra θ₂
    change Fintype.card (GPRBaseKey n i c kExtra θ₁ ⊕ GPRBaseKey n i c kExtra θ₂) ≤ s₁ n + s₂ n
    rw [Fintype.card_sum]; exact Nat.add_le_add (h₁ n) (h₂ n)
  | _, .or θ₁ θ₂ => by
    obtain ⟨s₁, _, h₁⟩ := gprBaseKey_card_poly θ₁
    obtain ⟨s₂, _, h₂⟩ := gprBaseKey_card_poly θ₂
    refine ⟨fun n => s₁ n + s₂ n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeGPRBaseKey n i c kExtra θ₁
    let _ := instFintypeGPRBaseKey n i c kExtra θ₂
    change Fintype.card (GPRBaseKey n i c kExtra θ₁ ⊕ GPRBaseKey n i c kExtra θ₂) ≤ s₁ n + s₂ n
    rw [Fintype.card_sum]; exact Nat.add_le_add (h₁ n) (h₂ n)
  | _, .guardedEx _ body => by
    obtain ⟨sb, _, hb⟩ := gprBaseKey_card_poly body
    refine ⟨fun n => n ^ (i * c + kExtra) * sb n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeGPRBaseKey n i c kExtra body
    change Fintype.card (RecCoord n i c kExtra × GPRBaseKey n i c kExtra body) ≤ _
    rw [Fintype.card_prod, Fintype.card_congr (recCoordEquivTuple n i c kExtra)]
    simpa using Nat.mul_le_mul_left _ (hb n)
  | _, .guardedAll _ body => by
    obtain ⟨sb, _, hb⟩ := gprBaseKey_card_poly body
    refine ⟨fun n => n ^ (i * c + kExtra) * sb n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeGPRBaseKey n i c kExtra body
    change Fintype.card (RecCoord n i c kExtra × GPRBaseKey n i c kExtra body) ≤ _
    rw [Fintype.card_prod, Fintype.card_congr (recCoordEquivTuple n i c kExtra)]
    simpa using Nat.mul_le_mul_left _ (hb n)

private noncomputable def compileGPRBaseLeaf {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n extra : ℕ}
    (auxS : BoolRelInterp (Fin n) L_static) (spec : BoolDynSpec n extra ars)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) →
      GPRBaseKey n i c kExtra θ → Circuit (boolSig bounded) (n + extra) 1
  | _, zs, .base φ => fun _ => compileBoolFO bounded auxS spec φ (bodyEnv x y zs)
  | _, _, .recCall _ => fun e => nomatch e
  | _, zs, .and θ₁ θ₂ => fun
    | .inl k => compileGPRBaseLeaf auxS spec x y zs θ₁ k
    | .inr k => compileGPRBaseLeaf auxS spec x y zs θ₂ k
  | _, zs, .or θ₁ θ₂ => fun
    | .inl k => compileGPRBaseLeaf auxS spec x y zs θ₁ k
    | .inr k => compileGPRBaseLeaf auxS spec x y zs θ₂ k
  | _, zs, .guardedEx _ body => fun (z, k) =>
    compileGPRBaseLeaf auxS spec x y (Fin.snoc zs z) body k
  | _, zs, .guardedAll _ body => fun (z, k) =>
    compileGPRBaseLeaf auxS spec x y (Fin.snoc zs z) body k

private theorem compileGPRBaseLeaf_bounds {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n extra : ℕ) (auxS : BoolRelInterp (Fin n) L_static)
          (spec : BoolDynSpec n extra ars)
          (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
          (zs : Fin m → RecCoord n i c kExtra) (k : GPRBaseKey n i c kExtra θ),
          (compileGPRBaseLeaf auxS spec x y zs θ k).depth ≤
            (if bounded then D * (Nat.log 2 n + 1) else D) ∧
          (compileGPRBaseLeaf auxS spec x y zs θ k).size ≤ s n
  | _, .base φ => by
    obtain ⟨D, s, hs, h⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded φ
    exact ⟨D, s, hs, fun n extra auxS spec x y zs () => h n extra auxS spec (bodyEnv x y zs)⟩
  | _, .recCall _ => ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ _ _ _ e => nomatch e⟩
  | _, .and θ₁ θ₂ => by
    obtain ⟨D₁, s₁, _, h₁⟩ := compileGPRBaseLeaf_bounds θ₁
    obtain ⟨D₂, s₂, _, h₂⟩ := compileGPRBaseLeaf_bounds θ₂
    refine ⟨max D₁ D₂, fun n => s₁ n + s₂ n, by fun_prop, fun n extra auxS spec x y zs k => ?_⟩
    cases k with
    | inl k =>
      obtain ⟨hd, hsz⟩ := h₁ n extra auxS spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_right _ _)⟩
      cases bounded
      · simpa [compileGPRBaseLeaf] using hd.trans (le_max_left D₁ D₂)
      · simpa [compileGPRBaseLeaf] using hd.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    | inr k =>
      obtain ⟨hd, hsz⟩ := h₂ n extra auxS spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_left _ _)⟩
      cases bounded
      · simpa [compileGPRBaseLeaf] using hd.trans (le_max_right D₁ D₂)
      · simpa [compileGPRBaseLeaf] using hd.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
  | _, .or θ₁ θ₂ => by
    obtain ⟨D₁, s₁, _, h₁⟩ := compileGPRBaseLeaf_bounds θ₁
    obtain ⟨D₂, s₂, _, h₂⟩ := compileGPRBaseLeaf_bounds θ₂
    refine ⟨max D₁ D₂, fun n => s₁ n + s₂ n, by fun_prop, fun n extra auxS spec x y zs k => ?_⟩
    cases k with
    | inl k =>
      obtain ⟨hd, hsz⟩ := h₁ n extra auxS spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_right _ _)⟩
      cases bounded
      · simpa [compileGPRBaseLeaf] using hd.trans (le_max_left D₁ D₂)
      · simpa [compileGPRBaseLeaf] using hd.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    | inr k =>
      obtain ⟨hd, hsz⟩ := h₂ n extra auxS spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_left _ _)⟩
      cases bounded
      · simpa [compileGPRBaseLeaf] using hd.trans (le_max_right D₁ D₂)
      · simpa [compileGPRBaseLeaf] using hd.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
  | _, .guardedEx _ body => by
    obtain ⟨D, s, hs, h⟩ := compileGPRBaseLeaf_bounds body
    exact ⟨D, s, hs, fun n extra auxS spec x y zs ⟨z, k⟩ =>
      h n extra auxS spec x y (Fin.snoc zs z) k⟩
  | _, .guardedAll _ body => by
    obtain ⟨D, s, hs, h⟩ := compileGPRBaseLeaf_bounds body
    exact ⟨D, s, hs, fun n extra auxS spec x y zs ⟨z, k⟩ =>
      h n extra auxS spec x y (Fin.snoc zs z) k⟩

/-- Constant-depth single-round table update circuit for a `GPRBodyFormula` on `M + N` wires. -/
private noncomputable def compileGPRBodyStep {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n M N : ℕ}
    (auxS : BoolRelInterp (Fin n) L_static)
    (argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m) →
      (GPRBaseKey n i c kExtra θ → Fin M) → Circuit (boolSig bounded) (M + N) 1
  | _, _, .base _, lk => bInput bounded (M + N) (Fin.castAdd N (lk ()))
  | _, zs, .recCall idx, _ => bInput bounded (M + N) (Fin.natAdd M (argWire x (zs idx)))
  | _, zs, .and θ₁ θ₂, lk =>
    bAnd2 bounded (compileGPRBodyStep auxS argWire x y zs θ₁ (lk ∘ .inl))
      (compileGPRBodyStep auxS argWire x y zs θ₂ (lk ∘ .inr))
  | _, zs, .or θ₁ θ₂, lk =>
    bOr2 bounded (compileGPRBodyStep auxS argWire x y zs θ₁ (lk ∘ .inl))
      (compileGPRBodyStep auxS argWire x y zs θ₂ (lk ∘ .inr))
  | _, zs, .guardedEx ξ body, lk =>
    bBigOr bounded (activeGPRGuardSet bounded auxS x y zs ξ) fun z =>
      compileGPRBodyStep auxS argWire x y (Fin.snoc zs z) body (fun k => lk (z, k))
  | _, zs, .guardedAll ξ body, lk =>
    bBigAnd bounded (activeGPRGuardSet bounded auxS x y zs ξ) fun z =>
      compileGPRBodyStep auxS argWire x y (Fin.snoc zs z) body (fun k => lk (z, k))

private theorem eval_compileGPRBodyStep {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra n extra M N : ℕ}
    (w : Fin n → Bool) (ext : Fin extra → Bool)
    (auxS : BoolRelInterp (Fin n) L_static) (auxD : BoolRelInterp (Fin n) (DynAux ars))
    (spec : BoolDynSpec n extra ars)
    (hspec : ∀ {k} (P : DynAux ars k) (args : Fin k → Fin n),
      ext (spec P args) = true ↔ auxD P args)
    (argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N)
    (baseVals : Fin M → Bool) (tabVals : Fin N → Bool)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ} (zs : Fin m → RecCoord n i c kExtra)
      (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m)
      (lk : GPRBaseKey n i c kExtra θ → Fin M),
      (∀ k, baseVals (lk k) =
        (compileGPRBaseLeaf auxS spec x y zs θ k).eval (boolInterp bounded) (Fin.append w ext) 0) →
      ((compileGPRBodyStep auxS argWire x y zs θ lk).eval (boolInterp bounded)
          (Fin.append baseVals tabVals) 0 = true ↔
        θ.Realize w auxS auxD x y (fun z => tabVals (argWire x z) = true) zs)
  | _, zs, .base φ, lk, hlk => by
    simp only [compileGPRBodyStep, eval_bInput, Fin.append_left, hlk (), compileGPRBaseLeaf,
      GPRBodyFormula.realize_base]
    exact eval_compileBoolFO bounded w ext auxS auxD spec hspec φ (bodyEnv x y zs)
  | _, _, .recCall _, _, _ => by simp [compileGPRBodyStep, eval_bInput]
  | _, zs, .and θ₁ θ₂, lk, hlk => by
    simp only [compileGPRBodyStep, eval_bAnd2, Bool.and_eq_true, GPRBodyFormula.realize_and]
    exact and_congr
      (eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y zs θ₁
        (lk ∘ .inl) (fun k => hlk (.inl k)))
      (eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y zs θ₂
        (lk ∘ .inr) (fun k => hlk (.inr k)))
  | _, zs, .or θ₁ θ₂, lk, hlk => by
    simp only [compileGPRBodyStep, eval_bOr2, Bool.or_eq_true, GPRBodyFormula.realize_or]
    exact or_congr
      (eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y zs θ₁
        (lk ∘ .inl) (fun k => hlk (.inl k)))
      (eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y zs θ₂
        (lk ∘ .inr) (fun k => hlk (.inr k)))
  | _, zs, .guardedEx ξ body, lk, hlk => by
    simp only [compileGPRBodyStep, eval_bBigOr, GPRBodyFormula.realize_guardedEx]
    exact exists_congr fun z => and_congr_right fun _ =>
      eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y
        (Fin.snoc zs z) body (fun k => lk (z, k)) (fun k => hlk (z, k))
  | _, zs, .guardedAll ξ body, lk, hlk => by
    simp only [compileGPRBodyStep, eval_bBigAnd, GPRBodyFormula.realize_guardedAll]
    exact forall_congr' fun z => imp_congr_right fun _ =>
      eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals tabVals x y
        (Fin.snoc zs z) body (fun k => lk (z, k)) (fun k => hlk (z, k))

private theorem compileGPRBodyStep_bounds {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (θ : GPRBodyFormula L_static ars i bounded kFix c kExtra m),
      ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n M N : ℕ) (auxS : BoolRelInterp (Fin n) L_static)
          (aw : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N)
          (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
          (zs : Fin m → RecCoord n i c kExtra) (lk : GPRBaseKey n i c kExtra θ → Fin M),
          (compileGPRBodyStep auxS aw x y zs θ lk).depth ≤ D ∧
          (compileGPRBodyStep auxS aw x y zs θ lk).size ≤ s n
  | _, .base _ => ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ _ _ _ _ _ =>
      by simp [compileGPRBodyStep, depth_bInput, size_bInput]⟩
  | _, .recCall _ => ⟨0, fun _ => 0, by fun_prop, fun _ _ _ _ _ _ _ _ _ =>
      by simp [compileGPRBodyStep, depth_bInput, size_bInput]⟩
  | _, .and θ₁ θ₂ => by
    obtain ⟨D₁, s₁, _, h₁⟩ := compileGPRBodyStep_bounds θ₁
    obtain ⟨D₂, s₂, _, h₂⟩ := compileGPRBodyStep_bounds θ₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop,
      fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := h₁ n M N auxS aw x y zs (lk ∘ .inl)
    obtain ⟨hd₂, hsz₂⟩ := h₂ n M N auxS aw x y zs (lk ∘ .inr)
    exact ⟨depth_bAnd2_le bounded _ _ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      by rw [compileGPRBodyStep, size_bAnd2]; dsimp only; omega⟩
  | _, .or θ₁ θ₂ => by
    obtain ⟨D₁, s₁, _, h₁⟩ := compileGPRBodyStep_bounds θ₁
    obtain ⟨D₂, s₂, _, h₂⟩ := compileGPRBodyStep_bounds θ₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, by fun_prop,
      fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd₁, hsz₁⟩ := h₁ n M N auxS aw x y zs (lk ∘ .inl)
    obtain ⟨hd₂, hsz₂⟩ := h₂ n M N auxS aw x y zs (lk ∘ .inr)
    exact ⟨depth_bOr2_le bounded _ _ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      by rw [compileGPRBodyStep, size_bOr2]; dsimp only; omega⟩
  | _, .guardedEx ξ body => by
    obtain ⟨D, s, _, h⟩ := compileGPRBodyStep_bounds body
    refine ⟨D + 3, fun n => n ^ (i * c + kExtra) * (s n + 1) + 1, by fun_prop,
      fun n M N auxS aw x y zs lk => ?_⟩
    have hcardLe : (activeGPRGuardSet bounded auxS x y zs ξ).card ≤ n ^ (i * c + kExtra) := by
      calc (activeGPRGuardSet bounded auxS x y zs ξ).card
          ≤ Fintype.card (RecCoord n i c kExtra) := Finset.card_le_univ _
        _ = n ^ (i * c + kExtra) := by
          rw [Fintype.card_congr (recCoordEquivTuple n i c kExtra)]; simp
    have hd := depth_bBigOr_le bounded (activeGPRGuardSet bounded auxS x y zs ξ)
      (fun z => compileGPRBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k)))
      (fun z _ => (h n M N auxS aw x y _ _).1)
    have hsz := size_bBigOr_le bounded (activeGPRGuardSet bounded auxS x y zs ξ)
      (fun z => compileGPRBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k)))
      (fun z _ => (h n M N auxS aw x y _ _).2)
    refine ⟨hd.trans ?_, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcardLe) 1)⟩
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hc2 := card_activeGPRGuardSet_le_two auxS x y zs ξ
      have hlog : Nat.log 2 (activeGPRGuardSet true auxS x y zs ξ).card ≤ 1 := by
        calc Nat.log 2 (activeGPRGuardSet true auxS x y zs ξ).card ≤ Nat.log 2 2 :=
              Nat.log_mono_right hc2
          _ = 1 := by decide
      omega
  | _, .guardedAll ξ body => by
    obtain ⟨D, s, _, h⟩ := compileGPRBodyStep_bounds body
    refine ⟨D + 3, fun n => n ^ (i * c + kExtra) * (s n + 1) + 1, by fun_prop,
      fun n M N auxS aw x y zs lk => ?_⟩
    have hcardLe : (activeGPRGuardSet bounded auxS x y zs ξ).card ≤ n ^ (i * c + kExtra) := by
      calc (activeGPRGuardSet bounded auxS x y zs ξ).card
          ≤ Fintype.card (RecCoord n i c kExtra) := Finset.card_le_univ _
        _ = n ^ (i * c + kExtra) := by
          rw [Fintype.card_congr (recCoordEquivTuple n i c kExtra)]; simp
    have hd := depth_bBigAnd_le bounded (activeGPRGuardSet bounded auxS x y zs ξ)
      (fun z => compileGPRBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k)))
      (fun z _ => (h n M N auxS aw x y _ _).1)
    have hsz := size_bBigAnd_le bounded (activeGPRGuardSet bounded auxS x y zs ξ)
      (fun z => compileGPRBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k)))
      (fun z _ => (h n M N auxS aw x y _ _).2)
    refine ⟨hd.trans ?_, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcardLe) 1)⟩
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hc2 := card_activeGPRGuardSet_le_two auxS x y zs ξ
      have hlog : Nat.log 2 (activeGPRGuardSet true auxS x y zs ξ).card ≤ 1 := by
        calc Nat.log 2 (activeGPRGuardSet true auxS x y zs ξ).card ≤ Nat.log 2 2 :=
              Nat.log_mono_right hc2
          _ = 1 := by decide
      omega

private theorem compile_gprRecBind_table {L_static : ℕ → Type} {ars : List ℕ}
    {i : ℕ} {bounded : Bool} (hi : bounded = true → 1 ≤ i) {kFix c kExtra : ℕ}
    (body : GPRBodyFormula L_static ars i bounded kFix c kExtra 0) :
    ∃ (cDepth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n extra : ℕ) (auxS : BoolRelInterp (Fin n) L_static) (spec : BoolDynSpec n extra ars),
        let N_table := n ^ (kFix + (i * c + kExtra))
        let argEquiv : Fin N_table ≃ (Fin (kFix + (i * c + kExtra)) → Fin n) :=
          (Fintype.equivFinOfCardEq (by simp [N_table])).symm
        ∃ tabCirc : Circuit (boolSig bounded) (n + extra) N_table,
          tabCirc.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i ∧
          tabCirc.size ≤ s n ∧
          ∀ (w : Fin n → Bool) (ext : Fin extra → Bool) (auxD : BoolRelInterp (Fin n) (DynAux ars)),
            (∀ {k} (P : DynAux ars k) (args : Fin k → Fin n),
              ext (spec P args) = true ↔ auxD P args) →
            ∀ j : Fin N_table,
              tabCirc.eval (boolInterp bounded) (Fin.append w ext) j = true ↔
                gprRecPred body w auxS auxD (argEquiv j) := by
  obtain ⟨D_base, s_base, _, hBase⟩ := compileGPRBaseLeaf_bounds body
  obtain ⟨s_key, _, hKey⟩ := gprBaseKey_card_poly body
  obtain ⟨D_step, s_step, _, hStep⟩ := compileGPRBodyStep_bounds body
  let ar := kFix + (i * c + kExtra)
  let cDepth := (c + 2) ^ i * D_step + (D_base + 1)
  let s : ℕ → ℕ := fun n =>
    ((c + 2) * (n + 1)) ^ i * (n ^ ar * s_step n) +
      (n ^ ar * s_key n * s_base n + n ^ ar)
  refine ⟨cDepth, s, by dsimp only [s]; fun_prop, fun n extra auxS spec => ?_⟩
  let N_table := n ^ ar
  let argEquiv : Fin N_table ≃ (Fin ar → Fin n) :=
    (Fintype.equivFinOfCardEq (by simp [N_table])).symm
  let splitArg : (Fin ar → Fin n) → (Fin kFix → Fin n) × RecCoord n i c kExtra :=
    fun a => (fun j => a (Fin.castAdd (i * c + kExtra) j),
      tupleToRecCoord fun j => a (Fin.natAdd kFix j))
  let joinArg : (Fin kFix → Fin n) → RecCoord n i c kExtra → (Fin ar → Fin n) :=
    fun x y => Fin.append x (recCoordToTuple y)
  have hsplitJoin : ∀ x y, splitArg (joinArg x y) = (x, y) := by
    intro x y; apply Prod.ext
    · funext j; simp [splitArg, joinArg]
    · simp only [splitArg, joinArg, Fin.append_right]; exact tupleToRecCoord_recCoordToTuple y
  let argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N_table :=
    fun x y => argEquiv.symm (joinArg x y)
  let _ : Fintype (GPRBaseKey n i c kExtra body) := instFintypeGPRBaseKey n i c kExtra body
  let M_base := Fintype.card (Fin N_table × GPRBaseKey n i c kExtra body)
  let baseEquiv : Fin M_base ≃ Fin N_table × GPRBaseKey n i c kExtra body :=
    (Fintype.equivFin _).symm
  let baseCirc : Circuit (boolSig bounded) (n + extra) M_base :=
    Circuit.pi fun p : Fin M_base =>
      let ab := baseEquiv p
      let xy := splitArg (argEquiv ab.1)
      compileGPRBaseLeaf auxS spec xy.1 xy.2 Fin.elim0 body ab.2
  let stepTable : Circuit (boolSig bounded) (M_base + N_table) N_table :=
    Circuit.pi fun j : Fin N_table =>
      let xy := splitArg (argEquiv j)
      compileGPRBodyStep auxS argWire xy.1 xy.2 Fin.elim0 body (fun k => baseEquiv.symm (j, k))
  let stepAll : Circuit (boolSig bounded) (M_base + N_table) (M_base + N_table) :=
    (Circuit.wiring (boolSig bounded) (Fin.castAdd N_table)).append stepTable
  let initCirc : Circuit (boolSig bounded) (n + extra) (M_base + N_table) :=
    baseCirc.append (Circuit.pi fun _ : Fin N_table => bConst bounded (n + extra) false)
  let T : ℕ := (Nat.log 2 (n ^ c) + 2) ^ i
  let tabCirc : Circuit (boolSig bounded) (n + extra) N_table :=
    ((stepAll.iterate T).comp initCirc).comapOutputs (Fin.natAdd M_base)
  have hTle : T ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := by
    have hlog : Nat.log 2 (n ^ c) ≤ c * (Nat.log 2 n + 1) := by
      cases c with
      | zero => simp
      | succ c' =>
        by_cases hn : n = 0
        · subst hn; simp
        · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
          have hpow : n ^ (c' + 1) < 2 ^ ((c' + 1) * (Nat.log 2 n + 1)) := by
            rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left hlt (by omega)
          exact le_of_lt ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr hpow)
    have hbase : Nat.log 2 (n ^ c) + 2 ≤ (c + 2) * (Nat.log 2 n + 1) := by
      calc Nat.log 2 (n ^ c) + 2 ≤ c * (Nat.log 2 n + 1) + 2 * (Nat.log 2 n + 1) := by omega
        _ = (c + 2) * (Nat.log 2 n + 1) := by ring
    calc T ≤ ((c + 2) * (Nat.log 2 n + 1)) ^ i := Nat.pow_le_pow_left hbase i
      _ = (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := mul_pow _ _ _
  have hTpoly : T ≤ ((c + 2) * (n + 1)) ^ i := by
    have hlog : Nat.log 2 n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log_le_self 2 n) 1
    calc T ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := hTle
      _ ≤ (c + 2) ^ i * (n + 1) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog i)
      _ = ((c + 2) * (n + 1)) ^ i := (mul_pow _ _ _).symm
  have hBaseDepth : baseCirc.depth ≤ D_base * (Nat.log 2 n + 1) ^ i := by
    refine Circuit.depth_pi_le _ fun p => ?_
    let xy := splitArg (argEquiv (baseEquiv p).1)
    have hd := (hBase n extra auxS spec xy.1 xy.2 Fin.elim0 (baseEquiv p).2).1
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact hd.trans (Nat.le_mul_of_pos_right D_base (pow_pos (Nat.succ_pos _) i))
    · simp only [↓reduceIte] at hd
      have hpow : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ i :=
        le_self_pow₀ (Nat.succ_pos _) (by have := hi rfl; omega)
      exact hd.trans (Nat.mul_le_mul_left D_base hpow)
  have hStepDepth : stepAll.depth ≤ D_step := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · rw [Circuit.depth_wiring]; exact Nat.zero_le _
    · refine Circuit.depth_pi_le _ fun j => ?_
      let xy := splitArg (argEquiv j)
      exact (hStep n M_base N_table auxS argWire xy.1 xy.2 Fin.elim0 _).1
  have hInitDepth : initCirc.depth ≤ (D_base + 1) * (Nat.log 2 n + 1) ^ i := by
    have h1 : initCirc.depth ≤ max (D_base * (Nat.log 2 n + 1) ^ i) 1 := by
      refine (Circuit.depth_append_le _ _).trans (max_le (hBaseDepth.trans (le_max_left _ _)) ?_)
      refine Circuit.depth_pi_le _ fun _ =>
        (depth_bConst_le bounded _ false).trans (le_max_right _ _)
    have h1pow : 1 ≤ (Nat.log 2 n + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
    have hmax : max (D_base * (Nat.log 2 n + 1) ^ i) 1 ≤ (D_base + 1) * (Nat.log 2 n + 1) ^ i := by
      rw [add_mul, one_mul]
      exact max_le (Nat.le_add_right _ _) (h1pow.trans (Nat.le_add_left _ _))
    exact h1.trans hmax
  have hTabDepth : tabCirc.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i := by
    have h4 : T * D_step ≤ (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i := by
      calc T * D_step ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i * D_step :=
            Nat.mul_le_mul_right D_step hTle
        _ = (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i := by ring
    calc tabCirc.depth
        ≤ ((stepAll.iterate T).comp initCirc).depth :=
          (Circuit.depth_le_iff _).mpr fun j =>
            ((stepAll.iterate T).comp initCirc).outputDepths_le_depth _
      _ ≤ (stepAll.iterate T).depth + initCirc.depth := Circuit.depth_comp_le _ _
      _ ≤ T * D_step + (D_base + 1) * (Nat.log 2 n + 1) ^ i :=
        Nat.add_le_add ((Circuit.depth_iterate_le _ _).trans (Nat.mul_le_mul_left T hStepDepth))
          hInitDepth
      _ ≤ (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i + (D_base + 1) * (Nat.log 2 n + 1) ^ i :=
        Nat.add_le_add_right h4 _
      _ = cDepth * (Nat.log 2 n + 1) ^ i := by dsimp only [cDepth]; ring
  have hMle : M_base ≤ n ^ ar * s_key n := by
    change Fintype.card (Fin N_table × GPRBaseKey n i c kExtra body) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left (n ^ ar) (hKey n)
  have hBaseSize : baseCirc.size ≤ n ^ ar * s_key n * s_base n := by
    rw [Circuit.size_pi]
    have hsum : (∑ p : Fin M_base,
        (compileGPRBaseLeaf auxS spec (splitArg (argEquiv (baseEquiv p).1)).1
          (splitArg (argEquiv (baseEquiv p).1)).2 Fin.elim0 body (baseEquiv p).2).size) ≤
        ∑ _ : Fin M_base, s_base n :=
      Finset.sum_le_sum fun p _ => (hBase n extra auxS spec _ _ Fin.elim0 (baseEquiv p).2).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right (s_base n) hMle)
  have hStepSize : stepAll.size ≤ n ^ ar * s_step n := by
    rw [Circuit.size_append, Circuit.size_wiring, zero_add, Circuit.size_pi]
    have hsum : (∑ j : Fin N_table,
        (compileGPRBodyStep auxS argWire (splitArg (argEquiv j)).1 (splitArg (argEquiv j)).2
          Fin.elim0 body (fun k => baseEquiv.symm (j, k))).size) ≤ ∑ _ : Fin N_table, s_step n :=
      Finset.sum_le_sum fun j _ =>
        (hStep n M_base N_table auxS argWire _ _ Fin.elim0 _).2
    simpa [Finset.sum_const, N_table] using hsum
  have hTabSize : tabCirc.size ≤ s n := by
    have hconstSz : (Circuit.pi fun _ : Fin N_table => bConst bounded (n + extra) false).size =
        n ^ ar := by
      simp [Circuit.size_pi, size_bConst, N_table]
    change ((stepAll.iterate T).comp initCirc).size ≤ s n
    rw [Circuit.size_comp, Circuit.size_iterate, Circuit.size_append, hconstSz, add_comm]
    dsimp only [s]
    exact Nat.add_le_add (Nat.mul_le_mul hTpoly hStepSize) (Nat.add_le_add_right hBaseSize _)
  refine ⟨tabCirc, hTabDepth, hTabSize, fun w ext auxD hspec j => ?_⟩
  let baseVals : Fin M_base → Bool := baseCirc.eval (boolInterp bounded) (Fin.append w ext)
  let initVec : Fin (M_base + N_table) → Bool :=
    initCirc.eval (boolInterp bounded) (Fin.append w ext)
  have hstepLeft : ∀ (v : Fin (M_base + N_table) → Bool) (p : Fin M_base),
      stepAll.eval (boolInterp bounded) v (Fin.castAdd N_table p) = v (Fin.castAdd N_table p) := by
    intro v p; simp [stepAll, Circuit.eval_append, Circuit.eval_wiring]
  have hiterLeft : ∀ (t : ℕ) (p : Fin M_base),
      ((stepAll.eval (boolInterp bounded))^[t] initVec) (Fin.castAdd N_table p) = baseVals p := by
    intro t
    induction t with
    | zero => intro p; simp [initVec, initCirc, Circuit.eval_append, baseVals]
    | succ t ih => intro p; rw [Function.iterate_succ_apply', hstepLeft, ih p]
  have hiterRight : ∀ (t : ℕ) (a : Fin ar → Fin n),
      gfrRank (n ^ c) (fun r => tupleVal ((splitArg a).2.1 r)) < t →
      (((stepAll.eval (boolInterp bounded))^[t] initVec) (Fin.natAdd M_base (argEquiv.symm a)) =
        true ↔ gprRecPred body w auxS auxD a) := by
    intro t
    induction t with
    | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ t ih =>
      intro a hlt
      rw [Function.iterate_succ_apply']
      set v := (stepAll.eval (boolInterp bounded))^[t] initVec
      have hvEq : v = Fin.append baseVals (fun q => v (Fin.natAdd M_base q)) := by
        funext u
        induction u using Fin.addCases with
        | left p => simp [v, hiterLeft t p]
        | right q => simp
      simp only [stepAll, Circuit.eval_append, Fin.append_right, stepTable, Circuit.eval_pi,
        Equiv.apply_symm_apply]
      rw [hvEq, eval_compileGPRBodyStep w ext auxS auxD spec hspec argWire baseVals
        (fun q => v (Fin.natAdd M_base q)) (splitArg a).1 (splitArg a).2 Fin.elim0 body
        (fun k => baseEquiv.symm (argEquiv.symm a, k)) (fun k => by
          simp [baseVals, baseCirc, Circuit.eval_pi])]
      rw [gprRecPred_apply]
      change body.Realize w auxS auxD (splitArg a).1 (splitArg a).2
        (fun z => v (Fin.natAdd M_base (argWire (splitArg a).1 z)) = true) Fin.elim0 ↔
        gprRecVal body w auxS auxD (splitArg a).1 (splitArg a).2
      rw [gprRecVal_eq]
      refine GPRBodyFormula.realize_congr_table w auxS auxD (splitArg a).1 (splitArg a).2 ?_
        Fin.elim0 (fun idx => idx.elim0) body
      intro z hz
      have hrankLt : gfrRank (n ^ c) (fun r => tupleVal (z.1 r)) <
          gfrRank (n ^ c) (fun r => tupleVal ((splitArg a).2.1 r)) :=
        gfrRank_lt_of_strictLexHalfRel (n ^ c) (fun r => tupleVal_le_pow _)
          (fun r => tupleVal_le_pow _) (recCoordGuard_iff.mp hz)
      have hrankLt' : gfrRank (n ^ c) (fun r =>
          tupleVal ((splitArg (joinArg (splitArg a).1 z)).2.1 r)) < t := by
        rw [hsplitJoin]; dsimp only; omega
      have hih := ih (joinArg (splitArg a).1 z) hrankLt'
      rw [gprRecPred_apply] at hih
      have hargEq : gprRecVal body w auxS auxD
          (fun j => joinArg (splitArg a).1 z (Fin.castAdd (i * c + kExtra) j))
          (tupleToRecCoord fun j => joinArg (splitArg a).1 z (Fin.natAdd kFix j)) =
          gprRecVal body w auxS auxD (splitArg a).1 z := by
        have h1 : (fun j => joinArg (splitArg a).1 z (Fin.castAdd (i * c + kExtra) j)) =
            (splitArg a).1 := by funext j; simp [joinArg]
        have h2 : tupleToRecCoord (fun j => joinArg (splitArg a).1 z (Fin.natAdd kFix j)) = z := by
          simp only [joinArg, Fin.append_right]; exact tupleToRecCoord_recCoordToTuple z
        rw [h1, h2]
      rwa [hargEq] at hih
  have hrankAll : gfrRank (n ^ c) (fun r => tupleVal ((splitArg (argEquiv j)).2.1 r)) < T :=
    gfrRank_lt_pow (n ^ c) (fun r => tupleVal_le_pow _)
  simpa [tabCirc, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_iterate, initVec]
    using hiterRight T (argEquiv j) hrankAll

private theorem compile_gprFormula {L_static : ℕ → Type}
    {i : ℕ} {bounded : Bool} (hi : bounded = true → 1 ≤ i) :
    ∀ {ars : List ℕ} {v : ℕ} (φ : GPRFormula L_static i bounded ars v),
      ∃ (cDepth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
        ∀ (n extra : ℕ) (auxS : BoolRelInterp (Fin n) L_static)
          (spec : BoolDynSpec n extra ars) (env : Fin v → Fin n),
          ∃ C : Circuit (boolSig bounded) (n + extra) 1,
            C.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i ∧
            C.size ≤ s n ∧
            ∀ (w : Fin n → Bool) (ext : Fin extra → Bool)
              (auxD : BoolRelInterp (Fin n) (DynAux ars)),
              (∀ {k} (P : DynAux ars k) (args : Fin k → Fin n),
                ext (spec P args) = true ↔ auxD P args) →
              (C.eval (boolInterp bounded) (Fin.append w ext) 0 = true ↔
                φ.Realize w auxS auxD env)
  | ars, _, .fo ψ => by
    obtain ⟨D, s, hs, hψ⟩ := compileBoolFO_bounds (L_static := L_static) (ars := ars) bounded ψ
    refine ⟨D, s, hs, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd, hsz⟩ := hψ n extra auxS spec env
    refine ⟨compileBoolFO bounded auxS spec ψ env, ?_, hsz, fun w ext auxD hspec =>
      (eval_compileBoolFO bounded w ext auxS auxD spec hspec ψ env).trans
        (GPRFormula.realize_fo w auxS auxD env ψ).symm⟩
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact hd.trans (Nat.le_mul_of_pos_right D (pow_pos (Nat.succ_pos _) i))
    · simp only [↓reduceIte] at hd
      have hpow : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ i :=
        le_self_pow₀ (Nat.succ_pos _) (by have := hi rfl; omega)
      exact hd.trans (Nat.mul_le_mul_left D hpow)
  | ars, _, .recBind kFix c kExtra body rest => by
    obtain ⟨cT, sT, _, hT⟩ := compile_gprRecBind_table hi body
    obtain ⟨cR, sR, _, hR⟩ := compile_gprFormula hi rest
    refine ⟨cR + cT, fun n => sR n + sT n, by fun_prop, fun n extra auxS spec env => ?_⟩
    let ar := kFix + (i * c + kExtra)
    let N_table := n ^ ar
    let argEquiv : Fin N_table ≃ (Fin ar → Fin n) :=
      (Fintype.equivFinOfCardEq (by simp [N_table])).symm
    obtain ⟨tabCirc, hdT, hszT, hevalT⟩ := hT n extra auxS spec
    let spec' : BoolDynSpec n (extra + N_table) (ar :: ars) :=
      fun {k} d args =>
        Fin.cases (motive := fun j : Fin (ars.length + 1) =>
            (ar :: ars)[j] = k → Fin (extra + N_table))
          (fun h0 => Fin.natAdd extra (argEquiv.symm (args ∘ Fin.cast h0)))
          (fun j' hj' => Fin.castAdd N_table (spec ⟨j', hj'⟩ args))
          d.1 d.2
    obtain ⟨restCirc, hdR, hszR, hevalR⟩ := hR n (extra + N_table) auxS spec' env
    let wireStage : Circuit (boolSig bounded) (n + extra) (n + (extra + N_table)) :=
      ((Circuit.wiring (boolSig bounded) id).append tabCirc).comapOutputs
        (Fin.cast (Nat.add_assoc n extra N_table).symm)
    let C : Circuit (boolSig bounded) (n + extra) 1 := restCirc.comp wireStage
    have hwd : wireStage.depth ≤ cT * (Nat.log 2 n + 1) ^ i := by
      have h1 : wireStage.depth ≤ ((Circuit.wiring (boolSig bounded) id).append tabCirc).depth :=
        (Circuit.depth_le_iff _).mpr fun j =>
          ((Circuit.wiring (boolSig bounded) id).append tabCirc).outputDepths_le_depth _
      refine h1.trans ((Circuit.depth_append_le _ _).trans ?_)
      rw [Circuit.depth_wiring]
      exact max_le (Nat.zero_le _) hdT
    refine ⟨C, ?_, ?_, fun w ext auxD hspec => ?_⟩
    · calc C.depth ≤ restCirc.depth + wireStage.depth := Circuit.depth_comp_le _ _
        _ ≤ cR * (Nat.log 2 n + 1) ^ i + cT * (Nat.log 2 n + 1) ^ i := Nat.add_le_add hdR hwd
        _ = (cR + cT) * (Nat.log 2 n + 1) ^ i := by ring
    · change ((Circuit.wiring (boolSig bounded) id).append tabCirc).size + restCirc.size ≤
          sR n + sT n
      rw [Circuit.size_append, Circuit.size_wiring, zero_add]
      omega
    · let tabOut : Fin N_table → Bool := tabCirc.eval (boolInterp bounded) (Fin.append w ext)
      let ext' : Fin (extra + N_table) → Bool := Fin.append ext tabOut
      have hstage : wireStage.eval (boolInterp bounded) (Fin.append w ext) =
          Fin.append w ext' := by
        funext p
        simp only [wireStage, Circuit.eval_comapOutputs, Circuit.eval_append, Circuit.eval_wiring,
          Function.comp_apply, Function.comp_id, tabOut, ext']
        induction p using Fin.addCases with
        | left p₀ =>
          have hc : Fin.cast (Nat.add_assoc n extra N_table).symm (Fin.castAdd (extra + N_table) p₀)
              = Fin.castAdd N_table (Fin.castAdd extra p₀) := by ext; simp
          rw [hc, Fin.append_left, Fin.append_left, Fin.append_left]
        | right q =>
          induction q using Fin.addCases with
          | left e =>
            have hc : Fin.cast (Nat.add_assoc n extra N_table).symm
                (Fin.natAdd n (Fin.castAdd N_table e)) =
                Fin.castAdd N_table (Fin.natAdd n e) := by ext; simp
            rw [hc, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
          | right j =>
            have hc : Fin.cast (Nat.add_assoc n extra N_table).symm
                (Fin.natAdd n (Fin.natAdd extra j)) =
                Fin.natAdd (n + extra) j := by ext; simp [Nat.add_assoc]
            rw [hc, Fin.append_right, Fin.append_right, Fin.append_right]
      have hspec' : ∀ {k} (d : DynAux (ar :: ars) k) (args : Fin k → Fin n),
          ext' (spec' d args) = true ↔
            consDynRel (gprRecPred body w auxS auxD) auxD d args := by
        intro k ⟨j, hj⟩ args
        refine Fin.cases (motive := fun j : Fin (ars.length + 1) =>
            ∀ hj : (ar :: ars)[j] = k,
              ext' (spec' ⟨j, hj⟩ args) = true ↔
                consDynRel (gprRecPred body w auxS auxD) auxD ⟨j, hj⟩ args)
          (fun h0 => ?_) (fun j' hj' => ?_) j hj
        · rw [consDynRel_zero]
          dsimp only [spec', ext']
          rw [Fin.cases_zero, Fin.append_right]
          have hT0 := hevalT w ext auxD hspec (argEquiv.symm (args ∘ Fin.cast h0))
          simpa [tabOut, argEquiv] using hT0
        · rw [consDynRel_succ]
          dsimp only [spec', ext']
          rw [Fin.cases_succ, Fin.append_left]
          exact hspec ⟨j', hj'⟩ args
      rw [show C.eval (boolInterp bounded) (Fin.append w ext) 0 =
          restCirc.eval (boolInterp bounded) (Fin.append w ext') 0 by
        rw [Circuit.eval_comp, hstage]]
      exact (hevalR w ext' (consDynRel (gprRecPred body w auxS auxD) auxD) hspec').trans
        (GPRFormula.realize_recBind w auxS auxD env kFix c kExtra body rest).symm

/-- `FO[Arb] + GPR^i ⊆ AC^i` for all `i : ℕ` (`Corollary 4.19(1)`, `⊆` direction). -/
theorem gpr_subset_boolean_ac (i : ℕ) : GPRClass i false ⊆ Boolean.AC i := by
  intro S hS
  rw [mem_gprClass_iff] at hS
  obtain ⟨L_static, _, _, _, φ, hφ⟩ := hS
  obtain ⟨cDepth, s, hs, hcomp⟩ := compile_gprFormula (i := i) (bounded := false)
    (fun h => nomatch h) φ
  refine ⟨cDepth, s, hs, fun n => ?_⟩
  obtain ⟨auxS, hdec⟩ := hφ n
  obtain ⟨C, hd, hsz, heval⟩ := hcomp n 0 auxS (fun {_} d _ => d.1.elim0) Fin.elim0
  refine ⟨C, fun w => ?_, hd, hsz⟩
  funext j; fin_cases j
  have hAppend : Fin.append w (Fin.elim0 : Fin 0 → Bool) = w := by funext p; simp
  have hev := heval w Fin.elim0 (emptyDynRel n) (fun {_} d _ => d.1.elim0)
  rw [hAppend] at hev
  change C.eval (boolInterp false) w 0 = S.slice n w
  rw [Bool.eq_iff_iff, hev, ← hdec w, Language.slice_eq_true_iff]

/-- `FO[Arb] + GPR^i_bound ⊆ NC^i` for all `i ≥ 1` (`Corollary 4.19(2)`, `⊆` direction). -/
theorem gpr_bound_subset_boolean_nc {i : ℕ} (hi : 1 ≤ i) :
    GPRClass i true ⊆ Boolean.NC i := by
  intro S hS
  rw [mem_gprClass_iff] at hS
  obtain ⟨L_static, _, _, _, φ, hφ⟩ := hS
  obtain ⟨cDepth, s, hs, hcomp⟩ := compile_gprFormula (i := i) (bounded := true) (fun _ => hi) φ
  refine ⟨cDepth, s, hs, fun n => ?_⟩
  obtain ⟨auxS, hdec⟩ := hφ n
  obtain ⟨C, hd, hsz, heval⟩ := hcomp n 0 auxS (fun {_} d _ => d.1.elim0) Fin.elim0
  refine ⟨C, fun w => ?_, hd, hsz⟩
  funext j; fin_cases j
  have hAppend : Fin.append w (Fin.elim0 : Fin 0 → Bool) = w := by funext p; simp
  have hev := heval w Fin.elim0 (emptyDynRel n) (fun {_} d _ => d.1.elim0)
  rw [hAppend] at hev
  change C.eval (boolInterp true) w 0 = S.slice n w
  rw [Bool.eq_iff_iff, hev, ← hdec w, Language.slice_eq_true_iff]

end

end Papers.arxiv_2302_13764
