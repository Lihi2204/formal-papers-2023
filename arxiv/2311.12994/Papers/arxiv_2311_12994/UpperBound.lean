module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Kilian Risse, "Sum-of-Squares
   Lower Bounds for the Minimum Circuit Size Problem", arXiv:2311.12994,
   https://arxiv.org/abs/2311.12994. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12994.CircuitEncoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Linear Sum-of-Squares Refutation Degree Upper Bound

This module formalizes Proposition 1.2 and Section 6 (`upper-bound.tex`) of Per Austrin and Kilian
Risse, *"Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem"* (arXiv:2311.12994): for
every Boolean function `f : {0, 1}^n → {0, 1}` whose circuit encoding `Circuit_s(f)` (respectively
`Circuit_s^mon(f)`) is unsatisfiable, there exists an explicit Sum-of-Squares (in fact
Nullstellensatz) refutation of degree at most `6 * s + 2 = O(s)`, matching the `Ω(s^{1-ε})` degree
lower bounds of Theorems 1.1 and 1.4.

## Main results

* `Papers.«arxiv-2311.12994».circuitFormula_degree_upper_bound`: Proposition 1.2 (§6).
* `Papers.«arxiv-2311.12994».monotoneCircuitFormula_degree_upper_bound`: monotone Proposition 1.2.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 1.1 and 6.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ProofComplexity

/-! ### Nullstellensatz Derivability Helpers for `Circuit_s(f)` -/

private theorem ns_axiom {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p ∈ F) (hd : p.totalDegree ≤ d) : NsDerivableInDegree F p d :=
  NsDerivableInDegree.of_list [(1, p)]
    (fun pr h ↦ by obtain rfl := List.mem_singleton.mp h; simpa using ⟨hp, hd⟩)
    (by simp)

private theorem ns_mul_axiom {σ : Type*} {F : List (MvPolynomial σ ℝ)}
    (q : MvPolynomial σ ℝ) {p : MvPolynomial σ ℝ} {d : ℕ}
    (hp : p ∈ F) (hd : (q * p).totalDegree ≤ d) : NsDerivableInDegree F (q * p) d :=
  NsDerivableInDegree.of_list [(q, p)]
    (fun pr h ↦ by obtain rfl := List.mem_singleton.mp h; exact ⟨hp, hd⟩)
    (by simp)

private theorem ns_sub {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p q : MvPolynomial σ ℝ} {d : ℕ}
    (hp : NsDerivableInDegree F p d) (hq : NsDerivableInDegree F q d) :
    NsDerivableInDegree F (p - q) d := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

private theorem ns_mono {σ : Type*} {F : List (MvPolynomial σ ℝ)} {p : MvPolynomial σ ℝ}
    {d₁ d₂ : ℕ} (h : NsDerivableInDegree F p d₁) (hd : d₁ ≤ d₂) : NsDerivableInDegree F p d₂ := by
  obtain ⟨m, heq, hdeg⟩ := h
  exact ⟨m, heq, fun i ↦ (hdeg i).trans hd⟩

private theorem td_add {σ : Type*} {a b : MvPolynomial σ ℝ} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a + b).totalDegree ≤ d :=
  (totalDegree_add a b).trans (max_le ha hb)

private theorem td_sub {σ : Type*} {a b : MvPolynomial σ ℝ} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a - b).totalDegree ≤ d :=
  (totalDegree_sub a b).trans (max_le ha hb)

private theorem td_mul {σ : Type*} {a b : MvPolynomial σ ℝ} {d₁ d₂ : ℕ}
    (ha : a.totalDegree ≤ d₁) (hb : b.totalDegree ≤ d₂) : (a * b).totalDegree ≤ d₁ + d₂ :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

private theorem td_cvar {n s : ℕ} (w : CircuitVar n s) : (cvar w).totalDegree ≤ 1 :=
  totalDegree_var_le _

private theorem td_cbar {n s : ℕ} (w : CircuitVar n s) : (cbar w).totalDegree ≤ 1 :=
  totalDegree_var_le _

private theorem td_boolConst {σ : Type*} (b : Bool) :
    (boolConst b : MvPolynomial σ ℝ).totalDegree ≤ 0 := by
  cases b <;> simp [boolConst]

private theorem mem_cf_struct {n s : ℕ} {f : BitString n → Bool}
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hp : p ∈ circuitStructAxioms n s) :
    p ∈ circuitFormula s f := by simp [circuitFormula_eq_append, hp]

private theorem mem_cf_eval {n s : ℕ} {f : BitString n → Bool}
    {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} (hp : p ∈ circuitEvalAxioms n s) :
    p ∈ circuitFormula s f := by simp [circuitFormula_eq_append, hp]

private theorem mem_cf_bool {n s : ℕ} {f : BitString n → Bool} (l : Lit (CircuitVar n s)) :
    boolAxiom ℝ l ∈ circuitFormula s f := by
  simp [circuitFormula_eq_append, boolAxiom_mem_twinBoolAxioms]

private theorem mem_cf_compl {n s : ℕ} {f : BitString n → Bool} (w : CircuitVar n s) :
    (1 - cvar w - cbar w) ∈ circuitFormula s f := by
  simp [circuitFormula_eq_append, cvar_eq_X, cbar_eq_X, complAxiom_mem_twinBoolAxioms]

private theorem mem_cf_isInput_mul {n s : ℕ} {f : BitString n → Bool} (v : Fin s) (a : Bool)
    {i j : Fin n} (hij : i < j) :
    cvar (.isInput v a i) * cvar (.isInput v a j) ∈ circuitFormula s f := by
  refine mem_cf_struct ?_
  simp only [circuitStructAxioms_eq_append, List.mem_append]; left; right
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
    ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [hij]⟩⟩⟩⟩

private theorem mem_cf_isGate_mul {n s : ℕ} {f : BitString n → Bool} (v : Fin s) (a : Bool)
    {u u' : Fin v.val} (hu : u < u') :
    cvar (.isGate v a u) * cvar (.isGate v a u') ∈ circuitFormula s f := by
  refine mem_cf_struct ?_
  simp only [circuitStructAxioms_eq_append, List.mem_append]; right
  refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
    ⟨a, by cases a <;> simp, List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_flatMap.mpr ⟨u', List.mem_finRange u', by simp [hu]⟩⟩⟩⟩

/-! ### Section 6: Linear `O(s)` SoS Degree Upper Bound (Proposition 1.2) -/

private noncomputable def opFactor {n s : ℕ} (v : Fin s) :
    EncGateOp → MvPolynomial (Lit (CircuitVar n s)) ℝ
  | .neg => cvar (.isNeg v)
  | .or => cvar (.isOr v)
  | .and => cvar (.isAnd v)

private noncomputable def wireFactor {n s : ℕ} (v : Fin s) (a : Bool) :
    EncWire n v.val → MvPolynomial (Lit (CircuitVar n s)) ℝ
  | .const true => cvar (.isFromConst v a) * cvar (.constVal v a)
  | .const false => cvar (.isFromConst v a) * cbar (.constVal v a)
  | .input i => cvar (.isFromInput v a) * cvar (.isInput v a i)
  | .gate u => cvar (.isFromGate v a) * cvar (.isGate v a u)

private abbrev GateChoice (n d : ℕ) := EncGateOp × EncWire n d × EncWire n d

private noncomputable def gateFactor {n s : ℕ} (v : Fin s) (g : GateChoice n v.val) :
    MvPolynomial (Lit (CircuitVar n s)) ℝ :=
  opFactor v g.1 * wireFactor v false g.2.1 * wireFactor v true g.2.2

private noncomputable def circuitMonom {n s : ℕ} (C : EncodedCircuit n s) :
    MvPolynomial (Lit (CircuitVar n s)) ℝ :=
  ∏ v : Fin s, gateFactor v (C.op v, C.wire v false, C.wire v true)

private theorem td_opFactor {n s : ℕ} (v : Fin s) (op : EncGateOp) :
    (opFactor (n := n) v op).totalDegree ≤ 1 := by
  cases op <;> exact td_cvar _

private theorem td_wireFactor {n s : ℕ} (v : Fin s) (a : Bool) (w : EncWire n v.val) :
    (wireFactor v a w).totalDegree ≤ 2 := by
  rcases w with (_ | _) | i | u <;> exact td_mul (td_cvar _) (totalDegree_var_le _)

private theorem td_gateFactor {n s : ℕ} (v : Fin s) (g : GateChoice n v.val) :
    (gateFactor v g).totalDegree ≤ 5 :=
  td_mul (td_mul (td_opFactor v g.1) (td_wireFactor v false g.2.1)) (td_wireFactor v true g.2.2)

private theorem td_sum_le_of_forall {σ ι : Type*} (S : Finset ι) (g : ι → MvPolynomial σ ℝ) {d : ℕ}
    (hg : ∀ i ∈ S, (g i).totalDegree ≤ d) : (∑ i ∈ S, g i).totalDegree ≤ d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact td_add (hg x (Finset.mem_insert_self x S))
      (ih fun y hy ↦ hg y (Finset.mem_insert_of_mem hy))

private theorem td_prod_gateFactor {n s : ℕ} (S : Finset (Fin s)) (C : EncodedCircuit n s) :
    (∏ v ∈ S, gateFactor v (C.op v, C.wire v false, C.wire v true)).totalDegree ≤ 5 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih =>
    rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv, Nat.mul_succ, Nat.add_comm]
    exact td_mul (td_gateFactor v _) ih

private theorem td_circuitMonom {n s : ℕ} (C : EncodedCircuit n s) :
    (circuitMonom C).totalDegree ≤ 5 * s := by
  simpa [circuitMonom] using td_prod_gateFactor Finset.univ C

private theorem sum_wireFactor_eq {n s : ℕ} (v : Fin s) (a : Bool) :
    ∑ w : EncWire n v.val, wireFactor v a w =
      cvar (.isFromConst v a) * (cvar (.constVal v a) + cbar (.constVal v a)) +
      cvar (.isFromInput v a) * (∑ i : Fin n, cvar (.isInput v a i)) +
      cvar (.isFromGate v a) * (∑ u : Fin v.val, cvar (.isGate v a u)) := by
  let ew : Bool ⊕ Fin n ⊕ Fin v.val ≃ EncWire n v.val :=
    { toFun := fun x ↦ match x with
        | .inl b => .const b
        | .inr (.inl i) => .input i
        | .inr (.inr u) => .gate u
      invFun := fun w ↦ match w with
        | .const b => .inl b
        | .input i => .inr (.inl i)
        | .gate u => .inr (.inr u)
      left_inv := fun x ↦ by rcases x with _ | _ | _ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }
  rw [← Equiv.sum_comp ew]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, ew, Equiv.coe_fn_mk, wireFactor,
    Finset.mul_sum]
  ring

private theorem ns_sum_wireFactor_sub_one {n s : ℕ} (f : BitString n → Bool)
    (v : Fin s) (a : Bool) :
    NsDerivableInDegree (circuitFormula s f)
      ((∑ w : EncWire n v.val, wireFactor v a w) - 1) 2 := by
  have h1_mem : cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1 ∈
      circuitFormula s f := mem_cf_struct <| by
    simp only [circuitStructAxioms_eq_append,
      List.mem_append]; left; left; left; left; left; left; left
    exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_map_of_mem (by cases a <;> simp)⟩
  have hC : NsDerivableInDegree (circuitFormula s f)
      (cvar (.isFromConst v a) * (cvar (.constVal v a) + cbar (.constVal v a) - 1)) 2 := by
    have heq : cvar (n := n) (.isFromConst v a) *
          (cvar (.constVal v a) + cbar (.constVal v a) - 1) =
        (-cvar (.isFromConst v a)) * (1 - cvar (.constVal v a) - cbar (.constVal v a)) := by ring
    rw [heq]
    refine ns_mul_axiom _ (mem_cf_compl (.constVal v a)) ?_
    refine (td_mul ((totalDegree_neg _).trans_le (td_cvar _))
      (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))).trans (by omega)
  have hI : NsDerivableInDegree (circuitFormula s f)
      (cvar (.isFromInput v a) * ((∑ i : Fin n, cvar (.isInput v a i)) - 1)) 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hmem : cvar (.isFromInput v a) ∈ circuitFormula s f := mem_cf_struct <| by
        simp only [circuitStructAxioms_eq_append, ↓reduceIte, List.mem_append]
        left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          List.mem_map_of_mem (by cases a <;> simp)⟩
      have heq : cvar (.isFromInput v a) * ((∑ i : Fin 0, cvar (.isInput v a i)) - 1) =
          -cvar (.isFromInput v a) := by simp
      rw [heq]; exact (ns_axiom hmem ((td_cvar _).trans (by omega))).neg
    · have hmem : (∑ i : Fin n, cvar (.isInput v a i)) - 1 ∈ circuitFormula s f :=
        mem_cf_struct <| by
          simp only [circuitStructAxioms_eq_append, hn, ↓reduceIte, List.mem_append]
          left; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            List.mem_map_of_mem (by cases a <;> simp)⟩
      exact ns_mul_axiom _ hmem (td_mul (td_cvar _)
        (td_sub (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _) (by simp)))
  have hG : NsDerivableInDegree (circuitFormula s f)
      (cvar (.isFromGate v a) * ((∑ u : Fin v.val, cvar (.isGate v a u)) - 1)) 2 := by
    rcases Nat.eq_zero_or_pos v.val with hv0 | hvp
    · have hmem : cvar (.isFromGate v a) ∈ circuitFormula s f := mem_cf_struct <| by
        simp only [circuitStructAxioms_eq_append, List.mem_append]
        left; left; left; left; left; left; right
        exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
          by simp only [hv0, ↓reduceIte]; exact List.mem_map_of_mem (by cases a <;> simp)⟩
      have hsum0 : (∑ u : Fin v.val, cvar (n := n) (.isGate v a u)) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ absurd u.isLt (by omega)
      have heq : cvar (n := n) (.isFromGate v a) * ((∑ u : Fin v.val, cvar (.isGate v a u)) - 1) =
          -cvar (.isFromGate v a) := by rw [hsum0]; ring
      rw [heq]; exact (ns_axiom hmem ((td_cvar _).trans (by omega))).neg
    · have hmem : (∑ u : Fin v.val, cvar (.isGate v a u)) - 1 ∈ circuitFormula s f :=
        mem_cf_struct <| by
          simp only [circuitStructAxioms_eq_append, List.mem_append]; left; left; right
          exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
            by simp only [hvp, ↓reduceIte]; exact List.mem_map_of_mem (by cases a <;> simp)⟩
      exact ns_mul_axiom _ hmem (td_mul (td_cvar _)
        (td_sub (td_sum_le_of_forall _ _ fun _ _ ↦ td_cvar _) (by simp)))
  have h1 : NsDerivableInDegree (circuitFormula s f)
      (cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1) 2 :=
    ns_axiom h1_mem ((td_sub (td_add (td_add (td_cvar _) (td_cvar _)) (td_cvar _))
      (by simp)).trans (by omega))
  have hid : (∑ w : EncWire n v.val, wireFactor v a w) - 1 =
      cvar (.isFromConst v a) * (cvar (.constVal v a) + cbar (.constVal v a) - 1) +
      cvar (.isFromInput v a) * ((∑ i : Fin n, cvar (.isInput v a i)) - 1) +
      cvar (.isFromGate v a) * ((∑ u : Fin v.val, cvar (.isGate v a u)) - 1) +
      (cvar (.isFromConst v a) + cvar (.isFromInput v a) + cvar (.isFromGate v a) - 1) := by
    rw [sum_wireFactor_eq]; ring
  rw [hid]; exact ((hC.add hI).add hG).add h1

private theorem ns_sum_gateFactor_sub_one {n s : ℕ} (f : BitString n → Bool) (v : Fin s) :
    NsDerivableInDegree (circuitFormula s f)
      ((∑ g : GateChoice n v.val, gateFactor v g) - 1) 5 := by
  set O : MvPolynomial (Lit (CircuitVar n s)) ℝ :=
    cvar (.isNeg v) + cvar (.isOr v) + cvar (.isAnd v)
  set W₁ := ∑ w : EncWire n v.val, wireFactor (n := n) v false w
  set W₂ := ∑ w : EncWire n v.val, wireFactor (n := n) v true w
  have hO_eq : ∑ op : EncGateOp, opFactor (n := n) v op = O := by
    let eo : Fin 3 ≃ EncGateOp :=
      { toFun := ![.neg, .or, .and]
        invFun := fun o ↦ match o with | .neg => 0 | .or => 1 | .and => 2
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl }
    rw [← Equiv.sum_comp eo, Fin.sum_univ_three]; simp [eo, opFactor, O, add_assoc]
  have hO_mem : O - 1 ∈ circuitFormula s f := mem_cf_struct <| by
    simp only [circuitStructAxioms_eq_append, List.mem_append]; left; left; left; left; right
    exact List.mem_map_of_mem (List.mem_finRange v)
  have htdO : O.totalDegree ≤ 1 := td_add (td_add (td_cvar _) (td_cvar _)) (td_cvar _)
  have htdW₁ : W₁.totalDegree ≤ 2 := td_sum_le_of_forall _ _ fun w _ ↦ td_wireFactor v false w
  have hsum : (∑ g : GateChoice n v.val, gateFactor v g) - 1 =
      (O - 1) + O * (W₁ - 1) + (O * W₁) * (W₂ - 1) := by
    have hprod : ∑ g : GateChoice n v.val, gateFactor v g = O * W₁ * W₂ := by
      simp only [gateFactor, Fintype.sum_prod_type]
      have hstep1 : ∀ (op : EncGateOp) (w₁ : EncWire n v.val),
          (∑ w₂ : EncWire n v.val, opFactor v op * wireFactor v false w₁ * wireFactor v true w₂) =
            opFactor v op * (wireFactor v false w₁ * W₂) := fun op w₁ ↦ by
        rw [← Finset.mul_sum, mul_assoc]
      have hstep2 : ∀ op : EncGateOp,
          (∑ w₁ : EncWire n v.val, opFactor v op * (wireFactor v false w₁ * W₂)) =
            opFactor v op * (W₁ * W₂) := fun op ↦ by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hstep1, hstep2, ← Finset.sum_mul, hO_eq, mul_assoc]
    rw [hprod]; ring
  rw [hsum]
  have d1 : NsDerivableInDegree (circuitFormula s f) (O - 1) 5 :=
    ns_axiom hO_mem ((td_sub htdO (by simp)).trans (by omega))
  have d2 : NsDerivableInDegree (circuitFormula s f) (O * (W₁ - 1)) 5 :=
    ns_mono ((ns_sum_wireFactor_sub_one f v false).mul_left O) (by omega)
  have d3 : NsDerivableInDegree (circuitFormula s f) ((O * W₁) * (W₂ - 1)) 5 :=
    ns_mono ((ns_sum_wireFactor_sub_one f v true).mul_left (O * W₁))
      (by have := td_mul htdO htdW₁; omega)
  exact (d1.add d2).add d3

private theorem ns_sum_circuitMonom_sub_one {n s : ℕ} (f : BitString n → Bool) :
    NsDerivableInDegree (circuitFormula s f)
      ((∑ C : EncodedCircuit n s, circuitMonom C) - 1) (5 * s) := by
  classical
  have hpre : ∀ (r : ℕ) (hr : r ≤ s),
      NsDerivableInDegree (circuitFormula s f)
        ((∑ p : ∀ k : Fin r, GateChoice n k.val,
          ∏ k : Fin r, gateFactor ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (p k)) - 1) (5 * r) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have heq : (∑ p : ∀ k : Fin 0, GateChoice n k.val,
          ∏ k : Fin 0, gateFactor (n := n) (s := s)
            ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (p k)) - 1 = 0 := by simp
      rw [heq]; exact NsDerivableInDegree.of_list [] (by simp) (by simp)
    | succ r ih =>
      intro hr
      let vr : Fin s := ⟨r, hr⟩
      let castG {d₁ d₂ : ℕ} (hd : d₁ = d₂) (g : GateChoice n d₁) : GateChoice n d₂ :=
        hd ▸ g
      let sp : (∀ k : Fin (r + 1), GateChoice n k.val) ≃
          (∀ k : Fin r, GateChoice n k.val) × GateChoice n r :=
        { toFun := fun p ↦ (fun k ↦ p k.castSucc, p (Fin.last r))
          invFun := fun ⟨p₀, g⟩ k ↦ if hk : k.val < r then p₀ ⟨k.val, hk⟩
            else castG (by have := k.isLt; omega) g
          left_inv := fun p ↦ funext fun k ↦ by
            by_cases hk : k.val < r
            · dsimp; simp only [hk, ↓reduceDIte]
            · have hkeq : k = Fin.last r := Fin.ext (by have := k.isLt; simp [Fin.last]; omega)
              subst hkeq; dsimp [castG, Fin.last]; simp
          right_inv := fun ⟨p₀, g⟩ ↦ Prod.ext (funext fun k ↦ by dsimp; simp [k.isLt])
            (by dsimp [castG, Fin.last]; simp) }
      set A := fun p₀ : ∀ k : Fin r, GateChoice n k.val ↦
        ∏ k : Fin r, gateFactor (n := n) (s := s) ⟨k.val, by omega⟩ (p₀ k)
      set G := ∑ g : GateChoice n vr.val, gateFactor (n := n) vr g
      have hrewrite : (∑ p : ∀ k : Fin (r + 1), GateChoice n k.val,
          ∏ k : Fin (r + 1), gateFactor (n := n) ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (p k)) - 1 =
          (∑ p₀, A p₀ * (G - 1)) + ((∑ p₀, A p₀) - 1) := by
        rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
        have hinner : ∀ p₀, (∑ g : GateChoice n r,
            ∏ k : Fin (r + 1),
              gateFactor (n := n) (s := s) ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (sp.symm (p₀, g) k)) =
            A p₀ * G := fun p₀ ↦ by
          have hterm : ∀ g : GateChoice n r,
              (∏ k : Fin (r + 1), gateFactor (n := n) (s := s)
                ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ (sp.symm (p₀, g) k)) =
                A p₀ * gateFactor (n := n) vr g := fun g ↦ by
            rw [Fin.prod_univ_castSucc]
            congr 1
            · exact Finset.prod_congr rfl fun k _ ↦ by dsimp [sp]; simp [k.isLt]
            · dsimp [sp, castG, Fin.last, vr]; simp
          simp_rw [hterm]; rw [← Finset.mul_sum]
        simp_rw [hinner, ← Finset.sum_mul]; ring
      rw [hrewrite, show 5 * (r + 1) = 5 * r + 5 by ring]
      have hA_deg : ∀ p₀, (A p₀).totalDegree ≤ 5 * r := fun p₀ ↦ by
        dsimp only [A]
        have hstep : ∀ S : Finset (Fin r),
            (∏ k ∈ S, gateFactor (n := n) (s := s) ⟨k.val, by omega⟩ (p₀ k)).totalDegree ≤
              5 * S.card := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | insert k S hk iS =>
            rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.mul_succ, Nat.add_comm]
            exact td_mul (td_gateFactor _ _) iS
        simpa only [Finset.card_univ, Fintype.card_fin] using hstep Finset.univ
      have hG_ns := ns_sum_gateFactor_sub_one f vr
      have h1 : NsDerivableInDegree (circuitFormula s f) (∑ p₀, A p₀ * (G - 1)) (5 * r + 5) :=
        NsDerivableInDegree.finsetSum Finset.univ fun p₀ _ ↦
          ns_mono (hG_ns.mul_left (A p₀)) (by have := hA_deg p₀; omega)
      exact h1.add (ns_mono (ih (by omega)) (by omega))
  have hec : (∑ C : EncodedCircuit n s, circuitMonom C) =
      ∑ p : ∀ v : Fin s, GateChoice n v.val, ∏ v : Fin s, gateFactor v (p v) := by
    let ec : EncodedCircuit n s ≃ ∀ v : Fin s, GateChoice n v.val :=
      { toFun := fun C v ↦ (C.op v, C.wire v false, C.wire v true)
        invFun := fun p ↦ ⟨fun v ↦ (p v).1, fun v a ↦ if a then (p v).2.2 else (p v).2.1⟩
        left_inv := fun ⟨op, wire⟩ ↦ by
          simp only [EncodedCircuit.mk.injEq, true_and]; funext v a; cases a <;> rfl
        right_inv := fun p ↦ funext fun v ↦ by
          rcases h : p v with ⟨o, w₁, w₂⟩; dsimp; simp [h] }
    exact Equiv.sum_comp ec fun p ↦ ∏ v : Fin s, gateFactor v (p v)
  rw [hec]; exact hpre s le_rfl

private theorem factor_wireFactor {n s : ℕ} (C : EncodedCircuit n s) (v : Fin s) (a : Bool) :
    ∃ R : MvPolynomial (Lit (CircuitVar n s)) ℝ,
      circuitMonom C = R * wireFactor v a (C.wire v a) ∧ R.totalDegree + 2 ≤ 5 * s := by
  classical
  have h1 : 1 ≤ s := by have := v.isLt; omega
  let rest := ∏ u ∈ Finset.univ.erase v, gateFactor u (C.op u, C.wire u false, C.wire u true)
  have hrest_td : rest.totalDegree ≤ 5 * (s - 1) := by
    have hcard : (Finset.univ.erase v).card = s - 1 := by simp [Finset.card_erase_of_mem]
    simpa [hcard] using td_prod_gateFactor (Finset.univ.erase v) C
  have hsplit : circuitMonom C = rest * gateFactor v (C.op v, C.wire v false, C.wire v true) := by
    dsimp [circuitMonom, rest]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ v)]
  cases a
  · refine ⟨rest * opFactor v (C.op v) * wireFactor v true (C.wire v true),
      by rw [hsplit]; dsimp [gateFactor]; ring, ?_⟩
    have := td_mul (td_mul hrest_td (td_opFactor v (C.op v))) (td_wireFactor v true (C.wire v true))
    omega
  · refine ⟨rest * opFactor v (C.op v) * wireFactor v false (C.wire v false),
      by rw [hsplit]; dsimp [gateFactor]; ring, ?_⟩
    have := td_mul (td_mul hrest_td (td_opFactor v (C.op v)))
      (td_wireFactor v false (C.wire v false))
    omega

private theorem factor_opFactor {n s : ℕ} (C : EncodedCircuit n s) (v : Fin s) :
    ∃ R : MvPolynomial (Lit (CircuitVar n s)) ℝ,
      circuitMonom C = R * opFactor v (C.op v) ∧ R.totalDegree + 1 ≤ 5 * s := by
  classical
  have h1 : 1 ≤ s := by have := v.isLt; omega
  let rest := ∏ u ∈ Finset.univ.erase v, gateFactor u (C.op u, C.wire u false, C.wire u true)
  have hrest_td : rest.totalDegree ≤ 5 * (s - 1) := by
    have hcard : (Finset.univ.erase v).card = s - 1 := by simp [Finset.card_erase_of_mem]
    simpa [hcard] using td_prod_gateFactor (Finset.univ.erase v) C
  have hsplit : circuitMonom C = rest * gateFactor v (C.op v, C.wire v false, C.wire v true) := by
    dsimp [circuitMonom, rest]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ v)]
  refine ⟨rest * wireFactor v false (C.wire v false) * wireFactor v true (C.wire v true),
    by rw [hsplit]; dsimp [gateFactor]; ring, ?_⟩
  have := td_mul (td_mul hrest_td (td_wireFactor v false (C.wire v false)))
    (td_wireFactor v true (C.wire v true))
  omega

/-- Inductive Nullstellensatz derivation of `m_C * (Out_α(v) - C.evalGate α v)` in degree
`5 * s + 2 + (v.val + 1)` following equations (17)–(23) of `upper-bound.tex:111-235`. -/
private theorem ns_circuitMonom_evalGate {n s : ℕ} (f : BitString n → Bool)
    (C : EncodedCircuit n s) (α : BitString n) :
    ∀ (t : ℕ) (ht : t < s),
      NsDerivableInDegree (circuitFormula s f)
        (circuitMonom C * (cvar (.outWire α ⟨t, ht⟩) - boolConst (C.evalGate α ⟨t, ht⟩)))
        (5 * s + 2 + (t + 1)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    set v : Fin s := ⟨t, ht⟩
    set m := circuitMonom C
    have hm_td : m.totalDegree ≤ 5 * s := td_circuitMonom C
    -- Step 1: derive `q_a = m * (In_α(v, a) - C.evalWire α v a)` in degree `5 * s + 2 + t`
    have hqa : ∀ a : Bool, NsDerivableInDegree (circuitFormula s f)
        (m * (cvar (.inWire α v a) - boolConst (C.evalWire α v a))) (5 * s + 2 + t) := fun a ↦ by
      obtain ⟨R, hR_eq, hR_td⟩ := factor_wireFactor C v a
      dsimp only [EncodedCircuit.evalWire_eq_match]
      cases hw : C.wire v a with
      | const b =>
        have hax : cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a)) ∈
            circuitFormula s f := mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; left; left
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
              List.mem_map_of_mem (by cases a <;> simp)⟩⟩
        have hbax : boolAxiom ℝ (Lit.pos (CircuitVar.constVal (n := n) v a)) ∈
            circuitFormula s f := mem_cf_bool _
        have htd_ax : (cvar (n := n) (.isFromConst v a) *
            (cvar (.inWire α v a) - cvar (.constVal v a))).totalDegree ≤ 2 :=
          td_mul (td_cvar _) (td_sub (td_cvar _) (td_cvar _))
        have htd_bax : (boolAxiom ℝ (Lit.pos (CircuitVar.constVal (n := n) v a))).totalDegree ≤ 2 :=
          totalDegree_boolAxiom_le _
        cases b
        · -- Equation (18)
          have hid : m * (cvar (.inWire α v a) - boolConst false) =
              (R * cbar (.constVal v a)) *
                (cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a))) -
              (R * cvar (.isFromConst v a) * cvar (.constVal v a)) *
                (1 - cvar (.constVal v a) - cbar (.constVal v a)) -
              (R * cvar (.isFromConst v a)) * boolAxiom ℝ (Lit.pos (.constVal v a)) := by
            dsimp only [m]; rw [hR_eq, hw]
            simp only [wireFactor, boolConst_eq_ite, Bool.false_eq_true, ↓reduceIte,
              boolAxiom_eq_sub, cvar_eq_X]
            ring
          rw [hid]
          have p1 := ns_mul_axiom (R * cbar (.constVal v a)) hax (d := 5 * s + 2 + t)
            ((td_mul (td_mul le_rfl (td_cbar _)) htd_ax).trans (by omega))
          have p2 := ns_mul_axiom (R * cvar (.isFromConst v a) * cvar (.constVal v a))
            (mem_cf_compl (f := f) (.constVal v a)) (d := 5 * s + 2 + t)
            ((td_mul (td_mul (td_mul le_rfl (td_cvar _)) (td_cvar _))
              (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))).trans (by omega))
          have p3 := ns_mul_axiom (R * cvar (.isFromConst v a)) hbax (d := 5 * s + 2 + t)
            ((td_mul (td_mul le_rfl (td_cvar _)) htd_bax).trans (by omega))
          exact ns_sub (ns_sub p1 p2) p3
        · -- Equation (17)
          have hid : m * (cvar (.inWire α v a) - boolConst true) =
              (R * cvar (.constVal v a)) *
                (cvar (.isFromConst v a) * (cvar (.inWire α v a) - cvar (.constVal v a))) +
              (R * cvar (.isFromConst v a)) * boolAxiom ℝ (Lit.pos (.constVal v a)) := by
            dsimp only [m]; rw [hR_eq, hw]
            simp only [wireFactor, boolConst_eq_ite, ↓reduceIte, boolAxiom_eq_sub, cvar_eq_X]
            ring
          rw [hid]
          have p1 := ns_mul_axiom (R * cvar (.constVal v a)) hax (d := 5 * s + 2 + t)
            ((td_mul (td_mul le_rfl (td_cvar _)) htd_ax).trans (by omega))
          have p2 := ns_mul_axiom (R * cvar (.isFromConst v a)) hbax (d := 5 * s + 2 + t)
            ((td_mul (td_mul le_rfl (td_cvar _)) htd_bax).trans (by omega))
          exact p1.add p2
      | input i =>
        -- Equation (19)
        have hax : cvar (.isFromInput v a) * cvar (.isInput v a i) *
            (cvar (.inWire α v a) - boolConst (α i)) ∈ circuitFormula s f := mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
              ⟨a, by cases a <;> simp, List.mem_map_of_mem (List.mem_finRange i)⟩⟩⟩
        have hid : m * (cvar (.inWire α v a) - boolConst (α i)) =
            R * (cvar (.isFromInput v a) * cvar (.isInput v a i) *
              (cvar (.inWire α v a) - boolConst (α i))) := by
          dsimp only [m]; rw [hR_eq, hw]; dsimp [wireFactor]; ring
        rw [hid]
        exact ns_mul_axiom R hax
          ((td_mul le_rfl (td_mul (td_mul (td_cvar _) (td_cvar _))
            (td_sub (td_cvar _) ((td_boolConst _).trans (by omega))))).trans (by omega))
      | gate u =>
        -- Equation (20)
        have hax : cvar (.isFromGate v a) * cvar (.isGate v a u) *
            (cvar (.inWire α v a) - cvar (.outWire α ⟨u.val, u.isLt.trans ht⟩)) ∈
            circuitFormula s f := mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v, List.mem_flatMap.mpr
              ⟨a, by cases a <;> simp, List.mem_map_of_mem (List.mem_finRange u)⟩⟩⟩
        have hid : m * (cvar (.inWire α v a) -
              boolConst (C.evalGate α ⟨u.val, u.isLt.trans ht⟩)) =
            R * (cvar (.isFromGate v a) * cvar (.isGate v a u) *
              (cvar (.inWire α v a) - cvar (.outWire α ⟨u.val, u.isLt.trans ht⟩))) +
            m * (cvar (.outWire α ⟨u.val, u.isLt.trans ht⟩) -
              boolConst (C.evalGate α ⟨u.val, u.isLt.trans ht⟩)) := by
          dsimp only [m]; rw [hR_eq, hw]; dsimp only [wireFactor]; ring
        rw [hid]
        have p1 := ns_mul_axiom R hax (d := 5 * s + 2 + t)
          ((td_mul le_rfl (td_mul (td_mul (td_cvar _) (td_cvar _))
            (td_sub (td_cvar _) (td_cvar _)))).trans (by omega))
        have hu_lt : u.val < t := by change u.val < v.val; exact u.isLt
        have p2 : NsDerivableInDegree (circuitFormula s f)
            (m * (cvar (.outWire α ⟨u.val, hu_lt.trans ht⟩) -
              boolConst (C.evalGate α ⟨u.val, hu_lt.trans ht⟩))) (5 * s + 2 + t) :=
          ns_mono (ih u.val hu_lt (hu_lt.trans ht)) (by omega)
        exact p1.add p2
    -- Step 2: derive `p_v = m * (Out_α(v) - C.evalGate α v)` in degree `5 * s + 2 + (t + 1)`
    obtain ⟨Ro, hRo_eq, hRo_td⟩ := factor_opFactor C v
    rw [EncodedCircuit.evalGate_eq]
    set c1 := C.evalWire α v false
    set c2 := C.evalWire α v true
    cases hop : C.op v with
    | neg =>
      -- Equation (21)
      have hax : cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false)) ∈
          circuitFormula s f := mem_cf_eval <| by
        simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
          List.mem_map_of_mem (List.mem_finRange v)⟩
      have hbc : (boolConst (EncGateOp.neg.eval c1 c2) :
          MvPolynomial (Lit (CircuitVar n s)) ℝ) = 1 - boolConst c1 := by
        cases c1 <;> simp [EncGateOp.eval_eq_match, boolConst_eq_ite]
      have hid : m * (cvar (.outWire α v) - boolConst (EncGateOp.neg.eval c1 c2)) =
          Ro * (cvar (.isNeg v) * (cvar (.outWire α v) - cbar (.inWire α v false))) +
          (-m) * (1 - cvar (.inWire α v false) - cbar (.inWire α v false)) -
          m * (cvar (.inWire α v false) - boolConst c1) := by
        dsimp only [m]; rw [hbc, hRo_eq, hop]; dsimp only [opFactor]; ring
      rw [hid]
      have p1 := ns_mul_axiom Ro hax (d := 5 * s + 2 + (t + 1))
        ((td_mul le_rfl (td_mul (td_cvar _) (td_sub (td_cvar _) (td_cbar _)))).trans (by omega))
      have p2 := ns_mul_axiom (-m) (mem_cf_compl (f := f) (.inWire α v false))
        (d := 5 * s + 2 + (t + 1))
        ((td_mul ((totalDegree_neg m).trans_le hm_td)
          (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))).trans (by omega))
      exact ns_sub (p1.add p2) (ns_mono (hqa false) (by omega))
    | or =>
      -- Equation (22)
      have hax : cvar (.isOr v) * (cvar (.outWire α v) -
          (1 - cbar (.inWire α v false) * cbar (.inWire α v true))) ∈ circuitFormula s f :=
        mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
      have hbc : (boolConst (EncGateOp.or.eval c1 c2) :
          MvPolynomial (Lit (CircuitVar n s)) ℝ) =
          1 - (1 - boolConst c1) * (1 - boolConst c2) := by
        cases c1 <;> cases c2 <;> simp [EncGateOp.eval_eq_match, boolConst_eq_ite]
      have hid : m * (cvar (.outWire α v) - boolConst (EncGateOp.or.eval c1 c2)) =
          Ro * (cvar (.isOr v) * (cvar (.outWire α v) -
            (1 - cbar (.inWire α v false) * cbar (.inWire α v true)))) +
          (m * cbar (.inWire α v false)) *
            (1 - cvar (.inWire α v true) - cbar (.inWire α v true)) +
          (m * (1 - cvar (.inWire α v true))) *
            (1 - cvar (.inWire α v false) - cbar (.inWire α v false)) +
          (1 - cvar (.inWire α v false)) * (m * (cvar (.inWire α v true) - boolConst c2)) +
          (1 - boolConst c2) * (m * (cvar (.inWire α v false) - boolConst c1)) := by
        dsimp only [m]; rw [hbc, hRo_eq, hop]; dsimp only [opFactor]; ring
      rw [hid]
      have p1 := ns_mul_axiom Ro hax (d := 5 * s + 2 + (t + 1))
        ((td_mul le_rfl (td_mul (td_cvar _) (td_sub ((td_cvar _).trans (by omega))
          (td_sub (by simp) (td_mul (td_cbar _) (td_cbar _)))))).trans (by omega))
      have p2 := ns_mul_axiom (m * cbar (.inWire α v false))
        (mem_cf_compl (f := f) (.inWire α v true))
        (d := 5 * s + 2 + (t + 1))
        ((td_mul (td_mul hm_td (td_cbar _))
          (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))).trans (by omega))
      have p3 := ns_mul_axiom (m * (1 - cvar (.inWire α v true)))
        (mem_cf_compl (f := f) (.inWire α v false)) (d := 5 * s + 2 + (t + 1))
        ((td_mul (td_mul hm_td (td_sub (by simp) (td_cvar _)))
          (td_sub (td_sub (by simp) (td_cvar _)) (td_cbar _))).trans (by omega))
      have p4 : NsDerivableInDegree (circuitFormula s f)
          ((1 - cvar (.inWire α v false)) * (m * (cvar (.inWire α v true) - boolConst c2)))
          (5 * s + 2 + (t + 1)) :=
        ns_mono ((hqa true).mul_left (1 - cvar (.inWire α v false)))
          (by have := td_sub
                (show (1 : MvPolynomial (Lit (CircuitVar n s)) ℝ).totalDegree ≤ 1 by simp)
                (td_cvar (s := s) (.inWire α v false)); omega)
      have p5 : NsDerivableInDegree (circuitFormula s f)
          ((1 - boolConst c2) * (m * (cvar (.inWire α v false) - boolConst c1)))
          (5 * s + 2 + (t + 1)) :=
        ns_mono ((hqa false).mul_left (1 - boolConst c2))
          (by have := td_sub
                (show (1 : MvPolynomial (Lit (CircuitVar n s)) ℝ).totalDegree ≤ 0 by simp)
                (td_boolConst (σ := Lit (CircuitVar n s)) c2); omega)
      exact (((p1.add p2).add p3).add p4).add p5
    | and =>
      -- Equation (23)
      have hax : cvar (.isAnd v) * (cvar (.outWire α v) -
          cvar (.inWire α v false) * cvar (.inWire α v true)) ∈ circuitFormula s f :=
        mem_cf_eval <| by
          simp only [circuitEvalAxioms_eq_append, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨α, Finset.mem_toList.mpr (Finset.mem_univ α),
            List.mem_map_of_mem (List.mem_finRange v)⟩
      have hbc : (boolConst (EncGateOp.and.eval c1 c2) :
          MvPolynomial (Lit (CircuitVar n s)) ℝ) = boolConst c1 * boolConst c2 := by
        cases c1 <;> cases c2 <;> simp [EncGateOp.eval_eq_match, boolConst_eq_ite]
      have hid : m * (cvar (.outWire α v) - boolConst (EncGateOp.and.eval c1 c2)) =
          Ro * (cvar (.isAnd v) * (cvar (.outWire α v) -
            cvar (.inWire α v false) * cvar (.inWire α v true))) +
          cvar (.inWire α v false) * (m * (cvar (.inWire α v true) - boolConst c2)) +
          boolConst c2 * (m * (cvar (.inWire α v false) - boolConst c1)) := by
        dsimp only [m]; rw [hbc, hRo_eq, hop]; dsimp only [opFactor]; ring
      rw [hid]
      have p1 := ns_mul_axiom Ro hax (d := 5 * s + 2 + (t + 1))
        ((td_mul le_rfl (td_mul (td_cvar _)
          (td_sub ((td_cvar _).trans (by omega))
            (td_mul (td_cvar _) (td_cvar _))))).trans (by omega))
      have p2 : NsDerivableInDegree (circuitFormula s f)
          (cvar (.inWire α v false) * (m * (cvar (.inWire α v true) - boolConst c2)))
          (5 * s + 2 + (t + 1)) :=
        ns_mono ((hqa true).mul_left (cvar (.inWire α v false)))
          (by have := td_cvar (s := s) (.inWire α v false); omega)
      have p3 : NsDerivableInDegree (circuitFormula s f)
          (boolConst c2 * (m * (cvar (.inWire α v false) - boolConst c1)))
          (5 * s + 2 + (t + 1)) :=
        ns_mono ((hqa false).mul_left (boolConst c2))
          (by have := td_boolConst (σ := Lit (CircuitVar n s)) c2; omega)
      exact (p1.add p2).add p3

private theorem ns_neg_circuitMonom_of_ne {n s : ℕ} (hs : 1 ≤ s) {f : BitString n → Bool}
    (C : EncodedCircuit n s) (hne : C.eval ≠ f) :
    NsDerivableInDegree (circuitFormula s f) (-circuitMonom C) (6 * s + 2) := by
  have hex : ∃ α : BitString n, C.eval α ≠ f α := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨α, hα⟩ := hex
  have hp := ns_circuitMonom_evalGate f C α (s - 1) (by omega)
  have hdeg_eq : 5 * s + 2 + (s - 1 + 1) = 6 * s + 2 := by omega
  rw [hdeg_eq] at hp
  have hO_mem : cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst (f α) ∈ circuitFormula s f := by
    simp only [circuitFormula_eq_append, List.mem_append]; left; right
    simp only [circuitOutputAxioms_eq_dite, show 0 < s by omega, ↓reduceDIte]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ α))
  have hO := ns_mul_axiom (circuitMonom C) hO_mem (d := 6 * s + 2)
    ((td_mul (td_circuitMonom C)
      (td_sub (td_cvar _) ((td_boolConst _).trans (by omega)))).trans (by omega))
  have hdiff := ns_sub hp hO
  have hcev : C.evalGate α ⟨s - 1, by omega⟩ = C.eval α := by
    simp [EncodedCircuit.eval_eq_dite, show 0 < s by omega]
  rw [hcev] at hdiff
  cases hc : C.eval α <;> cases hf : f α <;> simp only [hc, hf] at hα hdiff
  · exact (hα rfl).elim
  · have : circuitMonom C * (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst false) -
        circuitMonom C * (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst true) =
        circuitMonom C := by simp [boolConst_eq_ite]; ring
    rw [this] at hdiff; exact hdiff.neg
  · have : circuitMonom C * (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst true) -
        circuitMonom C * (cvar (.outWire α ⟨s - 1, by omega⟩) - boolConst false) =
        -circuitMonom C := by simp [boolConst_eq_ite]; ring
    rwa [this] at hdiff
  · exact (hα rfl).elim

/-- **Proposition 1.2** (`results.tex:30-33`, Section 6, `upper-bound.tex:1-240`): for every `n, s`
and Boolean function `f : {0, 1}^n → {0, 1}` that has no size-`s` Boolean circuit (equivalently,
`Circuit_s(f)` is `{0, 1}`-unsatisfiable), there is a Sum-of-Squares (in fact Nullstellensatz)
refutation of `Circuit_s(f)` of degree at most `6 * s + 2 = O(s)`. -/
theorem circuitFormula_degree_upper_bound {n : ℕ} (s : ℕ) {f : BitString n → Bool}
    (hunsat : ¬ IsTwinSatisfiable (circuitFormula s f)) :
    SosRefutableInDegree (circuitFormula s f) (6 * s + 2) := by
  have hns : NsDerivableInDegree (circuitFormula s f) (-1) (6 * s + 2) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h1 : (1 : MvPolynomial (Lit (CircuitVar n 0)) ℝ) ∈ circuitFormula 0 f :=
        List.mem_append_left _ (List.mem_append_right _ (by simp [circuitOutputAxioms_eq_dite]))
      simpa using (ns_axiom h1 (d := 2) (by simp)).neg
    · have hno : ∀ C : EncodedCircuit n s, C.eval ≠ f := fun C hC ↦
        hunsat ((isTwinSatisfiable_circuitFormula_iff f).mpr ⟨hs, C, hC⟩)
      have hpart := ns_mono (ns_sum_circuitMonom_sub_one (s := s) f)
        (show 5 * s ≤ 6 * s + 2 by omega)
      have hkill : NsDerivableInDegree (circuitFormula s f)
          (∑ C : EncodedCircuit n s, -circuitMonom C) (6 * s + 2) :=
        NsDerivableInDegree.finsetSum Finset.univ fun C _ ↦ ns_neg_circuitMonom_of_ne hs C (hno C)
      have hid : ((∑ C : EncodedCircuit n s, circuitMonom C) - 1) +
          (∑ C : EncodedCircuit n s, -circuitMonom C) = -1 := by
        rw [Finset.sum_neg_distrib]; ring
      rw [← hid]; exact hpart.add hkill
  exact hns.toSos

/-- Monotone analogue of Proposition 1.2 (§6): whenever `Circuit_s^mon(f)` is unsatisfiable (no
monotone circuit of size `s` computes `f`), `Circuit_s^mon(f)` admits a Sum-of-Squares refutation
of degree at most `6 * s + 2 = O(s)`. -/
theorem monotoneCircuitFormula_degree_upper_bound {n : ℕ} (s : ℕ) {f : BitString n → Bool}
    (hunsat : ¬ IsTwinSatisfiable (monotoneCircuitFormula s f)) :
    SosRefutableInDegree (monotoneCircuitFormula s f) (6 * s + 2) := by
  classical
  have hns_restrict : ∀ {p : MvPolynomial (Lit (CircuitVar n s)) ℝ} {d : ℕ},
      NsDerivableInDegree (circuitFormula s f) p d →
      NsDerivableInDegree (monotoneCircuitFormula s f)
        ((monotoneSubst n s).toAtomSubst.evalHom p) d := fun ⟨m, heq, hdeg⟩ ↦ by
    let F := circuitFormula s f
    let ρ := (monotoneSubst n s).toAtomSubst
    let terms := ((List.finRange F.length).map fun i ↦ (ρ.evalHom (m i), ρ.evalHom (F.get i)))
      |>.filter fun pr ↦ decide (pr.2 ≠ 0)
    refine NsDerivableInDegree.of_list terms ?_ ?_
    · intro pr hpr
      simp only [terms, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
        decide_eq_true_eq] at hpr
      obtain ⟨⟨i, rfl⟩, hne⟩ := hpr
      refine ⟨?_, ?_⟩
      · simp only [monotoneCircuitFormula_eq_restrict, TwinVarSubst.restrict_eq_restrictSystem,
        AtomSubst.restrictSystem_eq_filter,
          List.mem_filter, List.mem_map, decide_eq_true_eq]
        exact ⟨⟨F.get i, List.get_mem F i, rfl⟩, hne⟩
      · rw [← map_mul]; exact (ρ.totalDegree_evalHom_le _).trans (hdeg i)
    · have hfilt : ∀ l : List (MvPolynomial (Lit (CircuitVar n s)) ℝ × _),
          ((l.filter fun pr ↦ decide (pr.2 ≠ 0)).map fun pr ↦ pr.1 * pr.2).sum =
            (l.map fun pr ↦ pr.1 * pr.2).sum := fun l ↦ by
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          split_ifs with ha
          · rw [List.map_cons, List.sum_cons, ih]
          · have h0 : a.2 = 0 := not_ne_iff.mp fun h ↦ ha (decide_eq_true h)
            rw [h0, mul_zero, zero_add, ih]
      dsimp only [terms]
      rw [hfilt, List.map_map, ← heq, map_sum, ← Fin.sum_univ_def]
      congr 1; funext i; exact (map_mul _ _ _).symm
  have hns : NsDerivableInDegree (monotoneCircuitFormula s f) (-1) (6 * s + 2) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h1 : (1 : MvPolynomial (Lit (CircuitVar n 0)) ℝ) ∈ circuitFormula 0 f :=
        List.mem_append_left _ (List.mem_append_right _ (by simp [circuitOutputAxioms_eq_dite]))
      simpa using hns_restrict (ns_axiom h1 (d := 2) (by simp)).neg
    · let ρ := (monotoneSubst n s).toAtomSubst
      have hpart := hns_restrict
        (ns_mono (ns_sum_circuitMonom_sub_one (s := s) f) (show 5 * s ≤ 6 * s + 2 by omega))
      have hkill_each : ∀ C : EncodedCircuit n s,
          NsDerivableInDegree (monotoneCircuitFormula s f) (-ρ.evalHom (circuitMonom C))
            (6 * s + 2) := fun C ↦ by
        by_cases hmon : C.IsMonotone
        · have hne : C.eval ≠ f := fun hC ↦
            hunsat ((isTwinSatisfiable_monotoneCircuitFormula_iff f).mpr ⟨hs, C, hmon, hC⟩)
          simpa [map_neg] using hns_restrict (ns_neg_circuitMonom_of_ne hs C hne)
        · rw [EncodedCircuit.isMonotone_iff] at hmon; push Not at hmon
          obtain ⟨v, hv⟩ := hmon
          obtain ⟨Ro, hRo, -⟩ := factor_opFactor C v
          have hzero : ρ.evalHom (circuitMonom C) = 0 := by
            rw [hRo, hv, map_mul]
            have : ρ.evalHom (opFactor v .neg) = 0 := by
              simp [opFactor, cvar_eq_X, ρ, AtomSubst.evalHom_eq_aeval,
                TwinVarSubst.toAtomSubst_eq_match, monotoneSubst_eq_match, Lit.pos_eq_pair]
            rw [this, mul_zero]
          rw [hzero, neg_zero]
          exact NsDerivableInDegree.of_list [] (by simp) (by simp)
      have hkill := NsDerivableInDegree.finsetSum Finset.univ fun C _ ↦ hkill_each C
      have hid : ρ.evalHom ((∑ C : EncodedCircuit n s, circuitMonom C) - 1) +
          (∑ C : EncodedCircuit n s, -ρ.evalHom (circuitMonom C)) = -1 := by
        rw [map_sub, map_one, map_sum, Finset.sum_neg_distrib]; ring
      rw [← hid]; exact hpart.add hkill
  exact hns.toSos

end Papers.arxiv_2311_12994
