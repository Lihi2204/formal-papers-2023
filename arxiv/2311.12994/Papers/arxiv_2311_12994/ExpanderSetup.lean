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

public import Papers.arxiv_2311_12994.GadgetTemplate
import Cslib.Computability.Circuit.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Expander Instantiation, Sub-Builders, and Circuit Counting

This module gathers the shared prefix-parity and symbolic circuit sub-builders (`prefixNeighbors`,
`subsetParity`, `addParamGates`, `appendCircuitFamily_spec`), the polynomial-parameter
instantiation of Guruswami–Umans–Vadhan expanders and selector circuits
(`exists_guv_expander_for_size`), the shared Atserias–Hakoniemi numerical exponent calculation
(`size_lower_bound_of_restricted_expander`), and the circuit-counting and binary-comparator
utilities used across both Section 4 (general circuits) and Section 5 (monotone circuits) of Per
Austrin and Kilian Risse, *"Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem"*
(arXiv:2311.12994).

## Main definitions

* `Papers.«arxiv-2311.12994».prefixNeighbors`, `Papers.«arxiv-2311.12994».subsetParity`: prefix
  neighborhoods and Boolean subset parity for iterative XOR gadgets (§4, §5).
* `Papers.«arxiv-2311.12994».addParamGates`, `Papers.«arxiv-2311.12994».bitStringEquivFin`,
  `Papers.«arxiv-2311.12994».geLsbCircuit`: symbolic parameter gates, little-endian encoding
  bijection, and linear-size threshold comparator circuit.

## Main results

* `Papers.«arxiv-2311.12994».addParamGates_spec`,
  `Papers.«arxiv-2311.12994».appendCircuitFamily_spec`: compositional sub-builder specifications.
* `Papers.«arxiv-2311.12994».exists_guv_expander_for_size`: Guruswami–Umans–Vadhan expander and
  selector-circuit parameter selection (§4, §5).
* `Papers.«arxiv-2311.12994».size_lower_bound_of_restricted_expander`: shared Atserias–Hakoniemi
  size lower bound deduction (§4, §5).
* `Papers.«arxiv-2311.12994».card_encodedCircuit_lt`,
  `Papers.«arxiv-2311.12994».exists_nat_pow_lt_two_pow`: Shannon circuit-counting bounds.

## References

* P. Austrin and K. Risse, *Sum-of-Squares Lower Bounds for the Minimum Circuit Size Problem*,
  arXiv:2311.12994, 2023, Sections 4–5.
-/

public section

namespace Papers.arxiv_2311_12994

open Cslib Cslib.Circuits MvPolynomial PaperLib PaperLib.ParvareshVardy PaperLib.ProofComplexity

/-! ### Shared Prefix-Neighbor, Parity, and Parameter/Selector Sub-Builders -/

/-- Neighbors of `α : BitString n` with index strictly less than `r`. -/
noncomputable def prefixNeighbors {n m : ℕ} (adj : BitString n → Fin m → Prop)
    (α : BitString n) (r : ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ i.val < r ∧ adj α i

/-- At `r = 0`, `prefixNeighbors adj α 0` is empty. -/
@[simp]
theorem prefixNeighbors_zero {n m : ℕ} (adj : BitString n → Fin m → Prop) (α : BitString n) :
    prefixNeighbors adj α 0 = ∅ := by
  classical
  ext i; simp [prefixNeighbors]

/-- Stepping `prefixNeighbors adj α` from `r` to `r + 1` (`r < m`). -/
theorem prefixNeighbors_succ {n m : ℕ} (adj : BitString n → Fin m → Prop) (α : BitString n)
    {r : ℕ} (hr : r < m) :
    prefixNeighbors adj α (r + 1) =
      if @decide (adj α ⟨r, hr⟩) (Classical.propDecidable _) then
        insert ⟨r, hr⟩ (prefixNeighbors adj α r)
      else prefixNeighbors adj α r := by
  classical
  split_ifs with h
  · have hadj : adj α ⟨r, hr⟩ := of_decide_eq_true h
    ext i
    simp only [prefixNeighbors, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hi⟩
      by_cases heq : i.val = r
      · left; exact Fin.ext heq
      · right; exact ⟨by omega, hi⟩
    · rintro (rfl | ⟨hlt, hi⟩)
      · exact ⟨Nat.lt_succ_self r, hadj⟩
      · exact ⟨by omega, hi⟩
  · have hna : ¬ adj α ⟨r, hr⟩ := of_decide_eq_false (Bool.eq_false_iff.mpr h)
    ext i
    simp only [prefixNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hlt, hi⟩ ↦ ⟨?_, hi⟩, fun ⟨hlt, hi⟩ ↦ ⟨by omega, hi⟩⟩
    by_contra hge
    have heq : i = ⟨r, hr⟩ := Fin.ext (show i.val = r by omega)
    exact hna (heq ▸ hi)

/-- Index `⟨r, hr⟩` is not in `prefixNeighbors adj α r`. -/
theorem not_mem_prefixNeighbors_self {n m : ℕ} (adj : BitString n → Fin m → Prop)
    (α : BitString n) {r : ℕ} (hr : r < m) :
    (⟨r, hr⟩ : Fin m) ∉ prefixNeighbors adj α r := by
  classical
  simp [prefixNeighbors]

/-- At `r = m`, `prefixNeighbors adj α m` equals `bipartiteNeighbors adj α`. -/
@[simp]
theorem prefixNeighbors_full {n m : ℕ} (adj : BitString n → Fin m → Prop) (α : BitString n) :
    prefixNeighbors adj α m = bipartiteNeighbors adj α := by
  classical
  ext i; simp [prefixNeighbors]

/-- Every prefix neighborhood is contained in `bipartiteNeighbors adj α`. -/
theorem prefixNeighbors_subset {n m : ℕ} (adj : BitString n → Fin m → Prop) (α : BitString n)
    (r : ℕ) : prefixNeighbors adj α r ⊆ bipartiteNeighbors adj α := by
  classical
  intro i hi
  simp only [prefixNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact mem_bipartiteNeighbors.mpr hi.2

/-- Boolean parity `⊕_{i ∈ S} β_i` over `S : Finset (Fin m)`. -/
def subsetParity {m : ℕ} (S : Finset (Fin m)) (β : Fin m → Bool) : Bool :=
  decide ((S.filter fun i ↦ β i = true).card % 2 = 1)

/-- Parity of the empty set is `false`. -/
@[simp]
theorem subsetParity_empty {m : ℕ} (β : Fin m → Bool) :
    subsetParity (∅ : Finset (Fin m)) β = false := by
  simp [subsetParity]

/-- Inserting a fresh element `j ∉ S` XORs `subsetParity S β` with `β j`. -/
theorem subsetParity_insert {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S)
    (β : Fin m → Bool) :
    subsetParity (insert j S) β = xor (subsetParity S β) (β j) := by
  simp only [subsetParity, Finset.filter_insert]
  have hnj : j ∉ S.filter (fun i ↦ β i = true) := fun h ↦ hj (Finset.mem_of_mem_filter j h)
  cases hβ : β j
  · simp
  · simp only [↓reduceIte]
    rw [Finset.card_insert_of_notMem hnj]
    set c := (S.filter fun i ↦ β i = true).card
    by_cases hc : c % 2 = 1
    · have hc' : (c + 1) % 2 ≠ 1 := by omega
      simp [hc, hc']
    · have hc' : (c + 1) % 2 = 1 := by omega
      simp [hc, hc']

/-- `subsetParity S β` depends only on coordinates `i ∈ S`. -/
theorem subsetParity_congr {m : ℕ} (S : Finset (Fin m)) {β₁ β₂ : Fin m → Bool}
    (h : ∀ i ∈ S, β₁ i = β₂ i) : subsetParity S β₁ = subsetParity S β₂ := by
  have hflt : S.filter (fun i ↦ β₁ i = true) = S.filter (fun i ↦ β₂ i = true) :=
    Finset.filter_congr fun i hi ↦ by rw [h i hi]
  simp only [subsetParity, hflt]

/-- `xorBoolPoly S` evaluates to `bReal (subsetParity S β)` at `boolPoint ℝ β`. -/
theorem eval_xorBoolPoly_eq_bReal {m : ℕ} (S : Finset (Fin m)) (β : Fin m → Bool) :
    eval (boolPoint ℝ β) (xorBoolPoly S) = bReal (subsetParity S β) := by
  rw [eval_boolPoint_xorBoolPoly]
  have heq : Cslib.parityOn S β = subsetParity S β := by
    induction S using Finset.induction_on with
    | empty => simp [Cslib.parityOn_empty]
    | insert j S hj ih =>
      rw [Cslib.parityOn_insert hj, subsetParity_insert hj, ih]
      cases β j <;> cases subsetParity S β <;> rfl
  rw [heq]; cases subsetParity S β <;> simp [bReal_eq_ite]

/-- Multilinear uniqueness identifies `boolFuncOnPoly D h` with `boolConst b` whenever `h ≡ b`. -/
theorem boolFuncOnPoly_eq_const {m : ℕ} (D : Finset (Fin m)) {h : (Fin m → Bool) → Bool}
    (b : Bool) (hh : ∀ β, h β = b) :
    boolFuncOnPoly D h = boolConst b := by
  have hdep : ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ D, β₁ i = β₂ i) → h β₁ = h β₂ :=
    fun β₁ β₂ _ ↦ (hh β₁).trans (hh β₂).symm
  obtain ⟨hml, -, hev⟩ := boolFuncOnPoly_spec D hdep
  refine eq_of_degreeOf_le_one_of_eval_boolPoint hml
    (fun j ↦ by cases b <;> simp [boolConst_eq_ite])
    fun β ↦ ?_
  rw [hev β, hh β, eval_boolConst]

/-- Multilinear uniqueness identifies `boolFuncOnPoly D h` with `xorBoolPoly S` whenever
`h` depends only on `D` and equals `subsetParity S` everywhere. -/
theorem boolFuncOnPoly_eq_xorBoolPoly {m : ℕ} (D S : Finset (Fin m))
    {h : (Fin m → Bool) → Bool}
    (hdep : ∀ β₁ β₂ : Fin m → Bool, (∀ i ∈ D, β₁ i = β₂ i) → h β₁ = h β₂)
    (hh : ∀ β, h β = subsetParity S β) :
    boolFuncOnPoly D h = xorBoolPoly S := by
  obtain ⟨hml, -, hev⟩ := boolFuncOnPoly_spec D hdep
  refine eq_of_degreeOf_le_one_of_eval_boolPoint hml (degreeOf_xorBoolPoly_le_one S) fun β ↦ ?_
  rw [hev β, hh β, eval_xorBoolPoly_eq_bReal]

/-- Append `r` monotone parameter-reader gates `OR(false, param j isNeg)` (`j = 0, …, r - 1`) to
`P : SymProg n m g`, adding `0` free evaluation variables (used in both Figures 1 and 2). -/
def addParamGates {n m : ℕ} (isNeg : Bool) :
    ∀ (r : ℕ), r ≤ m → ∀ {g : ℕ}, SymProg n m g → SymProg n m (g + r)
  | 0, _, _, P => P
  | r + 1, hr, _, P =>
    let Q := addParamGates isNeg r (by omega) P
    Q.snoc .or (.const false) (.param ⟨r, hr⟩ isNeg) fun _ ↦ .param ⟨r, hr⟩ isNeg

/-- Specification of `addParamGates`: preserves soundness, `k`-dependency (`k ≥ 1`), monotonicity,
`freeCount`, earlier wires/gates, and records wire `true = .param j isNeg` and output `y_j` / `ȳ_j`
at gate `g + j`. -/
theorem addParamGates_spec {n m g k : ℕ} (hk : 1 ≤ k) (isNeg : Bool) (r : ℕ) (hr : r ≤ m)
    (P : SymProg n m g) (hsnd : P.Sound) (hdep : P.DependsOn k) :
    let Q := addParamGates isNeg r hr P
    Q.Sound ∧ Q.DependsOn k ∧ Q.freeCount = P.freeCount ∧
    (P.IsMonotone → Q.IsMonotone) ∧
    (∀ (t : ℕ) (ht : t < g), Q.wire ⟨t, by omega⟩ = P.wire ⟨t, ht⟩) ∧
    (∀ β α (t : ℕ) (ht : t < g),
      (Q.inst β).evalGate α ⟨t, by omega⟩ = (P.inst β).evalGate α ⟨t, ht⟩) ∧
    (∀ (j : ℕ) (hj : j < r),
      Q.wire ⟨g + j, by omega⟩ true = .param ⟨j, by omega⟩ isNeg ∧
      ∀ β α, (Q.inst β).evalGate α ⟨g + j, by omega⟩ =
        if isNeg then !(β ⟨j, by omega⟩) else β ⟨j, by omega⟩) := by
  induction r with
  | zero =>
    exact ⟨hsnd, hdep, rfl, id, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ hj ↦ by omega⟩
  | succ r ih =>
    obtain ⟨hsQ, hdQ, hfQ, hmQ, hwQ, heQ, hjQ⟩ := ih (by omega)
    set Q := addParamGates isNeg r (by omega) P
    have hinv := Q.snoc_invariants .or (.const false) (.param ⟨r, hr⟩ isNeg)
      (fun _ ↦ .param ⟨r, hr⟩ isNeg) hsQ hdQ
      (fun β _ ↦ by simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match])
      (fun _ ↦ ⟨{⟨r, hr⟩}, by rw [Finset.card_singleton]; exact hk, fun β₁ β₂ hβ ↦ by
        simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match,
          hβ _ (Finset.mem_singleton_self _)]⟩)
    have hfc : (Q.snoc .or (.const false) (.param ⟨r, hr⟩ isNeg)
        (fun _ ↦ .param ⟨r, hr⟩ isNeg)).freeCount = P.freeCount := by
      rw [hinv.2.2.2, hfQ]
      have hempty : (Finset.univ.filter fun _ : BitString n ↦
          (SymOutSpec.param ⟨r, hr⟩ isNeg : SymOutSpec m (g + r)).isFree = true) = ∅ := by
        ext; simp [SymOutSpec.isFree_eq_match]
      rw [hempty, Finset.card_empty, add_zero]
    refine ⟨hinv.1, hinv.2.1, hfc,
      fun hP ↦ hinv.2.2.1 (hmQ hP) (by decide),
      fun t ht ↦ ?_, fun β α t ht ↦ ?_, fun j hj ↦ ?_⟩
    · have hlt : t < g + r := by omega
      change (Q.snoc _ _ _ _).wire ⟨t, _⟩ = _
      simp only [SymProg.snoc_wire_eq_dite, hlt, ↓reduceDIte]; exact hwQ t ht
    · exact (Q.snoc_evalGate_lt _ _ _ _ β α (show t < g + r by omega)).trans (heQ β α t ht)
    · by_cases hjr : j < r
      · have hlt : g + j < g + r := by omega
        refine ⟨?_, fun β α ↦
          (Q.snoc_evalGate_lt _ _ _ _ β α hlt).trans ((hjQ j hjr).2 β α)⟩
        change (Q.snoc _ _ _ _).wire ⟨g + j, _⟩ true = _
        simp only [SymProg.snoc_wire_eq_dite, hlt, ↓reduceDIte]; exact (hjQ j hjr).1
      · have hjeq : j = r := by omega
        subst hjeq
        refine ⟨?_, fun β α ↦ ?_⟩
        · change (Q.snoc _ _ _ _).wire (Fin.last (g + j)) true = _
          simp [SymProg.snoc_wire_eq_dite, SymWire.castLE_eq_match]
        · change ((Q.snoc _ _ _ _).inst β).evalGate α (Fin.last (g + j)) = _
          rw [Q.snoc_evalGate_last]; simp [EncGateOp.eval_eq_match, SymProg.evalSymWire_eq_match]

/-- Bulk-append a family of `r` multi-output `Cslib` De Morgan circuits `cs j` (`j < r`, each with
`q` outputs and size `≤ S_c`) onto `P : SymProg n m g`, preserving all invariants and adding `0`
free evaluation variables. -/
theorem appendCircuitFamily_spec {n m g k q S_c : ℕ} (P : SymProg n m g)
    (hsnd : P.Sound) (hdep : P.DependsOn k)
    (r : ℕ) (cs : Fin r → Circuit Boolean.signature n q)
    (hsz : ∀ j : Fin r, (cs j).size ≤ S_c) :
    ∃ (g' : ℕ) (Q : SymProg n m g') (outW : Fin r → Fin q → SymWire n m g') (hgg : g ≤ g'),
      g' ≤ g + r * S_c ∧
      Q.Sound ∧ Q.DependsOn k ∧ Q.freeCount = P.freeCount ∧
      ((P.IsMonotone ∧ ∀ j, (encodedCircuitOfProgram (cs j).program).IsMonotone) →
        Q.IsMonotone) ∧
      (∀ (t : ℕ) (ht : t < g), Q.wire ⟨t, lt_of_lt_of_le ht hgg⟩ = P.wire ⟨t, ht⟩) ∧
      (∀ β α (t : ℕ) (ht : t < g),
        (Q.inst β).evalGate α ⟨t, lt_of_lt_of_le ht hgg⟩ = (P.inst β).evalGate α ⟨t, ht⟩) ∧
      (∀ β α (j : Fin r) (o : Fin q),
        Q.evalSymWire β α (outW j o) = (cs j).eval Boolean.interpretation α o) := by
  induction r with
  | zero =>
    exact ⟨g, P, fun j ↦ j.elim0, le_rfl, by simp, hsnd, hdep, rfl, fun h ↦ h.1,
      fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ j ↦ j.elim0⟩
  | succ r ih =>
    obtain ⟨g₁, Q₁, outW₁, hgg₁, hsz₁, hs₁, hd₁, hf₁, hm₁, hw₁, he₁, hout₁⟩ :=
      ih (fun j ↦ cs j.castSucc) (fun j ↦ hsz j.castSucc)
    let cLast := cs (Fin.last r)
    have hsp := Q₁.appendProgram_spec (k := k) cLast.program hs₁ hd₁
    set Q₂ := Q₁.appendProgram cLast.program
    obtain ⟨hs₂, hd₂, hf₂, hw₂, he₂, htr₂, hm₂⟩ := hsp
    let outW₂ (j : Fin (r + 1)) (o : Fin q) : SymWire n m (g₁ + cLast.size) :=
      if hj : j.val < r then (outW₁ ⟨j.val, hj⟩ o).castLE (Nat.le_add_right g₁ cLast.size)
      else SymProg.ofProgramWire m g₁ (cLast.outputs o)
    refine ⟨g₁ + cLast.size, Q₂, outW₂, by omega, ?_, hs₂, hd₂, hf₂.trans hf₁, ?_,
      fun t ht ↦ (hw₂ t (lt_of_lt_of_le ht hgg₁)).trans (hw₁ t ht),
      fun β α t ht ↦ (he₂ β α t (lt_of_lt_of_le ht hgg₁)).trans (he₁ β α t ht),
      fun β α j o ↦ ?_⟩
    · calc
        g₁ + cLast.size ≤ (g + r * S_c) + S_c := Nat.add_le_add hsz₁ (hsz (Fin.last r))
        _ = g + (r + 1) * S_c := by ring
    · rintro ⟨hPm, hallm⟩
      exact hm₂ (hm₁ ⟨hPm, fun j ↦ hallm j.castSucc⟩) (hallm (Fin.last r))
    · dsimp only [outW₂]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
        have hprev : Q₁.evalSymWire β α (outW₁ ⟨j.val, hj⟩ o) =
            (cs j).eval Boolean.interpretation α o := by
          simpa using hout₁ β α ⟨j.val, hj⟩ o
        rw [← hprev]
        cases outW₁ ⟨j.val, hj⟩ o with
        | gate u => exact he₂ β α u.val u.isLt
        | const _ => rfl
        | param _ _ => rfl
        | input _ => rfl
      · have hjeq : j = Fin.last r := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
        subst hjeq
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
        exact htr₂ β α (cLast.outputs o)

/-! ### Shared Guruswami–Umans–Vadhan Parameter Instantiation for Sections 4 and 5 -/

/-- Little-endian binary encoding bijection `BitString n ≃ Fin (2 ^ n)`. -/
def bitStringEquivFin (n : ℕ) : BitString n ≃ Fin (2 ^ n) where
  toFun α := ⟨lsbValue (List.ofFn α), by simpa using lsbValue_lt_two_pow (List.ofFn α)⟩
  invFun u i := u.val.testBit i.val
  left_inv α := funext fun i ↦ by
    simp [testBit_lsbValue, List.getD_eq_getElem?_getD]
  right_inv u := Fin.ext <| Nat.eq_of_testBit_eq fun i ↦ by
    by_cases hi : i < n
    · simp [testBit_lsbValue, List.getD_eq_getElem?_getD, hi]
    · have hpow : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : lsbValue (List.ofFn fun j : Fin n ↦ u.val.testBit j.val) < 2 ^ n := by
        simpa using lsbValue_lt_two_pow (List.ofFn fun j : Fin n ↦ u.val.testBit j.val)
      rw [Nat.testBit_lt_two_pow (hlt.trans_le hpow), Nat.testBit_lt_two_pow (u.isLt.trans_le hpow)]

/-- The underlying value of `bitStringEquivFin n α` is `lsbValue (List.ofFn α)`. -/
@[simp]
theorem bitStringEquivFin_val (n : ℕ) (α : BitString n) :
    (bitStringEquivFin n α).val = lsbValue (List.ofFn α) := by
  rfl

/-- Polynomial-parameter instantiation of Theorem 2.3 (`thm:expander`) for Sections 4 and 5: for
every `ε > 0`, letting `γ = min (ε / 6) (1 / 12)`, there exists `d ≥ 12` such that for all `n ≥ 2`
and `n ^ d ≤ s < 5 * 2 ^ n`, there is an `(r, k, (3 / 4) * k)`-expander `adj : BitString n →
Fin m → Prop` with selector circuits `sel j` of size `≤ S_sel` satisfying
`3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s`, `k ≤ s ^ γ`, and `(1 / 2) * s ^ (1 - 2 * γ) ≤ r`. -/
theorem exists_guv_expander_for_size {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 12 ≤ d ∧
      ∀ (n s : ℕ), 2 ≤ n → n ^ d ≤ s → s < 5 * 2 ^ n →
        let γ : ℝ := min (ε / 6) (1 / 12)
        ∃ (m r k S_sel : ℕ) (adj : BitString n → Fin m → Prop)
          (sel : Fin m → Circuit Boolean.signature n 1),
          1 ≤ m ∧ m ≤ 2 ^ n ∧ m ≤ s ∧
          32 ≤ r ∧ r ≤ 2 ^ n ∧
          1 ≤ k ∧ (k : ℝ) ≤ (s : ℝ) ^ γ ∧
          IsExpander adj r k ((3 / 4 : ℝ) * (k : ℝ)) ∧
          (∀ j : Fin m, (sel j).size ≤ S_sel ∧
            ∀ α : BitString n, (sel j).eval Boolean.interpretation α 0 =
              @decide (adj α j) (Classical.propDecidable _)) ∧
          3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s ∧
          (1 / 2 : ℝ) * (s : ℝ) ^ (1 - 2 * γ) ≤ (r : ℝ) := by
  classical
  set γ : ℝ := min (ε / 6) (1 / 12)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by norm_num)
  have hγ_le12 : γ ≤ 1 / 12 := min_le_right _ _
  obtain ⟨C₀, K₀, hGUV⟩ := expander_existence
  obtain ⟨Cγ, hCγ_pos, hGUVγ⟩ := hGUV hγ_pos
  let C₁ : ℕ := max 1 ⌈Cγ⌉₊
  let E₁ : ℕ := max 1 ⌈4 * (1 + 1 / γ)⌉₊
  let C₂ : ℕ := C₀ * 3 ^ K₀ * C₁ ^ K₀ + 4 * C₁ + 1
  let E₂ : ℕ := K₀ * E₁ + E₁ + 2
  let C₃ : ℕ := 3 * (C₂ + 44)
  let C₄ : ℕ := C₃ * C₁ ^ 2
  let E₄ : ℕ := E₂ + 2 * E₁
  let d : ℕ := max 12 ⌈((C₄ + E₄ : ℕ) : ℝ) / γ⌉₊
  refine ⟨d, le_max_left _ _, fun n s hn hns hsub ↦ ?_⟩
  have hC₁_pos : 1 ≤ C₁ := le_max_left _ _
  have hE₁_pos : 1 ≤ E₁ := le_max_left _ _
  have hC₃_ge : 5 ≤ C₃ := by dsimp [C₃]; omega
  have hC₄_ge : 5 ≤ C₄ := by
    have : 1 ≤ C₁ ^ 2 := Nat.one_le_pow 2 C₁ hC₁_pos
    dsimp [C₄]; nlinarith
  let Bk : ℕ := C₁ * n ^ E₁
  let S_sel : ℕ := C₂ * n ^ E₂
  let Qn : ℕ := C₃ * n ^ E₂
  let Pn : ℕ := C₄ * n ^ E₄
  have hPn_eq : Pn = Qn * Bk ^ 2 := by dsimp [Pn, Qn, Bk, C₄, E₄]; ring
  have hQn_ge : 5 ≤ Qn := by
    have : 1 ≤ n ^ E₂ := Nat.one_le_pow E₂ n (by omega)
    dsimp [Qn]; nlinarith
  have hPn_ge : 5 ≤ Pn := by
    have : 1 ≤ n ^ E₄ := Nat.one_le_pow E₄ n (by omega)
    dsimp [Pn]; nlinarith
  have hPn_pos : (0 : ℝ) < (Pn : ℝ) := by exact_mod_cast (show 0 < Pn by omega)
  have hd_ge12 : 12 ≤ d := le_max_left _ _
  have hs_ge4096 : 4096 ≤ s := by
    calc
      4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_ge12
      _ ≤ n ^ d := Nat.pow_le_pow_left hn d
      _ ≤ s := hns
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hPn_le_sγ : (Pn : ℝ) ≤ (s : ℝ) ^ γ := by
    have hPn_pow : Pn ≤ n ^ (C₄ + E₄) := by
      have hC4 : C₄ ≤ n ^ C₄ := (Nat.lt_two_pow_self (n := C₄)).le.trans
        (Nat.pow_le_pow_left hn C₄)
      simpa [Pn, Nat.pow_add] using Nat.mul_le_mul_right (n ^ E₄) hC4
    have hdγ : ((C₄ + E₄ : ℕ) : ℝ) ≤ (d : ℝ) * γ := by
      have h1 : ((C₄ + E₄ : ℕ) : ℝ) / γ ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 12 _)
      exact (div_le_iff₀ hγ_pos).mp h1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      (Pn : ℝ) ≤ ((n ^ (C₄ + E₄) : ℕ) : ℝ) := by exact_mod_cast hPn_pow
      _ = (n : ℝ) ^ ((C₄ + E₄ : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (n : ℝ) ^ ((d : ℝ) * γ) := Real.rpow_le_rpow_of_exponent_le hn1 hdγ
      _ = ((n ^ d : ℕ) : ℝ) ^ γ := by
          rw [Real.rpow_mul (by positivity), Real.rpow_natCast, Nat.cast_pow]
      _ ≤ (s : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hns) hγ_pos.le
  have hs12_ge : (64 : ℝ) ≤ (s : ℝ) ^ (1 - 2 * γ) := by
    calc
      (64 : ℝ) ≤ (1024 : ℝ) := by norm_num
      _ = ((2 : ℝ) ^ (12 : ℝ)) ^ (5 / 6 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = (4096 : ℝ) ^ (5 / 6 : ℝ) := by norm_num
      _ ≤ (s : ℝ) ^ (5 / 6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hs_ge4096) (by norm_num)
      _ ≤ (s : ℝ) ^ (1 - 2 * γ) := Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
  set x : ℝ := ((s : ℝ) / (Pn : ℝ)) ^ (1 / (1 + γ))
  have hx_ge : (s : ℝ) ^ (1 - 2 * γ) ≤ x := by
    have hdiv : (s : ℝ) ^ (1 - γ) ≤ (s : ℝ) / (Pn : ℝ) := by
      rw [Real.rpow_sub hs_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hs_pos.le
        (by exact_mod_cast (show 0 < Pn by omega)) hPn_le_sγ
    have hexp : 1 - 2 * γ ≤ (1 - γ) * (1 / (1 + γ)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]
      have : 0 ≤ 2 * γ ^ 2 := by positivity
      nlinarith
    calc
      (s : ℝ) ^ (1 - 2 * γ) ≤ (s : ℝ) ^ ((1 - γ) * (1 / (1 + γ))) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp
      _ = ((s : ℝ) ^ (1 - γ)) ^ (1 / (1 + γ)) := by rw [Real.rpow_mul hs_pos.le]
      _ ≤ x := Real.rpow_le_rpow (by positivity) hdiv (by positivity)
  let r : ℕ := ⌊x⌋₊
  have hr_lb : (1 / 2 : ℝ) * (s : ℝ) ^ (1 - 2 * γ) ≤ (r : ℝ) := by
    have hlt : x - 1 < (r : ℝ) := by linarith [Nat.lt_floor_add_one x]
    linarith
  have hr_ge32 : 32 ≤ r := by
    have : (32 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr_pow : (r : ℝ) ^ (1 + γ) ≤ (s : ℝ) / (Pn : ℝ) := by
    have hrl : (r : ℝ) ≤ x := Nat.floor_le (by positivity)
    calc
      (r : ℝ) ^ (1 + γ) ≤ x ^ (1 + γ) := Real.rpow_le_rpow (by positivity) hrl (by linarith)
      _ = ((s : ℝ) / (Pn : ℝ)) ^ ((1 / (1 + γ)) * (1 + γ)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = (s : ℝ) / (Pn : ℝ) := by
          rw [one_div_mul_cancel (by linarith), Real.rpow_one]
  have hr_le_2n : r ≤ 2 ^ n := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hlt : (r : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      calc
        (r : ℝ) = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (r : ℝ) ^ (1 + γ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
        _ ≤ (s : ℝ) / (Pn : ℝ) := hr_pow
        _ ≤ (s : ℝ) / 5 :=
            div_le_div_of_nonneg_left hs_pos.le (by norm_num) (by exact_mod_cast hPn_ge)
        _ < ((2 ^ n : ℕ) : ℝ) := by
            have : (s : ℝ) < 5 * ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hsub
            linarith
    exact_mod_cast hlt.le
  -- Instantiate GUV expander at `M = 2 ^ n`, `r`, `ε_exp = 1 / 4`
  obtain ⟨m, k, neighbor, cN, hexp₀, hm_ub, hrm, hk_ub, hcN_sz, hcN_ev⟩ :=
    hGUVγ (2 ^ n) r hr_le_2n (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hk1, hm_pow⟩ := hrm (by omega)
  have hm1 : 1 ≤ m := by rw [hm_pow]; exact Nat.one_le_two_pow
  have hk_le_Bk : k ≤ Bk := by
    have hlogM : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one]
    have hlogr : Real.logb 2 (r : ℝ) ≤ (n : ℝ) := by
      rw [← hlogM]
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (show 0 < r by omega))
        (by exact_mod_cast hr_le_2n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmaxM : max 1 (Real.logb 2 ((2 ^ n : ℕ) : ℝ)) = (n : ℝ) := by
      rw [hlogM]; exact max_eq_right (by linarith)
    have hmaxr : max 1 (Real.logb 2 (r : ℝ)) ≤ (n : ℝ) := max_le (by linarith) hlogr
    have hbase : max 1 (Real.logb 2 ((2 ^ n : ℕ) : ℝ)) * max 1 (Real.logb 2 (r : ℝ)) / (1 / 4) ≤
        (n : ℝ) ^ (4 : ℝ) := by
      rw [hmaxM, show (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ 4 by norm_cast]
      have hmul : (n : ℝ) * max 1 (Real.logb 2 (r : ℝ)) ≤ (n : ℝ) ^ 2 := by nlinarith
      have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hrhs : (k : ℝ) ≤ (Bk : ℝ) := by
      calc
        (k : ℝ) ≤ Cγ * ((n : ℝ) ^ (4 : ℝ)) ^ (1 + 1 / γ) :=
            hk_ub.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hCγ_pos.le)
        _ = Cγ * (n : ℝ) ^ (4 * (1 + 1 / γ)) := by rw [← Real.rpow_mul (by positivity)]
        _ ≤ (C₁ : ℝ) * (n : ℝ) ^ (E₁ : ℝ) :=
            mul_le_mul ((Nat.le_ceil Cγ).trans (by exact_mod_cast le_max_right 1 ⌈Cγ⌉₊))
              (Real.rpow_le_rpow_of_exponent_le (by linarith)
                ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)))
              (by positivity) (by positivity)
        _ = (Bk : ℝ) := by simp [Bk, Real.rpow_natCast]
    exact_mod_cast hrhs
  have hk_le_sγ : (k : ℝ) ≤ (s : ℝ) ^ γ := by
    have hBk_Pn : Bk ≤ Pn := by
      rw [hPn_eq]
      calc
        Bk = 1 * (Bk * 1) := by ring
        _ ≤ Qn * (Bk * Bk) := Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_left Bk (Nat.mul_pos hC₁_pos (Nat.pow_pos (by omega))))
        _ = Qn * Bk ^ 2 := by ring
    exact ((Nat.cast_le.mpr (hk_le_Bk.trans hBk_Pn)).trans hPn_le_sγ)
  have hmQn_le : m * Qn ≤ s := by
    have hBk_pos : (0 : ℝ) < (Bk : ℝ) ^ 2 := by
      have : 0 < Bk := Nat.mul_pos hC₁_pos (Nat.pow_pos (by omega))
      positivity
    have h1 : (m : ℝ) * (Qn : ℝ) ≤ (s : ℝ) := by
      have hm_div : (m : ℝ) ≤ (s : ℝ) / (Qn : ℝ) := by
        calc
          (m : ℝ) ≤ (k : ℝ) ^ 2 * (r : ℝ) ^ (1 + γ) := hm_ub
          _ ≤ (Bk : ℝ) ^ 2 * ((s : ℝ) / (Pn : ℝ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk_le_Bk) 2)
                hr_pow (by positivity) (by positivity)
          _ = (s : ℝ) / (Qn : ℝ) := by
              have hne : ((Bk : ℝ) ^ 2) ≠ 0 := ne_of_gt hBk_pos
              have hPcast : (Pn : ℝ) = (Qn : ℝ) * (Bk : ℝ) ^ 2 := by exact_mod_cast hPn_eq
              have hcalc : (Bk : ℝ) ^ 2 * ((s : ℝ) / (Pn : ℝ)) = (s : ℝ) / (Qn : ℝ) := by
                rw [hPcast, mul_comm (Qn : ℝ), ← div_div, ← mul_div_assoc,
                  mul_div_cancel₀ (s : ℝ) hne]
              exact hcalc
      exact (le_div_iff₀ (by exact_mod_cast (show 0 < Qn by omega))).mp hm_div
    exact_mod_cast h1
  have hm_le_2n : m ≤ 2 ^ n := by
    have h5m : m * 5 ≤ s := (Nat.mul_le_mul_left m (show 5 ≤ Qn by omega)).trans hmQn_le
    omega
  have hm_le_s : m ≤ s := (Nat.le_mul_of_pos_right m (show 0 < Qn by omega)).trans hmQn_le
  have hs_budget : 3 * m * (S_sel + 14 * n ^ 2 + 30) ≤ s := by
    have hn2 : n ^ 2 ≤ n ^ E₂ := Nat.pow_le_pow_right (by omega) (by dsimp [E₂]; omega)
    have h1n : 1 ≤ n ^ E₂ := Nat.one_le_pow E₂ n (by omega)
    have hQ : 3 * (S_sel + 14 * n ^ 2 + 30) ≤ Qn := by
      calc
        3 * (S_sel + 14 * n ^ 2 + 30)
            = 3 * (C₂ * n ^ E₂) + 42 * n ^ 2 + 90 * 1 := by dsimp [S_sel]; ring
        _ ≤ 3 * (C₂ * n ^ E₂) + 42 * n ^ E₂ + 90 * n ^ E₂ :=
            Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 42 hn2))
              (Nat.mul_le_mul_left 90 h1n)
        _ = (3 * C₂ + 132) * n ^ E₂ := by ring
        _ ≤ C₃ * n ^ E₂ := Nat.mul_le_mul_right _ (by dsimp [C₃]; omega)
    calc
      3 * m * (S_sel + 14 * n ^ 2 + 30) = m * (3 * (S_sel + 14 * n ^ 2 + 30)) := by ring
      _ ≤ m * Qn := Nat.mul_le_mul_left m hQ
      _ ≤ s := hmQn_le
  -- Pull back expander and build selector circuits
  let adj : BitString n → Fin m → Prop :=
    fun α v ↦ ∃ j : Fin k, neighbor (bitStringEquivFin n α) j = v
  have hexp : IsExpander adj r k ((3 / 4 : ℝ) * (k : ℝ)) :=
    isBipartiteExpander_pullback hexp₀ (bitStringEquivFin n) (bitStringEquivFin n).injective
      (Equiv.refl (Fin m)) le_rfl (by linarith)
  have hcn : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by decide)
  have hcm : Nat.clog 2 m ≤ n :=
    (Nat.clog_mono_right 2 hm_le_2n).trans_eq (Nat.clog_pow 2 n (by decide))
  classical
  let cN' : Circuit Boolean.signature n (k * Nat.clog 2 m) := cN.mapInputs (Fin.cast hcn)
  have hsel_all : ∀ v : Fin m, ∃ sv : Circuit Boolean.signature n 1,
      sv.size ≤ S_sel ∧ ∀ α : BitString n, sv.eval Boolean.interpretation α 0 = decide (adj α v) :=
    fun v ↦ by
      obtain ⟨sv, hsv_sz, hsv_ev⟩ := selector_circuit_of_neighbor_circuit cN'
        (fun α j ↦ neighbor (bitStringEquivFin n α) j)
        (fun α j b idx hidx ↦ by
          simp only [cN', Circuit.eval_mapInputs]
          have hfn : List.ofFn (α ∘ Fin.cast hcn) = List.ofFn α :=
            List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, hcn]) fun i _ _ ↦ by
              rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
          have hlt : lsbValue (List.ofFn (α ∘ Fin.cast hcn)) < 2 ^ n := by
            rw [hfn]; simpa using lsbValue_lt_two_pow (List.ofFn α)
          refine (hcN_ev (α ∘ Fin.cast hcn) hlt j b idx hidx).trans ?_
          congr 3; exact Fin.ext (congrArg lsbValue hfn)) v
      refine ⟨sv, ?_, fun α ↦ (hsv_ev α).trans (decide_eq_decide.mpr Iff.rfl)⟩
      have hbase : k + n + 2 ≤ 3 * Bk := by
        have hnBk : n ≤ Bk := by
          calc
            n ≤ n ^ E₁ := Nat.le_self_pow (by omega) n
            _ ≤ C₁ * n ^ E₁ := Nat.le_mul_of_pos_left _ hC₁_pos
        omega
      have ht1 : cN'.size ≤ C₀ * 3 ^ K₀ * C₁ ^ K₀ * n ^ E₂ := by
        rw [Circuit.mapInputs_size]
        calc
          cN.size ≤ C₀ * (k + n + 2) ^ K₀ := by simpa only [hcn] using hcN_sz
          _ ≤ C₀ * (3 * Bk) ^ K₀ := Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hbase K₀)
          _ = C₀ * 3 ^ K₀ * C₁ ^ K₀ * n ^ (K₀ * E₁) := by dsimp [Bk]; ring
          _ ≤ C₀ * 3 ^ K₀ * C₁ ^ K₀ * n ^ E₂ := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp [E₂]; omega))
      have ht2 : k * (2 * Nat.clog 2 m + 2) ≤ 4 * C₁ * n ^ E₂ := by
        calc
          k * (2 * Nat.clog 2 m + 2) ≤ Bk * (2 * n + 2) := Nat.mul_le_mul hk_le_Bk (by omega)
          _ ≤ Bk * (4 * n) := Nat.mul_le_mul_left Bk (by omega)
          _ = 4 * C₁ * n ^ (E₁ + 1) := by dsimp [Bk]; ring
          _ ≤ 4 * C₁ * n ^ E₂ := Nat.mul_le_mul_left _
              (Nat.pow_le_pow_right (by omega) (by dsimp [E₂]; omega))
      have ht3 : 1 ≤ n ^ E₂ := Nat.one_le_pow E₂ n (by omega)
      calc
        sv.size ≤ cN'.size + k * (2 * Nat.clog 2 m + 2) + 1 := hsv_sz
        _ ≤ C₀ * 3 ^ K₀ * C₁ ^ K₀ * n ^ E₂ + 4 * C₁ * n ^ E₂ + 1 * n ^ E₂ := by omega
        _ = S_sel := by dsimp [S_sel, C₂]; ring
  exact ⟨m, r, k, S_sel, adj, fun v ↦ Classical.choose (hsel_all v), hm1, hm_le_2n, hm_le_s,
    hr_ge32, hr_le_2n, hk1, hk_le_sγ, hexp,
    fun v ↦ ⟨(Classical.choose_spec (hsel_all v)).1, fun α ↦
      ((Classical.choose_spec (hsel_all v)).2 α).trans (decide_eq_decide.mpr Iff.rfl)⟩,
    hs_budget, hr_lb⟩

/-- Shared Atserias–Hakoniemi numerical step for Theorems 1.3 and 1.5: if `ρ.restrict F` lies on
`U` with `|U| ≤ m + 6 * t * k`, has degree `≤ 3`, requires SoS degree `≥ r / 4`, and `m, r, k`
satisfy the bounds of `exists_guv_expander_for_size` with `1 ≤ s ≤ t`, then every SoS refutation
`π` of `F` has size at least `exp((1 / 2150400) * s ^ (2 - ε) / t)`. -/
theorem size_lower_bound_of_restricted_expander {V : Type*} {F : List (MvPolynomial (Lit V) ℝ)}
    (ρ : VarSubst V) {U : Finset V} {ε : ℝ} (hε : 0 < ε) {m r k s t : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t) (hm1 : 1 ≤ m) (hms : m ≤ s) (hr32 : 32 ≤ r)
    (hkγ : (k : ℝ) ≤ (s : ℝ) ^ min (ε / 6) (1 / 12))
    (hr_lb : (1 / 2 : ℝ) * (s : ℝ) ^ (1 - 2 * min (ε / 6) (1 / 12)) ≤ (r : ℝ))
    (hcardU : U.card ≤ m + 6 * t * k)
    (hvars : ∀ p ∈ ρ.restrict F, ∀ l ∈ p.vars, l.1 ∈ U)
    (hbool : ∀ u ∈ U, ∀ b : Bool, boolAxiom ℝ (u, b) ∈ ρ.restrict F)
    (hdeg3 : ∀ p ∈ ρ.restrict F, p.totalDegree ≤ 3)
    (hdeg_lb : ∀ d' : ℕ, SosRefutableInDegree (ρ.restrict F) d' → (r : ℝ) / 4 ≤ (d' : ℝ))
    (π : SosRefutation F) :
    Real.exp ((1 / 2150400 : ℝ) * (s : ℝ) ^ (2 - ε) / (t : ℝ)) ≤ (π.size : ℝ) := by
  set γ : ℝ := min (ε / 6) (1 / 12)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by norm_num)
  have hγ_eps : γ ≤ ε / 6 := min_le_left _ _
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  let d₀ : ℕ := ⌈(r : ℝ) / 4⌉₊
  have hr4_ge8 : (8 : ℝ) ≤ (r : ℝ) / 4 := by
    have : (32 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr32
    linarith
  have hd₀_ge3 : 3 ≤ d₀ := by
    have : (8 : ℝ) ≤ (d₀ : ℝ) := hr4_ge8.trans (Nat.le_ceil _)
    have : (3 : ℝ) ≤ (d₀ : ℝ) := by linarith
    exact_mod_cast this
  have hnd : ∀ d' < d₀, ¬ SosRefutableInDegree (ρ.restrict F) d' := fun d' hd' href ↦
    not_le_of_gt (Nat.lt_ceil.mp hd') (hdeg_lb d' href)
  let N : ℕ := m + 6 * t * k
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hsize_sub : sosRefuteSize (ρ.restrict F) ≤ ((π.size : ℕ) : ℕ∞) :=
    (sosRefuteSize_atomSubst_le ρ.toAtomSubst F).trans (sosRefuteSize_le_of_refutable ⟨π, le_rfl⟩)
  have hex_sub : ∃ π' : SosRefutation (ρ.restrict F), π'.size ≤ π.size := by
    by_contra hno; push Not at hno
    have hgt : ((π.size + 1 : ℕ) : ℕ∞) ≤ sosRefuteSize (ρ.restrict F) :=
      le_sosRefuteSize_iff.mpr fun sz ⟨π', hπ'⟩ ↦
        WithTop.coe_le_coe.mpr (by have := hno π'; omega)
    have : ((π.size + 1 : ℕ) : ℕ∞) ≤ ((π.size : ℕ) : ℕ∞) := hgt.trans hsize_sub
    exact absurd (WithTop.coe_le_coe.mp this) (by omega)
  obtain ⟨π', hπ'⟩ := hex_sub
  have hah := size_degree_tradeoff_active hcardU hvars hbool hdeg3 hd₀_ge3 hnd π'
  refine (Real.exp_le_exp.mpr ?_).trans (hah.trans (by exact_mod_cast hπ'))
  have hnum : (1 / 256 : ℝ) * (s : ℝ) ^ (2 - 4 * γ) ≤ ((d₀ : ℝ) - 3) ^ 2 := by
    have hd_sub : (1 / 16 : ℝ) * (s : ℝ) ^ (1 - 2 * γ) ≤ (d₀ : ℝ) - 3 := by
      have hd_ceil : (r : ℝ) / 4 ≤ (d₀ : ℝ) := Nat.le_ceil _
      have hr8 : (r : ℝ) / 8 ≤ (d₀ : ℝ) - 3 := by linarith
      linarith
    have hsq : ((1 / 16 : ℝ) * (s : ℝ) ^ (1 - 2 * γ)) ^ 2 ≤ ((d₀ : ℝ) - 3) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hd_sub 2
    refine le_trans ?_ hsq
    rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (1 - 2 * γ)) 2, ← Real.rpow_mul hs_pos.le]
    norm_num; ring_nf; rfl
  have hden : (1200 : ℝ) * (N : ℝ) ≤ 8400 * (t : ℝ) * (s : ℝ) ^ γ := by
    have hm_t : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hms.trans hst)
    have hsγ1 : (1 : ℝ) ≤ (s : ℝ) ^ γ := Real.one_le_rpow hs_ge1 hγ_pos.le
    have hmt : (m : ℝ) ≤ (t : ℝ) * (s : ℝ) ^ γ := hm_t.trans (le_mul_of_one_le_right ht_pos.le hsγ1)
    have htk : 6 * (t : ℝ) * (k : ℝ) ≤ 6 * (t : ℝ) * (s : ℝ) ^ γ :=
      mul_le_mul_of_nonneg_left hkγ (by positivity)
    have hN_ub : (N : ℝ) ≤ 7 * (t : ℝ) * (s : ℝ) ^ γ := by
      have hNc : (N : ℝ) = (m : ℝ) + 6 * (t : ℝ) * (k : ℝ) := by dsimp [N]; push_cast; ring
      linarith
    linarith
  have hpow_mono : (s : ℝ) ^ (2 - ε) ≤ (s : ℝ) ^ (2 - 5 * γ) :=
    Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
  have hpow_div : (s : ℝ) ^ (2 - 5 * γ) = (s : ℝ) ^ (2 - 4 * γ) / (s : ℝ) ^ γ := by
    rw [← Real.rpow_sub hs_pos]; congr 1; ring
  calc
    (1 / 2150400 : ℝ) * (s : ℝ) ^ (2 - ε) / (t : ℝ)
        ≤ (1 / 2150400 : ℝ) * (s : ℝ) ^ (2 - 5 * γ) / (t : ℝ) := by
          gcongr
    _ = ((1 / 256 : ℝ) * (s : ℝ) ^ (2 - 4 * γ)) / (8400 * (t : ℝ) * (s : ℝ) ^ γ) := by
        rw [hpow_div]; field_simp; norm_num
    _ ≤ ((d₀ : ℝ) - 3) ^ 2 / (8400 * (t : ℝ) * (s : ℝ) ^ γ) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((d₀ : ℝ) - 3) ^ 2 / (1200 * (N : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ = ((d₀ : ℝ) - (3 : ℕ)) ^ 2 / (1200 * (N : ℝ)) := by norm_num

/-! ### Unconditional Non-Degenerate Hard-Function Witness in `F_n(s / 2, t)` -/

/-- MSB-recursive circuit computing `decide (B ≤ lsbValue (List.ofFn α))` in size `≤ n + 1`
(used to construct genuine sub-`2 ^ n` errorless heuristic circuits for Sections 4 and 5). -/
def geLsbCircuit : ∀ (n : ℕ), ℕ → Circuit Boolean.signature n 1
  | 0, B => gateCircuit Boolean.signature (.const (decide (B = 0)))
  | n + 1, B =>
    if 2 ^ (n + 1) ≤ B then (gateCircuit Boolean.signature (.const false)).mapInputs Fin.elim0
    else
      let msb : Circuit Boolean.signature (n + 1) 1 :=
        Circuit.wiring Boolean.signature (fun _ ↦ Fin.last n)
      let low := (geLsbCircuit n (B % 2 ^ n)).mapInputs Fin.castSucc
      if 2 ^ n ≤ B then (gateCircuit Boolean.signature .and).comp (Circuit.pi ![msb, low])
      else (gateCircuit Boolean.signature .or).comp (Circuit.pi ![msb, low])

/-- `geLsbCircuit n B` has size at most `n + 1`. -/
theorem geLsbCircuit_size_le (n B : ℕ) : (geLsbCircuit n B).size ≤ n + 1 := by
  induction n generalizing B with
  | zero => simp [geLsbCircuit]
  | succ n ih =>
    dsimp only [geLsbCircuit]
    split_ifs
    · simp
    · simp only [Circuit.size_comp, gateCircuit_size, Circuit.size_pi, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring, Circuit.mapInputs_size]
      have := ih (B % 2 ^ n); omega
    · simp only [Circuit.size_comp, gateCircuit_size, Circuit.size_pi, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.size_wiring, Circuit.mapInputs_size]
      have := ih (B % 2 ^ n); omega

/-- `geLsbCircuit n B` evaluates to `decide (B ≤ lsbValue (List.ofFn α))`. -/
theorem geLsbCircuit_eval (n B : ℕ) (α : BitString n) :
    (geLsbCircuit n B).eval Boolean.interpretation α 0 = decide (B ≤ lsbValue (List.ofFn α)) := by
  induction n generalizing B with
  | zero =>
    have h0 : List.ofFn α = [] := by simp
    rw [h0]; simp [geLsbCircuit, Boolean.interpretation]
  | succ n ih =>
    have hsplit : lsbValue (List.ofFn α) =
        lsbValue (List.ofFn (α ∘ Fin.castSucc)) + (if α (Fin.last n) then 2 ^ n else 0) := by
      have hfn : List.ofFn α = List.ofFn (α ∘ Fin.castSucc) ++ [α (Fin.last n)] :=
        List.ext_getElem (by simp) fun i h1 h2 ↦ by
          rw [List.getElem_ofFn]
          by_cases hi : i < n
          · have hlen : i < (List.ofFn (α ∘ Fin.castSucc)).length := by simpa using hi
            rw [List.getElem_append_left hlen, List.getElem_ofFn]; rfl
          · have heq : i = n := by rw [List.length_ofFn] at h1; omega
            subst heq
            have hlen : (List.ofFn (α ∘ Fin.castSucc)).length = i := List.length_ofFn
            rw [List.getElem_append_right (by omega)]; simp [hlen, Fin.last]
      have hcat : ∀ (l : List Bool) (b : Bool),
          lsbValue (l ++ [b]) = lsbValue l + if b then 2 ^ l.length else 0 := fun l b ↦ by
        induction l with
        | nil => cases b <;> simp [Bool.toNat]
        | cons a l ihl =>
          rw [List.cons_append, lsbValue_cons, ihl, lsbValue_cons, List.length_cons, Nat.pow_succ]
          cases b
          · dsimp [Bool.toNat]
          · dsimp [Bool.toNat]; ring
      rw [hfn, hcat, List.length_ofFn]
    have hlow_lt : lsbValue (List.ofFn (α ∘ Fin.castSucc)) < 2 ^ n := by
      simpa using lsbValue_lt_two_pow (List.ofFn (α ∘ Fin.castSucc))
    dsimp only [geLsbCircuit]
    split_ifs with h1 h2
    · simp only [Circuit.eval_mapInputs, gateCircuit_eval, Boolean.interpretation]
      have hlt : lsbValue (List.ofFn α) < 2 ^ (n + 1) := by
        rw [hsplit, Nat.pow_succ]; split_ifs <;> omega
      exact (decide_eq_false (show ¬ (B ≤ lsbValue (List.ofFn α)) by omega)).symm
    · simp only [Circuit.eval_comp, gateCircuit_eval, Boolean.interpretation, Circuit.eval_pi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_wiring, Function.comp_apply,
        Circuit.eval_mapInputs, ih, hsplit]
      have hB : B = 2 ^ n + B % 2 ^ n := by
        have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
        have hge1 : 1 ≤ B / 2 ^ n := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using h2)
        have hlt2 : B / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr
          (by rw [Nat.pow_succ, Nat.mul_comm] at h1; omega)
        have hq : B / 2 ^ n = 1 := by omega
        have := Nat.div_add_mod B (2 ^ n); rw [hq, mul_one] at this; omega
      cases hlast : α (Fin.last n)
      · simp; omega
      · simp; omega
    · simp only [Circuit.eval_comp, gateCircuit_eval, Boolean.interpretation, Circuit.eval_pi,
        Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_wiring, Function.comp_apply,
        Circuit.eval_mapInputs, ih, hsplit]
      have hB : B % 2 ^ n = B := Nat.mod_eq_of_lt (by omega)
      rw [hB]
      cases hlast : α (Fin.last n)
      · simp
      · simp; omega

/-- Counting upper bound on `EncodedCircuit n s`: for `1 ≤ n` and `1 ≤ s`,
`Fintype.card (EncodedCircuit n s) < 2 ^ (3 * s * (Nat.clog 2 (2 + n + s) + 2))`. -/
theorem card_encodedCircuit_lt (n s : ℕ) (hs : 1 ≤ s) :
    Fintype.card (EncodedCircuit n s) < 2 ^ (3 * s * (Nat.clog 2 (2 + n + s) + 2)) := by
  let e : EncodedCircuit n s ≃
      (Fin s → EncGateOp) × (∀ v : Fin s, Bool → EncWire n v.val) :=
    ⟨fun C ↦ (C.op, C.wire), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcard_wire : ∀ d : ℕ, Fintype.card (EncWire n d) = 2 + n + d := fun d ↦ by
    let ew : EncWire n d ≃ Bool ⊕ Fin n ⊕ Fin d :=
      { toFun := fun w ↦ match w with
          | .const b => .inl b
          | .input i => .inr (.inl i)
          | .gate u => .inr (.inr u)
        invFun := fun x ↦ match x with
          | .inl b => .const b
          | .inr (.inl i) => .input i
          | .inr (.inr u) => .gate u
        left_inv := fun w ↦ by cases w <;> rfl
        right_inv := fun x ↦ by rcases x with _ | _ | _ <;> rfl }
    rw [Fintype.card_congr ew]; simp; omega
  set w := Nat.clog 2 (2 + n + s)
  have hle_pow : 2 + n + s ≤ 2 ^ w := Nat.le_pow_clog (by decide) _
  have hgate : 3 * (2 + n + s) ^ 2 < 2 ^ (3 * (w + 2)) := by
    calc
      3 * (2 + n + s) ^ 2 ≤ 3 * (2 ^ w) ^ 2 := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hle_pow 2)
      _ < 8 * (2 ^ w) ^ 2 := by
          have : 0 < (2 ^ w) ^ 2 := by positivity
          omega
      _ = 2 ^ (2 * w + 3) := by
          rw [show 8 = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (3 * (w + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hspos : 0 < s := hs
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  have hop : Fintype.card EncGateOp = 3 := rfl
  rw [hop, Fintype.card_fin]
  have hpi : ∏ v : Fin s, Fintype.card (Bool → EncWire n v.val) ≤ ((2 + n + s) ^ 2) ^ s := by
    calc
      ∏ v : Fin s, Fintype.card (Bool → EncWire n v.val)
          = ∏ v : Fin s, (2 + n + v.val) ^ 2 :=
            Finset.prod_congr rfl fun v _ ↦ by simp [hcard_wire]
      _ ≤ ∏ _v : Fin s, (2 + n + s) ^ 2 :=
          Finset.prod_le_prod fun v _ ↦ Nat.pow_le_pow_left (by omega) 2
      _ = ((2 + n + s) ^ 2) ^ s := by simp
  calc
    3 ^ s * ∏ v : Fin s, Fintype.card (Bool → EncWire n v.val)
        ≤ 3 ^ s * ((2 + n + s) ^ 2) ^ s := Nat.mul_le_mul_left _ hpi
    _ = (3 * (2 + n + s) ^ 2) ^ s := (Nat.mul_pow _ _ s).symm
    _ < (2 ^ (3 * (w + 2))) ^ s := Nat.pow_lt_pow_left hgate hspos.ne'
    _ = 2 ^ (3 * s * (w + 2)) := by rw [← pow_mul]; ring_nf

/-- Polynomial growth is eventually dominated by exponential growth: for every `a b : ℕ`, there
exists `N₀ : ℕ` such that for all `n ≥ N₀`, `a * n ^ b < 2 ^ n`. -/
theorem exists_nat_pow_lt_two_pow (a b : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, a * n ^ b < 2 ^ n := by
  -- Use `Real.tendsto_pow_const_div_const_pow_of_one_lt` via elementary binomial/doubling step:
  -- For `m ≥ 1`, `m ≤ 2 ^ (m - 1)` and for `k ≥ 4 * (b + 1)`, `n ≤ 2 ^ (n / (2 * (b + 1)))`!
  let M : ℕ := max 4 (2 * (b + 1) * (a + b + 4))
  refine ⟨M ^ 2, fun n hn ↦ ?_⟩
  -- Every `k ≥ 1` has `Nat.log 2 k + 1` bits; even simpler: `x ^ 2 ≤ 2 ^ x` for all `x ≥ 4`!
  have hsq_le : ∀ x ≥ 4, x ^ 2 ≤ 2 ^ x := fun x hx ↦ by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      have hlin : 2 * x + 1 ≤ x ^ 2 := by nlinarith
      calc
        (x + 1) ^ 2 = x ^ 2 + (2 * x + 1) := by ring
        _ ≤ x ^ 2 + x ^ 2 := by omega
        _ = 2 * x ^ 2 := by ring
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 1) := by ring
  -- Consequently `n < 2 ^ (2 * √n)`: let `q := Nat.sqrt n + 1`, so `n < q ^ 2` and `q ≥ M ≥ 4`.
  let q : ℕ := Nat.sqrt n + 1
  have hqM : M < q := by
    have : M ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    omega
  have hnq : n < q ^ 2 := by simpa [q, sq] using Nat.lt_succ_sqrt n
  have hq4 : 4 ≤ q := le_trans (le_max_left _ _) hqM.le
  have hqb : 2 * (b + 1) * (a + 1) ≤ q := by
    have : 2 * (b + 1) * (a + b + 4) ≤ q := le_trans (le_max_right _ _) hqM.le
    nlinarith
  have ha_lt : a < 2 ^ q := lt_of_lt_of_le (by nlinarith) (Nat.lt_two_pow_self (n := q)).le
  have hpow : a * n ^ b < 2 ^ ((2 * b + 1) * q) := by
    calc
      a * n ^ b ≤ a * (q ^ 2) ^ b := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hnq.le b)
      _ ≤ a * (2 ^ q) ^ b := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (hsq_le q hq4) b)
      _ < 2 ^ q * (2 ^ q) ^ b :=
          Nat.mul_lt_mul_of_pos_right ha_lt (by positivity)
      _ = 2 ^ ((b + 1) * q) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ ((2 * b + 1) * q) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hexp_le : (2 * b + 1) * q ≤ n := by
    let r : ℕ := Nat.sqrt n
    have hr_sq : r ^ 2 ≤ n := by simpa [r, sq] using Nat.sqrt_le n
    have hrM : M ≤ r := Nat.le_sqrt.mpr (by simpa [sq] using hn)
    have hr_lb : 2 * b + 4 ≤ r := by
      have : 2 * (b + 1) * (a + b + 4) ≤ r := le_trans (le_max_right _ _) hrM
      nlinarith
    have hq_eq : q = r + 1 := rfl
    rw [hq_eq]
    nlinarith
  exact hpow.trans_le (Nat.pow_le_pow_right (by decide) hexp_le)

end Papers.arxiv_2311_12994
