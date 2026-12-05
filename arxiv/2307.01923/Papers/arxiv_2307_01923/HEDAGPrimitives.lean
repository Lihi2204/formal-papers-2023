module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.ArithmeticDAGs
public import Papers.arxiv_2307_01923.HECircuitsAndComplexity

import Mathlib.Tactic.Ring

/-!
# Shared-Wire Arithmetic DAG Primitives (`mapFinDAG`, `powDAG`, `goldschmidtDAG`)

This module constructs foundational shared-wire `DagState` builders and proves exact plaintext
correctness, well-formedness, monotonic extension, exact wire multiplicative depths, maximum
internal gate depths, and explicit gate-count bounds (`dagMulCount`, `dagSmulCount`,
`dagAddCount`):

1. `DagState.mapFinDAG`: generic vector-mapping combinator preserving wire sharing.
2. `DagState.powDAG`: shared-squaring binary-splitting exponentiation with exact depth
   `S.wireDepth w + Nat.clog 2 m` (`1 ≤ m`) and `≤ 2 * Nat.log 2 m` multiplications.
3. `DagState.goldschmidtDAG`: Goldschmidt inversion sharing `b ^ 2` across numerator and update,
   with exact depth `+ goldDepth d` and `2 * d` multiplications.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

/-- Output-wire bound for `sumFinDAG` without requiring `S.Wf`. -/
theorem wire_lt_sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) :
    ∀ {m : ℕ} {ws : Fin m → ℕ}, (∀ i : Fin m, ws i < S.gates.length) →
      (sumFinDAG S m ws).2 < (sumFinDAG S m ws).1.gates.length
  | 0, _, _ => by rw [sumFinDAG_def, allocConst_eq]; exact pushGate_wire_lt S (.const 0)
  | 1, _, hws => by rw [sumFinDAG_def]; exact hws 0
  | _ + 2, _, _ => by rw [sumFinDAG_def]; exact allocAdd_wire_lt _ _ _

/-! ### Generic Vector-Mapping Combinator -/

section MapFinDAG

private def mapFinAux {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ) : ℕ → DagState R ι × (ℕ → ℕ)
  | 0 => (S, fun _ ↦ 0)
  | k + 1 =>
    let prev := mapFinAux S n step k
    if hk : k < n then
      let res := step prev.1 ⟨k, hk⟩
      (res.1, fun j ↦ if j = k then res.2 else prev.2 j)
    else prev

/-- Apply `step` sequentially across indices `0 .. n - 1` inside a shared `DagState`, returning the
extended state and vector of allocated output wires. -/
def mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ) : DagState R ι × (Fin n → ℕ) :=
  let res := mapFinAux S n step n
  (res.1, fun i ↦ res.2 i.val)

private lemma extends_mapFinAux {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hstep : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1) :
    ∀ k, S.Extends (mapFinAux S n step k).1
  | 0 => Extends.refl S
  | r + 1 => by
    have ih := extends_mapFinAux S n step hstep r
    rw [mapFinAux]; dsimp only
    split_ifs with hr
    · exact ih.trans (hstep _ ⟨r, hr⟩ ih)
    · exact ih

/-- `mapFinDAG` extends `S` whenever every single-step update extends its input state. -/
theorem extends_mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hstep : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1) :
    S.Extends (mapFinDAG S n step).1 :=
  extends_mapFinAux S n step hstep n

private lemma mapFinAux_wire_lt {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hlt : ∀ S' (i : Fin n), S.Extends S' → (step S' i).2 < (step S' i).1.gates.length) :
    ∀ k ≤ n, ∀ j < k, (hj : j < n) →
      (mapFinAux S n step k).2 j < (mapFinAux S n step k).1.gates.length
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | r + 1, hrn, j, hj, hjn => by
    have hr : r < n := hrn
    rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
    have hE := extends_mapFinAux S n step hext r
    by_cases hjr : j = r
    · subst hjr; simp only [↓reduceIte]; exact hlt _ ⟨j, hr⟩ hE
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
      exact lt_of_lt_of_le (mapFinAux_wire_lt S n step hext hlt r (Nat.le_of_lt hr)
        j (by omega) hjn) (hext _ ⟨r, hr⟩ hE).length_le

/-- Output-wire bounds for `mapFinDAG`. -/
theorem wire_lt_mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hlt : ∀ S' (i : Fin n), S.Extends S' → (step S' i).2 < (step S' i).1.gates.length) :
    ∀ i : Fin n, (mapFinDAG S n step).2 i < (mapFinDAG S n step).1.gates.length :=
  fun i ↦ mapFinAux_wire_lt S n step hext hlt n le_rfl i.val i.isLt i.isLt

private lemma wf_mapFinAux {R ι : Type*} {S : DagState R ι} (hS : S.Wf) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hwf : ∀ S' (i : Fin n), S.Extends S' → S'.Wf → (step S' i).1.Wf) :
    ∀ k ≤ n, (mapFinAux S n step k).1.Wf
  | 0, _ => hS
  | r + 1, hrn => by
    have hr : r < n := hrn
    rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
    exact hwf _ ⟨r, hr⟩ (extends_mapFinAux S n step hext r)
      (wf_mapFinAux hS n step hext hwf r (Nat.le_of_lt hr))

/-- Well-formedness preservation for `mapFinDAG`. -/
theorem wf_mapFinDAG {R ι : Type*} {S : DagState R ι} (hS : S.Wf) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hwf : ∀ S' (i : Fin n), S.Extends S' → S'.Wf → (step S' i).1.Wf) :
    (mapFinDAG S n step).1.Wf :=
  wf_mapFinAux hS n step hext hwf n le_rfl

/-- Plaintext evaluation of every output wire of `mapFinDAG`. -/
theorem evalWire_mapFinDAG {R ι : Type*} [Ring R] (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hlt : ∀ S' (i : Fin n), S.Extends S' → (step S' i).2 < (step S' i).1.gates.length)
    (x : ι → R) (val : Fin n → R)
    (heval : ∀ S' (i : Fin n), S.Extends S' → (step S' i).1.evalWire x (step S' i).2 = val i)
    (i : Fin n) :
    (mapFinDAG S n step).1.evalWire x ((mapFinDAG S n step).2 i) = val i := by
  have haux : ∀ k ≤ n, ∀ j < k, ∀ hjn : j < n,
      (mapFinAux S n step k).1.evalWire x ((mapFinAux S n step k).2 j) = val ⟨j, hjn⟩ := by
    intro k hk j hj hjn
    induction k with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ r ih =>
      have hr : r < n := hk
      rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
      have hE := extends_mapFinAux S n step hext r
      have hE' := hext (mapFinAux S n step r).1 ⟨r, hr⟩ hE
      by_cases hjr : j = r
      · subst hjr; simp only [↓reduceIte]; exact heval _ ⟨j, hr⟩ hE
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
        have hPrevLt := mapFinAux_wire_lt S n step hext hlt r (Nat.le_of_lt hr) j (by omega) hjn
        exact (evalWire_of_extends hE' x hPrevLt).trans (ih (Nat.le_of_lt hr) (by omega))
  exact haux n le_rfl i.val i.isLt i.isLt

/-- Exact wire depth of every output wire of `mapFinDAG`. -/
theorem wireDepth_mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (hlt : ∀ S' (i : Fin n), S.Extends S' → (step S' i).2 < (step S' i).1.gates.length)
    (dep : Fin n → ℕ)
    (hdep : ∀ S' (i : Fin n), S.Extends S' → (step S' i).1.wireDepth (step S' i).2 = dep i)
    (i : Fin n) :
    (mapFinDAG S n step).1.wireDepth ((mapFinDAG S n step).2 i) = dep i := by
  have haux : ∀ k ≤ n, ∀ j < k, ∀ hjn : j < n,
      (mapFinAux S n step k).1.wireDepth ((mapFinAux S n step k).2 j) = dep ⟨j, hjn⟩ := by
    intro k hk j hj hjn
    induction k with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ r ih =>
      have hr : r < n := hk
      rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
      have hE := extends_mapFinAux S n step hext r
      have hE' := hext (mapFinAux S n step r).1 ⟨r, hr⟩ hE
      by_cases hjr : j = r
      · subst hjr; simp only [↓reduceIte]; exact hdep _ ⟨j, hr⟩ hE
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
        have hPrevLt := mapFinAux_wire_lt S n step hext hlt r (Nat.le_of_lt hr) j (by omega) hjn
        exact (wireDepth_of_extends hE' hPrevLt).trans (ih (Nat.le_of_lt hr) (by omega))
  exact haux n le_rfl i.val i.isLt i.isLt

/-- Maximum gate depth after `mapFinDAG`. -/
theorem maxGateDepth_mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (dep : Fin n → ℕ)
    (hmax : ∀ S' (i : Fin n), S.Extends S' →
      (step S' i).1.maxGateDepth = max S'.maxGateDepth (dep i)) :
    (mapFinDAG S n step).1.maxGateDepth =
      max S.maxGateDepth (Finset.sup (Finset.univ : Finset (Fin n)) dep) := by
  have haux : ∀ k ≤ n, (mapFinAux S n step k).1.maxGateDepth =
      max S.maxGateDepth
        (Finset.sup (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) dep) := by
    intro k hk; induction k with
    | zero => simp [mapFinAux]
    | succ r ih =>
      have hr : r < n := hk
      rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
      have hE := extends_mapFinAux S n step hext r
      rw [hmax _ ⟨r, hr⟩ hE, ih (Nat.le_of_lt hr)]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < r)) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sup_insert]; omega
  simpa [mapFinDAG] using haux n le_rfl

/-- Gate count bounds for `mapFinDAG`. -/
theorem counts_mapFinDAG {R ι : Type*} (S : DagState R ι) (n : ℕ)
    (step : DagState R ι → Fin n → DagState R ι × ℕ)
    (hext : ∀ S' (i : Fin n), S.Extends S' → S'.Extends (step S' i).1)
    (dM dS dA : ℕ)
    (hmul : ∀ S' (i : Fin n), S.Extends S' → (step S' i).1.dagMulCount ≤ S'.dagMulCount + dM)
    (hsmul : ∀ S' (i : Fin n), S.Extends S' →
      (step S' i).1.dagSmulCount = S'.dagSmulCount + dS)
    (hadd : ∀ S' (i : Fin n), S.Extends S' → (step S' i).1.dagAddCount = S'.dagAddCount + dA) :
    (mapFinDAG S n step).1.dagMulCount ≤ S.dagMulCount + n * dM ∧
      (mapFinDAG S n step).1.dagSmulCount = S.dagSmulCount + n * dS ∧
      (mapFinDAG S n step).1.dagAddCount = S.dagAddCount + n * dA := by
  have haux : ∀ k ≤ n,
      (mapFinAux S n step k).1.dagMulCount ≤ S.dagMulCount + k * dM ∧
      (mapFinAux S n step k).1.dagSmulCount = S.dagSmulCount + k * dS ∧
      (mapFinAux S n step k).1.dagAddCount = S.dagAddCount + k * dA := by
    intro k hk; induction k with
    | zero => simp [mapFinAux]
    | succ r ih =>
      have hr : r < n := hk
      obtain ⟨i1, i2, i3⟩ := ih (Nat.le_of_lt hr)
      rw [mapFinAux]; dsimp only; rw [dite_eq_left hr]; dsimp only
      have hE := extends_mapFinAux S n step hext r
      refine ⟨(hmul _ ⟨r, hr⟩ hE).trans ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]; omega
      · rw [hsmul _ ⟨r, hr⟩ hE, i2, Nat.succ_mul, Nat.add_assoc]
      · rw [hadd _ ⟨r, hr⟩ hE, i3, Nat.succ_mul, Nat.add_assoc]
  exact haux n le_rfl

end MapFinDAG

/-! ### Balanced Shared-Squaring Exponentiation (`powDAG`) -/

section PowDAG

private def squareTableDAG {R ι : Type*} (S : DagState R ι) (w : ℕ) :
    ℕ → DagState R ι × (ℕ → ℕ)
  | 0 => (S, fun _ ↦ w)
  | k + 1 =>
    let prev := squareTableDAG S w k
    let res := prev.1.allocMul (prev.2 k) (prev.2 k)
    (res.1, fun j ↦ if j = k + 1 then res.2 else prev.2 j)

private lemma extends_squareTableDAG {R ι : Type*} (S : DagState R ι) (w : ℕ) :
    ∀ k, S.Extends (squareTableDAG S w k).1
  | 0 => Extends.refl S
  | k + 1 => (extends_squareTableDAG S w k).trans (extends_allocMul _ _ _)

private lemma wire_lt_squareTableDAG {R ι : Type*} (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) :
    ∀ k, ∀ j ≤ k, (squareTableDAG S w k).2 j < (squareTableDAG S w k).1.gates.length
  | 0, _, _ => hw
  | k + 1, j, hj => by
    rw [squareTableDAG]; dsimp only
    by_cases hjk : j = k + 1
    · subst hjk; simp only [↓reduceIte]; exact allocMul_wire_lt _ _ _
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      exact lt_of_lt_of_le (wire_lt_squareTableDAG S hw k j (by omega))
        (extends_allocMul _ _ _).length_le

private lemma wf_squareTableDAG {R ι : Type*} {S : DagState R ι} (hS : S.Wf) {w : ℕ}
    (hw : w < S.gates.length) : ∀ k, (squareTableDAG S w k).1.Wf
  | 0 => hS
  | k + 1 => by
    rw [squareTableDAG]; dsimp only
    have hlt := wire_lt_squareTableDAG S hw k k le_rfl
    exact wf_allocMul (wf_squareTableDAG hS hw k) hlt hlt

private lemma wireDepth_squareTableDAG {R ι : Type*} (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) :
    ∀ k, ∀ j ≤ k,
      (squareTableDAG S w k).1.wireDepth ((squareTableDAG S w k).2 j) = S.wireDepth w + j
  | 0, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [squareTableDAG]
  | k + 1, j, hj => by
    rw [squareTableDAG]; dsimp only
    by_cases hjk : j = k + 1
    · subst hjk; simp only [↓reduceIte, allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul]
      rw [wireDepth_squareTableDAG S hw k k le_rfl, max_self, Nat.add_assoc]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      have hlt := wire_lt_squareTableDAG S hw k j (by omega)
      rw [wireDepth_of_extends (extends_allocMul _ _ _) hlt,
        wireDepth_squareTableDAG S hw k j (by omega)]

private lemma evalWire_squareTableDAG {R ι : Type*} [Ring R] (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) (x : ι → R) :
    ∀ k, ∀ j ≤ k,
      (squareTableDAG S w k).1.evalWire x ((squareTableDAG S w k).2 j) =
        (S.evalWire x w) ^ (2 ^ j)
  | 0, j, hj => by
    obtain rfl : j = 0 := by omega
    simp [squareTableDAG]
  | k + 1, j, hj => by
    rw [squareTableDAG]; dsimp only
    by_cases hjk : j = k + 1
    · subst hjk; simp only [↓reduceIte, allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul]
      rw [evalWire_squareTableDAG S hw x k k le_rfl, ← pow_add, pow_succ, mul_two]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      have hlt := wire_lt_squareTableDAG S hw k j (by omega)
      rw [evalWire_of_extends (extends_allocMul _ _ _) x hlt,
        evalWire_squareTableDAG S hw x k j (by omega)]

private lemma maxGateDepth_squareTableDAG {R ι : Type*} (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) :
    ∀ k, (squareTableDAG S w k).1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + k)
  | 0 => (max_eq_left (S.wireDepth_le_maxGateDepth w)).symm
  | k + 1 => by
    have ih := maxGateDepth_squareTableDAG S hw k
    rw [squareTableDAG]; dsimp only; rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul,
      wireDepth_squareTableDAG S hw k k le_rfl, max_self, ih]
    omega

private lemma counts_squareTableDAG {R ι : Type*} (S : DagState R ι) (w : ℕ) :
    ∀ k, (squareTableDAG S w k).1.dagMulCount = S.dagMulCount + k ∧
      (squareTableDAG S w k).1.dagSmulCount = S.dagSmulCount ∧
      (squareTableDAG S w k).1.dagAddCount = S.dagAddCount
  | 0 => ⟨rfl, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := counts_squareTableDAG S w k
    rw [squareTableDAG]; dsimp only
    rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate,
      h1, h2, h3]
    simp [Nat.add_assoc]

private lemma mod_two_pow_succ (m k : ℕ) :
    m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := by
  have h1 : m = 2 ^ k * (m / 2 ^ k) + m % 2 ^ k := (Nat.div_add_mod m (2 ^ k)).symm
  have h2 : m / 2 ^ k = 2 * (m / 2 ^ (k + 1)) + (m / 2 ^ k) % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  have hlt : m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    have ha := Nat.mod_lt m (Nat.two_pow_pos k)
    have hb : (m / 2 ^ k) % 2 ≤ 1 := by omega
    calc m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2)
        < 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2) := Nat.add_lt_add_right ha _
      _ ≤ 2 ^ k + 2 ^ k * 1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring
  conv_lhs => rw [h1, h2]
  rw [show 2 ^ k * (2 * (m / 2 ^ (k + 1)) + (m / 2 ^ k) % 2) + m % 2 ^ k =
      2 ^ (k + 1) * (m / 2 ^ (k + 1)) + (m % 2 ^ k + 2 ^ k * ((m / 2 ^ k) % 2)) by
        rw [pow_succ]; ring,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private def combinePowBitsDAG {R ι : Type*} (S : DagState R ι) (ws : ℕ → ℕ) (m : ℕ) :
    ℕ → DagState R ι × Option ℕ
  | 0 => (S, none)
  | k + 1 =>
    let prev := combinePowBitsDAG S ws m k
    if (m / 2 ^ k) % 2 = 1 then
      match prev.2 with
      | none => (prev.1, some (ws k))
      | some acc => let res := prev.1.allocMul acc (ws k); (res.1, some res.2)
    else prev

private lemma extends_combinePowBitsDAG {R ι : Type*} (S : DagState R ι) (ws : ℕ → ℕ) (m : ℕ) :
    ∀ k, S.Extends (combinePowBitsDAG S ws m k).1
  | 0 => Extends.refl S
  | k + 1 => by
    have ih := extends_combinePowBitsDAG S ws m k
    rw [combinePowBitsDAG]; dsimp only
    split_ifs
    · cases (combinePowBitsDAG S ws m k).2 with
      | none => exact ih
      | some _ => exact ih.trans (extends_allocMul _ _ _)
    · exact ih

private lemma combinePowBitsDAG_wf_lt {R ι : Type*} (S : DagState R ι) (ws : ℕ → ℕ) (m : ℕ) :
    ∀ k, (∀ j < k, ws j < S.gates.length) →
      (S.Wf → (combinePowBitsDAG S ws m k).1.Wf) ∧
        (∀ out, (combinePowBitsDAG S ws m k).2 = some out →
          out < (combinePowBitsDAG S ws m k).1.gates.length)
  | 0, _ => ⟨fun h ↦ h, fun _ h ↦ by simp [combinePowBitsDAG] at h⟩
  | r + 1, hlt => by
    obtain ⟨ihWf, ihLt⟩ := combinePowBitsDAG_wf_lt S ws m r (fun j hj ↦ hlt j (by omega))
    have hE := extends_combinePowBitsDAG S ws m r
    have hwr_lt : ws r < (combinePowBitsDAG S ws m r).1.gates.length :=
      lt_of_lt_of_le (hlt r (Nat.lt_succ_self r)) hE.length_le
    rw [combinePowBitsDAG]; dsimp only
    split_ifs
    · cases h2 : (combinePowBitsDAG S ws m r).2 with
      | none =>
        refine ⟨ihWf, fun out hout ↦ ?_⟩
        dsimp only at hout; rw [Option.some.inj hout.symm]; exact hwr_lt
      | some acc =>
        have haccLt := ihLt acc h2
        dsimp only
        refine ⟨fun hS ↦ wf_allocMul (ihWf hS) haccLt hwr_lt, fun out hout ↦ ?_⟩
        rw [Option.some.inj hout.symm]; exact allocMul_wire_lt _ _ _
    · exact ⟨ihWf, ihLt⟩

private lemma combinePowBitsDAG_meta {R ι : Type*} (S : DagState R ι) (ws : ℕ → ℕ) (m d : ℕ) :
    ∀ k, (∀ j < k, ws j < S.gates.length) → (∀ j < k, S.wireDepth (ws j) = d + j) →
      let res := combinePowBitsDAG S ws m k
      (m % 2 ^ k = 0 → res = (S, none)) ∧
        (m % 2 ^ k ≠ 0 → ∃ out, res.2 = some out ∧ out < res.1.gates.length ∧
          res.1.wireDepth out ≤ d + k ∧
          res.1.maxGateDepth ≤ max S.maxGateDepth (d + k) ∧
          res.1.dagMulCount ≤ S.dagMulCount + (k - 1)) ∧
        res.1.dagSmulCount = S.dagSmulCount ∧ res.1.dagAddCount = S.dagAddCount := by
  intro k hlt hdep
  induction k with
  | zero => simp [combinePowBitsDAG, Nat.mod_one]
  | succ r ih =>
    obtain ⟨ih0, ihne, ihS, ihA⟩ := ih (fun j hj ↦ hlt j (by omega)) (fun j hj ↦ hdep j (by omega))
    have hE := extends_combinePowBitsDAG S ws m r
    have hwr_dep : (combinePowBitsDAG S ws m r).1.wireDepth (ws r) = d + r :=
      (wireDepth_of_extends hE (hlt r (Nat.lt_succ_self r))).trans (hdep r (Nat.lt_succ_self r))
    have hmod := mod_two_pow_succ m r
    rw [combinePowBitsDAG]; dsimp only
    by_cases hbit : (m / 2 ^ r) % 2 = 1
    · rw [ite_eq_left hbit]
      by_cases hmr : m % 2 ^ r = 0
      · have h0 := ih0 hmr
        have hnz : m % 2 ^ (r + 1) ≠ 0 := by
          rw [hmod, hmr, hbit, mul_one, zero_add]; exact (Nat.two_pow_pos r).ne'
        rw [h0]; dsimp only
        refine ⟨fun h ↦ absurd h hnz, fun _ ↦ ⟨ws r, rfl, hlt r (Nat.lt_succ_self r),
          (hdep r (Nat.lt_succ_self r)).le.trans (by omega),
          le_max_of_le_left le_rfl, Nat.le_add_right _ _⟩, rfl, rfl⟩
      · obtain ⟨acc, hacc, _, haccD, haccMax, haccMul⟩ := ihne hmr
        have hnz : m % 2 ^ (r + 1) ≠ 0 := by rw [hmod, hbit, mul_one]; omega
        have hr1 : 1 ≤ r := by
          rcases r with _ | r
          · simp [Nat.mod_one] at hmr
          · omega
        rw [hacc]; dsimp only
        refine ⟨fun h ↦ absurd h hnz, fun _ ↦ ⟨_, rfl, allocMul_wire_lt _ _ _,
            ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, hwr_dep]
          exact Nat.succ_le_succ (max_le haccD le_rfl)
        · rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, hwr_dep]
          have hstepD : max ((combinePowBitsDAG S ws m r).1.wireDepth acc) (d + r) + 1 ≤
              d + (r + 1) := Nat.succ_le_succ (max_le haccD le_rfl)
          exact max_le (le_max_of_le_right hstepD) (haccMax.trans (max_le (le_max_left _ _)
            (le_max_of_le_right (by omega))))
        · rw [allocMul_eq, dagMulCount_pushGate]
          simp only [DagGate.isMul_mul, ↓reduceIte]
          omega
        · rw [allocMul_eq, dagSmulCount_pushGate, ihS]; simp
        · rw [allocMul_eq, dagAddCount_pushGate, ihA]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbit]
      have hbit0 : (m / 2 ^ r) % 2 = 0 := by omega
      have hmeq : m % 2 ^ (r + 1) = m % 2 ^ r := by rw [hmod, hbit0, mul_zero, add_zero]
      refine ⟨fun hm0 ↦ ih0 (by omega), fun hmnz ↦ ?_, ihS, ihA⟩
      obtain ⟨acc, hacc, haccLt, haccD, haccMax, haccMul⟩ := ihne (by omega)
      exact ⟨acc, hacc, haccLt, haccD.trans (by omega),
        haccMax.trans (max_le (le_max_left _ _) (le_max_of_le_right (by omega))),
        haccMul.trans (Nat.add_le_add_left (by omega) _)⟩

private lemma combinePowBitsDAG_eval {R ι : Type*} [Ring R] (S : DagState R ι) (ws : ℕ → ℕ)
    (m : ℕ) (x : ι → R) (v : R) :
    ∀ k, (∀ j < k, ws j < S.gates.length) →
      (∀ j < k, S.evalWire x (ws j) = v ^ (2 ^ j)) →
      (m % 2 ^ k = 0 → (combinePowBitsDAG S ws m k) = (S, none)) ∧
        (m % 2 ^ k ≠ 0 → ∃ out, (combinePowBitsDAG S ws m k).2 = some out ∧
          (combinePowBitsDAG S ws m k).1.evalWire x out = v ^ (m % 2 ^ k)) := by
  intro k hlt hev
  induction k with
  | zero => exact ⟨fun _ ↦ rfl, fun h ↦ absurd (Nat.mod_one m) h⟩
  | succ r ih =>
    obtain ⟨ih0, ihne⟩ := ih (fun j hj ↦ hlt j (by omega)) (fun j hj ↦ hev j (by omega))
    have hE := extends_combinePowBitsDAG S ws m r
    have hwr_ev : (combinePowBitsDAG S ws m r).1.evalWire x (ws r) = v ^ (2 ^ r) :=
      (evalWire_of_extends hE x (hlt r (Nat.lt_succ_self r))).trans (hev r (Nat.lt_succ_self r))
    have hmod := mod_two_pow_succ m r
    rw [combinePowBitsDAG]; dsimp only
    by_cases hbit : (m / 2 ^ r) % 2 = 1
    · rw [ite_eq_left hbit]
      by_cases hmr : m % 2 ^ r = 0
      · have h0 := ih0 hmr
        have hnz : m % 2 ^ (r + 1) ≠ 0 := by
          rw [hmod, hmr, hbit, mul_one, zero_add]; exact (Nat.two_pow_pos r).ne'
        rw [h0]; dsimp only
        refine ⟨fun h ↦ absurd h hnz, fun _ ↦ ⟨ws r, rfl, ?_⟩⟩
        rw [hev r (Nat.lt_succ_self r), hmod, hmr, hbit, mul_one, zero_add]
      · obtain ⟨acc, hacc, haccEv⟩ := ihne hmr
        have hnz : m % 2 ^ (r + 1) ≠ 0 := by rw [hmod, hbit, mul_one]; omega
        rw [hacc]; dsimp only
        refine ⟨fun h ↦ absurd h hnz, fun _ ↦ ⟨_, rfl, ?_⟩⟩
        rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, haccEv, hwr_ev,
          ← pow_add, hmod, hbit, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbit]
      have hbit0 : (m / 2 ^ r) % 2 = 0 := by omega
      have hmeq : m % 2 ^ (r + 1) = m % 2 ^ r := by rw [hmod, hbit0, mul_zero, add_zero]
      exact ⟨fun hm0 ↦ ih0 (by omega), fun hmnz ↦ by simpa [hmeq] using ihne (by omega)⟩

/-- Balanced shared-squaring binary-splitting exponentiation computing `w ^ m` in a shared
`DagState` with exact depth `S.wireDepth w + Nat.clog 2 m` (`1 ≤ m`) and `≤ 2 * Nat.log 2 m`
multiplications. -/
def powDAG {R ι : Type*} [One R] (S : DagState R ι) (w m : ℕ) : DagState R ι × ℕ :=
  if m = 0 then S.allocConst 1
  else
    let r := Nat.log 2 m
    let tbl := squareTableDAG S w r
    let comb := combinePowBitsDAG tbl.1 tbl.2 m (r + 1)
    (comb.1, comb.2.getD w)

/-- `powDAG` extends `S`. -/
theorem extends_powDAG {R ι : Type*} [One R] (S : DagState R ι) (w m : ℕ) :
    S.Extends (powDAG S w m).1 := by
  rw [powDAG]; split_ifs
  · exact extends_allocConst _ _
  · exact (extends_squareTableDAG S w _).trans (extends_combinePowBitsDAG _ _ _ _)

/-- Wire bound for `powDAG`. -/
theorem wire_lt_powDAG {R ι : Type*} [One R] {S : DagState R ι} {w : ℕ}
    (hw : w < S.gates.length) (m : ℕ) :
    (powDAG S w m).2 < (powDAG S w m).1.gates.length := by
  rw [powDAG]; split_ifs with hm
  · exact allocConst_wire_lt _ _
  · set r := Nat.log 2 m
    have hm_lt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hmod_ne : m % 2 ^ (r + 1) ≠ 0 := by rwa [Nat.mod_eq_of_lt hm_lt]
    have hmeta := (combinePowBitsDAG_meta (squareTableDAG S w r).1 (squareTableDAG S w r).2 m
      (S.wireDepth w) (r + 1) (fun j hj ↦ wire_lt_squareTableDAG S hw r j (by omega))
      (fun j hj ↦ wireDepth_squareTableDAG S hw r j (by omega))).2.1 hmod_ne
    obtain ⟨out, hout, houtLt, _⟩ := hmeta
    dsimp only; rw [hout]; exact houtLt

/-- Well-formedness preservation for `powDAG`. -/
theorem wf_powDAG {R ι : Type*} [One R] {S : DagState R ι} (hS : S.Wf) {w : ℕ}
    (hw : w < S.gates.length) (m : ℕ) : (powDAG S w m).1.Wf := by
  rw [powDAG]; split_ifs with hm
  · exact wf_allocConst hS _
  · exact (combinePowBitsDAG_wf_lt _ _ _ _ fun j hj ↦
      wire_lt_squareTableDAG S hw _ j (by omega)).1 (wf_squareTableDAG hS hw _)

/-- Plaintext evaluation of `powDAG` yields `(S.evalWire x w) ^ m`. -/
theorem evalWire_powDAG {R ι : Type*} [Ring R] (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) (m : ℕ) (x : ι → R) :
    (powDAG S w m).1.evalWire x (powDAG S w m).2 = (S.evalWire x w) ^ m := by
  rw [powDAG]; split_ifs with hm
  · subst hm; simp
  · set r := Nat.log 2 m
    have hm_lt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hmod_ne : m % 2 ^ (r + 1) ≠ 0 := by rwa [Nat.mod_eq_of_lt hm_lt]
    have hev := (combinePowBitsDAG_eval (squareTableDAG S w r).1 (squareTableDAG S w r).2 m
      x (S.evalWire x w) (r + 1) (fun j hj ↦ wire_lt_squareTableDAG S hw r j (by omega))
      (fun j hj ↦ evalWire_squareTableDAG S hw x r j (by omega))).2 hmod_ne
    obtain ⟨out, hout, houtEv⟩ := hev
    dsimp only; rw [hout]; simpa [Nat.mod_eq_of_lt hm_lt] using houtEv

/-- Zero-th power `powDAG S w 0` has wire depth `0`. -/
@[simp] theorem wireDepth_powDAG_zero {R ι : Type*} [One R] (S : DagState R ι) (w : ℕ) :
    (powDAG S w 0).1.wireDepth (powDAG S w 0).2 = 0 := by
  simp [powDAG]

/-- Exact wire depth of `powDAG S w m` for `1 ≤ m`: `S.wireDepth w + Nat.clog 2 m`. -/
theorem wireDepth_powDAG {R ι : Type*} [One R] (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) {m : ℕ} (hm : 1 ≤ m) :
    (powDAG S w m).1.wireDepth (powDAG S w m).2 = S.wireDepth w + Nat.clog 2 m := by
  have hm0 : m ≠ 0 := by omega
  rw [powDAG, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]; dsimp only
  set r := Nat.log 2 m
  set tbl := squareTableDAG S w r
  have hle : 2 ^ r ≤ m := Nat.pow_log_le_self 2 hm0
  have hlt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hdiv : m / 2 ^ r = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hle) (by simpa [pow_succ', two_mul] using hlt)
  have hbit : (m / 2 ^ r) % 2 = 1 := by rw [hdiv]
  have htblLt : ∀ j ≤ r, tbl.2 j < tbl.1.gates.length := fun j hj ↦
    wire_lt_squareTableDAG S hw r j hj
  have htblD : ∀ j ≤ r, tbl.1.wireDepth (tbl.2 j) = S.wireDepth w + j := fun j hj ↦
    wireDepth_squareTableDAG S hw r j hj
  have hmetaR := combinePowBitsDAG_meta tbl.1 tbl.2 m (S.wireDepth w) r
    (fun j hj ↦ htblLt j hj.le) (fun j hj ↦ htblD j hj.le)
  have hEr := extends_combinePowBitsDAG tbl.1 tbl.2 m r
  have htr_dep : (combinePowBitsDAG tbl.1 tbl.2 m r).1.wireDepth (tbl.2 r) =
      S.wireDepth w + r :=
    (wireDepth_of_extends hEr (htblLt r le_rfl)).trans (htblD r le_rfl)
  rw [combinePowBitsDAG]; dsimp only; rw [ite_eq_left hbit]
  by_cases hpow : m = 2 ^ r
  · have hmr0 : m % 2 ^ r = 0 := by rw [hpow, Nat.mod_self]
    rw [hmetaR.1 hmr0]; dsimp only; rw [Option.getD_some]
    conv_lhs => rw [htblD r le_rfl]
    conv_rhs => rw [hpow, Nat.clog_pow _ _ (by norm_num)]
  · have hmr_ne : m % 2 ^ r ≠ 0 := by
      intro h; have := Nat.div_add_mod m (2 ^ r); rw [hdiv, mul_one, h, add_zero] at this
      exact hpow this.symm
    obtain ⟨acc, hacc, _, haccD, _⟩ := hmetaR.2.1 hmr_ne
    rw [hacc]; dsimp only; rw [Option.getD_some, allocMul_eq, wireDepth_pushGate_self,
      DagGate.depth_mul, htr_dep, max_eq_right haccD]
    have hm_gt : 2 ^ r < m := lt_of_le_of_ne hle (Ne.symm hpow)
    have hclog : Nat.clog 2 m = r + 1 := le_antisymm
      ((Nat.clog_le_iff_le_pow (by norm_num)).mpr hlt.le)
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hm_gt)
    rw [hclog, Nat.add_assoc]

/-- Maximum gate depth after `powDAG S w 0` equals `S.maxGateDepth`. -/
@[simp] theorem maxGateDepth_powDAG_zero {R ι : Type*} [One R] (S : DagState R ι) (w : ℕ) :
    (powDAG S w 0).1.maxGateDepth = S.maxGateDepth := by
  simp [powDAG]

/-- Maximum gate depth after `powDAG S w m` for `1 ≤ m`. -/
theorem maxGateDepth_powDAG {R ι : Type*} [One R] (S : DagState R ι) {w : ℕ}
    (hw : w < S.gates.length) {m : ℕ} (hm : 1 ≤ m) :
    (powDAG S w m).1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m) := by
  have hm0 : m ≠ 0 := by omega
  apply le_antisymm
  · rw [powDAG, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]; dsimp only
    set r := Nat.log 2 m
    set tbl := squareTableDAG S w r
    have hle : 2 ^ r ≤ m := Nat.pow_log_le_self 2 hm0
    have hlt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have htblMax : tbl.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + r) :=
      maxGateDepth_squareTableDAG S hw r
    have htblLt : ∀ j < r + 1, tbl.2 j < tbl.1.gates.length := fun j hj ↦
      wire_lt_squareTableDAG S hw r j (by omega)
    have htblD : ∀ j < r + 1, tbl.1.wireDepth (tbl.2 j) = S.wireDepth w + j := fun j hj ↦
      wireDepth_squareTableDAG S hw r j (by omega)
    by_cases hpow : m = 2 ^ r
    · have hdiv : m / 2 ^ r = 1 := by rw [hpow, Nat.div_self (Nat.two_pow_pos r)]
      have hmr0 : m % 2 ^ r = 0 := by rw [hpow, Nat.mod_self]
      have hmetaR := combinePowBitsDAG_meta tbl.1 tbl.2 m (S.wireDepth w) r
        (fun j hj ↦ htblLt j (by omega)) (fun j hj ↦ htblD j (by omega))
      rw [combinePowBitsDAG]; dsimp only
      rw [ite_eq_left (by rw [hdiv]), hmetaR.1 hmr0]; dsimp only
      rw [htblMax]; conv_rhs => rw [hpow, Nat.clog_pow _ _ (by norm_num)]
    · have hmod_ne : m % 2 ^ (r + 1) ≠ 0 := by rwa [Nat.mod_eq_of_lt hlt]
      have hmeta := (combinePowBitsDAG_meta tbl.1 tbl.2 m (S.wireDepth w) (r + 1)
        htblLt htblD).2.1 hmod_ne
      obtain ⟨_, _, _, _, hmaxC, _⟩ := hmeta
      have hm_gt : 2 ^ r < m := lt_of_le_of_ne hle (Ne.symm hpow)
      have hclog : Nat.clog 2 m = r + 1 := le_antisymm
        ((Nat.clog_le_iff_le_pow (by norm_num)).mpr hlt.le)
        ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hm_gt)
      rw [hclog]
      exact hmaxC.trans (by rw [htblMax]; omega)
  · exact max_le (maxGateDepth_mono (extends_powDAG S w m))
      ((wireDepth_powDAG S hw hm).symm ▸ wireDepth_le_maxGateDepth _ _)

/-- Gate count bounds for `powDAG S w m` when `1 ≤ m`: `≤ 2 * Nat.log 2 m` multiplications, `0`
smuls, and `0` additions. -/
theorem counts_powDAG {R ι : Type*} [One R] (S : DagState R ι) (w : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (powDAG S w m).1.dagMulCount ≤ S.dagMulCount + 2 * Nat.log 2 m ∧
      (powDAG S w m).1.dagSmulCount = S.dagSmulCount ∧
      (powDAG S w m).1.dagAddCount = S.dagAddCount := by
  have hm0 : m ≠ 0 := by omega
  rw [powDAG, ite_eq_right_iff.mpr fun h ↦ absurd h hm0]; dsimp only
  set r := Nat.log 2 m
  set tbl := squareTableDAG S w r
  have htblC := counts_squareTableDAG S w r
  have hdummy : ∀ k,
      (combinePowBitsDAG tbl.1 tbl.2 m k).1.dagMulCount ≤ tbl.1.dagMulCount + k ∧
      (combinePowBitsDAG tbl.1 tbl.2 m k).1.dagSmulCount = tbl.1.dagSmulCount ∧
      (combinePowBitsDAG tbl.1 tbl.2 m k).1.dagAddCount = tbl.1.dagAddCount := fun k ↦ by
    induction k with
    | zero => simp [combinePowBitsDAG]
    | succ q ihq =>
      rw [combinePowBitsDAG]; dsimp only
      split_ifs
      · cases (combinePowBitsDAG tbl.1 tbl.2 m q).2 with
        | none => exact ⟨ihq.1.trans (by omega), ihq.2.1, ihq.2.2⟩
        | some acc =>
          dsimp only
          rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate]
          simp only [DagGate.isMul_mul, DagGate.isSmul_mul, DagGate.isAdd_mul, Bool.false_eq_true,
            ↓reduceIte, Nat.add_zero]
          exact ⟨by omega, ihq.2.1, ihq.2.2⟩
      · exact ⟨ihq.1.trans (by omega), ihq.2.1, ihq.2.2⟩
  have hcomb : (combinePowBitsDAG tbl.1 tbl.2 m (r + 1)).1.dagMulCount ≤ tbl.1.dagMulCount + r ∧
      (combinePowBitsDAG tbl.1 tbl.2 m (r + 1)).1.dagSmulCount = tbl.1.dagSmulCount ∧
      (combinePowBitsDAG tbl.1 tbl.2 m (r + 1)).1.dagAddCount = tbl.1.dagAddCount := by
    have hbase := hdummy r
    have hle : 2 ^ r ≤ m := Nat.pow_log_le_self 2 hm0
    have hlt : m < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hdiv : m / 2 ^ r = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hle) (by simpa [pow_succ', two_mul] using hlt)
    rw [combinePowBitsDAG]; dsimp only; rw [ite_eq_left (by rw [hdiv])]
    by_cases hpow : m = 2 ^ r
    · have h0 : ∀ q ≤ r, (combinePowBitsDAG tbl.1 tbl.2 m q) = (tbl.1, none) := by
        intro q hq; induction q with
        | zero => rfl
        | succ a iha =>
          rw [combinePowBitsDAG]; dsimp only
          have hbit0 : (m / 2 ^ a) % 2 = 0 := by
            rw [hpow]
            have ha : a < r := hq
            have : 2 ^ r = 2 ^ a * 2 ^ (r - a) := by rw [← pow_add, Nat.add_sub_of_le ha.le]
            rw [this, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
            have : r - a = (r - a - 1) + 1 := by omega
            rw [this, pow_succ', Nat.mul_mod_right]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          exact iha (Nat.le_of_lt hq)
      rw [h0 r le_rfl]; dsimp only; exact ⟨Nat.le_add_right _ _, rfl, rfl⟩
    · have h1 : 1 ≤ r := by
        rcases r with _ | r
        · simp only [zero_add, pow_one] at hlt; omega
        · omega
      cases h2 : (combinePowBitsDAG tbl.1 tbl.2 m r).2 with
      | none => exact ⟨hbase.1, hbase.2.1, hbase.2.2⟩
      | some _ =>
        have hstep : (combinePowBitsDAG tbl.1 tbl.2 m r).1.dagMulCount ≤
            tbl.1.dagMulCount + (r - 1) := by
          clear hbase h2
          suffices hsuf : ∀ k, k ≤ r →
              ((combinePowBitsDAG tbl.1 tbl.2 m k).2 = none →
                (combinePowBitsDAG tbl.1 tbl.2 m k).1.dagMulCount = tbl.1.dagMulCount) ∧
              ((combinePowBitsDAG tbl.1 tbl.2 m k).2 ≠ none →
                (combinePowBitsDAG tbl.1 tbl.2 m k).1.dagMulCount ≤
                  tbl.1.dagMulCount + (k - 1)) by
            rcases eq_or_ne (combinePowBitsDAG tbl.1 tbl.2 m r).2 none with h | h
            · exact (hsuf r le_rfl).1 h ▸ Nat.le_add_right _ _
            · exact (hsuf r le_rfl).2 h
          intro k hk; induction k with
          | zero => simp [combinePowBitsDAG]
          | succ a iha =>
            obtain ⟨i1, i2⟩ := iha (Nat.le_of_lt hk)
            rw [combinePowBitsDAG]; dsimp only; split_ifs
            · cases hca : (combinePowBitsDAG tbl.1 tbl.2 m a).2 with
              | none =>
                exact ⟨fun h ↦ by simp at h, fun _ ↦ (i1 hca).le.trans (Nat.le_add_right _ _)⟩
              | some acc =>
                dsimp only
                rw [allocMul_eq, dagMulCount_pushGate]; simp only [DagGate.isMul_mul, ↓reduceIte]
                have ha1 : 1 ≤ a := by
                  rcases a with _ | a
                  · simp [combinePowBitsDAG] at hca
                  · omega
                have hne : (combinePowBitsDAG tbl.1 tbl.2 m a).2 ≠ none := by simp [hca]
                exact ⟨fun h ↦ by simp at h, fun _ ↦ by have := i2 hne; omega⟩
            · exact ⟨i1, fun h ↦ (i2 h).trans (by omega)⟩
        dsimp only
        rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate]
        simp only [DagGate.isMul_mul, DagGate.isSmul_mul, DagGate.isAdd_mul, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero]
        exact ⟨by omega, hbase.2.1, hbase.2.2⟩
  exact ⟨hcomb.1.trans (by rw [htblC.1]; omega),
    hcomb.2.1.trans htblC.2.1, hcomb.2.2.trans htblC.2.2⟩

end PowDAG

/-! ### Shared Goldschmidt Inversion (`goldschmidtDAG`) -/

section GoldschmidtDAG

private def goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ) :
    DagState ℝ ι × ℕ × ℕ :=
  let bSq := st.1.allocMul st.2.2 st.2.2
  let c1 := bSq.1.allocConst 1
  let factor := c1.1.allocAdd c1.2 bSq.2
  let a' := factor.1.allocMul st.2.1 factor.2
  (a'.1, a'.2, bSq.2)

private lemma extends_goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ) :
    st.1.Extends (goldschmidtStepDAG st).1 :=
  (extends_allocMul _ _ _).trans ((extends_allocConst _ _).trans
    ((extends_allocAdd _ _ _).trans (extends_allocMul _ _ _)))

private lemma wire_lt_goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ) :
    (goldschmidtStepDAG st).2.1 < (goldschmidtStepDAG st).1.gates.length ∧
      (goldschmidtStepDAG st).2.2 < (goldschmidtStepDAG st).1.gates.length := by
  rw [goldschmidtStepDAG]; dsimp only
  refine ⟨allocMul_wire_lt _ _ _, ?_⟩
  have h1 := allocMul_wire_lt st.1 st.2.2 st.2.2
  set bSq := st.1.allocMul st.2.2 st.2.2
  set c1 := bSq.1.allocConst 1
  set factor := c1.1.allocAdd c1.2 bSq.2
  have hExt : bSq.1.Extends (factor.1.allocMul st.2.1 factor.2).1 :=
    (extends_allocConst bSq.1 1).trans
      ((extends_allocAdd c1.1 c1.2 bSq.2).trans (extends_allocMul factor.1 st.2.1 factor.2))
  exact lt_of_lt_of_le h1 hExt.length_le

private lemma wf_goldschmidtStepDAG {ι : Type*} {st : DagState ℝ ι × ℕ × ℕ} (hS : st.1.Wf)
    (ha : st.2.1 < st.1.gates.length) (hb : st.2.2 < st.1.gates.length) :
    (goldschmidtStepDAG st).1.Wf := by
  rw [goldschmidtStepDAG]; dsimp only
  set bSq := st.1.allocMul st.2.2 st.2.2
  set c1 := bSq.1.allocConst 1
  set factor := c1.1.allocAdd c1.2 bSq.2
  have hbWf : bSq.1.Wf := wf_allocMul hS hb hb
  have hbLt : bSq.2 < bSq.1.gates.length := allocMul_wire_lt st.1 st.2.2 st.2.2
  have hcWf : c1.1.Wf := wf_allocConst hbWf 1
  have hcLt : c1.2 < c1.1.gates.length := allocConst_wire_lt bSq.1 1
  have hbLt' : bSq.2 < c1.1.gates.length :=
    lt_of_lt_of_le hbLt (extends_allocConst bSq.1 1).length_le
  have hfWf : factor.1.Wf := wf_allocAdd hcWf hcLt hbLt'
  have hfLt : factor.2 < factor.1.gates.length := allocAdd_wire_lt c1.1 c1.2 bSq.2
  have ha' : st.2.1 < factor.1.gates.length :=
    lt_of_lt_of_le ha ((extends_allocMul st.1 st.2.2 st.2.2).trans
      ((extends_allocConst bSq.1 1).trans (extends_allocAdd c1.1 c1.2 bSq.2))).length_le
  exact wf_allocMul hfWf ha' hfLt

private lemma eval_goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ)
    (ha : st.2.1 < st.1.gates.length) (x : ι → ℝ) :
    let res := goldschmidtStepDAG st
    (res.1.evalWire x res.2.1, res.1.evalWire x res.2.2) =
      goldschmidtStep (st.1.evalWire x st.2.1, st.1.evalWire x st.2.2) := by
  rw [goldschmidtStepDAG]; dsimp only
  set bSq := st.1.allocMul st.2.2 st.2.2
  set c1 := bSq.1.allocConst 1
  set factor := c1.1.allocAdd c1.2 bSq.2
  have hbSq_lt : bSq.2 < bSq.1.gates.length := allocMul_wire_lt st.1 st.2.2 st.2.2
  have hExt_b : st.1.Extends bSq.1 := extends_allocMul st.1 st.2.2 st.2.2
  have hExt_1 : bSq.1.Extends c1.1 := extends_allocConst bSq.1 1
  have hExt_f : c1.1.Extends factor.1 := extends_allocAdd c1.1 c1.2 bSq.2
  have hExt_a' : factor.1.Extends (factor.1.allocMul st.2.1 factor.2).1 :=
    extends_allocMul factor.1 st.2.1 factor.2
  have hExt_rest : bSq.1.Extends (factor.1.allocMul st.2.1 factor.2).1 :=
    hExt_1.trans (hExt_f.trans hExt_a')
  have hbSq_ev : bSq.1.evalWire x bSq.2 = st.1.evalWire x st.2.2 ^ 2 := by
    dsimp [bSq]; rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, sq]
  have hf_ev : factor.1.evalWire x factor.2 = 1 + st.1.evalWire x st.2.2 ^ 2 := by
    have hprev := evalWire_of_extends hExt_1 x hbSq_lt
    dsimp [factor, c1] at hprev ⊢
    rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add, hprev, hbSq_ev]
    rw [allocConst_eq, evalWire_pushGate_self, DagGate.eval_const]
  rw [goldschmidtStep_apply]
  refine Prod.ext ?_ ((evalWire_of_extends hExt_rest x hbSq_lt).trans hbSq_ev)
  have ha_prev := evalWire_of_extends (hExt_b.trans (hExt_1.trans hExt_f)) x ha
  rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, ha_prev, hf_ev]

private lemma depth_goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ)
    (ha : st.2.1 < st.1.gates.length) :
    let res := goldschmidtStepDAG st
    let db := st.1.wireDepth st.2.2
    let da := st.1.wireDepth st.2.1
    res.1.wireDepth res.2.1 = max da (db + 1) + 1 ∧
      res.1.wireDepth res.2.2 = db + 1 ∧
      res.1.maxGateDepth = max st.1.maxGateDepth (max da (db + 1) + 1) := by
  rw [goldschmidtStepDAG]; dsimp only
  set bSq := st.1.allocMul st.2.2 st.2.2
  set c1 := bSq.1.allocConst 1
  set factor := c1.1.allocAdd c1.2 bSq.2
  have hbSq_lt : bSq.2 < bSq.1.gates.length := allocMul_wire_lt st.1 st.2.2 st.2.2
  have hbSq_d : bSq.1.wireDepth bSq.2 = st.1.wireDepth st.2.2 + 1 := by
    dsimp [bSq]; rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, max_self]
  have hbSq_max : bSq.1.maxGateDepth = max st.1.maxGateDepth (st.1.wireDepth st.2.2 + 1) := by
    dsimp [bSq]; rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, max_self]; omega
  have hExt_b : st.1.Extends bSq.1 := extends_allocMul st.1 st.2.2 st.2.2
  have hExt_1 : bSq.1.Extends c1.1 := extends_allocConst bSq.1 1
  have hExt_f : c1.1.Extends factor.1 := extends_allocAdd c1.1 c1.2 bSq.2
  have hExt_a' : factor.1.Extends (factor.1.allocMul st.2.1 factor.2).1 :=
    extends_allocMul factor.1 st.2.1 factor.2
  have hExt_rest : bSq.1.Extends (factor.1.allocMul st.2.1 factor.2).1 :=
    hExt_1.trans (hExt_f.trans hExt_a')
  have hf_d : factor.1.wireDepth factor.2 = st.1.wireDepth st.2.2 + 1 := by
    have hprev := wireDepth_of_extends hExt_1 hbSq_lt
    dsimp [factor, c1] at hprev ⊢
    rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add, hprev, hbSq_d]
    rw [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const, Nat.zero_max]
  have hf_max : factor.1.maxGateDepth = max st.1.maxGateDepth (st.1.wireDepth st.2.2 + 1) := by
    have hprev := wireDepth_of_extends hExt_1 hbSq_lt
    have hc1_max : c1.1.maxGateDepth = max st.1.maxGateDepth (st.1.wireDepth st.2.2 + 1) := by
      dsimp [c1]; rw [allocConst_eq, maxGateDepth_pushGate, DagGate.depth_const, hbSq_max]; omega
    dsimp [factor, c1] at hprev hc1_max ⊢
    rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add, hprev, hbSq_d, hc1_max]
    rw [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const, Nat.zero_max]
    omega
  refine ⟨?_, (wireDepth_of_extends hExt_rest hbSq_lt).trans hbSq_d, ?_⟩
  · have ha_prev := wireDepth_of_extends (hExt_b.trans (hExt_1.trans hExt_f)) ha
    rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, ha_prev, hf_d]
  · have ha_prev := wireDepth_of_extends (hExt_b.trans (hExt_1.trans hExt_f)) ha
    rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, ha_prev, hf_d, hf_max]
    omega

private lemma counts_goldschmidtStepDAG {ι : Type*} (st : DagState ℝ ι × ℕ × ℕ) :
    (goldschmidtStepDAG st).1.dagMulCount = st.1.dagMulCount + 2 ∧
      (goldschmidtStepDAG st).1.dagSmulCount = st.1.dagSmulCount ∧
      (goldschmidtStepDAG st).1.dagAddCount = st.1.dagAddCount + 1 := by
  rw [goldschmidtStepDAG]; dsimp only
  simp [Nat.add_assoc]

private def goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) (w : ℕ) :
    DagState ℝ ι × ℕ × ℕ :=
  let c2 := S.allocConst 2
  let a0 := c2.1.allocSub c2.2 w
  let c1 := a0.1.allocConst 1
  let b0 := c1.1.allocSub c1.2 w
  (b0.1, a0.2, b0.2)

private lemma extends_goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) (w : ℕ) :
    S.Extends (goldschmidtInitDAG S w).1 :=
  (extends_allocConst S 2).trans ((extends_allocSub _ _ w).trans
    ((extends_allocConst _ 1).trans (extends_allocSub _ _ w)))

private lemma wire_lt_goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) (w : ℕ) :
    (goldschmidtInitDAG S w).2.1 < (goldschmidtInitDAG S w).1.gates.length ∧
      (goldschmidtInitDAG S w).2.2 < (goldschmidtInitDAG S w).1.gates.length := by
  rw [goldschmidtInitDAG]; dsimp only
  set c2 := S.allocConst 2
  set a0 := c2.1.allocSub c2.2 w
  set c1 := a0.1.allocConst 1
  have ha0 : a0.2 < a0.1.gates.length := allocSub_wire_lt c2.1 c2.2 w
  have ha0' : a0.2 < (c1.1.allocSub c1.2 w).1.gates.length := lt_of_lt_of_le ha0
    ((extends_allocConst a0.1 1).trans (extends_allocSub c1.1 c1.2 w)).length_le
  exact ⟨ha0', allocSub_wire_lt c1.1 c1.2 w⟩

private lemma wf_goldschmidtInitDAG {ι : Type*} {S : DagState ℝ ι} (hS : S.Wf) {w : ℕ}
    (hw : w < S.gates.length) : (goldschmidtInitDAG S w).1.Wf := by
  rw [goldschmidtInitDAG]; dsimp only
  set c2 := S.allocConst 2
  set a0 := c2.1.allocSub c2.2 w
  set c1 := a0.1.allocConst 1
  have hw1 : w < c2.1.gates.length := lt_of_lt_of_le hw (extends_allocConst S 2).length_le
  have hw2 : w < c1.1.gates.length := lt_of_lt_of_le hw1
    ((extends_allocSub c2.1 c2.2 w).trans (extends_allocConst a0.1 1)).length_le
  exact wf_allocSub (wf_allocConst (wf_allocSub (wf_allocConst hS 2)
    (allocConst_wire_lt S 2) hw1) 1) (allocConst_wire_lt a0.1 1) hw2

private lemma eval_goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ}
    (hw : w < S.gates.length) (x : ι → ℝ) :
    let st := goldschmidtInitDAG S w
    st.1.evalWire x st.2.1 = 2 - S.evalWire x w ∧
      st.1.evalWire x st.2.2 = 1 - S.evalWire x w := by
  rw [goldschmidtInitDAG]; dsimp only
  set c2 := S.allocConst 2
  set a0 := c2.1.allocSub c2.2 w
  set c1 := a0.1.allocConst 1
  have ha0_lt : a0.2 < a0.1.gates.length := allocSub_wire_lt c2.1 c2.2 w
  have hw_c2 : c2.1.evalWire x w = S.evalWire x w :=
    evalWire_of_extends (extends_allocConst S 2) x hw
  have ha0_ev : (c1.1.allocSub c1.2 w).1.evalWire x a0.2 = 2 - S.evalWire x w := by
    rw [evalWire_of_extends ((extends_allocConst a0.1 1).trans (extends_allocSub c1.1 c1.2 w)) x
      ha0_lt]
    dsimp [a0]
    rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub, hw_c2]
    dsimp [c2]; simp
  have hE : S.Extends c1.1 := (extends_allocConst S 2).trans
    ((extends_allocSub c2.1 c2.2 w).trans (extends_allocConst a0.1 1))
  have hb0_ev : (c1.1.allocSub c1.2 w).1.evalWire x (c1.1.allocSub c1.2 w).2 =
      1 - S.evalWire x w := by
    have hw_c1 := evalWire_of_extends hE x hw
    rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub, hw_c1]
    dsimp [c1]; simp
  exact ⟨ha0_ev, hb0_ev⟩

private lemma depth_goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ}
    (hw : w < S.gates.length) :
    let st := goldschmidtInitDAG S w
    st.1.wireDepth st.2.1 = S.wireDepth w ∧
      st.1.wireDepth st.2.2 = S.wireDepth w ∧
      st.1.maxGateDepth = S.maxGateDepth := by
  rw [goldschmidtInitDAG]; dsimp only
  set c2 := S.allocConst 2
  set a0 := c2.1.allocSub c2.2 w
  set c1 := a0.1.allocConst 1
  have ha0_lt : a0.2 < a0.1.gates.length := allocSub_wire_lt c2.1 c2.2 w
  have hw_c2 : c2.1.wireDepth w = S.wireDepth w := wireDepth_of_extends (extends_allocConst S 2) hw
  have ha0_d : (c1.1.allocSub c1.2 w).1.wireDepth a0.2 = S.wireDepth w := by
    rw [wireDepth_of_extends ((extends_allocConst a0.1 1).trans (extends_allocSub c1.1 c1.2 w))
      ha0_lt]
    dsimp [a0]
    rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub, hw_c2]
    dsimp [c2]; simp
  have hEc1 : S.Extends c1.1 := (extends_allocConst S 2).trans
    ((extends_allocSub c2.1 c2.2 w).trans (extends_allocConst a0.1 1))
  have hw_c1 : c1.1.wireDepth w = S.wireDepth w := wireDepth_of_extends hEc1 hw
  have hb0_d : (c1.1.allocSub c1.2 w).1.wireDepth (c1.1.allocSub c1.2 w).2 = S.wireDepth w := by
    rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub, hw_c1]
    dsimp [c1]; simp
  have ha0_max : a0.1.maxGateDepth = S.maxGateDepth := by
    have hle := S.wireDepth_le_maxGateDepth w
    dsimp [a0]; rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub, hw_c2]
    dsimp [c2]; simp only [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const,
      Nat.zero_max, maxGateDepth_pushGate]
    omega
  have hb0_max : (c1.1.allocSub c1.2 w).1.maxGateDepth = S.maxGateDepth := by
    have hle := S.wireDepth_le_maxGateDepth w
    rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub, hw_c1]
    dsimp [c1]; simp only [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const,
      Nat.zero_max, maxGateDepth_pushGate, ha0_max]
    omega
  exact ⟨ha0_d, hb0_d, hb0_max⟩

private lemma counts_goldschmidtInitDAG {ι : Type*} (S : DagState ℝ ι) (w : ℕ) :
    (goldschmidtInitDAG S w).1.dagMulCount = S.dagMulCount ∧
      (goldschmidtInitDAG S w).1.dagSmulCount = S.dagSmulCount ∧
      (goldschmidtInitDAG S w).1.dagAddCount = S.dagAddCount + 2 := by
  rw [goldschmidtInitDAG]; simp [Nat.add_assoc]

/-- Shared Goldschmidt inversion DAG `goldschmidtInv (eval w) d`, reusing `b ^ 2` across both
components, adding `2 * d` multiplications, `0` smuls, and `2 + d` additions with exact depth
`S.wireDepth w + goldDepth d`. -/
def goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) (w d : ℕ) : DagState ℝ ι × ℕ :=
  let fin := Nat.iterate goldschmidtStepDAG d (goldschmidtInitDAG S w)
  (fin.1, fin.2.1)

/-- `goldschmidtDAG` extends `S`. -/
theorem extends_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) (w d : ℕ) :
    S.Extends (goldschmidtDAG S w d).1 := by
  rw [goldschmidtDAG]; dsimp only
  have hiter : ∀ k (st : DagState ℝ ι × ℕ × ℕ),
      st.1.Extends (Nat.iterate goldschmidtStepDAG k st).1 := by
    intro k st; induction k with
    | zero => exact Extends.refl st.1
    | succ q ih => rw [Function.iterate_succ_apply']; exact ih.trans (extends_goldschmidtStepDAG _)
  exact (extends_goldschmidtInitDAG S w).trans (hiter d (goldschmidtInitDAG S w))

private lemma iterate_goldschmidt_meta {ι : Type*} :
    ∀ d (st : DagState ℝ ι × ℕ × ℕ),
      st.2.1 < st.1.gates.length → st.2.2 < st.1.gates.length →
      (Nat.iterate goldschmidtStepDAG d st).2.1 <
          (Nat.iterate goldschmidtStepDAG d st).1.gates.length ∧
        (Nat.iterate goldschmidtStepDAG d st).2.2 <
          (Nat.iterate goldschmidtStepDAG d st).1.gates.length ∧
        (st.1.Wf → (Nat.iterate goldschmidtStepDAG d st).1.Wf) := by
  intro d; induction d with
  | zero => intro st ha hb; exact ⟨ha, hb, fun h ↦ h⟩
  | succ k ih =>
    intro st ha hb
    obtain ⟨iha, ihb, ihw⟩ := ih st ha hb
    rw [Function.iterate_succ_apply']
    exact ⟨(wire_lt_goldschmidtStepDAG _).1, (wire_lt_goldschmidtStepDAG _).2,
      fun h ↦ wf_goldschmidtStepDAG (ihw h) iha ihb⟩

/-- Wire bound for `goldschmidtDAG`. -/
theorem wire_lt_goldschmidtDAG {ι : Type*} {S : DagState ℝ ι} {w : ℕ}
    (_ : w < S.gates.length) (d : ℕ) :
    (goldschmidtDAG S w d).2 < (goldschmidtDAG S w d).1.gates.length :=
  (iterate_goldschmidt_meta d _ (wire_lt_goldschmidtInitDAG S w).1
    (wire_lt_goldschmidtInitDAG S w).2).1

/-- Well-formedness preservation for `goldschmidtDAG`. -/
theorem wf_goldschmidtDAG {ι : Type*} {S : DagState ℝ ι} (hS : S.Wf) {w : ℕ}
    (hw : w < S.gates.length) (d : ℕ) : (goldschmidtDAG S w d).1.Wf :=
  (iterate_goldschmidt_meta d _ (wire_lt_goldschmidtInitDAG S w).1
    (wire_lt_goldschmidtInitDAG S w).2).2.2 (wf_goldschmidtInitDAG hS hw)

/-- Plaintext evaluation of `goldschmidtDAG` yields `goldschmidtInv (S.evalWire x w) d`. -/
theorem evalWire_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ} (hw : w < S.gates.length)
    (d : ℕ) (x : ι → ℝ) :
    (goldschmidtDAG S w d).1.evalWire x (goldschmidtDAG S w d).2 =
      goldschmidtInv (S.evalWire x w) d := by
  rw [goldschmidtDAG, goldschmidtInv_def]; dsimp only
  obtain ⟨hlt1, hlt2⟩ := wire_lt_goldschmidtInitDAG S w
  obtain ⟨hev1, hev2⟩ := eval_goldschmidtInitDAG S hw x
  have hiter : ∀ k,
      let st := Nat.iterate goldschmidtStepDAG k (goldschmidtInitDAG S w)
      (st.1.evalWire x st.2.1, st.1.evalWire x st.2.2) =
        Nat.iterate goldschmidtStep k (2 - S.evalWire x w, 1 - S.evalWire x w) := by
    intro k; induction k with
    | zero => exact Prod.ext hev1 hev2
    | succ q ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hqa, _, _⟩ := iterate_goldschmidt_meta q (goldschmidtInitDAG S w) hlt1 hlt2
      have hev := eval_goldschmidtStepDAG
        (Nat.iterate goldschmidtStepDAG q (goldschmidtInitDAG S w)) hqa x
      dsimp only at hev; rw [hev, ih]
  exact congrArg Prod.fst (hiter d)

/-- Exact wire depth and maximum gate depth of `goldschmidtDAG`. -/
theorem depth_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ} (hw : w < S.gates.length)
    (d : ℕ) :
    (goldschmidtDAG S w d).1.wireDepth (goldschmidtDAG S w d).2 = S.wireDepth w + goldDepth d ∧
      (goldschmidtDAG S w d).1.maxGateDepth =
        max S.maxGateDepth (S.wireDepth w + goldDepth d) := by
  rw [goldschmidtDAG]; dsimp only
  obtain ⟨hlt1, hlt2⟩ := wire_lt_goldschmidtInitDAG S w
  obtain ⟨ha0_d, hb0_d, hb0_max⟩ := depth_goldschmidtInitDAG S hw
  cases d with
  | zero => simp [goldDepth_zero, ha0_d, hb0_max, max_eq_left (S.wireDepth_le_maxGateDepth w)]
  | succ r =>
    have hiter : ∀ k,
        let st := Nat.iterate goldschmidtStepDAG (k + 1) (goldschmidtInitDAG S w)
        st.1.wireDepth st.2.1 = S.wireDepth w + (k + 2) ∧
          st.1.wireDepth st.2.2 = S.wireDepth w + (k + 1) ∧
          st.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + (k + 2)) := by
      intro k; induction k with
      | zero =>
        rw [Function.iterate_one]
        obtain ⟨h1, h2, h3⟩ := depth_goldschmidtStepDAG (goldschmidtInitDAG S w) hlt1
        dsimp only at h1 h2 h3 ⊢
        rw [ha0_d] at h1 h3; rw [hb0_d] at h1 h2 h3; rw [hb0_max] at h3
        exact ⟨by omega, by omega, by rw [h3]; congr 1; omega⟩
      | succ q ih =>
        obtain ⟨ih1, ih2, ih3⟩ := ih
        rw [Function.iterate_succ_apply']
        obtain ⟨hqa, _, _⟩ := iterate_goldschmidt_meta (q + 1) (goldschmidtInitDAG S w) hlt1 hlt2
        obtain ⟨h1, h2, h3⟩ := depth_goldschmidtStepDAG
          (Nat.iterate goldschmidtStepDAG (q + 1) (goldschmidtInitDAG S w)) hqa
        dsimp only at h1 h2 h3 ⊢
        rw [ih1] at h1 h3; rw [ih2] at h1 h2 h3; rw [ih3] at h3
        exact ⟨by omega, by omega, by rw [h3]; omega⟩
    obtain ⟨h1, _, h3⟩ := hiter r
    rw [goldDepth_of_pos (Nat.succ_pos r)]
    exact ⟨h1, h3⟩

/-- Wire depth of `goldschmidtDAG`. -/
theorem wireDepth_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ} (hw : w < S.gates.length)
    (d : ℕ) : (goldschmidtDAG S w d).1.wireDepth (goldschmidtDAG S w d).2 =
      S.wireDepth w + goldDepth d :=
  (depth_goldschmidtDAG S hw d).1

/-- Maximum gate depth after `goldschmidtDAG`. -/
theorem maxGateDepth_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) {w : ℕ}
    (hw : w < S.gates.length) (d : ℕ) :
    (goldschmidtDAG S w d).1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + goldDepth d) :=
  (depth_goldschmidtDAG S hw d).2

/-- Exact gate counts added by `goldschmidtDAG`: `2 * d` mults, `0` smuls, `2 + d` adds. -/
theorem counts_goldschmidtDAG {ι : Type*} (S : DagState ℝ ι) (w d : ℕ) :
    (goldschmidtDAG S w d).1.dagMulCount = S.dagMulCount + 2 * d ∧
      (goldschmidtDAG S w d).1.dagSmulCount = S.dagSmulCount ∧
      (goldschmidtDAG S w d).1.dagAddCount = S.dagAddCount + (2 + d) := by
  rw [goldschmidtDAG]; dsimp only
  obtain ⟨hm0, hs0, ha0⟩ := counts_goldschmidtInitDAG S w
  have hiter : ∀ k,
      (Nat.iterate goldschmidtStepDAG k (goldschmidtInitDAG S w)).1.dagMulCount =
        (goldschmidtInitDAG S w).1.dagMulCount + 2 * k ∧
      (Nat.iterate goldschmidtStepDAG k (goldschmidtInitDAG S w)).1.dagSmulCount =
        (goldschmidtInitDAG S w).1.dagSmulCount ∧
      (Nat.iterate goldschmidtStepDAG k (goldschmidtInitDAG S w)).1.dagAddCount =
        (goldschmidtInitDAG S w).1.dagAddCount + k := by
    intro k; induction k with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨c1', c2', c3'⟩ :=
        counts_goldschmidtStepDAG (Nat.iterate goldschmidtStepDAG q (goldschmidtInitDAG S w))
      exact ⟨by omega, by omega, by omega⟩
  obtain ⟨h1, h2, h3⟩ := hiter d
  exact ⟨by omega, by omega, by omega⟩

end GoldschmidtDAG

end DagState

end

end Papers.arxiv_2307_01923
