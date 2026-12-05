module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningyi Xie, Xinwei Lee, Dongsheng Cai,
   Yoshiyuki Saito, Nobuyoshi Asai, Hoong Chuin Lau, "A Feasibility-Preserved Quantum
   Approximate Solver for the Capacitated Vehicle Routing Problem", arXiv:2308.08785,
   https://arxiv.org/abs/2308.08785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08785.ConditionGates
public import Papers.arxiv_2308_08785.Decoding
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-!
# Condition Encoding Quantum Circuit ($U_E$) and Phase Separation ($U_P$)

Formalization of Sections 3.3 and 3.4 of Xie, Lee, Cai, Saito, Asai, and Lau
(`arXiv:2308.08785`, `main.tex:490-693`), building on the arithmetic and comparator gates in
`ConditionGates`:

1. The full 6-register reversible condition encoding unitary $U_E$ (`main.tex:530-693`) on
   register state `(x, y, a, d, c, r)`, including controlled demand addition (`[+q_i]_K`),
   double-flip-free condition encoding (`CNOT` + controlled `[> Q]`), controlled demand recovery
   (`[-q_i]_K`), customer-register recovery at $t = 2$ (Toffoli on $x_1, a_2$) and
   $t \in \{3, \dots, N-1\}$ (Toffoli on $c_i, a_t, r_{t,i}$ plus CNOT on $r_{t,i}, c_i$), and
   served-customer logging (`CNOT`).
2. Lockstep equivalence between $U_E$ and Algorithm 2 (`uePerm_correct`,
   `ueUnitary_eval_ket_feasible`).
3. The diagonal cost Hamiltonian $H_{\mathcal{C}}$ and conjugated phase separation unitary
   $U_P(\gamma) = U_E^\dagger e^{-i\gamma H_{\mathcal{C}}} U_E$ (`main.tex:525`), with exact
   phase evaluation and ancilla uncomputation on all feasible basis states
   (`phaseSepUE_eval_ket_feasible`, `conjugatedCostHamiltonian_diag_feasible`).

## Main definitions

- `UEState`, `ueStateEquiv`, `ueZeroAncilla`: 6-register state space `(x, y, a, d, c, r)` and
  zeroed-ancilla embedding.
- `ueLogDemandGate`, `ueLogDemandPerm`, `ueEncodeCondPerm`, `ueRecoverDemandGate`,
  `ueRecoverDemandPerm`, `ueRecoverCustStep2Perm`, `ueRecoverCustStepGe3Perm`, `ueLogCustPerm`,
  `ueStepPerm`, `uePrefixPerm`, `uePerm`, `ueUnitary`: gate-level reversible construction of $U_E$.
- `costHamiltonianUE`, `costPhaseUnitaryUE`, `phaseSepUE`: diagonal cost Hamiltonian
  $H_{\mathcal{C}}$ and phase separation operator $U_P(\gamma)$.

## Main results

- `uePerm_correct`: $U_E$ leaves $(x, y) \in F$ unchanged and writes
  $a = \mathrm{conditionEncode}(x, y)$.
- `ueUnitary_eval_ket_feasible`: unitary ket action of $U_E$ on feasible basis states.
- `phaseSepUE_eval_ket_feasible`: $U_P(\gamma)|x, y, 0\rangle = e^{-i\gamma C(x, y)}|x, y, 0\rangle$
  with exact ancilla uncomputation (`main.tex:525`).
- `conjugatedCostHamiltonian_diag_feasible`:
  $\langle x, y, 0 | U_E^\dagger H_{\mathcal{C}} U_E | x, y, 0 \rangle = C(x, y)$ (`main.tex:645`).
-/

public section

namespace Papers.arxiv_2308_08785

open Cslib.Quantum
open scoped Matrix

/-- Six-register computational basis state `(x, y, a, d, c, r)` of the CVRP AOA circuit
(`main.tex:532-537, 690, 770`):
- `x : PermBits N` ($N^2$ qubits),
- `y : DecisionBits N` ($N - 1$ qubits),
- `a : DecisionBits N` ($N - 1$ ancilla qubits),
- `d : Fin (2 ^ K)` ($K$-qubit demand register),
- `c : Fin N → Bool` ($N$-qubit customer tracker),
- `r : Fin (N - 3) → Fin N → Bool` ($(N - 3) N$ ancilla recovery qubits). -/
@[ext]
structure UEState (N K : ℕ) where
  /-- Permutation-matrix register $x$. -/
  x : PermBits N
  /-- Decision-bit register $y$. -/
  y : DecisionBits N
  /-- Condition-indicator ancilla register $a$. -/
  a : DecisionBits N
  /-- Demand-tracking ancilla register $d$ (in binary, $0 \le d < 2^K$). -/
  d : Fin (2 ^ K)
  /-- Served-customer indicator ancilla register $c$. -/
  c : Fin N → Bool
  /-- Customer-register recovery ancillas $r_3, \dots, r_{N-1}$. -/
  r : Fin (N - 3) → Fin N → Bool
deriving DecidableEq

/-- Canonical equivalence between `UEState N K` and the 6-fold product of register types. -/
def ueStateEquiv (N K : ℕ) :
    UEState N K ≃
      PermBits N × DecisionBits N × DecisionBits N × Fin (2 ^ K) ×
        (Fin N → Bool) × (Fin (N - 3) → Fin N → Bool) where
  toFun s := (s.x, s.y, s.a, s.d, s.c, s.r)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _⟩; rfl

instance instFintypeUEState (N K : ℕ) : Fintype (UEState N K) :=
  Fintype.ofEquiv _ (ueStateEquiv N K).symm

/-- Computational basis state `(x, y, 0_a, 0_d, 0_c, 0_r)` with all four ancilla registers
initialized to `0` (`main.tex:636-638`). -/
def ueZeroAncilla {N K : ℕ} (x : PermBits N) (y : DecisionBits N) : UEState N K :=
  { x := x
    y := y
    a := fun _ ↦ false
    d := ⟨0, Nat.two_pow_pos K⟩
    c := fun _ ↦ false
    r := fun _ _ ↦ false }

@[simp] theorem ueZeroAncilla_x {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).x = x := by rfl

@[simp] theorem ueZeroAncilla_y {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).y = y := by rfl

@[simp] theorem ueZeroAncilla_a {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).a = fun _ ↦ false := by rfl

@[simp] theorem ueZeroAncilla_d {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).d = ⟨0, Nat.two_pow_pos K⟩ := by rfl

@[simp] theorem ueZeroAncilla_c {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).c = fun _ ↦ false := by rfl

@[simp] theorem ueZeroAncilla_r {N K : ℕ} (x : PermBits N) (y : DecisionBits N) :
    (ueZeroAncilla (K := K) x y).r = fun _ _ ↦ false := by rfl

/-- Step 1 of $U_E$ at time step `t`: $x_{t,i}$-controlled $[+q_i]_K$ on register $d$ for
$i \in \mathrm{Fin}\,N$ (`main.tex:558-568`). -/
def ueLogDemandGate {N K : ℕ} (inst : CVRPInstance N) (t i : Fin N) :
    Equiv.Perm (UEState N K) where
  toFun s :=
    if s.x t i then { s with d := modAddPerm K (inst.demand i) s.d } else s
  invFun s :=
    if s.x t i then { s with d := (modAddPerm K (inst.demand i))⁻¹ s.d } else s
  left_inv s := by
    by_cases h : s.x t i = true <;> simp [h]
  right_inv s := by
    by_cases h : s.x t i = true <;> simp [h]

/-- Composition of all $N$ controlled demand-addition gates at time step `t`. -/
def ueLogDemandPerm {N K : ℕ} (inst : CVRPInstance N) (t : Fin N) :
    Equiv.Perm (UEState N K) :=
  ((List.finRange N).map (ueLogDemandGate inst t)).prod

/-- Step 2 of $U_E$ at time step `t` ($t \ge 1$ in 0-indexing): CNOT($y_m \to a_m$) followed by
($y_m = 0$)-controlled $[> Q]$ on `(d, a_m)` (`main.tex:591-614`). -/
def ueEncodeCondPerm {N K : ℕ} (inst : CVRPInstance N) (m : Fin (N - 1)) :
    Equiv.Perm (UEState N K) :=
  let cnotGate : Equiv.Perm (UEState N K) :=
    { toFun := fun s ↦ { s with a := Function.update s.a m (s.a m ^^ s.y m) }
      invFun := fun s ↦ { s with a := Function.update s.a m (s.a m ^^ s.y m) }
      left_inv := fun s ↦ by ext <;> simp
      right_inv := fun s ↦ by ext <;> simp }
  let ctrlGtStep (s : UEState N K) : UEState N K :=
    if s.y m = false then
      let out := gtComparatorPerm K inst.capacity (natToBits K s.d.val, s.a m)
      { s with a := Function.update s.a m out.2 }
    else s
  have hctrl_inv : ∀ s : UEState N K, ctrlGtStep (ctrlGtStep s) = s := fun s ↦ by
    dsimp only [ctrlGtStep]
    by_cases hy : s.y m = false
    · have hfst : (gtComparatorPerm K inst.capacity (natToBits K s.d.val, s.a m)).1 =
          natToBits K s.d.val :=
        gtComparatorPerm_fst K inst.capacity (natToBits K s.d.val, s.a m)
      have hinv := gtComparatorPerm_involutive K inst.capacity (natToBits K s.d.val, s.a m)
      have hsnd : (gtComparatorPerm K inst.capacity
          (natToBits K s.d.val,
            (gtComparatorPerm K inst.capacity (natToBits K s.d.val, s.a m)).2)).2 = s.a m := by
        have hpair : (natToBits K s.d.val,
            (gtComparatorPerm K inst.capacity (natToBits K s.d.val, s.a m)).2) =
            gtComparatorPerm K inst.capacity (natToBits K s.d.val, s.a m) :=
          Prod.ext hfst.symm rfl
        rw [hpair, hinv]
      simp only [hy, ↓reduceIte, Function.update_self, hsnd]
      ext <;> simp
    · simp [hy]
  let ctrlGtGate : Equiv.Perm (UEState N K) :=
    { toFun := ctrlGtStep, invFun := ctrlGtStep, left_inv := hctrl_inv, right_inv := hctrl_inv }
  ctrlGtGate * cnotGate

/-- Step 3a of $U_E$: $(a_m, c_i)$-controlled $[-q_i]_K$ on register $d$ (`main.tex:657-662`). -/
def ueRecoverDemandGate {N K : ℕ} (inst : CVRPInstance N) (m : Fin (N - 1)) (i : Fin N) :
    Equiv.Perm (UEState N K) where
  toFun s :=
    if s.a m && s.c i then { s with d := (modAddPerm K (inst.demand i))⁻¹ s.d } else s
  invFun s :=
    if s.a m && s.c i then { s with d := modAddPerm K (inst.demand i) s.d } else s
  left_inv s := by
    by_cases h : (s.a m && s.c i) = true <;> simp [h]
  right_inv s := by
    by_cases h : (s.a m && s.c i) = true <;> simp [h]

/-- Composition of all $N$ controlled demand-subtraction gates for step `m`. -/
def ueRecoverDemandPerm {N K : ℕ} (inst : CVRPInstance N) (m : Fin (N - 1)) :
    Equiv.Perm (UEState N K) :=
  ((List.finRange N).map (ueRecoverDemandGate inst m)).prod

/-- Step 3b of $U_E$ at time step 2 (`t = 1` in 0-indexing, `m = 0`): Toffoli gate with controls
$(x_{1,i}, a_2)$ and target $c_i$ (`main.tex:671-674`). -/
def ueRecoverCustStep2Perm {N K : ℕ} (hN : 2 < N) : Equiv.Perm (UEState N K) where
  toFun s :=
    { s with c := fun i ↦ s.c i ^^ (s.x ⟨0, by omega⟩ i && s.a ⟨0, by omega⟩) }
  invFun s :=
    { s with c := fun i ↦ s.c i ^^ (s.x ⟨0, by omega⟩ i && s.a ⟨0, by omega⟩) }
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

/-- Step 3b of $U_E$ at time steps $3 \dots N-1$ (`t = k + 2` in 0-indexing, `k : Fin (N - 3)`):
for each customer `i`, Toffoli on controls $(c_i, a_t)$ targeting $r_{t,i}$, followed by CNOT
on control $r_{t,i}$ targeting $c_i$ (`main.tex:675-680`). -/
def ueRecoverCustStepGe3Perm {N K : ℕ} (k : Fin (N - 3)) : Equiv.Perm (UEState N K) :=
  let m : Fin (N - 1) := ⟨k.val + 1, by omega⟩
  let toffoliR : Equiv.Perm (UEState N K) :=
    { toFun := fun s ↦
        { s with r := Function.update s.r k (fun i ↦ s.r k i ^^ (s.c i && s.a m)) }
      invFun := fun s ↦
        { s with r := Function.update s.r k (fun i ↦ s.r k i ^^ (s.c i && s.a m)) }
      left_inv := fun s ↦ by ext <;> simp
      right_inv := fun s ↦ by ext <;> simp }
  let cnotC : Equiv.Perm (UEState N K) :=
    { toFun := fun s ↦ { s with c := fun i ↦ s.c i ^^ s.r k i }
      invFun := fun s ↦ { s with c := fun i ↦ s.c i ^^ s.r k i }
      left_inv := fun s ↦ by ext <;> simp
      right_inv := fun s ↦ by ext <;> simp }
  cnotC * toffoliR

/-- Step 4 of $U_E$ at time step `t`: CNOT($x_{t,i} \to c_i$) for all $i \in \mathrm{Fin}\,N$
(`main.tex:683-685`). -/
def ueLogCustPerm {N K : ℕ} (t : Fin N) : Equiv.Perm (UEState N K) where
  toFun s := { s with c := fun i ↦ s.c i ^^ s.x t i }
  invFun s := { s with c := fun i ↦ s.c i ^^ s.x t i }
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

/-- Complete reversible permutation for a single time step `t : Fin N` of $U_E$
(`main.tex:539-693`). -/
def ueStepPerm {N K : ℕ} (inst : CVRPInstance N) (t : Fin N) : Equiv.Perm (UEState N K) :=
  let p1 := ueLogDemandPerm inst t
  let p2 :=
    if ht : 0 < t.val then ueEncodeCondPerm inst ⟨t.val - 1, by omega⟩ else 1
  let p3 :=
    if ht : 0 < t.val ∧ t.val + 1 < N then
      let m : Fin (N - 1) := ⟨t.val - 1, by omega⟩
      let recC :=
        if ht1 : t.val = 1 then
          ueRecoverCustStep2Perm (by omega)
        else
          ueRecoverCustStepGe3Perm ⟨t.val - 2, by omega⟩
      recC * ueRecoverDemandPerm inst m
    else 1
  let p4 :=
    if t.val + 1 < N then ueLogCustPerm t else 1
  p4 * p3 * p2 * p1

/-- Prefix composition of the first `k` time steps (`k ≤ N`) of $U_E$. -/
def uePrefixPerm {N K : ℕ} (inst : CVRPInstance N) :
    ∀ k : ℕ, k ≤ N → Equiv.Perm (UEState N K)
  | 0, _ => 1
  | k + 1, hk => ueStepPerm inst ⟨k, by omega⟩ * uePrefixPerm inst k (by omega)

/-- Full reversible permutation of the condition encoding operation $U_E$ (`main.tex:530-693`). -/
def uePerm {N : ℕ} (inst : CVRPInstance N) :
    Equiv.Perm (UEState N (demandQubits inst)) :=
  uePrefixPerm inst N le_rfl

/-- Unitary matrix of the condition encoding circuit $U_E$ (`main.tex:520-526, 530-693`). -/
def ueUnitary {N : ℕ} (inst : CVRPInstance N) :
    Matrix.unitaryGroup (UEState N (demandQubits inst)) ℂ :=
  permUnitary (uePerm inst)

private lemma list_sum_map_finRange {N : ℕ} (f : Fin N → ℕ) :
    ((List.finRange N).map f).sum = ∑ i : Fin N, f i := by
  rw [Fin.sum_univ_def]

private lemma ueLogDemandPerm_apply {N K : ℕ} (inst : CVRPInstance N) (t : Fin N)
    (s : UEState N K) :
    ueLogDemandPerm inst t s =
      { s with d := modAddPerm K (∑ i : Fin N, if s.x t i then inst.demand i else 0) s.d } := by
  unfold ueLogDemandPerm
  suffices ∀ (l : List (Fin N)) (st : UEState N K),
      (l.map (ueLogDemandGate inst t)).prod st =
        { st with
          d := modAddPerm K (l.map fun i ↦ if st.x t i then inst.demand i else 0).sum st.d } by
    rw [this (List.finRange N) s, list_sum_map_finRange]
  intro l
  induction l with
  | nil =>
    intro st
    simp [modAddPerm_zero]
  | cons i is ih =>
    intro st
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.sum_cons]
    change (if st.x t i = true then
      { st with
        d := modAddPerm K (inst.demand i)
          (modAddPerm K (List.map (fun j ↦ if st.x t j = true then inst.demand j else 0) is).sum
            st.d) }
      else { st with
        d := modAddPerm K (List.map (fun j ↦ if st.x t j = true then inst.demand j else 0) is).sum
          st.d }) = _
    by_cases hx : st.x t i = true
    · simp only [hx, ↓reduceIte, modAddPerm_add, Equiv.Perm.mul_apply]
    · have hxf : st.x t i = false := Bool.eq_false_iff.mpr hx
      simp [hxf]

private lemma ueRecoverDemandPerm_apply {N K : ℕ} (inst : CVRPInstance N) (m : Fin (N - 1))
    (s : UEState N K) :
    ueRecoverDemandPerm inst m s =
      if s.a m then
        { s with d := (modAddPerm K (∑ i : Fin N, if s.c i then inst.demand i else 0))⁻¹ s.d }
      else s := by
  unfold ueRecoverDemandPerm
  suffices ∀ (l : List (Fin N)) (st : UEState N K),
      (l.map (ueRecoverDemandGate inst m)).prod st =
        if st.a m then
          { st with
            d := (modAddPerm K (l.map fun i ↦ if st.c i then inst.demand i else 0).sum)⁻¹ st.d }
        else st by
    rw [this (List.finRange N) s, list_sum_map_finRange]
  intro l
  induction l with
  | nil =>
    intro st
    by_cases ha : st.a m = true <;> simp [ha, modAddPerm_zero]
  | cons i is ih =>
    intro st
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih, List.sum_cons]
    by_cases ha : st.a m = true
    · simp only [ha, ↓reduceIte]
      change (if (st.a m && st.c i) = true then
        { st with
          d := (modAddPerm K (inst.demand i))⁻¹
            ((modAddPerm K (List.map (fun j ↦ if st.c j = true then inst.demand j else 0) is).sum)⁻¹
              st.d) }
        else { st with
          d := (modAddPerm K
            (List.map (fun j ↦ if st.c j = true then inst.demand j else 0) is).sum)⁻¹ st.d }) = _
      by_cases hc : st.c i = true
      · simp only [ha, hc, Bool.and_self, ↓reduceIte]
        congr 1
        have hcomm : (modAddPerm K (inst.demand i))⁻¹ *
            (modAddPerm K (List.map (fun j ↦ if st.c j = true then inst.demand j else 0) is).sum)⁻¹
            = (modAddPerm K (inst.demand i +
              (List.map (fun j ↦ if st.c j = true then inst.demand j else 0) is).sum))⁻¹ := by
          rw [modAddPerm_add, modAddPerm_comm, mul_inv_rev]
        exact congrArg (fun p : Equiv.Perm (Fin (2 ^ K)) ↦ p st.d) hcomm
      · have hcf : st.c i = false := Bool.eq_false_iff.mpr hc
        simp only [ha, hcf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, zero_add]
    · have haf : st.a m = false := Bool.eq_false_iff.mpr ha
      simp only [haf, Bool.false_eq_true, ↓reduceIte]
      change (if (st.a m && st.c i) = true then _ else st) = st
      simp [haf]

private lemma ueRecoverCustStep2Perm_apply {N K : ℕ} (hN : 2 < N) (s : UEState N K) :
    ueRecoverCustStep2Perm hN s =
      { s with c := fun i ↦ s.c i ^^ (s.x ⟨0, by omega⟩ i && s.a ⟨0, by omega⟩) } := rfl

private lemma ueRecoverCustStepGe3Perm_apply {N K : ℕ} (k : Fin (N - 3)) (s : UEState N K) :
    let m : Fin (N - 1) := ⟨k.val + 1, by omega⟩
    let r' := Function.update s.r k (fun i ↦ s.r k i ^^ (s.c i && s.a m))
    ueRecoverCustStepGe3Perm k s =
      { s with c := fun i ↦ s.c i ^^ r' k i, r := r' } := rfl

private lemma ueLogCustPerm_apply {N K : ℕ} (t : Fin N) (s : UEState N K) :
    ueLogCustPerm t s = { s with c := fun i ↦ s.c i ^^ s.x t i } := rfl

private lemma uePrefixPerm_succ {N K : ℕ} (inst : CVRPInstance N) (k : ℕ) (hk : k + 1 ≤ N) :
    uePrefixPerm (K := K) inst (k + 1) hk =
      ueStepPerm inst ⟨k, by omega⟩ * uePrefixPerm (K := K) inst k (by omega) := rfl

private lemma ueStepPerm_apply {N K : ℕ} (inst : CVRPInstance N) (t : Fin N) (u : UEState N K) :
    ueStepPerm inst t u =
      ((if t.val + 1 < N then ueLogCustPerm t else (1 : Equiv.Perm (UEState N K))) :
          Equiv.Perm (UEState N K))
        (((if ht : 0 < t.val ∧ t.val + 1 < N then
            (if ht1 : t.val = 1 then ueRecoverCustStep2Perm (by omega)
              else ueRecoverCustStepGe3Perm ⟨t.val - 2, by omega⟩) *
              ueRecoverDemandPerm inst ⟨t.val - 1, by omega⟩
          else 1) : Equiv.Perm (UEState N K))
          (((if ht : 0 < t.val then ueEncodeCondPerm inst ⟨t.val - 1, by omega⟩ else 1) :
              Equiv.Perm (UEState N K))
            (ueLogDemandPerm inst t u))) := rfl

private lemma uePrefixPerm_lockstep {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∀ k (hk : k ≤ N),
      let u := uePrefixPerm (K := demandQubits inst) inst k hk
        (ueZeroAncilla (K := demandQubits inst) x y)
      let st := alg2Prefix inst x y k hk
      u.x = x ∧ u.y = y ∧ u.a = st.condReg ∧
      (k < N →
        u.d.val = st.demandReg ∧
        u.c = st.custReg ∧
        (∀ rIdx : Fin (N - 3), k ≤ rIdx.val + 2 → u.r rIdx = fun _ ↦ false)) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨rfl, rfl, ?_, fun _ ↦ ⟨?_, ?_, fun _ _ ↦ rfl⟩⟩
    · rw [alg2Prefix_zero, alg2Init_condReg]; rfl
    · rw [alg2Prefix_zero, alg2Init_demandReg]; rfl
    · rw [alg2Prefix_zero, alg2Init_custReg]; rfl
  | succ k ih =>
    obtain ⟨hux, huy, hua, humid⟩ := ih (by omega)
    obtain ⟨hud, huc, hur⟩ := humid (by omega)
    have halg_prev := alg2Prefix_register_invariant hN inst hx y k (by omega)
    obtain ⟨hseen, hsum_prev, _, hcond0, hcust1⟩ := halg_prev
    set K := demandQubits inst
    set u : UEState N K :=
      uePrefixPerm (K := K) inst k (by omega) (ueZeroAncilla (K := K) x y)
    set st := alg2Prefix inst x y k (by omega)
    set d₁ := alg2LoggedDemand inst x st ⟨k, by omega⟩
    have hd₁_lt : d₁ < 2 ^ K :=
      (conditionEncode_demand_bounds hN inst hx y ⟨k, by omega⟩).2.2
    have hQ_lt : inst.capacity < 2 ^ K := by
      have hcap := capacity_add_maxDemand_lt_two_pow inst
      change inst.capacity + maxDemand inst < 2 ^ K at hcap
      omega
    -- Step 1: log satisfied demand into register d
    have hu1 : ueLogDemandPerm inst ⟨k, by omega⟩ u =
        { u with d := ⟨d₁, hd₁_lt⟩ } := by
      rw [ueLogDemandPerm_apply, hux]
      congr 1
      ext
      rw [modAddPerm_apply, hud, ← alg2LoggedDemand_eq]
      exact Nat.mod_eq_of_lt hd₁_lt
    set u1 := ueLogDemandPerm inst ⟨k, by omega⟩ u
    have hu1_x : u1.x = x := by rw [hu1]; exact hux
    have hu1_y : u1.y = y := by rw [hu1]; exact huy
    have hu1_a : u1.a = st.condReg := by rw [hu1]; exact hua
    have hu1_d : u1.d = ⟨d₁, hd₁_lt⟩ := by rw [hu1]
    have hu1_c : u1.c = st.custReg := by rw [hu1]; exact huc
    have hu1_r : ∀ rIdx : Fin (N - 3), k ≤ rIdx.val + 2 → u1.r rIdx = fun _ ↦ false := by
      rw [hu1]; exact hur
    -- Step 2: encode condition bit a_k (if 0 < k)
    let p2 : Equiv.Perm (UEState N K) :=
      if ht : 0 < k then ueEncodeCondPerm inst ⟨k - 1, by omega⟩ else 1
    let a₁ := (alg2Step inst x y ⟨k, by omega⟩ st).condReg
    have ha₁_eq : a₁ =
        if ht : 0 < k then
          let m : Fin (N - 1) := ⟨k - 1, by omega⟩
          Function.update st.condReg m
            (st.condReg m || (decide (inst.capacity < d₁ ∧ y m = false) || y m))
        else st.condReg :=
      alg2Step_condReg inst x y ⟨k, by omega⟩ st
    have hu2 : p2 u1 = { u1 with a := a₁ } := by
      rw [ha₁_eq]
      by_cases hpos : 0 < k
      · dsimp only [p2]
        simp only [hpos, ↓reduceDIte]
        set m : Fin (N - 1) := ⟨k - 1, by omega⟩
        have ha0 : st.condReg m = false := hcond0 m (by simp [m]; omega)
        dsimp only [ueEncodeCondPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
        rw [hu1_a, hu1_y, hu1_d]
        by_cases hy : y m = false
        · simp only [hy, ↓reduceIte, Function.update_self, Function.update_idem]
          congr 1
          funext m'
          by_cases hm' : m' = m
          · subst hm'
            simp only [Function.update_self, ha0, Bool.false_or]
            have hcmp := gtComparatorPerm_apply hQ_lt (natToBits K d₁) (false ^^ false)
            rw [bitsToNat_natToBits hd₁_lt] at hcmp
            rw [hcmp]
            simp
          · simp [Function.update_of_ne hm']
        · have hyt : y m = true := Bool.eq_true_of_not_eq_false hy
          simp only [hyt, Bool.true_eq_false, ↓reduceIte]
          congr 1
          funext m'
          by_cases hm' : m' = m
          · subst hm'
            simp [ha0]
          · simp [Function.update_of_ne hm']
      · dsimp only [p2]
        simp only [hpos, ↓reduceDIte, Equiv.Perm.one_apply]
        ext <;> simp [hu1_a]
    set u2 := p2 u1
    let p3 : Equiv.Perm (UEState N K) :=
      if ht : 0 < k ∧ k + 1 < N then
        (if ht1 : k = 1 then ueRecoverCustStep2Perm (by omega)
          else ueRecoverCustStepGe3Perm ⟨k - 2, by omega⟩) *
          ueRecoverDemandPerm inst ⟨k - 1, by omega⟩
      else 1
    let p4 : Equiv.Perm (UEState N K) :=
      if k + 1 < N then ueLogCustPerm ⟨k, by omega⟩ else 1
    have hstep_eq : ueStepPerm inst ⟨k, by omega⟩ u = p4 (p3 u2) :=
      ueStepPerm_apply inst ⟨k, by omega⟩ u
    have hp3_xya : ∀ (s : UEState N K),
        (p3 s).x = s.x ∧ (p3 s).y = s.y ∧ (p3 s).a = s.a := by
      intro s
      dsimp only [p3]
      by_cases hboth : 0 < k ∧ k + 1 < N
      · simp only [hboth, and_self, ↓reduceDIte, Equiv.Perm.mul_apply]
        set s' := ueRecoverDemandPerm inst ⟨k - 1, by omega⟩ s
        have hrecD : s'.x = s.x ∧ s'.y = s.y ∧ s'.a = s.a := by
          dsimp only [s']
          rw [ueRecoverDemandPerm_apply]
          by_cases ha : s.a ⟨k - 1, by omega⟩ = true <;> simp [ha]
        by_cases hk1 : k = 1
        · simp only [hk1, ↓reduceDIte]
          rw [ueRecoverCustStep2Perm_apply]
          exact hrecD
        · simp only [hk1, ↓reduceDIte]
          rw [ueRecoverCustStepGe3Perm_apply]
          exact hrecD
      · simp [hboth]
    have hp4_xya : ∀ (s : UEState N K),
        (p4 s).x = s.x ∧ (p4 s).y = s.y ∧ (p4 s).a = s.a := by
      intro s
      dsimp only [p4]
      by_cases hlt : k + 1 < N
      · simp only [hlt, ↓reduceIte]
        rw [ueLogCustPerm_apply]
        exact ⟨rfl, rfl, rfl⟩
      · simp [hlt]
    dsimp only
    rw [uePrefixPerm_succ, Equiv.Perm.mul_apply, alg2Prefix_succ]
    have hstep_u : ueStepPerm inst ⟨k, by omega⟩
        ((uePrefixPerm (K := K) inst k (by omega)) (ueZeroAncilla (K := K) x y)) =
        p4 (p3 u2) := hstep_eq
    rw [hstep_u]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hp4_xya _).1, (hp3_xya _).1, hu2]; exact hu1_x
    · rw [(hp4_xya _).2.1, (hp3_xya _).2.1, hu2]; exact hu1_y
    · rw [(hp4_xya _).2.2, (hp3_xya _).2.2, hu2]
    · intro hlt
      have halg_step := alg2Step_demandReg_and_custReg_of_lt inst x y ⟨k, by omega⟩ hlt st
      dsimp only [p4, p3]
      simp only [hlt, ↓reduceIte]
      by_cases hpos : 0 < k
      · have hboth : 0 < k ∧ k + 1 < N := ⟨hpos, hlt⟩
        set m : Fin (N - 1) := ⟨k - 1, by omega⟩
        simp only [hboth, and_self, ↓reduceDIte, Equiv.Perm.mul_apply]
        have hu3a : ueRecoverDemandPerm inst m u2 =
            { u2 with
              d := ⟨if a₁ m then d₁ - ∑ i : Fin N, if st.custReg i then inst.demand i else 0
                    else d₁, by by_cases h : a₁ m = true <;> simp [h] <;> omega⟩ } := by
          rw [ueRecoverDemandPerm_apply, hu2]
          dsimp only
          rw [hu1_c, hu1_d]
          by_cases ham : a₁ m = true
          · simp only [ham, ↓reduceIte]
            congr 1
            have hle_d1 : (∑ i : Fin N, if st.custReg i then inst.demand i else 0) ≤ d₁ := by
              rw [hsum_prev]
              dsimp only [d₁]
              rw [alg2LoggedDemand_eq]
              exact Nat.le_add_right _ _
            exact modAddPerm_inv_sub hle_d1 hd₁_lt
          · simp [ham]
        set u3a := ueRecoverDemandPerm inst m u2
        have hu3b :
            ((if ht1 : k = 1 then ueRecoverCustStep2Perm (by omega)
              else ueRecoverCustStepGe3Perm ⟨k - 2, by omega⟩) u3a).d = u3a.d ∧
            ((if ht1 : k = 1 then ueRecoverCustStep2Perm (by omega)
              else ueRecoverCustStepGe3Perm ⟨k - 2, by omega⟩) u3a).c =
              (if a₁ m then fun _ ↦ false else st.custReg) ∧
            (∀ rIdx : Fin (N - 3), k + 1 ≤ rIdx.val + 2 →
              ((if ht1 : k = 1 then ueRecoverCustStep2Perm (by omega)
                else ueRecoverCustStepGe3Perm ⟨k - 2, by omega⟩) u3a).r rIdx = fun _ ↦ false) := by
          have hu3a_x : u3a.x = x := by rw [hu3a, hu2]; exact hu1_x
          have hu3a_a : u3a.a = a₁ := by rw [hu3a, hu2]
          have hu3a_c : u3a.c = st.custReg := by rw [hu3a, hu2]; exact hu1_c
          have hu3a_r : ∀ rIdx : Fin (N - 3), k ≤ rIdx.val + 2 → u3a.r rIdx = fun _ ↦ false := by
            rw [hu3a, hu2]; exact hu1_r
          by_cases hk1 : k = 1
          · simp only [hk1, ↓reduceDIte]
            rw [ueRecoverCustStep2Perm_apply]
            refine ⟨rfl, ?_, fun rIdx hr ↦ hu3a_r rIdx (by omega)⟩
            have hc1 : st.custReg = x ⟨0, hN⟩ := hcust1 hk1
            have hm0 : (⟨0, by omega⟩ : Fin (N - 1)) = m := by ext; simp [m, hk1]
            rw [hu3a_x, hu3a_a, hu3a_c, hm0, hc1]
            funext i
            cases ham : a₁ m <;> cases hx0 : x ⟨0, hN⟩ i <;> simp [hx0]
          · simp only [hk1, ↓reduceDIte]
            rw [ueRecoverCustStepGe3Perm_apply]
            have hm_eq : (⟨k - 2 + 1, by omega⟩ : Fin (N - 1)) = m := by ext; simp [m]; omega
            have hrk : u3a.r ⟨k - 2, by omega⟩ = fun _ ↦ false :=
              hu3a_r ⟨k - 2, by omega⟩ (by simp; omega)
            refine ⟨rfl, ?_, ?_⟩
            · funext i
              dsimp only
              rw [Function.update_self, hrk, hu3a_c, hu3a_a, hm_eq]
              cases ham : a₁ m <;> cases hc : st.custReg i <;> simp [hc]
            · intro rIdx hr
              dsimp only
              have hne : rIdx ≠ ⟨k - 2, by omega⟩ := by
                intro h; have : rIdx.val = k - 2 := congrArg Fin.val h; omega
              rw [Function.update_of_ne hne]
              exact hu3a_r rIdx (by omega)
        have hj_fresh_c : ∀ i : Fin N, x ⟨k, by omega⟩ i = true → st.custReg i = false := by
          intro i hxi
          cases hv : st.custReg i with
          | false => rfl
          | true =>
            obtain ⟨s, hs, hxs⟩ := hseen i hv
            have h1 := (permOfMatrix_spec hx s i).mp hxs
            have h2 := (permOfMatrix_spec hx ⟨k, by omega⟩ i).mp hxi
            have hsEq := (permOfMatrix x hx).injective (h1.trans h2.symm)
            have : s.val = k := congrArg Fin.val hsEq
            omega
        have hu3_x : ((if ht1 : k = 1 then ueRecoverCustStep2Perm (by omega)
            else ueRecoverCustStepGe3Perm ⟨k - 2, by omega⟩) u3a).x = x := by
          have h := (hp3_xya u2).1
          dsimp only [p3] at h
          simp only [hboth, and_self, ↓reduceDIte, Equiv.Perm.mul_apply] at h
          rw [h, hu2]; exact hu1_x
        rw [halg_step.1, halg_step.2, ueLogCustPerm_apply]
        simp only [hpos, ↓reduceDIte]
        refine ⟨?_, ?_, hu3b.2.2⟩
        · rw [hu3b.1, hu3a]
        · rw [hu3b.2.1, hu3_x]
          funext i
          by_cases ham : a₁ m = true <;> by_cases hxi : x ⟨k, by omega⟩ i = true
          · simp [ham, hxi, m, a₁]
          · simp [ham, hxi, m, a₁]
          · have hcf : st.custReg i = false := hj_fresh_c i hxi
            simp [ham, hxi, hcf, m, a₁]
          · have hxf : x ⟨k, by omega⟩ i = false := Bool.eq_false_iff.mpr hxi
            simp [ham, hxf, m, a₁]
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [halg_step.1, halg_step.2]
        simp only [Nat.lt_irrefl, false_and, ↓reduceDIte, Equiv.Perm.one_apply, ueLogCustPerm_apply]
        refine ⟨?_, ?_, fun rIdx hr ↦ by rw [hu2]; exact hu1_r rIdx (by omega)⟩
        · rw [hu2]; exact congrArg Fin.val hu1_d
        · rw [hu2, hu1_c, hu1_x]
          funext i
          have hst0 : st.custReg i = false := by
            change (alg2Prefix inst x y 0 (Nat.zero_le N)).custReg i = false
            rw [alg2Prefix_zero, alg2Init_custReg]
          rw [hst0]
          cases x ⟨0, hN⟩ i <;> simp

/-- Main correctness theorem for the condition encoding unitary $U_E$ (`main.tex:520-522, 530-693`):
on any feasible basis state $|x, y, 0_a, 0_d, 0_c, 0_r\rangle$ ($x \in F_x$), $U_E$ leaves
$(x, y)$ unchanged and writes the exact condition vector `conditionEncode inst x y` into
register $a$. -/
theorem uePerm_correct {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    let out := uePerm inst (ueZeroAncilla x y)
    out.x = x ∧ out.y = y ∧ out.a = conditionEncode inst x y := by
  have hlock := uePrefixPerm_lockstep hN inst hx y N le_rfl
  rw [conditionEncode_eq_alg2Prefix_condReg]
  exact ⟨hlock.1, hlock.2.1, hlock.2.2.1⟩

/-- Unitary ket action of $U_E$ on feasible computational basis states (`main.tex:520-522`). -/
theorem ueUnitary_eval_ket_feasible {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    ∃ s : UEState N (demandQubits inst),
      s.x = x ∧ s.y = y ∧ s.a = conditionEncode inst x y ∧
      unitaryEquiv (ueUnitary inst) (ket (ueZeroAncilla x y)) = ket s := by
  refine ⟨uePerm inst (ueZeroAncilla x y), ?_, ?_, ?_, permUnitary_eval_ket _ _⟩
  · exact (uePerm_correct hN inst hx y).1
  · exact (uePerm_correct hN inst hx y).2.1
  · exact (uePerm_correct hN inst hx y).2.2

/-- Diagonal cost Hamiltonian $H_{\mathcal{C}}$ on the 6-register space `UEState`, depending
exclusively on registers $x$ and $a$ via `reformulatedCost` (`main.tex:518-519`). -/
def costHamiltonianUE {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) :
    Matrix (UEState N (demandQubits inst)) (UEState N (demandQubits inst)) ℂ :=
  Matrix.diagonal fun s ↦ (reformulatedCost hN inst s.x s.a : ℂ)

theorem costHamiltonianUE_isHermitian {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) :
    (costHamiltonianUE hN inst).IsHermitian := by
  ext r c
  simp only [Matrix.conjTranspose_apply, costHamiltonianUE, Matrix.diagonal_apply]
  by_cases h : c = r
  · subst h; simp
  · have h' : r ≠ c := Ne.symm h
    simp [h, h']

private lemma exp_costHamiltonianUE_eq_diagonal {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    (γ : ℝ) :
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • costHamiltonianUE hN inst) =
      Matrix.diagonal fun s : UEState N (demandQubits inst) ↦
        Complex.exp (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ)) := by
  have hsmul : (-Complex.I * (γ : ℂ)) • costHamiltonianUE hN inst =
      Matrix.diagonal (fun s : UEState N (demandQubits inst) ↦
        -Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ)) := by
    ext r c
    unfold costHamiltonianUE
    by_cases h : r = c <;> simp [h]
  rw [hsmul, Matrix.exp_diagonal]
  ext r c
  by_cases h : r = c
  · subst h
    simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  · simp [h]

/-- Diagonal phase unitary $e^{-i\gamma H_{\mathcal{C}}}$ (`main.tex:525`). -/
noncomputable def costPhaseUnitaryUE {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (γ : ℝ) :
    Matrix.unitaryGroup (UEState N (demandQubits inst)) ℂ :=
  ⟨NormedSpace.exp ((-Complex.I * (γ : ℂ)) • costHamiltonianUE hN inst), by
    rw [Matrix.mem_unitaryGroup_iff', exp_costHamiltonianUE_eq_diagonal hN inst γ]
    ext r c
    change ((Matrix.diagonal fun s : UEState N (demandQubits inst) ↦
        Complex.exp (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ)))ᴴ *
      Matrix.diagonal fun s : UEState N (demandQubits inst) ↦
        Complex.exp (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ))) r c =
      (1 : Matrix _ _ ℂ) r c
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : r = c
    · subst h
      simp only [↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj,
        ← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst r.x r.a : ℂ)) +
          -Complex.I * (γ : ℂ) * (reformulatedCost hN inst r.x r.a : ℂ) = 0 := by
        simp [Complex.conj_ofReal]
      rw [h0, Complex.exp_zero]
    · simp [h]⟩

theorem costPhaseUnitaryUE_eq_diagonal {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (γ : ℝ) :
    (costPhaseUnitaryUE hN inst γ :
        Matrix (UEState N (demandQubits inst)) (UEState N (demandQubits inst)) ℂ) =
      Matrix.diagonal fun s : UEState N (demandQubits inst) ↦
        Complex.exp (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ)) :=
  exp_costHamiltonianUE_eq_diagonal hN inst γ

/-- Conjugated phase separation unitary
$U_P(\gamma) := U_E^\dagger e^{-i\gamma H_{\mathcal{C}}} U_E$ (`main.tex:525`). -/
noncomputable def phaseSepUE {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N) (γ : ℝ) :
    Matrix.unitaryGroup (UEState N (demandQubits inst)) ℂ :=
  (ueUnitary inst)⁻¹ * costPhaseUnitaryUE hN inst γ * ueUnitary inst

/-- Main phase-separation theorem (`main.tex:246, 525`):
for every feasible encoding $(x, y) \in F$ with zeroed ancillas,
$U_P(\gamma)|x, y, 0\rangle = e^{-i\gamma C(x, y)}|x, y, 0\rangle$,
computing the exact CVRP distance phase and uncomputing all ancillas $(a, d, c, r)$ back to $0$. -/
theorem phaseSepUE_eval_ket_feasible {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) (γ : ℝ) :
    unitaryEquiv (phaseSepUE hN inst γ) (ket (ueZeroAncilla x y)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (encodingCost hN inst (x, y) : ℂ)) •
        ket (ueZeroAncilla x y) := by
  unfold phaseSepUE
  rw [unitaryEquiv_mul, unitaryEquiv_mul, ueUnitary, permUnitary_eval_ket]
  set s := uePerm inst (ueZeroAncilla x y)
  have hdiag : unitaryEquiv (costPhaseUnitaryUE hN inst γ) (ket s) =
      Complex.exp (-Complex.I * (γ : ℂ) * (reformulatedCost hN inst s.x s.a : ℂ)) • ket s := by
    ext r
    rw [unitaryEquiv_apply, costPhaseUnitaryUE_eq_diagonal, Matrix.mulVec_diagonal]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
    by_cases h : r = s <;> simp [h]
  rw [hdiag, map_smul, ← permUnitary_inv, permUnitary_eval_ket]
  have hback : (uePerm inst)⁻¹ s = ueZeroAncilla x y := by
    rw [Equiv.Perm.inv_def]
    exact (uePerm inst).symm_apply_apply _
  rw [hback]
  have hcorr := uePerm_correct hN inst hx y
  rw [hcorr.1, hcorr.2.2, reformulatedCost_eq_encodingCost hN inst hx y]

/-- Exact energy expectation of the conjugated Hamiltonian $U_E^\dagger H_{\mathcal{C}} U_E$
on a feasible basis state (`main.tex:645`):
$\langle x, y, 0 | U_E^\dagger H_{\mathcal{C}} U_E | x, y, 0 \rangle = C(x, y)$. -/
theorem conjugatedCostHamiltonian_diag_feasible {N : ℕ} (hN : 0 < N) (inst : CVRPInstance N)
    {x : PermBits N} (hx : IsPermMatrix x) (y : DecisionBits N) :
    let U : Matrix (UEState N (demandQubits inst)) (UEState N (demandQubits inst)) ℂ :=
      (ueUnitary inst : Matrix (UEState N (demandQubits inst)) (UEState N (demandQubits inst)) ℂ)
    (Uᴴ * costHamiltonianUE hN inst * U) (ueZeroAncilla x y) (ueZeroAncilla x y) =
      (encodingCost hN inst (x, y) : ℂ) := by
  intro U
  set z₀ : UEState N (demandQubits inst) := ueZeroAncilla x y
  set s : UEState N (demandQubits inst) := uePerm inst z₀
  have hmul : (Uᴴ * costHamiltonianUE hN inst * U) z₀ z₀ =
      ∑ u, ∑ v, Uᴴ z₀ u * costHamiltonianUE hN inst u v * U v z₀ := by
    rw [Finset.sum_comm]
    simp [Matrix.mul_apply, Finset.sum_mul]
  rw [hmul]
  have hinner : ∀ u, (∑ v, Uᴴ z₀ u * costHamiltonianUE hN inst u v * U v z₀) =
      if u = s then (reformulatedCost hN inst s.x s.a : ℂ) else 0 := by
    intro u
    have hcongr : (∑ v, Uᴴ z₀ u * costHamiltonianUE hN inst u v * U v z₀) =
        ∑ v, if v = s then Uᴴ z₀ u * costHamiltonianUE hN inst u s else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv : U v z₀ = if v = s then 1 else 0 := permUnitary_apply (uePerm inst) v z₀
      rw [hv]
      by_cases hvs : v = s
      · subst hvs; simp
      · simp [hvs]
    rw [hcongr]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      costHamiltonianUE, Matrix.diagonal_apply]
    have hu : U u z₀ = if u = s then 1 else 0 := permUnitary_apply (uePerm inst) u z₀
    rw [hu]
    by_cases hus : u = s
    · subst hus; simp
    · simp [hus]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcorr := uePerm_correct hN inst hx y
  rw [hcorr.1, hcorr.2.2, reformulatedCost_eq_encodingCost hN inst hx y]

end Papers.arxiv_2308_08785

end
