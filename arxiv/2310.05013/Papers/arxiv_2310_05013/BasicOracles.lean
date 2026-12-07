module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v3), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.GroverFramework

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basic Quantum Oracle Constructions and Circuit Semantics

Formalization of Section 3.1 of `arXiv:2310.05013v3` under standard Lean axioms, providing an
explicit gate-list circuit carrier (`OracleGate`, `evalCircuit`), earliest-available-wire
quantum circuit depth (`circuitDepth`), variable-to-ancilla `MCX` commutativity
(`IsVarToAncillaMCX`, `varToAncillaMCX_comm`, `evalCircuit_perm_of_isVarToAncillaMCX`), the
function-controlled-`NOT` gate (`funcCtrlNotGates`) and single-equation phase oracle
(`singleEqOracleCircuit`), the product-reduction polynomial (`productReductionPoly`,
`anfProductReductionPoly`), and the vanilla stack-style multi-ancilla oracle
(`vanillaStackCompute`, `vanillaStackOracle`).

## Main declarations

- **Circuit carrier, semantics, and ASAP depth**: `OracleGate`, `OracleGate.qubits`,
  `OracleGate.eval`, `OracleGate.eval_comm_of_disjoint`, `evalCircuit`, `stepWireTimes`,
  `wireTimes`, `circuitDepth`, `circuitDepth_append_disjoint_layer_le`, `IsVarToAncillaMCX`,
  `varToAncillaMCX_comm`, `evalCircuit_perm_of_isVarToAncillaMCX`.
- **Function-controlled-`NOT` and single-equation oracle**: `monomialMCXGate`, `ancillaNotGate`,
  `funcCtrlNotGates`, `funcCtrlNotGates_jointKet`, `singleEqOracleCircuit`,
  `singleEqOracleCircuit_jointKet`, `sampleEqPoly`, `sampleEqCircuit`,
  `singleEqOracleCircuit_sampleEqPoly`, `sampleEqCircuit_jointKet`.
- **Product-reduction polynomial and 4-variable BQE example**: `productReductionPoly`,
  `anfProductReductionPoly`, `evalBoolPoly_productReductionPoly_eq_zero_iff`,
  `evalBoolPoly_anfProductReductionPoly_eq_zero_iff`, `example4VarBQE`,
  `example4VarBQEExpanded`, `anfProductReductionPoly_example4VarBQE`.
- **Vanilla stack-style oracle**: `vanillaStackCompute`, `vanillaStackOracle`,
  `vanillaStackOracle_correct`, `vanillaStackOracle_depth_le`, `vanillaStackOracle_grover_pow`.

## Source correspondence

From `main.tex` and `myCircuits.tex` (`arXiv:2310.05013v3`):
- Section 3.1 (`\label{sec:basic-oracle-construction}`): `OracleGate`, `evalCircuit`,
  `circuitDepth`, `IsVarToAncillaMCX`, `funcCtrlNotGates`, `singleEqOracleCircuit`.
- Figure 5 (`\label{fig:sample-equation-circuit}`, `\qcExampleFunctionControl`): `sampleEqPoly`,
  `sampleEqCircuit`, `singleEqOracleCircuit_sampleEqPoly`, `sampleEqCircuit_depth`,
  `sampleEqCircuit_jointKet`.
- Equation (8) (`\label{eq:multiple-all-equations-into-one}`, `\qcExampleExpandAll`):
  `productReductionPoly`, `anfProductReductionPoly`,
  `evalBoolPoly_productReductionPoly_eq_zero_iff`, `example4VarBQE`, `example4VarBQEExpanded`,
  `anfProductReductionPoly_example4VarBQE`.
- Figure 6 (`\label{fig:simple-stack-all-oracle-example}`, `\qcExampleStackAll`):
  `vanillaStackCompute`, `vanillaStackOracle`, `vanillaStackCompute_three`,
  `vanillaStackOracle_correct`, `vanillaStackOracle_grover_pow`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Elementary Oracle Gate Carrier and Sequential Circuit Semantics -/

/-- Elementary multi-qubit gate (`MCX` or `MCZ`) on `q` qubits for Boolean-equation oracles. -/
inductive OracleGate (q : ℕ) : Type
  | mcx (ctrls : Finset (Fin q)) (targ : Fin q) (htarg : targ ∉ ctrls)
  | mcz (qubits : Finset (Fin q))
  deriving DecidableEq

/-- Set of qubits acted upon (as controls or target) by an `OracleGate`. -/
def OracleGate.qubits {q : ℕ} : OracleGate q → Finset (Fin q)
  | .mcx ctrls targ _ => insert targ ctrls
  | .mcz qs => qs

theorem OracleGate.qubits_def {q : ℕ} (g : OracleGate q) :
    g.qubits = match g with | .mcx ctrls targ _ => insert targ ctrls | .mcz qs => qs := by rfl

@[simp, grind =] theorem OracleGate.qubits_mcx {q : ℕ} (ctrls : Finset (Fin q)) (targ : Fin q)
    (htarg : targ ∉ ctrls) : (OracleGate.mcx ctrls targ htarg).qubits = insert targ ctrls := by
  rfl

@[simp, grind =] theorem OracleGate.qubits_mcz {q : ℕ} (qs : Finset (Fin q)) :
    (OracleGate.mcz qs).qubits = qs := by rfl

theorem OracleGate.qubits_mcx_nonempty {q : ℕ} (ctrls : Finset (Fin q)) (targ : Fin q)
    (htarg : targ ∉ ctrls) : (OracleGate.mcx ctrls targ htarg).qubits.Nonempty := by
  exact Finset.insert_nonempty targ ctrls

/-- Unitary operator on `QubitSpace q` implementing an elementary `OracleGate`. -/
noncomputable def OracleGate.eval {q : ℕ} : OracleGate q → (QubitSpace q ≃ₗᵢ[ℂ] QubitSpace q)
  | .mcx ctrls targ htarg => mcxGate q ctrls targ htarg
  | .mcz qs => mczGate q qs

theorem OracleGate.eval_def {q : ℕ} (g : OracleGate q) :
    g.eval = match g with
      | .mcx ctrls targ htarg => mcxGate q ctrls targ htarg
      | .mcz qs => mczGate q qs := by rfl

@[simp, grind =] theorem OracleGate.eval_mcx {q : ℕ} (ctrls : Finset (Fin q)) (targ : Fin q)
    (htarg : targ ∉ ctrls) :
    (OracleGate.mcx ctrls targ htarg).eval = mcxGate q ctrls targ htarg := by rfl

@[simp, grind =] theorem OracleGate.eval_mcz {q : ℕ} (qs : Finset (Fin q)) :
    (OracleGate.mcz qs).eval = mczGate q qs := by rfl

@[simp] theorem OracleGate.eval_self {q : ℕ} (g : OracleGate q) (v : QubitSpace q) :
    g.eval (g.eval v) = v := by
  cases g with
  | mcx ctrls targ htarg => exact mcxGate_self q ctrls targ htarg v
  | mcz qs => exact mczGate_self q qs v

@[simp] theorem OracleGate.eval_symm {q : ℕ} (g : OracleGate q) : g.eval.symm = g.eval := by
  apply LinearIsometryEquiv.ext
  exact fun v ↦ g.eval.symm_apply_eq.mpr (g.eval_self v).symm

private lemma mcxGate_mczGate_comm {q : ℕ} (c : Finset (Fin q)) (t : Fin q) (ht : t ∉ c)
    (qs : Finset (Fin q)) (ht_not : t ∉ qs) (v : QubitSpace q) :
    mcxGate q c t ht (mczGate q qs v) = mczGate q qs (mcxGate q c t ht v) := by
  ext x; simp only [mcxGate_apply, mczGate_apply]
  have hcond : (∀ i ∈ qs, (if ∀ d ∈ c, x d = true then bitFlip t x else x) i = true) ↔
      (∀ i ∈ qs, x i = true) :=
    forall₂_congr fun i hi ↦ by
      have hne : i ≠ t := fun h ↦ ht_not (h ▸ hi)
      split_ifs <;> simp [bitFlip_ne x hne]
  simp only [hcond]

/-- Any two `OracleGate`s acting on disjoint qubit sets commute. -/
theorem OracleGate.eval_comm_of_disjoint {q : ℕ} {g₁ g₂ : OracleGate q}
    (hdisj : Disjoint g₁.qubits g₂.qubits) (v : QubitSpace q) :
    g₁.eval (g₂.eval v) = g₂.eval (g₁.eval v) := by
  cases g₁ with
  | mcx c₁ t₁ ht₁ =>
    cases g₂ with
    | mcx c₂ t₂ ht₂ =>
      simp only [qubits_mcx] at hdisj
      exact mcxGate_comm c₁ t₁ ht₁ c₂ t₂ ht₂
        (fun hc ↦ Finset.disjoint_left.mp hdisj (Finset.mem_insert_self t₁ c₁)
          (Finset.mem_insert_of_mem hc))
        (fun hc ↦ Finset.disjoint_right.mp hdisj (Finset.mem_insert_self t₂ c₂)
          (Finset.mem_insert_of_mem hc)) v
    | mcz qs₂ =>
      simp only [qubits_mcx, qubits_mcz] at hdisj
      exact mcxGate_mczGate_comm c₁ t₁ ht₁ qs₂
        (fun h ↦ Finset.disjoint_left.mp hdisj (Finset.mem_insert_self t₁ c₁) h) v
  | mcz qs₁ =>
    cases g₂ with
    | mcx c₂ t₂ ht₂ =>
      simp only [qubits_mcz, qubits_mcx] at hdisj
      exact (mcxGate_mczGate_comm c₂ t₂ ht₂ qs₁
        (fun h ↦ Finset.disjoint_right.mp hdisj (Finset.mem_insert_self t₂ c₂) h) v).symm
    | mcz qs₂ => ext x; simp only [eval_mcz, mczGate_apply]; split_ifs <;> simp

/-- Left-to-right sequential execution of a quantum circuit `List (OracleGate q)`.
Since `(U₁.trans U₂) v = U₂ (U₁ v)`, `g :: gs` applies `g` first and then `gs`. -/
noncomputable def evalCircuit {q : ℕ} :
    List (OracleGate q) → (QubitSpace q ≃ₗᵢ[ℂ] QubitSpace q)
  | [] => LinearIsometryEquiv.refl ℂ (QubitSpace q)
  | g :: gs => g.eval.trans (evalCircuit gs)

theorem evalCircuit_def {q : ℕ} (gs : List (OracleGate q)) :
    evalCircuit gs = match gs with
      | [] => LinearIsometryEquiv.refl ℂ (QubitSpace q)
      | g :: gs' => g.eval.trans (evalCircuit gs') := by cases gs <;> rfl

@[simp, grind =] theorem evalCircuit_nil {q : ℕ} :
    evalCircuit ([] : List (OracleGate q)) = LinearIsometryEquiv.refl ℂ (QubitSpace q) := by rfl

@[simp] theorem evalCircuit_cons {q : ℕ} (g : OracleGate q) (gs : List (OracleGate q)) :
    evalCircuit (g :: gs) = g.eval.trans (evalCircuit gs) := by rfl

@[grind =] theorem evalCircuit_cons_apply {q : ℕ} (g : OracleGate q) (gs : List (OracleGate q))
    (v : QubitSpace q) : evalCircuit (g :: gs) v = evalCircuit gs (g.eval v) := by rfl

theorem evalCircuit_singleton {q : ℕ} (g : OracleGate q) : evalCircuit [g] = g.eval := by
  ext v x; rfl

@[simp] theorem evalCircuit_append {q : ℕ} (c₁ c₂ : List (OracleGate q)) :
    evalCircuit (c₁ ++ c₂) = (evalCircuit c₁).trans (evalCircuit c₂) := by
  induction c₁ with
  | nil => ext v x; rfl
  | cons g gs ih => ext v x; simp [ih]

@[grind =] theorem evalCircuit_append_apply {q : ℕ} (c₁ c₂ : List (OracleGate q))
    (v : QubitSpace q) : evalCircuit (c₁ ++ c₂) v = evalCircuit c₂ (evalCircuit c₁ v) := by
  rw [evalCircuit_append, LinearIsometryEquiv.trans_apply]

theorem evalCircuit_append_reverse_apply {q : ℕ} (c : List (OracleGate q)) (v : QubitSpace q) :
    evalCircuit (c ++ c.reverse) v = v := by
  induction c generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [List.cons_append, evalCircuit_cons_apply, List.reverse_cons, ← List.append_assoc,
      evalCircuit_append_apply, ih, evalCircuit_singleton, g.eval_self]

@[simp] theorem evalCircuit_reverse_evalCircuit_apply {q : ℕ} (c : List (OracleGate q))
    (v : QubitSpace q) : evalCircuit c.reverse (evalCircuit c v) = v := by
  rw [← evalCircuit_append_apply, evalCircuit_append_reverse_apply]

@[simp] theorem evalCircuit_trans_reverse {q : ℕ} (c : List (OracleGate q)) :
    (evalCircuit c).trans (evalCircuit c.reverse) =
      LinearIsometryEquiv.refl ℂ (QubitSpace q) := by
  exact LinearIsometryEquiv.ext (evalCircuit_reverse_evalCircuit_apply c)

theorem evalCircuit_append_reverse {q : ℕ} (c : List (OracleGate q)) :
    evalCircuit (c ++ c.reverse) = LinearIsometryEquiv.refl ℂ (QubitSpace q) := by
  rw [evalCircuit_append, evalCircuit_trans_reverse]

theorem evalCircuit_reverse_append_apply {q : ℕ} (c : List (OracleGate q)) (v : QubitSpace q) :
    evalCircuit (c.reverse ++ c) v = v := by
  simpa using evalCircuit_append_reverse_apply c.reverse v

@[simp] theorem evalCircuit_evalCircuit_reverse_apply {q : ℕ} (c : List (OracleGate q))
    (v : QubitSpace q) : evalCircuit c (evalCircuit c.reverse v) = v := by
  rw [← evalCircuit_append_apply, evalCircuit_reverse_append_apply]

@[simp] theorem evalCircuit_symm {q : ℕ} (c : List (OracleGate q)) :
    (evalCircuit c).symm = evalCircuit c.reverse := by
  apply LinearIsometryEquiv.ext; intro v
  rw [LinearIsometryEquiv.symm_apply_eq, evalCircuit_evalCircuit_reverse_apply]

/-! ### ASAP Quantum Circuit Depth -/

/-- Earliest-available-wire (ASAP) profile step on `q` wires after scheduling gate `g`. -/
def stepWireTimes {q : ℕ} (t : Fin q → ℕ) (g : OracleGate q) : Fin q → ℕ :=
  fun i ↦ if i ∈ g.qubits then g.qubits.sup t + 1 else t i

theorem stepWireTimes_def {q : ℕ} (t : Fin q → ℕ) (g : OracleGate q) :
    stepWireTimes t g = fun i ↦ if i ∈ g.qubits then g.qubits.sup t + 1 else t i := by rfl

@[simp, grind =] theorem stepWireTimes_apply {q : ℕ} (t : Fin q → ℕ) (g : OracleGate q)
    (i : Fin q) : stepWireTimes t g i = if i ∈ g.qubits then g.qubits.sup t + 1 else t i := by rfl

theorem stepWireTimes_eq_sup'_of_nonempty {q : ℕ} (t : Fin q → ℕ) (g : OracleGate q)
    (hne : g.qubits.Nonempty) (i : Fin q) :
    stepWireTimes t g i = if i ∈ g.qubits then g.qubits.sup' hne t + 1 else t i := by
  rw [stepWireTimes_apply, Finset.sup'_eq_sup]

@[simp] theorem stepWireTimes_of_qubits_eq_empty {q : ℕ} (t : Fin q → ℕ) {g : OracleGate q}
    (hemp : g.qubits = ∅) : stepWireTimes t g = t := by ext i; simp [hemp]

/-- Per-wire completion times of a gate sequence scheduled in ASAP order from `0`. -/
def wireTimes {q : ℕ} (gs : List (OracleGate q)) : Fin q → ℕ :=
  gs.foldl stepWireTimes (fun _ ↦ 0)

theorem wireTimes_def {q : ℕ} (gs : List (OracleGate q)) :
    wireTimes gs = gs.foldl stepWireTimes (fun _ ↦ 0) := by rfl

@[simp] theorem wireTimes_nil {q : ℕ} : wireTimes ([] : List (OracleGate q)) = fun _ ↦ 0 := by rfl

@[simp] theorem wireTimes_append {q : ℕ} (gs₁ gs₂ : List (OracleGate q)) :
    wireTimes (gs₁ ++ gs₂) = gs₂.foldl stepWireTimes (wireTimes gs₁) := by
  exact List.foldl_append

/-- Standard ASAP quantum circuit depth: maximum wire completion time across all `q` wires. -/
def circuitDepth {q : ℕ} (gs : List (OracleGate q)) : ℕ :=
  Finset.univ.sup (wireTimes gs)

theorem circuitDepth_def {q : ℕ} (gs : List (OracleGate q)) :
    circuitDepth gs = Finset.univ.sup (wireTimes gs) := by rfl

theorem wireTimes_le_circuitDepth {q : ℕ} (gs : List (OracleGate q)) (i : Fin q) :
    wireTimes gs i ≤ circuitDepth gs := by
  exact Finset.le_sup (f := wireTimes gs) (Finset.mem_univ i)

@[simp] theorem circuitDepth_nil {q : ℕ} : circuitDepth ([] : List (OracleGate q)) = 0 := by
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)

@[simp] theorem circuitDepth_singleton {q : ℕ} {g : OracleGate q} (hne : g.qubits.Nonempty) :
    circuitDepth [g] = 1 := by
  rcases hne with ⟨i₀, hi₀⟩
  have hsup0 : g.qubits.sup (fun _ : Fin q ↦ (0 : ℕ)) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  rw [circuitDepth_def, wireTimes_def]; apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ ?_
    simp only [List.foldl_cons, List.foldl_nil, stepWireTimes_apply, hsup0]; split_ifs <;> omega
  · refine le_trans ?_ (Finset.le_sup (f := stepWireTimes (fun _ ↦ 0) g) (Finset.mem_univ i₀))
    simp [hi₀, hsup0]

private lemma foldl_stepWireTimes_shift_le {q : ℕ} (B : ℕ) :
    ∀ (gs : List (OracleGate q)) (t₁ t₂ : Fin q → ℕ), (∀ i, t₁ i ≤ B + t₂ i) →
      ∀ i, (gs.foldl stepWireTimes t₁) i ≤ B + (gs.foldl stepWireTimes t₂) i
  | [], _, _, h, i => h i
  | g :: gs, t₁, t₂, h, i =>
    foldl_stepWireTimes_shift_le B gs (stepWireTimes t₁ g) (stepWireTimes t₂ g) (fun j ↦ by
      simp only [stepWireTimes_apply]; split_ifs with hj
      · have hsup : g.qubits.sup t₁ ≤ B + g.qubits.sup t₂ :=
          Finset.sup_le fun k hk ↦ (h k).trans (Nat.add_le_add_left (Finset.le_sup hk) B)
        omega
      · exact h j) i

/-- Subadditivity of ASAP quantum circuit depth under circuit concatenation. -/
theorem circuitDepth_append_le {q : ℕ} (gs₁ gs₂ : List (OracleGate q)) :
    circuitDepth (gs₁ ++ gs₂) ≤ circuitDepth gs₁ + circuitDepth gs₂ := by
  rw [circuitDepth_def, wireTimes_append]; refine Finset.sup_le fun i _ ↦ ?_
  have hshift := foldl_stepWireTimes_shift_le (circuitDepth gs₁) gs₂ (wireTimes gs₁) (fun _ ↦ 0)
    (fun j ↦ by simpa using wireTimes_le_circuitDepth gs₁ j) i
  exact hshift.trans (Nat.add_le_add_left (wireTimes_le_circuitDepth gs₂ i) (circuitDepth gs₁))

/-- The ASAP depth of any gate list never exceeds its total gate count. -/
theorem circuitDepth_le_length {q : ℕ} (gs : List (OracleGate q)) :
    circuitDepth gs ≤ gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hsup0 : g.qubits.sup (fun _ : Fin q ↦ (0 : ℕ)) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
    have hsingle : circuitDepth [g] ≤ 1 := by
      rw [circuitDepth_def]; refine Finset.sup_le fun i _ ↦ ?_
      simp only [wireTimes_def, List.foldl_cons, List.foldl_nil, stepWireTimes_apply, hsup0]
      split_ifs <;> omega
    exact (circuitDepth_append_le [g] gs).trans
      (by simpa [Nat.add_comm] using Nat.add_le_add hsingle ih)

/-- Wire-degree lower bound: if `k` gates in `gs` touch wire `i`, then `k ≤ circuitDepth gs`. -/
theorem countP_mem_qubits_le_circuitDepth {q : ℕ} (gs : List (OracleGate q)) (i : Fin q) :
    gs.countP (fun g ↦ decide (i ∈ g.qubits)) ≤ circuitDepth gs := by
  suffices h : ∀ (l : List (OracleGate q)) (t : Fin q → ℕ),
      t i + l.countP (fun g ↦ decide (i ∈ g.qubits)) ≤ (l.foldl stepWireTimes t) i by
    have h0 := h gs (fun _ ↦ 0); rw [Nat.zero_add] at h0
    exact h0.trans (wireTimes_le_circuitDepth gs i)
  intro l; induction l with
  | nil => intro t; simp
  | cons g l ih =>
    intro t
    have hstep : t i + (if decide (i ∈ g.qubits) then 1 else 0) ≤ stepWireTimes t g i := by
      simp only [stepWireTimes_apply, decide_eq_true_eq]
      split_ifs with hi
      · exact Nat.add_le_add_right (Finset.le_sup hi) 1
      · omega
    have hrec := ih (stepWireTimes t g)
    rw [List.countP_cons, List.foldl_cons]; omega

private lemma foldl_stepWireTimes_disjoint_layer {q : ℕ} (B : ℕ) :
    ∀ (layer : List (OracleGate q)) (t : Fin q → ℕ),
      layer.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) →
      (∀ g ∈ layer, ∀ j ∈ g.qubits, t j ≤ B) → (∀ i, t i ≤ B + 1) →
      ∀ i, (layer.foldl stepWireTimes t) i ≤ B + 1
  | [], t, _, _, hall, i => hall i
  | g :: gs, t, hdisj, hactive, hall, i => by
    rcases List.pairwise_cons.mp hdisj with ⟨hd, htl⟩
    refine foldl_stepWireTimes_disjoint_layer B gs (stepWireTimes t g) htl ?_ ?_ i
    · intro g' hg' j hj
      have hj_not : j ∉ g.qubits := Finset.disjoint_right.mp (hd g' hg') hj
      rw [stepWireTimes_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj_not]
      exact hactive g' (List.mem_cons_of_mem g hg') j hj
    · intro j; rw [stepWireTimes_apply]; split_ifs with hj
      · have hsup : g.qubits.sup t ≤ B :=
          Finset.sup_le fun k hk ↦ hactive g List.mem_cons_self k hk
        omega
      · exact hall j

/-- Appending a pairwise qubit-disjoint gate layer increases every wire time to at most
`circuitDepth gs + 1`. -/
theorem wireTimes_append_disjoint_layer_le {q : ℕ} (gs layer : List (OracleGate q))
    (hdisj : layer.Pairwise fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) (i : Fin q) :
    wireTimes (gs ++ layer) i ≤ circuitDepth gs + 1 := by
  rw [wireTimes_append]
  exact foldl_stepWireTimes_disjoint_layer (circuitDepth gs) layer (wireTimes gs) hdisj
    (fun _ _ j _ ↦ wireTimes_le_circuitDepth gs j)
    (fun j ↦ (wireTimes_le_circuitDepth gs j).trans (Nat.le_succ _)) i

/-- Appending a pairwise qubit-disjoint gate layer increases `circuitDepth` by at most `1`. -/
theorem circuitDepth_append_disjoint_layer_le {q : ℕ} (gs layer : List (OracleGate q))
    (hdisj : layer.Pairwise fun g₁ g₂ ↦ Disjoint g₁.qubits g₂.qubits) :
    circuitDepth (gs ++ layer) ≤ circuitDepth gs + 1 := by
  rw [circuitDepth_def]
  exact Finset.sup_le fun i _ ↦ wireTimes_append_disjoint_layer_le gs layer hdisj i

/-! ### Variable-to-Ancilla `MCX` Gates and Permutation Invariance -/

/-- Predicate characterizing `MCX` gates on `QubitSpace (n + m)` whose controls lie in the first
`n` variable qubits (`c < n`) and whose target lies in the `m` ancilla qubits (`n ≤ targ`). -/
def IsVarToAncillaMCX (n m : ℕ) : OracleGate (n + m) → Prop
  | .mcx ctrls targ _ => (∀ c ∈ ctrls, (c : ℕ) < n) ∧ n ≤ (targ : ℕ)
  | .mcz _ => False

theorem isVarToAncillaMCX_def (n m : ℕ) (g : OracleGate (n + m)) :
    IsVarToAncillaMCX n m g = match g with
      | .mcx ctrls targ _ => (∀ c ∈ ctrls, (c : ℕ) < n) ∧ n ≤ (targ : ℕ)
      | .mcz _ => False := by rfl

@[simp, grind =] theorem isVarToAncillaMCX_mcx (n m : ℕ) (ctrls : Finset (Fin (n + m)))
    (targ : Fin (n + m)) (htarg : targ ∉ ctrls) :
    IsVarToAncillaMCX n m (OracleGate.mcx ctrls targ htarg) ↔
      (∀ c ∈ ctrls, (c : ℕ) < n) ∧ n ≤ (targ : ℕ) := by rfl

@[simp, grind =] theorem isVarToAncillaMCX_mcz (n m : ℕ) (qs : Finset (Fin (n + m))) :
    IsVarToAncillaMCX n m (OracleGate.mcz qs) ↔ False := by rfl

/-- Any two variable-to-ancilla `MCX` gates commute because ancilla targets (`≥ n`) are disjoint
from variable controls (`< n`). -/
theorem varToAncillaMCX_comm {n m : ℕ} {g₁ g₂ : OracleGate (n + m)}
    (hg₁ : IsVarToAncillaMCX n m g₁) (hg₂ : IsVarToAncillaMCX n m g₂)
    (v : QubitSpace (n + m)) : g₁.eval (g₂.eval v) = g₂.eval (g₁.eval v) := by
  cases g₁ with
  | mcz _ => exact False.elim hg₁
  | mcx c₁ t₁ ht₁ =>
    cases g₂ with
    | mcz _ => exact False.elim hg₂
    | mcx c₂ t₂ ht₂ =>
      exact mcxGate_comm c₁ t₁ ht₁ c₂ t₂ ht₂
        (fun h ↦ by have := hg₂.1 t₁ h; have := hg₁.2; omega)
        (fun h ↦ by have := hg₁.1 t₂ h; have := hg₂.2; omega) v

/-- Permuting any gate list consisting exclusively of variable-to-ancilla `MCX` gates preserves
its unitary semantics `evalCircuit`. -/
theorem evalCircuit_perm_of_isVarToAncillaMCX {n m : ℕ}
    {c₁ c₂ : List (OracleGate (n + m))} (hperm : c₁.Perm c₂)
    (hc : ∀ g ∈ c₁, IsVarToAncillaMCX n m g) : evalCircuit c₁ = evalCircuit c₂ := by
  induction hperm with
  | nil => rfl
  | cons g _ ih =>
    apply LinearIsometryEquiv.ext; intro v
    simp only [evalCircuit_cons_apply]; rw [ih fun g' hg' ↦ hc g' (List.mem_cons_of_mem g hg')]
  | swap g₁ g₂ l =>
    apply LinearIsometryEquiv.ext; intro v; simp only [evalCircuit_cons_apply]
    rw [varToAncillaMCX_comm (hc g₂ List.mem_cons_self)
      (hc g₁ (List.mem_cons_of_mem g₂ List.mem_cons_self)) v]
  | trans h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hc).trans (ih₂ fun g hg ↦ hc g (h₁₂.mem_iff.mpr hg))

/-! ### Function-Controlled-`NOT` Gate and Single-Equation Oracle -/

theorem natAdd_notMem_castAdd_map (n m : ℕ) (s : Finset (Fin n)) (targ : Fin m) :
    Fin.natAdd n targ ∉ s.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩ := by
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]; rintro ⟨i, _, hi⟩
  have hval := congrArg Fin.val hi; simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega

/-- Variable-to-ancilla `MCX` gate implementing a single product term `mon : Fin n →₀ ℕ`
targeting ancilla wire `targ : Fin m`. -/
def monomialMCXGate (n m : ℕ) (mon : Fin n →₀ ℕ) (targ : Fin m) : OracleGate (n + m) :=
  OracleGate.mcx (mon.support.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩)
    (Fin.natAdd n targ) (natAdd_notMem_castAdd_map n m mon.support targ)

theorem monomialMCXGate_def (n m : ℕ) (mon : Fin n →₀ ℕ) (targ : Fin m) :
    monomialMCXGate n m mon targ =
      OracleGate.mcx (mon.support.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩)
        (Fin.natAdd n targ) (natAdd_notMem_castAdd_map n m mon.support targ) := by rfl

/-- Single-qubit Pauli-`X` (`NOT`) gate on ancilla wire `targ : Fin m`. -/
def ancillaNotGate (n m : ℕ) (targ : Fin m) : OracleGate (n + m) :=
  OracleGate.mcx ∅ (Fin.natAdd n targ) (Finset.notMem_empty _)

theorem ancillaNotGate_def (n m : ℕ) (targ : Fin m) :
    ancillaNotGate n m targ = OracleGate.mcx ∅ (Fin.natAdd n targ) (Finset.notMem_empty _) := by
  rfl

@[simp] theorem isVarToAncillaMCX_monomialMCXGate (n m : ℕ) (mon : Fin n →₀ ℕ) (targ : Fin m) :
    IsVarToAncillaMCX n m (monomialMCXGate n m mon targ) := by
  rw [monomialMCXGate_def, isVarToAncillaMCX_mcx]
  exact ⟨fun c hc ↦ by rcases Finset.mem_map.mp hc with ⟨i, _, rfl⟩; exact i.isLt, by simp⟩

@[simp] theorem isVarToAncillaMCX_ancillaNotGate (n m : ℕ) (targ : Fin m) :
    IsVarToAncillaMCX n m (ancillaNotGate n m targ) := by simp [ancillaNotGate_def]

private lemma bitFlip_natAdd_append {n m : ℕ} (targ : Fin m) (x : Fin n → Bool)
    (a : Fin m → Bool) :
    bitFlip (Fin.natAdd n targ) (Fin.append x a) = Fin.append x (bitFlip targ a) := by
  ext k; by_cases hk : (k : ℕ) < n
  · have hk_eq : k = Fin.castAdd m ⟨k, hk⟩ := rfl
    have hne : k ≠ Fin.natAdd n targ := fun h ↦ by
      have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega
    rw [bitFlip_ne _ hne, hk_eq, Fin.append_left, Fin.append_left]
  · have hk_eq : k = Fin.natAdd n ⟨k - n, by omega⟩ := Fin.ext (by simp; omega)
    rw [hk_eq]; by_cases hj : (⟨(k : ℕ) - n, by omega⟩ : Fin m) = targ
    · rw [hj, bitFlip_same, Fin.append_right, Fin.append_right, bitFlip_same]
    · have hne : Fin.natAdd n (⟨(k : ℕ) - n, by omega⟩ : Fin m) ≠ Fin.natAdd n targ :=
        fun h ↦ hj (Fin.natAdd_injective m n h)
      rw [bitFlip_ne _ hne, Fin.append_right, Fin.append_right, bitFlip_ne _ hj]

@[simp] theorem monomialMCXGate_eval_jointKet (n m : ℕ) (mon : Fin n →₀ ℕ) (targ : Fin m)
    (x : Fin n → Bool) (a : Fin m → Bool) :
    (monomialMCXGate n m mon targ).eval (jointKet x a) =
      jointKet x (if ∀ i ∈ mon.support, x i = true then bitFlip targ a else a) := by
  rw [monomialMCXGate_def, OracleGate.eval_mcx, jointKet_def, mcxGate_ket]
  have hcond : (∀ c ∈ mon.support.map ⟨Fin.castAdd m, Fin.castAdd_injective n m⟩,
      Fin.append x a c = true) ↔ ∀ i ∈ mon.support, x i = true := by simp [Fin.append_left]
  simp only [hcond, bitFlip_natAdd_append, ← jointKet_def]; split_ifs <;> rfl

@[simp] theorem ancillaNotGate_eval_jointKet (n m : ℕ) (targ : Fin m)
    (x : Fin n → Bool) (a : Fin m → Bool) :
    (ancillaNotGate n m targ).eval (jointKet x a) = jointKet x (bitFlip targ a) := by
  rw [ancillaNotGate_def, OracleGate.eval_mcx, jointKet_def, mcxGate_ket]
  simp [bitFlip_natAdd_append, ← jointKet_def]

private noncomputable def sortedMonomials {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    List (Fin n →₀ ℕ) :=
  ((f.support.map ⟨toLex, toLex.injective⟩).sort (· ≤ ·)).map ofLex

private lemma sortedMonomials_nodup {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    (sortedMonomials f).Nodup := List.Nodup.map ofLex.injective (Finset.sort_nodup _ _)

private lemma mem_sortedMonomials {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (mon : Fin n →₀ ℕ) : mon ∈ sortedMonomials f ↔ mon ∈ f.support := by
  simp [sortedMonomials, Finset.mem_sort]

private lemma sortedMonomials_length {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) :
    (sortedMonomials f).length = f.support.card := by simp [sortedMonomials, Finset.length_sort]

/-- Function-controlled-`NOT` gate (`f`-controlled-`NOT`) on `QubitSpace (n + m)` targeting
ancilla wire `targ : Fin m`. -/
noncomputable def funcCtrlNotGates (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) : List (OracleGate (n + m)) :=
  ((sortedMonomials f).map fun mon ↦ monomialMCXGate n m mon targ) ++ [ancillaNotGate n m targ]

theorem funcCtrlNotGates_def (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    funcCtrlNotGates n m f targ =
      ((((f.support.map ⟨toLex, toLex.injective⟩).sort (· ≤ ·)).map ofLex).map
        fun mon ↦ monomialMCXGate n m mon targ) ++ [ancillaNotGate n m targ] := by rfl

@[simp] theorem funcCtrlNotGates_zero (n m : ℕ) (targ : Fin m) :
    funcCtrlNotGates n m 0 targ = [ancillaNotGate n m targ] := by simp [funcCtrlNotGates_def]

@[simp] theorem funcCtrlNotGates_length (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) : (funcCtrlNotGates n m f targ).length = f.support.card + 1 := by
  simp [funcCtrlNotGates, sortedMonomials_length]

theorem isVarToAncillaMCX_of_mem_funcCtrlNotGates {n m : ℕ}
    {f : MvPolynomial (Fin n) (ZMod 2)} {targ : Fin m} {g : OracleGate (n + m)}
    (hg : g ∈ funcCtrlNotGates n m f targ) : IsVarToAncillaMCX n m g := by
  rw [funcCtrlNotGates, List.mem_append, List.mem_map, List.mem_singleton] at hg
  rcases hg with ⟨mon, _, rfl⟩ | rfl
  · exact isVarToAncillaMCX_monomialMCXGate n m mon targ
  · exact isVarToAncillaMCX_ancillaNotGate n m targ

@[simp] theorem evalCircuit_funcCtrlNotGates_reverse (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) :
    evalCircuit (funcCtrlNotGates n m f targ).reverse =
      evalCircuit (funcCtrlNotGates n m f targ) :=
  evalCircuit_perm_of_isVarToAncillaMCX (List.reverse_perm _) fun _ hg ↦
    isVarToAncillaMCX_of_mem_funcCtrlNotGates (List.mem_reverse.mp hg)

theorem evalCircuit_funcCtrlNotGates_symm (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) :
    (evalCircuit (funcCtrlNotGates n m f targ)).symm =
      evalCircuit (funcCtrlNotGates n m f targ) := by
  rw [evalCircuit_symm, evalCircuit_funcCtrlNotGates_reverse]

@[simp] theorem evalCircuit_funcCtrlNotGates_self (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) (v : QubitSpace (n + m)) :
    evalCircuit (funcCtrlNotGates n m f targ)
      (evalCircuit (funcCtrlNotGates n m f targ) v) = v := by
  calc evalCircuit (funcCtrlNotGates n m f targ) (evalCircuit (funcCtrlNotGates n m f targ) v)
      = (evalCircuit (funcCtrlNotGates n m f targ)).symm
          (evalCircuit (funcCtrlNotGates n m f targ) v) := by
        rw [evalCircuit_funcCtrlNotGates_symm]
    _ = v := LinearIsometryEquiv.symm_apply_apply _ v

@[simp] theorem evalCircuit_funcCtrlNotGates_trans_self (n m : ℕ)
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    (evalCircuit (funcCtrlNotGates n m f targ)).trans
      (evalCircuit (funcCtrlNotGates n m f targ)) =
      LinearIsometryEquiv.refl ℂ (QubitSpace (n + m)) := by
  apply LinearIsometryEquiv.ext; intro v
  rw [LinearIsometryEquiv.trans_apply, evalCircuit_funcCtrlNotGates_self]; rfl

theorem evalCircuit_funcCtrlNotGates_append_self (n m : ℕ)
    (f : MvPolynomial (Fin n) (ZMod 2)) (targ : Fin m) :
    evalCircuit (funcCtrlNotGates n m f targ ++ funcCtrlNotGates n m f targ) =
      LinearIsometryEquiv.refl ℂ (QubitSpace (n + m)) := by
  rw [evalCircuit_append, evalCircuit_funcCtrlNotGates_trans_self]

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_prod_boolEquiv_eq_one_iff {n : ℕ} (s : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ i ∈ s, BooleanFunction.boolEquivZMod2 (x i)) = 1 ↔ ∀ i ∈ s, x i = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.forall_mem_insert, BooleanFunction.boolEquivZMod2_apply]
    cases x j <;> simp

private lemma condFlip_add {m : ℕ} (b₁ b₂ : ZMod 2) (targ : Fin m) (a : Fin m → Bool) :
    (if b₁ + b₂ = 1 then bitFlip targ a else a) =
      if b₂ = 1 then bitFlip targ (if b₁ = 1 then bitFlip targ a else a)
      else (if b₁ = 1 then bitFlip targ a else a) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
    simp [h11, bitFlip_bitFlip]

private lemma evalCircuit_monomialMCXGates_jointKet {n m : ℕ} (L : List (Fin n →₀ ℕ))
    (targ : Fin m) (x : Fin n → Bool) (a : Fin m → Bool) :
    evalCircuit (L.map fun mon ↦ monomialMCXGate n m mon targ) (jointKet x a) =
      jointKet x (if (L.map fun mon ↦
        ∏ i ∈ mon.support, BooleanFunction.boolEquivZMod2 (x i)).sum = 1
        then bitFlip targ a else a) := by
  induction L generalizing a with
  | nil => simp
  | cons mon ms ih =>
    rw [List.map_cons, evalCircuit_cons_apply, monomialMCXGate_eval_jointKet, ih]; congr 1
    rw [List.map_cons, List.sum_cons, condFlip_add]
    simp only [zmod2_prod_boolEquiv_eq_one_iff]

private lemma evalBoolPoly_eq_sum_support_prod {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    evalBoolPoly f x =
      ∑ mon ∈ f.support, ∏ i ∈ mon.support, BooleanFunction.boolEquivZMod2 (x i) := by
  rw [evalBoolPoly_def, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun mon hmon ↦ ?_
  have hc1 : f.coeff mon = 1 :=
    (zmod2_cases (f.coeff mon)).resolve_left (MvPolynomial.mem_support_iff.mp hmon)
  rw [hc1, one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [BooleanFunction.boolFunEquivZMod2_apply,
    BooleanFunction.pow_eq_self_of_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))]

/-- Exact basis-state semantics of `funcCtrlNotGates`: `targ` is flipped if and only if
`evalBoolPoly f x = 0`, while all variable wires and all other ancilla wires remain unchanged. -/
@[simp] theorem funcCtrlNotGates_jointKet (n m : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (targ : Fin m) (x : Fin n → Bool) (a : Fin m → Bool) :
    evalCircuit (funcCtrlNotGates n m f targ) (jointKet x a) =
      jointKet x (if evalBoolPoly f x = 0 then bitFlip targ a else a) := by
  rw [funcCtrlNotGates, evalCircuit_append_apply, evalCircuit_monomialMCXGates_jointKet,
    evalCircuit_singleton, ancillaNotGate_eval_jointKet]
  have htoFin : (sortedMonomials f).toFinset = f.support := by ext mon; simp [mem_sortedMonomials]
  have hsum : ((sortedMonomials f).map fun mon ↦
      ∏ i ∈ mon.support, BooleanFunction.boolEquivZMod2 (x i)).sum = evalBoolPoly f x := by
    rw [← List.sum_toFinset _ (sortedMonomials_nodup f), htoFin, evalBoolPoly_eq_sum_support_prod]
  rw [hsum]; congr 1
  rcases zmod2_cases (evalBoolPoly f x) with h | h
  · simp [h]
  · simp [h, bitFlip_bitFlip]

/-- Single-equation phase-oracle circuit on `n` variable qubits and `1` ancilla qubit. -/
noncomputable def singleEqOracleCircuit (n : ℕ) (f : MvPolynomial (Fin n) (ZMod 2)) :
    List (OracleGate (n + 1)) :=
  funcCtrlNotGates n 1 f 0 ++ [OracleGate.mcz {Fin.natAdd n 0}] ++ funcCtrlNotGates n 1 f 0

theorem singleEqOracleCircuit_def (n : ℕ) (f : MvPolynomial (Fin n) (ZMod 2)) :
    singleEqOracleCircuit n f =
      funcCtrlNotGates n 1 f 0 ++ [OracleGate.mcz {Fin.natAdd n 0}] ++
        funcCtrlNotGates n 1 f 0 := by rfl

/-- Phase-flip correctness and clean-ancilla restoration of `singleEqOracleCircuit` on
`|x⟩|0⟩`. -/
@[simp] theorem singleEqOracleCircuit_jointKet (n : ℕ) (f : MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → Bool) :
    evalCircuit (singleEqOracleCircuit n f) (jointKet x (fun _ ↦ false)) =
      (if evalBoolPoly f x = 0 then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  rw [singleEqOracleCircuit_def, evalCircuit_append_apply, evalCircuit_append_apply,
    funcCtrlNotGates_jointKet, evalCircuit_singleton, OracleGate.eval_mcz]
  by_cases hf : evalBoolPoly f x = 0
  · have hmcz : mczGate (n + 1) {Fin.natAdd n 0}
        (jointKet x (bitFlip 0 (fun _ : Fin 1 ↦ false))) =
        -jointKet x (bitFlip 0 (fun _ : Fin 1 ↦ false)) := by
      rw [jointKet_def, mczGate_ket]; simp [Fin.append_right]
    simp only [hf, ↓reduceIte, hmcz, map_neg, funcCtrlNotGates_jointKet, bitFlip_bitFlip,
      neg_one_smul]
  · have hmcz : mczGate (n + 1) {Fin.natAdd n 0} (jointKet x (fun _ : Fin 1 ↦ false)) =
        jointKet x (fun _ : Fin 1 ↦ false) := by
      rw [jointKet_def, mczGate_ket]; simp [Fin.append_right]
    simp only [hf, ↓reduceIte, hmcz, funcCtrlNotGates_jointKet, one_smul]

/-! ### Sample Single-Equation Oracle Circuit (`f(x) = x₁ ⊕ x₁ x₂`) -/

/-- Sample two-variable Boolean polynomial `f(x₁, x₂) = x₁ ⊕ x₁ x₂`. -/
noncomputable def sampleEqPoly : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1

theorem sampleEqPoly_def :
    sampleEqPoly = MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl

/-- Explicit 7-gate quantum circuit `[CNOT x₁ a, CCNOT {x₁, x₂} a, X a, Z a, CNOT x₁ a,
CCNOT {x₁, x₂} a, X a]` on `QubitSpace (2 + 1)` solving `x₁ ⊕ x₁ x₂ = 0`. -/
def sampleEqCircuit : List (OracleGate (2 + 1)) :=
  [OracleGate.mcx {0} 2 (by decide), OracleGate.mcx {0, 1} 2 (by decide),
   OracleGate.mcx ∅ 2 (by decide), OracleGate.mcz {2},
   OracleGate.mcx {0} 2 (by decide), OracleGate.mcx {0, 1} 2 (by decide),
   OracleGate.mcx ∅ 2 (by decide)]

theorem sampleEqCircuit_def :
    sampleEqCircuit =
      [OracleGate.mcx {0} 2 (by decide), OracleGate.mcx {0, 1} 2 (by decide),
       OracleGate.mcx ∅ 2 (by decide), OracleGate.mcz {2},
       OracleGate.mcx {0} 2 (by decide), OracleGate.mcx {0, 1} 2 (by decide),
       OracleGate.mcx ∅ 2 (by decide)] := by rfl

/-- The 7-gate sample single-equation circuit has ASAP circuit depth `7`. -/
theorem sampleEqCircuit_depth : circuitDepth sampleEqCircuit = 7 := by decide

private lemma finset_sort_two {α : Type*} [LinearOrder α] (s : Finset α) {a b : α}
    (hlt : a < b) (hc : s.card = 2) (hmem : ∀ z, z ∈ s ↔ z = a ∨ z = b) :
    s.sort (· ≤ ·) = [a, b] := by
  have hlen : (s.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort, hc]
  have hnd := Finset.sort_nodup s (· ≤ ·)
  have hpw := Finset.pairwise_sort s (· ≤ ·)
  rcases List.length_eq_two.mp hlen with ⟨x, y, hxy⟩
  have hx : x = a ∨ x = b := (hmem x).mp (by rw [← Finset.mem_sort (· ≤ ·), hxy]; simp)
  have hy : y = a ∨ y = b := (hmem y).mp (by rw [← Finset.mem_sort (· ≤ ·), hxy]; simp)
  rw [hxy] at hnd hpw
  have hxy_ne : x ≠ y := (List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr
  have hxy_le : x ≤ y := (List.pairwise_cons.mp hpw).1 _ (List.mem_singleton.mpr rfl)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy_ne
  · exact hxy
  · exact absurd (lt_of_lt_of_le hlt hxy_le) (lt_irrefl _)
  · exact absurd rfl hxy_ne

/-- `singleEqOracleCircuit 2 sampleEqPoly` coincides gate-for-gate with `sampleEqCircuit`. -/
theorem singleEqOracleCircuit_sampleEqPoly :
    singleEqOracleCircuit 2 sampleEqPoly = sampleEqCircuit := by
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hm_ne : m₁ ≠ m₂ := fun h ↦ by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m₁, m₂] at h1
  have hpoly : sampleEqPoly = MvPolynomial.monomial m₁ 1 + MvPolynomial.monomial m₂ 1 := by
    rw [sampleEqPoly_def, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hsupp : sampleEqPoly.support = {m₁, m₂} := by
    ext m
    have hcoeff : sampleEqPoly.coeff m =
        (MvPolynomial.monomial m₁ (1 : ZMod 2)).coeff m +
          (MvPolynomial.monomial m₂ (1 : ZMod 2)).coeff m := by
      rw [hpoly, ← Finsupp.add_apply]; exact DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _) m
    rw [MvPolynomial.mem_support_iff, hcoeff, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = m₁
    · subst h1; simp [hm_ne.symm, h10]
    · by_cases h2 : m = m₂
      · subst h2; simp [hm_ne, h10]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  have hlt : toLex m₁ < toLex m₂ := by
    rw [Finsupp.Lex.lt_iff]
    refine ⟨1, fun j hj ↦ ?_, by simp [ofLex_toLex, m₁, m₂]⟩
    have hj0 : j = 0 := by omega
    subst hj0; simp [ofLex_toLex, m₁, m₂]
  have hsort : sortedMonomials sampleEqPoly = [m₁, m₂] := by
    have htwo : (sampleEqPoly.support.map ⟨toLex, toLex.injective⟩).sort (· ≤ ·) =
        [toLex m₁, toLex m₂] :=
      finset_sort_two _ hlt (by rw [Finset.card_map, hsupp, Finset.card_pair hm_ne])
        (fun z ↦ by rw [hsupp]; simp)
    rw [sortedMonomials, htwo]; rfl
  have hs1 : m₁.support.map ⟨Fin.castAdd 1, Fin.castAdd_injective 2 1⟩ = {0} := by
    have hm1 : m₁.support = {0} := by ext i; fin_cases i <;> simp [m₁]
    rw [hm1]; decide
  have hs2 : m₂.support.map ⟨Fin.castAdd 1, Fin.castAdd_injective 2 1⟩ = {0, 1} := by
    have hm2 : m₂.support = {0, 1} := by ext i; fin_cases i <;> simp [m₂, Finsupp.mem_support_iff]
    rw [hm2]; decide
  have hg1 : monomialMCXGate 2 1 m₁ 0 = OracleGate.mcx {0} 2 (by decide) := by
    simp only [monomialMCXGate_def, hs1]; rfl
  have hg2 : monomialMCXGate 2 1 m₂ 0 = OracleGate.mcx {0, 1} 2 (by decide) := by
    simp only [monomialMCXGate_def, hs2]; rfl
  have hfcn : funcCtrlNotGates 2 1 sampleEqPoly 0 =
      [OracleGate.mcx {0} 2 (by decide), OracleGate.mcx {0, 1} 2 (by decide),
       OracleGate.mcx ∅ 2 (by decide)] := by
    rw [funcCtrlNotGates, hsort, List.map_cons, List.map_cons, List.map_nil, hg1, hg2]; rfl
  rw [singleEqOracleCircuit_def, hfcn, sampleEqCircuit_def]; rfl

/-- Explicit action of `sampleEqCircuit` on all 2-variable basis states: flips phase `-1` on the
three solutions `(0, 0)`, `(0, 1)`, `(1, 1)` of `x₁ ⊕ x₁ x₂ = 0` and leaves `(1, 0)` with `+1`. -/
theorem sampleEqCircuit_jointKet (x : Fin 2 → Bool) :
    evalCircuit sampleEqCircuit (jointKet x (fun _ ↦ false)) =
      (if x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, true]
        then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  rw [← singleEqOracleCircuit_sampleEqPoly, singleEqOracleCircuit_jointKet]; congr 1
  have hiff : ∀ b₀ b₁ : Bool,
      (evalBoolPoly sampleEqPoly ![b₀, b₁] = 0) =
        ((![b₀, b₁] : Fin 2 → Bool) = ![false, false] ∨
          (![b₀, b₁] : Fin 2 → Bool) = ![false, true] ∨
          (![b₀, b₁] : Fin 2 → Bool) = ![true, true]) := fun b₀ b₁ ↦ by
    rw [sampleEqPoly_def, evalBoolPoly_add, evalBoolPoly_mul, evalBoolPoly_X, evalBoolPoly_X,
      BooleanFunction.boolEquivZMod2_apply, BooleanFunction.boolEquivZMod2_apply]
    cases b₀ <;> cases b₁ <;> decide
  have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
  rw [hx]; simp only [hiff]

/-! ### Product-Reduction Polynomial and 4-Variable BQE Example -/

/-- Single-equation product reduction `f(x) = (∏ᵢ (fᵢ(x) + 1)) + 1` of an `R`-equation Boolean
equation system. -/
noncomputable def productReductionPoly {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  (∏ i : Fin R, (fs i + 1)) + 1

theorem productReductionPoly_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    productReductionPoly fs = (∏ i : Fin R, (fs i + 1)) + 1 := by rfl

/-- Multilinear Algebraic Normal Form (sum-of-products expansion) of `productReductionPoly fs`. -/
noncomputable def anfProductReductionPoly {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) : MvPolynomial (Fin n) (ZMod 2) :=
  BooleanFunction.anfPoly (fun u ↦ MvPolynomial.eval u (productReductionPoly fs))

theorem anfProductReductionPoly_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    anfProductReductionPoly fs =
      BooleanFunction.anfPoly (fun u ↦ MvPolynomial.eval u (productReductionPoly fs)) := by rfl

theorem isMultilinearPoly_anfProductReductionPoly {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    BooleanFunction.IsMultilinearPoly (anfProductReductionPoly fs) :=
  BooleanFunction.isMultilinearPoly_anfPoly _

@[simp] theorem evalBoolPoly_anfProductReductionPoly {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly (anfProductReductionPoly fs) x = evalBoolPoly (productReductionPoly fs) x := by
  rw [evalBoolPoly_def, anfProductReductionPoly_def, BooleanFunction.eval_anfPoly,
    evalBoolPoly_def]

/-- Equivalence between `productReductionPoly fs = 0` and solving the entire `R`-equation
system. -/
@[simp] theorem evalBoolPoly_productReductionPoly_eq_zero_iff {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly (productReductionPoly fs) x = 0 ↔ isSystemSolution fs x := by
  rw [evalBoolPoly_def, productReductionPoly_def, map_add, map_one, map_prod,
    isSystemSolution_iff]
  have hadd1 : ∀ z : ZMod 2, z + 1 = 0 ↔ z = 1 := fun z ↦ by
    rcases zmod2_cases z with rfl | rfl <;> decide
  have hadd0 : ∀ z : ZMod 2, z + 1 = 1 ↔ z = 0 := fun z ↦ by
    rcases zmod2_cases z with rfl | rfl <;> decide
  have hprod1 : ∀ g : Fin R → ZMod 2, (∏ i : Fin R, g i) = 1 ↔ ∀ i : Fin R, g i = 1 := fun g ↦
    ⟨fun hp i ↦ (zmod2_cases (g i)).resolve_left fun hg0 ↦
      one_ne_zero (hp ▸ Finset.prod_eq_zero (Finset.mem_univ i) hg0),
     fun hall ↦ Finset.prod_eq_one fun i _ ↦ hall i⟩
  rw [hadd1, hprod1]
  exact forall_congr' fun i ↦ by rw [map_add, map_one, ← evalBoolPoly_def, hadd0]

theorem evalBoolPoly_anfProductReductionPoly_eq_zero_iff {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalBoolPoly (anfProductReductionPoly fs) x = 0 ↔ isSystemSolution fs x := by
  rw [evalBoolPoly_anfProductReductionPoly, evalBoolPoly_productReductionPoly_eq_zero_iff]

/-- Single-equation oracle applied to `anfProductReductionPoly fs` implements the exact system
phase oracle for `solutionSet fs` using a single ancilla qubit. -/
theorem singleEqOracleCircuit_anfProductReductionPoly_jointKet {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalCircuit (singleEqOracleCircuit n (anfProductReductionPoly fs))
      (jointKet x (fun _ ↦ false)) =
      (if x ∈ solutionSet fs then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  rw [singleEqOracleCircuit_jointKet]; congr 1
  have hiff : evalBoolPoly (anfProductReductionPoly fs) x = 0 ↔ x ∈ solutionSet fs := by
    rw [evalBoolPoly_anfProductReductionPoly_eq_zero_iff, mem_solutionSet_iff]
  by_cases h : x ∈ solutionSet fs
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mpr h) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (hiff.mp hy) h,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h]

/-- Four-variable quadratic Boolean equation system (`x₁ ⊕ x₁ x₂`, `x₃ x₄`, `x₁ x₄`,
`x₂ ⊕ x₃ ⊕ x₄`). -/
noncomputable def example4VarBQE : Fin 4 → MvPolynomial (Fin 4) (ZMod 2)
  | 0 => MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
  | 1 => MvPolynomial.X 2 * MvPolynomial.X 3
  | 2 => MvPolynomial.X 0 * MvPolynomial.X 3
  | 3 => MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3

theorem example4VarBQE_def (j : Fin 4) :
    example4VarBQE j = match j with
      | 0 => MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1
      | 1 => MvPolynomial.X 2 * MvPolynomial.X 3
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 3
      | 3 => MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 := by rfl

/-- Explicit 11-term degree-3 sum-of-products polynomial for `example4VarBQE`. -/
noncomputable def example4VarBQEExpanded : MvPolynomial (Fin 4) (ZMod 2) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
    MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
    MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 +
    MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3

theorem example4VarBQEExpanded_def :
    example4VarBQEExpanded =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 2 * MvPolynomial.X 3 +
        MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + MvPolynomial.X 3 := by rfl

private lemma isMultilinear_add {n : ℕ} {p q : MvPolynomial (Fin n) (ZMod 2)}
    (hp : BooleanFunction.IsMultilinearPoly p) (hq : BooleanFunction.IsMultilinearPoly q) :
    BooleanFunction.IsMultilinearPoly (p + q) := fun m hm i ↦
  (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (fun h ↦ hp m h i) (fun h ↦ hq m h i)

private lemma isMultilinear_X {n : ℕ} (i : Fin n) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) := by
  intro m hm k; rw [MvPolynomial.X] at hm
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hm_eq
  by_cases hik : k = i <;> simp [hik]

private lemma isMultilinear_X₂ {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    BooleanFunction.IsMultilinearPoly
      (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin n) (ZMod 2)) := by
  intro m hm k
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at hm
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hm_eq
  rw [Finsupp.add_apply]; by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij]
    · simp [hki, hkj]

private lemma isMultilinear_X₃ {n : ℕ} {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    BooleanFunction.IsMultilinearPoly (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l :
      MvPolynomial (Fin n) (ZMod 2)) := by
  intro m hm k
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul] at hm
  have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm); subst hm_eq
  rw [Finsupp.add_apply, Finsupp.add_apply]; by_cases hki : k = i
  · subst hki; simp [hij, hil]
  · by_cases hkj : k = j
    · subst hkj; simp [hki, hjl]
    · by_cases hkl : k = l
      · subst hkl; simp [hil, hjl]
      · simp [hki, hkj, hkl]

/-- Exact verification of the 4-variable BQE product-reduction expansion:
`anfProductReductionPoly example4VarBQE` equals `example4VarBQEExpanded`. -/
theorem anfProductReductionPoly_example4VarBQE :
    anfProductReductionPoly example4VarBQE = example4VarBQEExpanded := by
  have hml : BooleanFunction.IsMultilinearPoly example4VarBQEExpanded := by
    rw [example4VarBQEExpanded_def]
    refine isMultilinear_add (isMultilinear_add (isMultilinear_add (isMultilinear_add
      (isMultilinear_add (isMultilinear_add (isMultilinear_add (isMultilinear_add
      (isMultilinear_add (isMultilinear_add
        (isMultilinear_X₃ (by decide) (by decide) (by decide))
        (isMultilinear_X₃ (by decide) (by decide) (by decide)))
        (isMultilinear_X₃ (by decide) (by decide) (by decide)))
        (isMultilinear_X₂ (by decide))) (isMultilinear_X₂ (by decide)))
        (isMultilinear_X₂ (by decide))) (isMultilinear_X₂ (by decide)))
        (isMultilinear_X 0)) (isMultilinear_X 1)) (isMultilinear_X 2)) (isMultilinear_X 3)
  refine BooleanFunction.eq_of_isMultilinearPoly_of_eval_eq
    (isMultilinearPoly_anfProductReductionPoly example4VarBQE) hml fun u ↦ ?_
  rw [anfProductReductionPoly_def, BooleanFunction.eval_anfPoly, productReductionPoly_def,
    example4VarBQEExpanded_def, Fin.prod_univ_four]
  simp only [example4VarBQE_def, map_add, map_mul, map_one, MvPolynomial.eval_X]
  generalize u 0 = u₀; generalize u 1 = u₁; generalize u 2 = u₂; generalize u 3 = u₃
  revert u₀ u₁ u₂ u₃; decide

/-! ### Vanilla Stack-Style Multi-Ancilla Oracle -/

/-- Forward computation stage of the vanilla stack-style oracle: applies
`funcCtrlNotGates n R (fs j) j` for `j = R - 1, …, 0`. -/
noncomputable def vanillaStackCompute {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) : List (OracleGate (n + R)) :=
  (List.finRange R).reverse.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j

theorem vanillaStackCompute_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    vanillaStackCompute fs =
      (List.finRange R).reverse.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j := by rfl

/-- Explicit three-equation gate-block expansion of `vanillaStackCompute`. -/
theorem vanillaStackCompute_three {n : ℕ} (fs : Fin 3 → MvPolynomial (Fin n) (ZMod 2)) :
    vanillaStackCompute fs =
      funcCtrlNotGates n 3 (fs 2) 2 ++ funcCtrlNotGates n 3 (fs 1) 1 ++
        funcCtrlNotGates n 3 (fs 0) 0 := by
  have hr : (List.finRange 3).reverse = [2, 1, 0] := by decide
  rw [vanillaStackCompute_def, hr]; simp [List.append_assoc]

/-- Vanilla stack-style phase oracle on `n` variable qubits and `R` ancilla qubits. -/
noncomputable def vanillaStackOracle {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) : List (OracleGate (n + R)) :=
  vanillaStackCompute fs ++
    [OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)] ++
    (vanillaStackCompute fs).reverse

theorem vanillaStackOracle_def {n R : ℕ} (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    vanillaStackOracle fs =
      vanillaStackCompute fs ++
        [OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)] ++
        (vanillaStackCompute fs).reverse := by rfl

private lemma evalCircuit_flatMap_funcCtrlNotGates {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (L : List (Fin R)) (hnd : L.Nodup)
    (x : Fin n → Bool) (a : Fin R → Bool) :
    evalCircuit (L.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j) (jointKet x a) =
      jointKet x (fun k ↦ if k ∈ L ∧ evalBoolPoly (fs k) x = 0 then !a k else a k) := by
  induction L generalizing a with
  | nil => simp
  | cons j js ih =>
    rcases List.nodup_cons.mp hnd with ⟨hj_not, hjs_nd⟩
    rw [List.flatMap_cons, evalCircuit_append_apply, funcCtrlNotGates_jointKet, ih hjs_nd]
    congr 1; ext k
    by_cases hkj : k = j
    · subst hkj
      simp only [hj_not, false_and, ↓reduceIte, List.mem_cons, true_or, true_and]
      split_ifs <;> simp [bitFlip_same]
    · have hbf : (if evalBoolPoly (fs j) x = 0 then bitFlip j a else a) k = a k := by
        split_ifs <;> simp [bitFlip_ne a hkj]
      simp only [List.mem_cons, hkj, false_or, hbf]

/-- Action of `vanillaStackCompute fs` on `|x⟩|0^R⟩`: sets the `j`-th ancilla to `true` iff
`evalBoolPoly (fs j) x = 0`. -/
@[simp] theorem vanillaStackCompute_jointKet_zero {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalCircuit (vanillaStackCompute fs) (jointKet x (fun _ ↦ false)) =
      jointKet x (fun j ↦ decide (evalBoolPoly (fs j) x = 0)) := by
  rw [vanillaStackCompute_def,
    evalCircuit_flatMap_funcCtrlNotGates fs _ (List.nodup_reverse.mpr (List.nodup_finRange R))]
  congr 1; ext j
  have hmem : j ∈ (List.finRange R).reverse := List.mem_reverse.mpr (List.mem_finRange j)
  by_cases hj : evalBoolPoly (fs j) x = 0 <;> simp [hmem, hj]

/-- Reversed uncomputation `(vanillaStackCompute fs).reverse` has identical unitary semantics to
applying `funcCtrlNotGates n R (fs j) j` in ascending order `j = 0, …, R - 1`. -/
theorem evalCircuit_vanillaStackCompute_reverse {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) :
    evalCircuit (vanillaStackCompute fs).reverse =
      evalCircuit ((List.finRange R).flatMap fun j ↦ funcCtrlNotGates n R (fs j) j) := by
  suffices h : ∀ L : List (Fin R),
      evalCircuit (L.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j).reverse =
        evalCircuit (L.reverse.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j) by
    simpa [vanillaStackCompute_def] using h (List.finRange R).reverse
  intro L; induction L with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, List.reverse_append, evalCircuit_append, ih,
      evalCircuit_funcCtrlNotGates_reverse, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton, evalCircuit_append]

/-- Exact phase-oracle correctness and clean-ancilla restoration of `vanillaStackOracle` for all
`R : ℕ`. -/
@[simp] theorem vanillaStackOracle_correct {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    evalCircuit (vanillaStackOracle fs) (jointKet x (fun _ ↦ false)) =
      (if x ∈ solutionSet fs then (-1 : ℂ) else 1) • jointKet x (fun _ ↦ false) := by
  rw [vanillaStackOracle_def, evalCircuit_append_apply, evalCircuit_append_apply,
    evalCircuit_singleton, OracleGate.eval_mcz]
  let a_sol : Fin R → Bool := fun j ↦ decide (evalBoolPoly (fs j) x = 0)
  have hcomp : evalCircuit (vanillaStackCompute fs) (jointKet x (fun _ ↦ false)) =
      jointKet x a_sol := vanillaStackCompute_jointKet_zero fs x
  have hmcz : mczGate (n + R) (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)
      (jointKet x a_sol) =
      (if x ∈ solutionSet fs then (-1 : ℂ) else 1) • jointKet x a_sol := by
    rw [jointKet_def, mczGate_ket]
    have hcond : (∀ q ∈ Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩,
        Fin.append x a_sol q = true) ↔ x ∈ solutionSet fs := by
      simp [a_sol, Fin.append_right, mem_solutionSet_iff, isSystemSolution_iff]
    simp only [hcond]; split_ifs <;> simp
  rw [hcomp, hmcz, ← hcomp, map_smul, ← evalCircuit_append_apply,
    evalCircuit_append_reverse_apply]

/-- Circuit depth upper bound for `vanillaStackOracle`: if every equation has at most `P` nonzero
product terms, the circuit depth is at most `2 * (R * (P + 1)) + 1`. -/
theorem vanillaStackOracle_depth_le {n R P : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2))
    (hP : ∀ j : Fin R, (fs j).support.card ≤ P) :
    circuitDepth (vanillaStackOracle fs) ≤ 2 * (R * (P + 1)) + 1 := by
  have hlen : ∀ L : List (Fin R),
      (L.flatMap fun j ↦ funcCtrlNotGates n R (fs j) j).length ≤ L.length * (P + 1) := by
    intro L; induction L with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons, List.length_append, funcCtrlNotGates_length, List.length_cons,
        Nat.succ_mul, Nat.add_comm (js.length * (P + 1))]
      exact Nat.add_le_add (Nat.succ_le_succ (hP j)) ih
  have hcomp : (vanillaStackCompute fs).length ≤ R * (P + 1) := by
    simpa [vanillaStackCompute_def] using hlen (List.finRange R).reverse
  have hd1 := (circuitDepth_le_length _).trans hcomp
  have hd2 : circuitDepth (vanillaStackCompute fs).reverse ≤ R * (P + 1) :=
    (circuitDepth_le_length _).trans (by simpa using hcomp)
  have hmcz : circuitDepth
      [OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)] ≤ 1 :=
    circuitDepth_le_length _
  rw [vanillaStackOracle_def]
  have hstep1 := circuitDepth_append_le
    (vanillaStackCompute fs ++
      [OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)])
    (vanillaStackCompute fs).reverse
  have hstep2 := circuitDepth_append_le (vanillaStackCompute fs)
    [OracleGate.mcz (Finset.univ.map ⟨Fin.natAdd n, Fin.natAdd_injective R n⟩)]
  omega

/-- Iterating Grover's algorithm on `QubitSpace (n + R)` with `vanillaStackOracle fs` preserves
the clean ancilla state `|0^R⟩` and tracks `groverOperator (solutionSet fs)` on `QubitSpace n`. -/
theorem vanillaStackOracle_grover_pow {n R : ℕ}
    (fs : Fin R → MvPolynomial (Fin n) (ZMod 2)) (k : ℕ) (v : QubitSpace n) :
    (((evalCircuit (vanillaStackOracle fs)).trans
        (liftVariableUnitary n R (diffusionOp n))) ^ k)
      (ancillaZeroEmbed n R v) =
      ancillaZeroEmbed n R (((groverOperator (solutionSet fs)) ^ k) v) := by
  rw [groverOperator_def]
  exact grover_joint_iteration_ancilla_invariant (solutionSet fs)
    (evalCircuit (vanillaStackOracle fs)) (vanillaStackOracle_correct fs) k v

end Papers.arxiv_2310_05013
