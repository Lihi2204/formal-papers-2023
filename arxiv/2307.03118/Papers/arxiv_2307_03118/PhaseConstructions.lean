module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagnik Chatterjee, Vyacheslav Kungurtsev,
   "Quantum Solutions to the Privacy vs. Utility Tradeoff", arXiv:2307.03118,
   https://arxiv.org/abs/2307.03118. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03118.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Trapdoor Functions and Phase-Encoded PRS Constructions

Formalization of Section 3 (first two constructions) of `arXiv:2307.03118`
(*Quantum Solutions to the Privacy vs. Utility Tradeoff* by Sagnik Chatterjee and
Vyacheslav Kungurtsev):

* **Definition 1** (`main.tex:328-330`): Quantum Trapdoor Function
  tuple $(\mathrm{GenTR}, \mathrm{GenEV}, \mathrm{Eval}, \mathrm{Invert})$ (recalling
  Coladangelo 2023) together with its canonical QPRF-based phase-oracle instantiation and exact
  inversion theorem.
* **Construction 1** (`\label{cons:PEPRS}`, `main.tex:332-341`): Phase-Encoded PRS construction
  $\ket{\phi_x} = Z^x \ket{+}^{\otimes n}$, $\ket{\mathrm{PRS}(x,k)} = O_{f_k}\ket{\phi_x}$,
  commutation $\ket{\mathrm{PRS}(x,k)} = Z^x \ket{\mathrm{PRS}(k)}$, and unitary preservation of
  all quantum distinguishability measures $\mathbb{D}$.
* **Construction 2** (`\label{cons:PPEPRS}`, `main.tex:343-352`): Parameterized Phase-Encoded PRS
  construction with $RZ(\theta)^x = \bigotimes_{i=1}^n RZ(\theta_i)^{x_i}$, commutation with
  phase kickback, distinguishability preservation, closed-form feature-weighted inner product and
  fidelity formulas, and specialization to Construction 1 at $\theta_i = \pi$.

## Main definitions

* `Papers.arxiv_2307_03118.zTwirl`: multi-qubit $Z$-twirl operator
  $Z^x = \bigotimes_{i=1}^n Z^{x_i}$, coinciding with `InformationTheory.Coding.PauliOp.pauliZ`.
* `Papers.arxiv_2307_03118.QuantumTrapdoorFunction`: formal QTF tuple structure (Definition 1).
* `Papers.arxiv_2307_03118.qprfQTF`: canonical QPRF/phase-oracle QTF instantiation.
* `Papers.arxiv_2307_03118.phaseEncodedState`, `Papers.arxiv_2307_03118.peprsState`:
  Construction 1 (`cons:PEPRS`) states.
* `Papers.arxiv_2307_03118.rzTwirl`, `Papers.arxiv_2307_03118.paramPhaseEncodedState`,
  `Papers.arxiv_2307_03118.ppeprsState`: Construction 2 (`cons:PPEPRS`) operators and states.

## Main results

* `Papers.arxiv_2307_03118.zTwirl_eq_pauliOp_toLin`: `zTwirl x` agrees with the canonical
  `PaperLib` multi-qubit Pauli operator `(PauliOp.pauliZ x).toLin`.
* `Papers.arxiv_2307_03118.peprsState_eq_zTwirl_phaseState`: Construction 1 equals
  $Z^x \ket{\mathrm{PRS}(k)}$ via diagonal commutation.
* `Papers.arxiv_2307_03118.peprs_preserves_distinguishability`: Construction 1 preserves every
  unitarily invariant distinguishability measure $\mathbb{D}$ on $(\ket{x}, \ket{x'})$.
* `Papers.arxiv_2307_03118.ppeprsState_eq_rzTwirl_phaseState`: Construction 2 equals
  $RZ(\theta)^x \ket{\mathrm{PRS}(k)}$ via diagonal commutation.
* `Papers.arxiv_2307_03118.ppeprs_preserves_distinguishability`,
  `Papers.arxiv_2307_03118.inner_ppeprsState`,
  `Papers.arxiv_2307_03118.pureFidelity_ppeprsState`: Construction 2 preserves all unitarily
  invariant distinguishability measures and yields exact feature-weighted fidelity
  $\prod_{i : x_i \neq x'_i} \cos^2(\theta_i / 2)$.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2307_03118

/-! ### 1. Multi-qubit $Z$-twirl operator $Z^x$ and Definition 1 (Quantum Trapdoor Function) -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma neg_one_pow_zmod2_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (∏ a ∈ s, (-1 : ℂ) ^ (f a).val) = (-1 : ℂ) ^ (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases (f a) with ha | ha <;>
      rcases zmod2_cases (∑ x ∈ t, f x) with ht | ht <;>
      simp [ha, ht, hv1]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h2]

private lemma norm_prod_neg_one_pow {n : ℕ} (x y : Fin n → ZMod 2) :
    ‖∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-- Multi-qubit $Z$-twirl operator $Z^x := \bigotimes_{i=1}^n Z^{x_i}$ acting diagonally on
`QubitState n` by $\ket{y} \mapsto (-1)^{x \cdot y} \ket{y}$ (`main.tex:331`). -/
def zTwirl {n : ℕ} (x : Fin n → ZMod 2) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  diagUnitary (fun y ↦ ∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val) (norm_prod_neg_one_pow x)

@[simp]
theorem zTwirl_apply {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitState n) (y : Fin n → ZMod 2) :
    (zTwirl x ψ).ofLp y = (∏ i : Fin n, (-1 : ℂ) ^ (x i * y i).val) * ψ.ofLp y := by
  rw [zTwirl, diagUnitary_apply]

/-- Coordinate action of `zTwirl x` written in terms of the binary dot product $x \cdot y$. -/
theorem zTwirl_apply_dot {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitState n) (y : Fin n → ZMod 2) :
    (zTwirl x ψ).ofLp y = (-1 : ℂ) ^ (∑ i : Fin n, x i * y i).val * ψ.ofLp y := by
  rw [zTwirl_apply, neg_one_pow_zmod2_sum]

/-- `zTwirl x` agrees pointwise with the canonical `PaperLib` multi-qubit Pauli operator
`(InformationTheory.Coding.PauliOp.pauliZ x).toLin`. -/
theorem zTwirl_eq_pauliOp_toLin {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitState n) :
    zTwirl x ψ = (PauliOp.pauliZ x).toLin ψ := by
  ext y
  rw [zTwirl_apply, PauliOp.toLin_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  change _ = ∑ z : Fin n → ZMod 2, (PauliOp.pauliZ x).toMatrix y z * ψ.ofLp z
  rw [Finset.sum_eq_single y]
  · simp [PauliOp.toMatrix_apply, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ]
  · intro z _ hzy
    have hyz : y ≠ z := hzy.symm
    simp [PauliOp.toMatrix_apply, PauliOp.xVec_pauliZ, hyz]
  · intro h
    exact (h (Finset.mem_univ y)).elim

/-- Every $Z$-twirl operator is an involution: $Z^x Z^x = I$. -/
@[simp]
theorem zTwirl_involutive {n : ℕ} (x : Fin n → ZMod 2) (ψ : QubitState n) :
    zTwirl x (zTwirl x ψ) = ψ := by
  ext y
  rw [zTwirl_apply_dot, zTwirl_apply_dot, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- Every $Z$-twirl operator commutes with every binary phase oracle $O_r$. -/
theorem zTwirl_comm_phaseOracle {n : ℕ} (x : Fin n → ZMod 2)
    (r : (Fin n → ZMod 2) → ZMod 2) (ψ : QubitState n) :
    phaseOracle r (zTwirl x ψ) = zTwirl x (phaseOracle r ψ) := by
  ext y
  simp only [phaseOracle_apply, zTwirl_apply]
  ring

/-- **Definition 1** (Quantum Trapdoor Function, recalling Coladangelo 2023;
`main.tex:328-330`): a tuple
$(\mathrm{GenTR}, \mathrm{GenEV}, \mathrm{Eval}, \mathrm{Invert})$ on $n$ qubits with trapdoor
key space `Tr`, where $\mathrm{GenEV}(\mathrm{tr})$ produces a normalized evaluation state,
$\mathrm{Eval}(\ket{\mathrm{eval}}, x) = Z^x \ket{\mathrm{eval}}$, and
$\mathrm{Invert}(\mathrm{tr}, \ket{\phi})$ recovers $\ket{x}$. -/
@[ext]
structure QuantumTrapdoorFunction (n : ℕ) (Tr : Type*) where
  /-- Trapdoor generator outputting a trapdoor key $\mathrm{tr} \in \mathrm{Tr}$. -/
  genTR : Tr
  /-- Evaluation-key state generator $\mathrm{GenEV}(\mathrm{tr}) \mapsto \ket{\mathrm{eval}}$. -/
  genEV : Tr → QubitState n
  /-- Evaluation map $\mathrm{Eval}(\ket{\mathrm{eval}}, x) = Z^x \ket{\mathrm{eval}}$. -/
  eval : QubitState n → (Fin n → ZMod 2) → QubitState n
  /-- Trapdoor inversion algorithm $\mathrm{Invert}(\mathrm{tr}, \ket{\phi}) \mapsto \ket{x}$. -/
  invert : Tr → QubitState n → QubitState n
  /-- Every generated evaluation key state is a valid unit quantum state. -/
  genEV_isQuantumState : ∀ tr : Tr, IsQuantumState (genEV tr)
  /-- Evaluation applies the $Z$-twirl $Z^x$ to the evaluation key state. -/
  eval_eq_zTwirl : ∀ (ψ : QubitState n) (x : Fin n → ZMod 2), eval ψ x = zTwirl x ψ
  /-- Correctness of trapdoor inversion:
  $\mathrm{Invert}(\mathrm{tr}, \mathrm{Eval}(\mathrm{GenEV}(\mathrm{tr}), x)) = \ket{x}$. -/
  invert_eval : ∀ (tr : Tr) (x : Fin n → ZMod 2), invert tr (eval (genEV tr) x) = ket x

/-! ### 2. Construction 1 (`cons:PEPRS`): Phase-Encoded PRS Construction -/

/-- Phase-encoded quantum state $\ket{\phi_x} = Z^x \ket{+}^{\otimes n}$ from Construction 1,
step 1 (`main.tex:335`). -/
def phaseEncodedState {n : ℕ} (x : Fin n → ZMod 2) : QubitState n :=
  zTwirl x (plusState n)

/-- Phase-encoded state $\ket{\phi_x} = Z^x \ket{+}^{\otimes n}$ coincides with the Walsh--Hadamard
transform $H^{\otimes n} \ket{x}$ of the computational basis state $\ket{x}$. -/
theorem phaseEncodedState_eq_hadamardOp_ket {n : ℕ} (x : Fin n → ZMod 2) :
    phaseEncodedState x = hadamardOp n (ket x) := by
  ext y
  rw [phaseEncodedState, zTwirl_apply_dot, plusState_apply, hadamardOp_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm]
  congr 3
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)

/-- Every phase-encoded state $\ket{\phi_x}$ is a valid quantum state. -/
theorem isQuantumState_phaseEncodedState {n : ℕ} (x : Fin n → ZMod 2) :
    IsQuantumState (phaseEncodedState x) :=
  isQuantumState_map_unitary (zTwirl x) (isQuantumState_plusState n)

/-- **Construction 1** (`\label{cons:PEPRS}`, `main.tex:332-340`): given classical input
$x \in \mathbb{F}_2^n$ and keyed function $f_k : \mathbb{F}_2^n \to \mathbb{F}_2$, apply phase
kickback $O_{f_k}$ to $\ket{\phi_x} = Z^x \ket{+}^{\otimes n}$ to produce
$\ket{\mathrm{PRS}(x, k)}$. -/
def peprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) : QubitState n :=
  phaseOracle f_k (phaseEncodedState x)

/-- QTF commutation identity for Construction 1 (`main.tex:306, 331, 341`):
$\ket{\mathrm{PRS}(x, k)} = O_{f_k} Z^x \ket{+}^{\otimes n} = Z^x \ket{\mathrm{PRS}(k)}$. -/
theorem peprsState_eq_zTwirl_phaseState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    peprsState f_k x = zTwirl x (phaseState f_k) := by
  rw [peprsState, phaseEncodedState, zTwirl_comm_phaseOracle,
    ← phaseState_eq_phaseOracle_plusState]

/-- Equivalent factored unitary representation of Construction 1 on computational basis states:
$\ket{\mathrm{PRS}(x, k)} = O_{f_k} H^{\otimes n} \ket{x}$. -/
theorem peprsState_eq_phaseOracle_hadamard {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    peprsState f_k x = phaseOracle f_k (hadamardOp n (ket x)) := by
  rw [peprsState, phaseEncodedState_eq_hadamardOp_ket]

/-- Every Construction 1 state $\ket{\mathrm{PRS}(x, k)}$ is a valid unit quantum state. -/
theorem isQuantumState_peprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) :
    IsQuantumState (peprsState f_k x) :=
  isQuantumState_map_unitary (phaseOracle f_k) (isQuantumState_phaseEncodedState x)

/-- Exact trapdoor inversion of Construction 1 (`main.tex:328-330`): applying the trapdoor phase
oracle $O_{f_k}$ followed by $H^{\otimes n}$ deterministically recovers $\ket{x}$. -/
theorem peprs_invert {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    hadamardOp n (phaseOracle f_k (peprsState f_k x)) = ket x := by
  rw [peprsState, phaseOracle_involutive, phaseEncodedState_eq_hadamardOp_ket,
    hadamardOp_involutive]

/-- Canonical QPRF-based Quantum Trapdoor Function instantiation (`Definition 1`,
`main.tex:328-331`) built from any keyed family $f : K \to (\mathbb{F}_2^n \to \mathbb{F}_2)$
and default key `k₀ : K`. -/
def qprfQTF {n : ℕ} {K : Type*} (k₀ : K) (f : K → (Fin n → ZMod 2) → ZMod 2) :
    QuantumTrapdoorFunction n K where
  genTR := k₀
  genEV k := phaseState (f k)
  eval ψ x := zTwirl x ψ
  invert k φ := hadamardOp n (phaseOracle (f k) φ)
  genEV_isQuantumState k := isQuantumState_phaseState (f k)
  eval_eq_zTwirl _ _ := rfl
  invert_eval k x := by
    rw [← peprsState_eq_zTwirl_phaseState]
    exact peprs_invert (f k) x

/-- Construction 1 preserves the inner product with respect to both $\ket{\phi_x}$ and $\ket{x}$
(`main.tex:341`): $\langle \mathrm{PRS}(x, k) \mid \mathrm{PRS}(x', k) \rangle =
  \langle x \mid x' \rangle$. -/
theorem inner_peprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (x x' : Fin n → ZMod 2) :
    ⟪peprsState f_k x, peprsState f_k x'⟫_ℂ = ⟪ket x, ket x'⟫_ℂ := by
  rw [peprsState, peprsState, unitary_inner_eq, phaseEncodedState_eq_hadamardOp_ket,
    phaseEncodedState_eq_hadamardOp_ket, unitary_inner_eq]

/-- Construction 1 preserves pure-state fidelity (`main.tex:341`):
$F(\ket{\mathrm{PRS}(x,k)}, \ket{\mathrm{PRS}(x',k)}) = F(\ket{x}, \ket{x'}) = \delta_{x, x'}$. -/
theorem pureFidelity_peprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (x x' : Fin n → ZMod 2) :
    pureFidelity (peprsState f_k x) (peprsState f_k x') = pureFidelity (ket x) (ket x') :=
  pureFidelity_eq_of_inner_eq (inner_peprsState f_k x x')

/-- Construction 1 (`\label{cons:PEPRS}`, `main.tex:341`) preserves every unitarily invariant
quantum distinguishability measure $\mathbb{D}$:
$\mathbb{D}(\ket{\mathrm{PRS}(x, k)}, \ket{\mathrm{PRS}(x', k)}) =
  \mathbb{D}(\ket{x}, \ket{x'})$. -/
theorem peprs_preserves_distinguishability {n : ℕ} {α : Type*}
    {D : QubitState n → QubitState n → α}
    (hD : IsUnitarilyInvariantDistinguishability D)
    (f_k : (Fin n → ZMod 2) → ZMod 2) (x x' : Fin n → ZMod 2) :
    D (peprsState f_k x) (peprsState f_k x') = D (ket x) (ket x') := by
  rw [peprsState, peprsState, unitary_preserves_distinguishability hD,
    phaseEncodedState_eq_hadamardOp_ket, phaseEncodedState_eq_hadamardOp_ket,
    unitary_preserves_distinguishability hD]

/-! ### 3. Construction 2 (`cons:PPEPRS`): Parameterized Phase-Encoded PRS Construction -/

/-- Single-qubit $RZ(\theta)^b$ diagonal entry at computational basis bit $y \in \mathbb{F}_2$:
$1$ if $b = 0$, $e^{-i\theta/2}$ if $b = 1, y = 0$, and $e^{i\theta/2}$ if $b = 1, y = 1$. -/
def rzDiagEntry (θ : ℝ) (b y : ZMod 2) : ℂ :=
  if b = 0 then 1
  else Complex.exp ((((if y = 0 then -(θ / 2) else θ / 2) : ℝ) : ℂ) * Complex.I)

private lemma norm_rzDiagEntry (θ : ℝ) (b y : ZMod 2) : ‖rzDiagEntry θ b y‖ = 1 := by
  by_cases hb : b = 0
  · simp [rzDiagEntry, hb]
  · simp [rzDiagEntry, hb, Complex.norm_exp_ofReal_mul_I]

private lemma norm_prod_rzDiagEntry {n : ℕ} (θ : Fin n → ℝ) (x y : Fin n → ZMod 2) :
    ‖∏ i : Fin n, rzDiagEntry (θ i) (x i) (y i)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun i _ ↦ norm_rzDiagEntry (θ i) (x i) (y i)

/-- Parameterized multi-qubit $Z$-twirl operator
$RZ(\theta)^x := \bigotimes_{i=1}^n RZ(\theta_i)^{x_i}$ (`main.tex:343`). -/
def rzTwirl {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → ZMod 2) : QubitState n ≃ₗᵢ[ℂ] QubitState n :=
  diagUnitary (fun y ↦ ∏ i : Fin n, rzDiagEntry (θ i) (x i) (y i)) (norm_prod_rzDiagEntry θ x)

@[simp]
theorem rzTwirl_apply {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → ZMod 2) (ψ : QubitState n)
    (y : Fin n → ZMod 2) :
    (rzTwirl θ x ψ).ofLp y = (∏ i : Fin n, rzDiagEntry (θ i) (x i) (y i)) * ψ.ofLp y := by
  rw [rzTwirl, diagUnitary_apply]

/-- Since $RZ(\theta)^x$ is a diagonal unitary, it commutes with every binary phase oracle $O_r$
(and hence with the QTF construction; `main.tex:343`). -/
theorem rzTwirl_comm_phaseOracle {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → ZMod 2)
    (r : (Fin n → ZMod 2) → ZMod 2) (ψ : QubitState n) :
    phaseOracle r (rzTwirl θ x ψ) = rzTwirl θ x (phaseOracle r ψ) := by
  ext y
  simp only [phaseOracle_apply, rzTwirl_apply]
  ring

/-- Parameterized phase-encoded state $\ket{\phi_{x, \theta}} = RZ(\theta)^x \ket{+}^{\otimes n}$
from Construction 2, step 1 (`main.tex:347`). -/
def paramPhaseEncodedState {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → ZMod 2) : QubitState n :=
  rzTwirl θ x (plusState n)

/-- Every parameterized phase-encoded state $\ket{\phi_{x, \theta}}$ is a valid quantum state. -/
theorem isQuantumState_paramPhaseEncodedState {n : ℕ} (θ : Fin n → ℝ) (x : Fin n → ZMod 2) :
    IsQuantumState (paramPhaseEncodedState θ x) :=
  isQuantumState_map_unitary (rzTwirl θ x) (isQuantumState_plusState n)

/-- **Construction 2** (`\label{cons:PPEPRS}`, `main.tex:344-352`): given input
$x \in \mathbb{F}_2^n$, feature weights $\theta : \mathrm{Fin}\, n \to \mathbb{R}$, and keyed
function $f_k : \mathbb{F}_2^n \to \mathbb{F}_2$, apply phase kickback $O_{f_k}$ to
$\ket{\phi_{x, \theta}} = RZ(\theta)^x \ket{+}^{\otimes n}$ to produce
$\ket{\mathrm{PRS}(x, k, \theta)}$. -/
def ppeprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (θ : Fin n → ℝ)
    (x : Fin n → ZMod 2) : QubitState n :=
  phaseOracle f_k (paramPhaseEncodedState θ x)

/-- QTF commutation identity for Construction 2 (`main.tex:343`):
$\ket{\mathrm{PRS}(x, k, \theta)} = RZ(\theta)^x \ket{\mathrm{PRS}(k)}$. -/
theorem ppeprsState_eq_rzTwirl_phaseState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (θ : Fin n → ℝ) (x : Fin n → ZMod 2) :
    ppeprsState f_k θ x = rzTwirl θ x (phaseState f_k) := by
  rw [ppeprsState, paramPhaseEncodedState, rzTwirl_comm_phaseOracle,
    ← phaseState_eq_phaseOracle_plusState]

/-- Every Construction 2 state $\ket{\mathrm{PRS}(x, k, \theta)}$ is a valid unit quantum state. -/
theorem isQuantumState_ppeprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (θ : Fin n → ℝ)
    (x : Fin n → ZMod 2) :
    IsQuantumState (ppeprsState f_k θ x) :=
  isQuantumState_map_unitary (phaseOracle f_k) (isQuantumState_paramPhaseEncodedState θ x)

/-- Construction 2 (`\label{cons:PPEPRS}`, `main.tex:344-352`) preserves every unitarily
invariant quantum distinguishability measure $\mathbb{D}$ on the parameterized encodings
$(\ket{\phi_{x, \theta}}, \ket{\phi_{x', \theta}})$. -/
theorem ppeprs_preserves_distinguishability {n : ℕ} {α : Type*}
    {D : QubitState n → QubitState n → α}
    (hD : IsUnitarilyInvariantDistinguishability D)
    (f_k : (Fin n → ZMod 2) → ZMod 2) (θ : Fin n → ℝ) (x x' : Fin n → ZMod 2) :
    D (ppeprsState f_k θ x) (ppeprsState f_k θ x') =
      D (paramPhaseEncodedState θ x) (paramPhaseEncodedState θ x') := by
  rw [ppeprsState, ppeprsState, unitary_preserves_distinguishability hD]

private lemma exp_neg_I_add_exp_I_div_two (r : ℝ) :
    (2 : ℂ)⁻¹ * (Complex.exp (((-r : ℝ) : ℂ) * Complex.I) +
      Complex.exp ((r : ℂ) * Complex.I)) = (Real.cos r : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma star_exp_ofReal_mul_I (r : ℝ) :
    starRingEnd ℂ (Complex.exp ((r : ℂ) * Complex.I)) =
      Complex.exp (((-r : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf

private lemma single_qubit_rz_inner (θ : ℝ) (b b' : ZMod 2) :
    (2 : ℂ)⁻¹ * ∑ y : ZMod 2, rzDiagEntry θ b' y * starRingEnd ℂ (rzDiagEntry θ b y) =
      if b = b' then 1 else (Real.cos (θ / 2) : ℂ) := by
  have hsum : ∀ g : ZMod 2 → ℂ, ∑ y : ZMod 2, g y = g 0 + g 1 := fun g ↦ by
    change ∑ y : Fin 2, g y = g 0 + g 1
    exact Fin.sum_univ_two g
  rw [hsum]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases b' with rfl | rfl
  · simp [rzDiagEntry]
    ring
  · simp only [rzDiagEntry, h10, ↓reduceIte, map_one, mul_one, h10.symm]
    exact exp_neg_I_add_exp_I_div_two (θ / 2)
  · simp only [rzDiagEntry, h10, ↓reduceIte, one_mul, star_exp_ofReal_mul_I, neg_neg]
    rw [add_comm]
    exact exp_neg_I_add_exp_I_div_two (θ / 2)
  · simp only [rzDiagEntry, h10, ↓reduceIte, star_exp_ofReal_mul_I, neg_neg, ← Complex.exp_add]
    have h0a : (((-(θ / 2) : ℝ) : ℂ) * Complex.I + (((θ / 2 : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast; ring
    have h0b : (((θ / 2 : ℝ) : ℂ) * Complex.I + (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) = 0 := by
      push_cast; ring
    rw [h0a, h0b, Complex.exp_zero]
    ring

/-- Exact closed-form inner product of parameterized phase-encoded states:
$\langle \phi_{x, \theta} \mid \phi_{x', \theta} \rangle = \prod_{i=1}^n \text{(if } x_i =
  x'_i \text{ then } 1 \text{ else } \cos(\theta_i / 2))$. -/
theorem inner_paramPhaseEncodedState {n : ℕ} (θ : Fin n → ℝ) (x x' : Fin n → ZMod 2) :
    ⟪paramPhaseEncodedState θ x, paramPhaseEncodedState θ x'⟫_ℂ =
      ∏ i : Fin n, if x i = x' i then (1 : ℂ) else (Real.cos (θ i / 2) : ℂ) := by
  have hinv_sq :
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
        ∏ _ : Fin n, (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow]
  rw [PiLp.inner_apply]
  have hterm : ∀ y : Fin n → ZMod 2,
      inner ℂ ((paramPhaseEncodedState θ x).ofLp y) ((paramPhaseEncodedState θ x').ofLp y) =
        ∏ i : Fin n, (2 : ℂ)⁻¹ *
          (rzDiagEntry (θ i) (x' i) (y i) * starRingEnd ℂ (rzDiagEntry (θ i) (x i) (y i))) := by
    intro y
    simp only [paramPhaseEncodedState, rzTwirl_apply, plusState_apply, RCLike.inner_apply,
      map_mul, Complex.conj_ofReal, map_prod]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hinv_sq]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (i : Fin n) (b : ZMod 2) ↦
      (2 : ℂ)⁻¹ * (rzDiagEntry (θ i) (x' i) b * starRingEnd ℂ (rzDiagEntry (θ i) (x i) b)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  exact single_qubit_rz_inner (θ i) (x i) (x' i)

/-- Exact closed-form inner product of Construction 2 PRS states:
$\langle \mathrm{PRS}(x, k, \theta) \mid \mathrm{PRS}(x', k, \theta) \rangle =
  \prod_{i=1}^n \text{(if } x_i = x'_i \text{ then } 1 \text{ else } \cos(\theta_i / 2))$. -/
theorem inner_ppeprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (θ : Fin n → ℝ)
    (x x' : Fin n → ZMod 2) :
    ⟪ppeprsState f_k θ x, ppeprsState f_k θ x'⟫_ℂ =
      ∏ i : Fin n, if x i = x' i then (1 : ℂ) else (Real.cos (θ i / 2) : ℂ) := by
  rw [ppeprsState, ppeprsState, unitary_inner_eq, inner_paramPhaseEncodedState]

/-- Exact closed-form feature-weighted pure-state fidelity for Construction 2 (`cons:PPEPRS`):
$F(\ket{\mathrm{PRS}(x, k, \theta)}, \ket{\mathrm{PRS}(x', k, \theta)}) =
  \prod_{i=1}^n \text{(if } x_i = x'_i \text{ then } 1 \text{ else } \cos^2(\theta_i / 2))$. -/
theorem pureFidelity_ppeprsState {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2) (θ : Fin n → ℝ)
    (x x' : Fin n → ZMod 2) :
    pureFidelity (ppeprsState f_k θ x) (ppeprsState f_k θ x') =
      ∏ i : Fin n, if x i = x' i then (1 : ℝ) else Real.cos (θ i / 2) ^ 2 := by
  rw [pureFidelity_eq_norm_inner_sq, inner_ppeprsState, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : x i = x' i
  · simp [h]
  · simp only [h, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Specialization of Construction 2 at uniform weights $\theta_i = \pi$: the fidelity recovers
Construction 1 identically (`F = 1` if `x = x'`, and `0` otherwise). -/
theorem pureFidelity_ppeprsState_pi {n : ℕ} (f_k : (Fin n → ZMod 2) → ZMod 2)
    (x x' : Fin n → ZMod 2) :
    pureFidelity (ppeprsState f_k (fun _ ↦ Real.pi) x) (ppeprsState f_k (fun _ ↦ Real.pi) x') =
      pureFidelity (peprsState f_k x) (peprsState f_k x') := by
  rw [pureFidelity_ppeprsState, pureFidelity_peprsState, pureFidelity_ket_ket]
  by_cases h : x = x'
  · subst h
    simp
  · have hex : ∃ i : Fin n, x i ≠ x' i := Function.ne_iff.mp h
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, Real.cos_pi_div_two])

end Papers.arxiv_2307_03118
