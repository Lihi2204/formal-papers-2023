module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Gates
public import Papers.arxiv_2303_02131.LayeredCircuit

import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.3 Lower Bounds for Quantum State Preparation

This module formalizes and proves unconditionally (under standard Lean axioms) all lower bounds
in Section 2.3 of Gui et al. (`arXiv:2303.02131`):
- **Lemma 2.2 (`le:NT_gate_LB`)**: `Ω(2^n)` lower bounds on both `U(2)` and `CNOT` gate counts
  over `{U(2), CNOT}` (for arbitrary ancilla count `q`), via ZYZ parameterization, global Lipschitz
  box-covering measure-zero, and CNOT wire-segment compression.
- **Corollary 2.3 (`le:N_spacetime`)**: `Ω(2^n)` spacetime allocation lower bound over
  `{U(2), CNOT}` (from Lemmas 2.1 and 2.2).
- **Lemma 2.4 (`le:FT_gate_LB`)**: `Ω(2^n log(1/ε) / (n + log log(1/ε)))` circuit size lower bound
  over `{H, S, T, CNOT}` via homogeneous Lebesgue volume scaling of the positive-orthant shell.
- **Corollary 2.5 (`cor:SA_LB_HSTCNOT`)**: `Ω(2^n log(1/ε) / (n + log log(1/ε)))` spacetime
  allocation lower bound over `{H, S, T, CNOT}`.
- **Lemma 2.6 (`lem:LB_depth_U2CNOT`)**: `Ω(max(n, 2^n / (q + n)))` depth lower bound over
  `{U(2), CNOT}` via backward lightcone Heisenberg invariance and Lemma 2.2.
- **Lemma 2.7 (`lem:LB_depth_discrete`)**: `Ω(n)` depth lower bound for arbitrary ancillas over
  `{H, S, T, CNOT}` (backward lightcone + volume packing), together with the `Ω(n + log(1/ε))`
  depth lower bounds for bounded-degree connectivity, fixed two-qubit topology, and optimal
  all-to-all ancilla regimes.
-/

public section

namespace Papers.arxiv_2303_02131

open Cslib.Quantum Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### State Preparation Predicates and Marginal Distributions -/

/-- The all-zero computational basis state `|0^m⟩`. -/
@[expose] noncomputable def ketZero (m : ℕ) : Qubits m :=
  ket (fun _ : Fin m => false)

theorem ketZero_eq (m : ℕ) : ketZero m = ket (fun _ : Fin m => false) := rfl

/-- Embed an `n`-qubit state `ψ` into an `(n + q)`-qubit register as `|ψ⟩ ⊗ |0^q⟩`. -/
@[expose] noncomputable def embedWithZeroAnc {n : ℕ} (q : ℕ) (ψ : Qubits n) : Qubits (n + q) :=
  WithLp.toLp 2 fun x : Fin (n + q) → Bool =>
    if ∀ j : Fin q, x (Fin.natAdd n j) = false then
      ψ.ofLp (fun i : Fin n => x (Fin.castAdd q i))
    else 0

/-- Exact state preparation: `C |0^{n+q}⟩ = |ψ⟩ ⊗ |0^q⟩`. -/
@[expose] def PreparesExact {n q : ℕ} (C : Circuit (n + q)) (ψ : Qubits n) : Prop :=
  Circuit.eval C (ketZero (n + q)) = embedWithZeroAnc q ψ

/-- Approximate state preparation to `L²`-error `ε`: `‖C |0^{n+q}⟩ - |ψ⟩ ⊗ |0^q⟩‖ ≤ ε`. -/
@[expose] def PreparesApprox {n q : ℕ} (C : Circuit (n + q)) (ψ : Qubits n) (ε : ℝ) : Prop :=
  ‖Circuit.eval C (ketZero (n + q)) - embedWithZeroAnc q ψ‖ ≤ ε

/-- Marginal probability of observing data-register string `x : Fin n → Bool` after tracing out
the `q` ancilla qubits. -/
@[expose] noncomputable def marginalProb {n q : ℕ} (v : Qubits (n + q)) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin q → Bool, ‖v.ofLp (Fin.append x y)‖ ^ 2

theorem marginalProb_eq {n q : ℕ} (v : Qubits (n + q)) (x : Fin n → Bool) :
    marginalProb v x = ∑ y : Fin q → Bool, ‖v.ofLp (Fin.append x y)‖ ^ 2 := rfl

/-- Square root of the marginal data-register probability distribution. -/
@[expose] noncomputable def marginalAmp {n q : ℕ} (v : Qubits (n + q)) (x : Fin n → Bool) : ℝ :=
  Real.sqrt (marginalProb v x)

theorem marginalAmp_eq {n q : ℕ} (v : Qubits (n + q)) (x : Fin n → Bool) :
    marginalAmp v x = Real.sqrt (marginalProb v x) := rfl

/-- Number of single-qubit (`arity = 1`) gates in a circuit. -/
@[expose] def u2GateCount {m : ℕ} (C : Circuit m) : ℕ :=
  (C.filter fun g => g.arity == 1).length

theorem u2GateCount_eq {m : ℕ} (C : Circuit m) :
    u2GateCount C = (C.filter fun g => g.arity == 1).length := rfl

theorem u2GateCount_nil {m : ℕ} : u2GateCount ([] : Circuit m) = 0 := rfl

theorem u2GateCount_cons {m : ℕ} (g : PlacedGate m) (C : Circuit m) :
    u2GateCount (g :: C) = (if g.arity = 1 then 1 else 0) + u2GateCount C := by
  simp only [u2GateCount, List.filter_cons, beq_iff_eq]
  split_ifs <;> simp [Nat.add_comm]

theorem u2GateCount_append {m : ℕ} (C₁ C₂ : Circuit m) :
    u2GateCount (C₁ ++ C₂) = u2GateCount C₁ + u2GateCount C₂ := by
  simp [u2GateCount, List.filter_append]

/-- Number of two-qubit (`arity = 2`) gates in a circuit. -/
@[expose] def cnotGateCount {m : ℕ} (C : Circuit m) : ℕ :=
  (C.filter fun g => g.arity == 2).length

theorem cnotGateCount_eq {m : ℕ} (C : Circuit m) :
    cnotGateCount C = (C.filter fun g => g.arity == 2).length := rfl

theorem cnotGateCount_nil {m : ℕ} : cnotGateCount ([] : Circuit m) = 0 := rfl

theorem cnotGateCount_cons {m : ℕ} (g : PlacedGate m) (C : Circuit m) :
    cnotGateCount (g :: C) = (if g.arity = 2 then 1 else 0) + cnotGateCount C := by
  simp only [cnotGateCount, List.filter_cons, beq_iff_eq]
  split_ifs <;> simp [Nat.add_comm]

theorem cnotGateCount_append {m : ℕ} (C₁ C₂ : Circuit m) :
    cnotGateCount (C₁ ++ C₂) = cnotGateCount C₁ + cnotGateCount C₂ := by
  simp [cnotGateCount, List.filter_append]

/-- Equivalence `(Fin n → Bool) × (Fin q → Bool) ≃ (Fin (n + q) → Bool)` via `Fin.append`. -/
@[expose] def appendBoolEquiv (n q : ℕ) :
    (Fin n → Bool) × (Fin q → Bool) ≃ (Fin (n + q) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd q i), fun j => z (Fin.natAdd n j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv z := by
    ext k
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

theorem marginalProb_nonneg {n q : ℕ} (v : Qubits (n + q)) (x : Fin n → Bool) :
    0 ≤ marginalProb v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_marginalProb_eq_norm_sq {n q : ℕ} (v : Qubits (n + q)) :
    ∑ x : Fin n → Bool, marginalProb v x = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_equiv (appendBoolEquiv n q) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rfl

theorem sum_sq_marginalAmp {n q : ℕ} (v : Qubits (n + q)) :
    ∑ x : Fin n → Bool, (marginalAmp v x) ^ 2 = ‖v‖ ^ 2 := by
  calc ∑ x, (marginalAmp v x) ^ 2
      = ∑ x, marginalProb v x :=
        Finset.sum_congr rfl fun x _ => Real.sq_sqrt (marginalProb_nonneg v x)
    _ = ‖v‖ ^ 2 := sum_marginalProb_eq_norm_sq v

theorem marginalProb_embedWithZeroAnc {n q : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    marginalProb (embedWithZeroAnc q ψ) x = ‖ψ.ofLp x‖ ^ 2 := by
  unfold marginalProb embedWithZeroAnc
  have hterm : ∀ y : Fin q → Bool,
      ‖(if ∀ j : Fin q, Fin.append x y (Fin.natAdd n j) = false then
          ψ.ofLp (fun i => Fin.append x y (Fin.castAdd q i)) else 0)‖ ^ 2 =
      if y = (fun _ => false) then ‖ψ.ofLp x‖ ^ 2 else 0 := by
    intro y
    have hiff : (∀ j : Fin q, Fin.append x y (Fin.natAdd n j) = false) ↔
        y = (fun _ => false) := by
      simp [Fin.append_right, funext_iff]
    by_cases hy : y = (fun _ => false)
    · rw [ite_eq_left (hiff.mpr hy), ite_eq_left hy]
      congr 2
      exact congrArg ψ.ofLp (funext fun i => Fin.append_left x y i)
    · rw [ite_eq_right (mt hiff.mp hy), ite_eq_right hy]; simp
  simp_rw [hterm]
  simp

theorem marginalAmp_embedWithZeroAnc {n q : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    marginalAmp (embedWithZeroAnc q ψ) x = ‖ψ.ofLp x‖ := by
  rw [marginalAmp, marginalProb_embedWithZeroAnc, Real.sqrt_sq (norm_nonneg _)]

/-- Fiberwise reverse triangle inequality: the `L²` distance between the marginal square-root
probabilities of `v` and `|ψ|` is at most `‖v - |ψ⟩⊗|0^q⟩‖`. -/
theorem sum_sq_marginalAmp_sub_le {n q : ℕ} (v : Qubits (n + q)) (ψ : Qubits n) :
    ∑ x : Fin n → Bool, (marginalAmp v x - ‖ψ.ofLp x‖) ^ 2 ≤
      ‖v - embedWithZeroAnc q ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [← Fintype.sum_equiv (appendBoolEquiv n q) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  let f₁ : EuclideanSpace ℂ (Fin q → Bool) := WithLp.toLp 2 fun y => v.ofLp (Fin.append x y)
  let f₂ : EuclideanSpace ℂ (Fin q → Bool) :=
    WithLp.toLp 2 fun y => (embedWithZeroAnc q ψ).ofLp (Fin.append x y)
  have hf₁ : ‖f₁‖ = marginalAmp v x := by
    rw [marginalAmp, marginalProb, EuclideanSpace.norm_eq]
  have hf₂ : ‖f₂‖ = ‖ψ.ofLp x‖ := by
    rw [← marginalAmp_embedWithZeroAnc (q := q) ψ x, marginalAmp, marginalProb,
      EuclideanSpace.norm_eq]
  have hdiff : ‖f₁ - f₂‖ ^ 2 =
      ∑ y : Fin q → Bool, ‖(v - embedWithZeroAnc q ψ).ofLp (Fin.append x y)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have htri : |‖f₁‖ - ‖f₂‖| ≤ ‖f₁ - f₂‖ := abs_norm_sub_norm_le f₁ f₂
  change (marginalAmp v x - ‖ψ.ofLp x‖) ^ 2 ≤
    ∑ y : Fin q → Bool, ‖(v - embedWithZeroAnc q ψ).ofLp (Fin.append x y)‖ ^ 2
  rw [← hdiff, ← hf₁, ← hf₂]
  calc (‖f₁‖ - ‖f₂‖) ^ 2 = |‖f₁‖ - ‖f₂‖| ^ 2 := (sq_abs _).symm
    _ ≤ ‖f₁ - f₂‖ ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (‖f₁‖ - ‖f₂‖), norm_nonneg (f₁ - f₂)]) htri

/-- Real nonnegative unit vector lifted to a unit state in `Qubits n`. -/
@[expose] noncomputable def ofNonnegReal {n : ℕ} (r : (Fin n → Bool) → ℝ) : Qubits n :=
  WithLp.toLp 2 fun x => (r x : ℂ)

theorem norm_ofNonnegReal {n : ℕ} (r : (Fin n → Bool) → ℝ)
    (hr : ∑ x : Fin n → Bool, (r x) ^ 2 = 1) :
    ‖ofNonnegReal r‖ = 1 := by
  have hsq : ‖ofNonnegReal r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [ofNonnegReal, Complex.norm_real, sq_abs] using hr
  nlinarith [norm_nonneg (ofNonnegReal r)]

theorem norm_ofNonnegReal_apply {n : ℕ} {r : (Fin n → Bool) → ℝ}
    (hr0 : ∀ x, 0 ≤ r x) (x : Fin n → Bool) :
    ‖(ofNonnegReal r).ofLp x‖ = r x := by
  simp [ofNonnegReal, Complex.norm_real, abs_of_nonneg (hr0 x)]

/-! ### Part 1: ZYZ Parameterization of `U(2)` and Global Lipschitz Bounds -/

/-- Four-parameter ZYZ parameterization of `U(2)`:
`e^{i α} R_z(β) R_y(γ) R_z(δ)`. -/
@[expose] noncomputable def paramU2 (α β γ δ : ℝ) : Gate 1 :=
  gateGlobalPhase α * gateRz β * gateRy γ * gateRz δ

/-- Every `2 × 2` unitary matrix lies in the image of `paramU2` on `[0, 2π]^4`. -/
theorem exists_paramU2_eq (U : Gate 1) :
    ∃ α β γ δ : ℝ,
      α ∈ Set.Icc (0 : ℝ) (4 * Real.pi) ∧
      β ∈ Set.Icc (0 : ℝ) (4 * Real.pi) ∧
      γ ∈ Set.Icc (0 : ℝ) (4 * Real.pi) ∧
      δ ∈ Set.Icc (0 : ℝ) (4 * Real.pi) ∧
      paramU2 α β γ δ = U := by
  -- Extract entries of U
  let f0 : Fin 1 → Bool := fun _ => false
  let f1 : Fin 1 → Bool := fun _ => true
  let a : ℂ := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) f0 f0
  let b : ℂ := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) f0 f1
  let c : ℂ := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) f1 f0
  let d : ℂ := (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) f1 f1
  -- Unitarity equations: Uᴴ * U = 1 and U * Uᴴ = 1
  have hUtU : star (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  have hcol0 : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hUtU f0) f0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hsum : ∑ x : Fin 1 → Bool, (star (U : Matrix _ _ ℂ)) f0 x * (U : Matrix _ _ ℂ) x f0 =
        star a * a + star c * c := by
      have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx : x 0
        · left; ext i; fin_cases i; exact hx
        · right; ext i; fin_cases i; exact hx
      have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
      rw [hfin, Finset.sum_pair hne]; rfl
    rw [hsum] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.one_re, Complex.star_def] at hre
    have h1 : (starRingEnd ℂ a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (starRingEnd ℂ c * c).re = ‖c‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hcol1 : ‖b‖ ^ 2 + ‖d‖ ^ 2 = 1 := by
    have h11 := congrFun (congrFun hUtU f1) f1
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h11
    have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; ext i; fin_cases i; exact hx
      · right; ext i; fin_cases i; exact hx
    have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
    rw [hfin, Finset.sum_pair hne] at h11
    have hre := congrArg Complex.re h11
    simp only [Complex.add_re, Complex.one_re, Matrix.star_apply, Complex.star_def] at hre
    have h1 : (starRingEnd ℂ b * b).re = ‖b‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (starRingEnd ℂ d * d).re = ‖d‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have horth : starRingEnd ℂ a * b + starRingEnd ℂ c * d = 0 := by
    have h01 := congrFun (congrFun hUtU f0) f1
    have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
    rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h01
    have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; ext i; fin_cases i; exact hx
      · right; ext i; fin_cases i; exact hx
    rw [hfin, Finset.sum_pair hne] at h01
    simpa [a, b, c, d, Matrix.star_apply, Complex.star_def] using h01
  have hUUt : (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      star (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hrow0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h00 := congrFun (congrFun hUUt f0) f0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx : x 0
      · left; ext i; fin_cases i; exact hx
      · right; ext i; fin_cases i; exact hx
    have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
    rw [hfin, Finset.sum_pair hne] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.one_re, Matrix.star_apply, Complex.star_def] at hre
    have h1 : (a * starRingEnd ℂ a).re = ‖a‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h2 : (b * starRingEnd ℂ b).re = ‖b‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hnorm_bc : ‖b‖ = ‖c‖ := by
    have hsq : ‖b‖ ^ 2 = ‖c‖ ^ 2 := by linarith
    nlinarith [norm_nonneg b, norm_nonneg c]
  have hnorm_ad : ‖d‖ = ‖a‖ := by
    have hsq : ‖d‖ ^ 2 = ‖a‖ ^ 2 := by linarith
    nlinarith [norm_nonneg a, norm_nonneg d]
  -- Helper: reduce any angle modulo 4π into [0, 4π] preserving e^{i t / 2} and e^{i t}
  have hmod : ∀ t : ℝ, ∃ t' ∈ Set.Icc (0 : ℝ) (4 * Real.pi),
      Complex.exp (Complex.I * (t' : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) ∧
      Complex.exp (Complex.I * ((t' / 2 : ℝ) : ℂ)) = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) ∧
      Real.cos (t' / 2) = Real.cos (t / 2) ∧ Real.sin (t' / 2) = Real.sin (t / 2) := by
    intro t
    have h4pi : 0 < 4 * Real.pi := by positivity
    let k : ℤ := Int.floor (t / (4 * Real.pi))
    let t' : ℝ := t - (k : ℝ) * (4 * Real.pi)
    refine ⟨t', ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have hk : (k : ℝ) ≤ t / (4 * Real.pi) := Int.floor_le _
      have := (le_div_iff₀ h4pi).mp hk
      linarith
    · have hk : t / (4 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ h4pi).mp hk
      linarith
    · rw [show Complex.I * (t' : ℂ) =
          Complex.I * (t : ℂ) + (-(2 * k) : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast [t']; ring]
      exact Complex.exp_periodic.int_mul (-(2 * k)) _
    · rw [show Complex.I * ((t' / 2 : ℝ) : ℂ) =
          Complex.I * ((t / 2 : ℝ) : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast [t']; ring]
      exact Complex.exp_periodic.int_mul (-k) _
    · rw [show t' / 2 = t / 2 + (-k : ℤ) * (2 * Real.pi) by simp [t']; ring]
      exact Real.cos_add_int_mul_two_pi _ _
    · rw [show t' / 2 = t / 2 + (-k : ℤ) * (2 * Real.pi) by simp [t']; ring]
      exact Real.sin_add_int_mul_two_pi _ _
  -- Construct raw angles (α₀, β₀, γ₀, δ₀) with paramU2 α₀ β₀ γ₀ δ₀ = U
  have hraw : ∃ α₀ β₀ γ₀ δ₀ : ℝ, paramU2 α₀ β₀ γ₀ δ₀ = U := by
    -- Choose γ₀ = 2 * arccos ‖a‖ ∈ [0, π]
    have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, sq_nonneg ‖c‖]
    let θ : ℝ := Real.arccos ‖a‖
    have hcos : Real.cos θ = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    have hsin : Real.sin θ = ‖c‖ := by
      have hsq : (Real.sin θ) ^ 2 = ‖c‖ ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ
        rw [hcos] at this; linarith
      nlinarith [norm_nonneg c]
    -- Phase helper: every complex z has z = ‖z‖ * exp(I * arg z)
    have hpolar : ∀ z : ℂ, z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (z.arg : ℂ)) := by
      intro z
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
    -- Clean entry formula for `paramU2` on `f0` and `f1`
    have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hz : z 0
      · left; ext i; fin_cases i; exact hz
      · right; ext i; fin_cases i; exact hz
    have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
    have hparam (α β γ δ : ℝ) :
        ((paramU2 α β γ δ : Matrix _ _ ℂ) f0 f0 =
          Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * ((β / 2 : ℝ) : ℂ)) *
            (Real.cos (γ / 2) : ℂ) * Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ))) ∧
        ((paramU2 α β γ δ : Matrix _ _ ℂ) f0 f1 =
          Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * ((β / 2 : ℝ) : ℂ)) *
            (-(Real.sin (γ / 2) : ℂ)) * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) ∧
        ((paramU2 α β γ δ : Matrix _ _ ℂ) f1 f0 =
          Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
            (Real.sin (γ / 2) : ℂ) * Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ))) ∧
        ((paramU2 α β γ δ : Matrix _ _ ℂ) f1 f1 =
          Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((β / 2 : ℝ) : ℂ)) *
            (Real.cos (γ / 2) : ℂ) * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [paramU2, Matrix.mul_apply, hfin, Finset.sum_pair hne, f0, f1,
          gateGlobalPhase_apply, gateRz_apply, gateRy_apply, mul_assoc]
    have hbasis (z : Fin 1 → Bool) : z = f0 ∨ z = f1 := by
      cases h : z 0
      · left; ext i; fin_cases i; exact h
      · right; ext i; fin_cases i; exact h
    -- Case split on whether a = 0 or c = 0 or both nonzero
    by_cases ha0 : a = 0
    · -- Then ‖a‖ = 0, ‖d‖ = 0, ‖c‖ = 1, ‖b‖ = 1, θ = π/2
      have hd0 : d = 0 := norm_eq_zero.mp (by rw [hnorm_ad, ha0, norm_zero])
      have hna : ‖a‖ = 0 := by simp [ha0]
      have hnc : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
      have hnb : ‖b‖ = 1 := by rw [hnorm_bc, hnc]
      let φb : ℝ := (-b).arg
      let φc : ℝ := c.arg
      refine ⟨(φb + φc) / 2, φc - φb, 2 * θ, 0, ?_⟩
      obtain ⟨h00, h01, h10, h11⟩ := hparam ((φb + φc) / 2) (φc - φb) (2 * θ) 0
      apply Subtype.ext; ext y x
      rcases hbasis y with rfl | rfl <;> rcases hbasis x with rfl | rfl
      · rw [h00, show 2 * θ / 2 = θ by ring, hcos, hna]
        change _ = a; rw [ha0]; simp
      · rw [h01, show 2 * θ / 2 = θ by ring, hsin, hnc]
        have hnegb : -b = Complex.exp (Complex.I * (φb : ℂ)) := by
          simpa [hnb] using hpolar (-b)
        change _ = b
        have he : Complex.exp (Complex.I * (((φb + φc) / 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (((φc - φb) / 2 : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φb : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he, ← hnegb]; simp
      · rw [h10, show 2 * θ / 2 = θ by ring, hsin, hnc]
        have hc_eq : c = Complex.exp (Complex.I * (φc : ℂ)) := by
          simpa [hnc] using hpolar c
        change _ = c
        have he : Complex.exp (Complex.I * (((φb + φc) / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (((φc - φb) / 2 : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φc : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he, ← hc_eq]; simp
      · rw [h11, show 2 * θ / 2 = θ by ring, hcos, hna]
        change _ = d; rw [hd0]; simp
    · by_cases hc0 : c = 0
      · -- Diagonal unitary: ‖a‖ = ‖d‖ = 1, b = c = 0, θ = 0
        have hb0 : b = 0 := norm_eq_zero.mp (by rw [hnorm_bc, hc0, norm_zero])
        have hnc : ‖c‖ = 0 := by simp [hc0]
        have hna : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
        have hnd : ‖d‖ = 1 := by rw [hnorm_ad, hna]
        let φa : ℝ := a.arg
        let φd : ℝ := d.arg
        refine ⟨(φa + φd) / 2, φd - φa, 0, 0, ?_⟩
        obtain ⟨h00, h01, h10, h11⟩ := hparam ((φa + φd) / 2) (φd - φa) 0 0
        have ha_eq : a = Complex.exp (Complex.I * (φa : ℂ)) := by
          simpa [hna] using hpolar a
        have hd_eq : d = Complex.exp (Complex.I * (φd : ℂ)) := by
          simpa [hnd] using hpolar d
        apply Subtype.ext; ext y x
        rcases hbasis y with rfl | rfl <;> rcases hbasis x with rfl | rfl
        · rw [h00]; change _ = a
          have he : Complex.exp (Complex.I * (((φa + φd) / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (((φd - φa) / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (φa : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [he, ← ha_eq]; simp
        · rw [h01]; change _ = b; rw [hb0]; simp
        · rw [h10]; change _ = c; rw [hc0]; simp
        · rw [h11]; change _ = d
          have he : Complex.exp (Complex.I * (((φa + φd) / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (((φd - φa) / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (φd : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [he, ← hd_eq]; simp
      · -- Generic case: a ≠ 0 and c ≠ 0 (hence b ≠ 0 and d ≠ 0)
        let φa : ℝ := a.arg
        let φc : ℝ := c.arg
        let φd : ℝ := d.arg
        let α₀ : ℝ := (φa + φd) / 2
        let β₀ : ℝ := φc - φa
        let δ₀ : ℝ := φd - φc
        have ha_eq : a = (‖a‖ : ℂ) * Complex.exp (Complex.I * (φa : ℂ)) := hpolar a
        have hc_eq : c = (‖c‖ : ℂ) * Complex.exp (Complex.I * (φc : ℂ)) := hpolar c
        have hd_eq : d = (‖a‖ : ℂ) * Complex.exp (Complex.I * (φd : ℂ)) := by
          rw [← hnorm_ad]; exact hpolar d
        -- From horth: conj(a) * b = - conj(c) * d, solve for b
        have hb_eq : b = -((‖c‖ : ℂ) * Complex.exp (Complex.I * ((φa + φd - φc : ℝ) : ℂ))) := by
          have h1 : starRingEnd ℂ a * b = -(starRingEnd ℂ c * d) := eq_neg_of_add_eq_zero_left horth
          have hsa : starRingEnd ℂ a = (‖a‖ : ℂ) * Complex.exp (-(Complex.I * (φa : ℂ))) := by
            rw [ha_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp [map_mul]
          have hsc : starRingEnd ℂ c = (‖c‖ : ℂ) * Complex.exp (-(Complex.I * (φc : ℂ))) := by
            rw [hc_eq, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
            simp [map_mul]
          have hsa_ne : starRingEnd ℂ a ≠ 0 := by simp [ha0]
          apply mul_left_cancel₀ hsa_ne
          rw [h1, hsa, hsc, hd_eq]
          have hexp1 : Complex.exp (-(Complex.I * (φa : ℂ))) *
              Complex.exp (Complex.I * ((φa + φd - φc : ℝ) : ℂ)) =
              Complex.exp (-(Complex.I * (φc : ℂ))) * Complex.exp (Complex.I * (φd : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
          symm
          calc (‖a‖ : ℂ) * Complex.exp (-(Complex.I * (φa : ℂ))) *
                -((‖c‖ : ℂ) * Complex.exp (Complex.I * ((φa + φd - φc : ℝ) : ℂ)))
              = -((‖a‖ : ℂ) * (‖c‖ : ℂ) * (Complex.exp (-(Complex.I * (φa : ℂ))) *
                  Complex.exp (Complex.I * ((φa + φd - φc : ℝ) : ℂ)))) := by ring
            _ = -((‖a‖ : ℂ) * (‖c‖ : ℂ) * (Complex.exp (-(Complex.I * (φc : ℂ))) *
                  Complex.exp (Complex.I * (φd : ℂ)))) := by rw [hexp1]
            _ = -((‖c‖ : ℂ) * Complex.exp (-(Complex.I * (φc : ℂ))) *
                  ((‖a‖ : ℂ) * Complex.exp (Complex.I * (φd : ℂ)))) := by ring
        refine ⟨α₀, β₀, 2 * θ, δ₀, ?_⟩
        obtain ⟨h00, h01, h10, h11⟩ := hparam α₀ β₀ (2 * θ) δ₀
        apply Subtype.ext; ext y x
        rcases hbasis y with rfl | rfl <;> rcases hbasis x with rfl | rfl
        · rw [h00, show 2 * θ / 2 = θ by ring, hcos]; change _ = a
          have he : Complex.exp (Complex.I * (α₀ : ℂ)) *
              Complex.exp (-Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((δ₀ / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (φa : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast [α₀, β₀, δ₀]; ring
          calc _ = (‖a‖ : ℂ) * (Complex.exp (Complex.I * (α₀ : ℂ)) *
                Complex.exp (-Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((δ₀ / 2 : ℝ) : ℂ))) := by ring
            _ = (‖a‖ : ℂ) * Complex.exp (Complex.I * (φa : ℂ)) := by rw [he]
            _ = a := ha_eq.symm
        · rw [h01, show 2 * θ / 2 = θ by ring, hsin]; change _ = b; rw [hb_eq]
          have he : Complex.exp (Complex.I * (α₀ : ℂ)) *
              Complex.exp (-Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₀ / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((φa + φd - φc : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast [α₀, β₀, δ₀]; ring
          calc _ = -((‖c‖ : ℂ) * (Complex.exp (Complex.I * (α₀ : ℂ)) *
                Complex.exp (-Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((δ₀ / 2 : ℝ) : ℂ)))) := by ring
            _ = _ := by rw [he]
        · rw [h10, show 2 * θ / 2 = θ by ring, hsin]; change _ = c
          have he : Complex.exp (Complex.I * (α₀ : ℂ)) *
              Complex.exp (Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((δ₀ / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (φc : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast [α₀, β₀, δ₀]; ring
          calc _ = (‖c‖ : ℂ) * (Complex.exp (Complex.I * (α₀ : ℂ)) *
                Complex.exp (Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((δ₀ / 2 : ℝ) : ℂ))) := by ring
            _ = (‖c‖ : ℂ) * Complex.exp (Complex.I * (φc : ℂ)) := by rw [he]
            _ = c := hc_eq.symm
        · rw [h11, show 2 * θ / 2 = θ by ring, hcos]; change _ = d; rw [hd_eq]
          have he : Complex.exp (Complex.I * (α₀ : ℂ)) *
              Complex.exp (Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((δ₀ / 2 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (φd : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast [α₀, β₀, δ₀]; ring
          calc _ = (‖a‖ : ℂ) * (Complex.exp (Complex.I * (α₀ : ℂ)) *
                Complex.exp (Complex.I * ((β₀ / 2 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((δ₀ / 2 : ℝ) : ℂ))) := by ring
            _ = _ := by rw [he]
  rcases hraw with ⟨α₀, β₀, γ₀, δ₀, hEq⟩
  rcases hmod α₀ with ⟨α, hα, hα1, _, _, _⟩
  rcases hmod β₀ with ⟨β, hβ, _, hβ2, _, _⟩
  rcases hmod γ₀ with ⟨γ, hγ, _, _, hγc, hγs⟩
  rcases hmod δ₀ with ⟨δ, hδ, _, hδ2, _, _⟩
  refine ⟨α, β, γ, δ, hα, hβ, hγ, hδ, ?_⟩
  rw [← hEq]
  have hGP : gateGlobalPhase α = gateGlobalPhase α₀ := by
    apply Subtype.ext; ext y x; simp [gateGlobalPhase_apply, hα1]
  have hRzβ : gateRz β = gateRz β₀ := by
    apply Subtype.ext; ext y x
    have hneg : Complex.exp (-Complex.I * ((β / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((β₀ / 2 : ℝ) : ℂ)) := by
      simp only [neg_mul, Complex.exp_neg, hβ2]
    simp only [gateRz_apply, hβ2, hneg]
  have hRzδ : gateRz δ = gateRz δ₀ := by
    apply Subtype.ext; ext y x
    have hneg : Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((δ₀ / 2 : ℝ) : ℂ)) := by
      simp only [neg_mul, Complex.exp_neg, hδ2]
    simp only [gateRz_apply, hδ2, hneg]
  have hRyγ : gateRy γ = gateRy γ₀ := by
    apply Subtype.ext; ext y x; simp [gateRy_apply, hγc, hγs]
  simp [paramU2, hGP, hRzβ, hRzδ, hRyγ]

/-- Operator norm bound for a matrix via its Frobenius norm: `‖M‖ ≤ √(∑ i j, ‖M i j‖²)`. -/
private theorem l2OpNorm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    ‖M‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) x‖ ^ 2 ≤
      (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : ((Matrix.toEuclideanCLM (𝕜 := ℂ) M) x).ofLp i = ∑ j : ι, M i j * x.ofLp j := rfl
    rw [hi]
    have htri : ‖∑ j : ι, M i j * x.ofLp j‖ ≤ ∑ j : ι, ‖M i j‖ * ‖x.ofLp j‖ := by
      calc ‖∑ j : ι, M i j * x.ofLp j‖
          ≤ ∑ j : ι, ‖M i j * x.ofLp j‖ := norm_sum_le _ _
        _ = ∑ j : ι, ‖M i j‖ * ‖x.ofLp j‖ := Finset.sum_congr rfl fun _ _ => norm_mul _ _
    have hcs : (∑ j : ι, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 ≤
        (∑ j : ι, ‖M i j‖ ^ 2) * (∑ j : ι, ‖x.ofLp j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x.ofLp j‖)
    have hsum_nn : 0 ≤ ∑ j : ι, ‖M i j‖ * ‖x.ofLp j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg (M i j)) (norm_nonneg (x.ofLp j))
    exact (sq_le_sq' (by linarith [norm_nonneg (∑ j : ι, M i j * x.ofLp j), hsum_nn])
      htri).trans hcs
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq2 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) x‖ ^ 2 ≤
      (Real.sqrt (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnonneg]; exact hsq
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) M) x‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2) * ‖x‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ) M) x),
    mul_nonneg (Real.sqrt_nonneg (∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2)) (norm_nonneg x)]

private theorem norm_cexp_I_sub_le (s t : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |s - t| := by
  have h1 : Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- ‖exp(i u) - 1‖ = 2 |sin(u/2)| ≤ |u|
  let u : ℝ := s - t
  have h2 : Complex.exp (Complex.I * (u : ℂ)) - 1 =
      (Real.cos u - 1 : ℝ) + (Real.sin u : ℝ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast; ring
  have hsq : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [h2, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul' (u / 2)
      rw [show 2 * (u / 2) = u by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (u / 2)
      linarith
    have hsin : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have := Real.sin_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at this; exact this
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    rw [hcos, hsin]
    nlinarith
  have hsin_le : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hle : |2 * Real.sin (u / 2)| ≤ |u| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
    linarith
  have hsq_le : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rw [hsq, ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (2 * Real.sin (u / 2)), abs_nonneg u]) hle
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (u : ℂ)) - 1), abs_nonneg u]

/-- Operator-norm Lipschitz bound on `paramU2`:
`‖paramU2 α β γ δ - paramU2 α' β' γ' δ'‖ ≤ 2 * (|α - α'| + |β - β'| + |γ - γ'| + |δ - δ'|)`. -/
theorem norm_paramU2_sub_le (α β γ δ α' β' γ' δ' : ℝ) :
    ‖(paramU2 α β γ δ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (paramU2 α' β' γ' δ' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ≤
      2 * (|α - α'| + |β - β'| + |γ - γ'| + |δ - δ'|) := by
  have hgp : ∀ s t : ℝ, ‖(gateGlobalPhase s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (gateGlobalPhase t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ≤ 2 * |s - t| := by
    intro s t
    refine (l2OpNorm_le_sqrt_sum_sq _).trans ?_
    have hbd : ∑ i : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        ‖((gateGlobalPhase s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (gateGlobalPhase t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2 ≤
          (2 * |s - t|) ^ 2 := by
      let f0 : Fin 1 → Bool := fun _ => false
      let f1 : Fin 1 → Bool := fun _ => true
      have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hz : z 0
        · left; ext i; fin_cases i; exact hz
        · right; ext i; fin_cases i; exact hz
      have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
      rw [hfin, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [Matrix.sub_apply, gateGlobalPhase_apply, f0, f1, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, sub_self, norm_zero, sq, mul_zero, add_zero, zero_add]
      have h := norm_cexp_I_sub_le s t
      nlinarith [norm_nonneg (Complex.exp (Complex.I * (s : ℂ)) -
        Complex.exp (Complex.I * (t : ℂ))),
        abs_nonneg (s - t)]
    exact (Real.sqrt_le_sqrt hbd).trans (by rw [Real.sqrt_sq (by positivity)])
  have hrz : ∀ s t : ℝ, ‖(gateRz s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (gateRz t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ≤ 2 * |s - t| := by
    intro s t
    refine (l2OpNorm_le_sqrt_sum_sq _).trans ?_
    have hbd : ∑ i : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        ‖((gateRz s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (gateRz t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2 ≤
          (2 * |s - t|) ^ 2 := by
      let f0 : Fin 1 → Bool := fun _ => false
      let f1 : Fin 1 → Bool := fun _ => true
      have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hz : z 0
        · left; ext i; fin_cases i; exact hz
        · right; ext i; fin_cases i; exact hz
      have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
      rw [hfin, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [Matrix.sub_apply, gateRz_apply, f0, f1, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, sub_self, norm_zero, sq, mul_zero, add_zero, zero_add]
      have h1 : ‖Complex.exp (-Complex.I * ((s / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))‖ ≤ |s - t| := by
        have := norm_cexp_I_sub_le (-(s / 2)) (-(t / 2))
        have hrew : |-(s / 2) - -(t / 2)| = |s - t| / 2 := by
          rw [show -(s / 2) - -(t / 2) = -((s - t) / 2) by ring, abs_neg, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcast : ∀ r : ℝ, Complex.I * ((-(r / 2) : ℝ) : ℂ) =
            -Complex.I * ((r / 2 : ℝ) : ℂ) := by
          intro r; push_cast; ring
        rw [hcast, hcast, hrew] at this
        linarith [abs_nonneg (s - t)]
      have h2 : ‖Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))‖ ≤ |s - t| := by
        have := norm_cexp_I_sub_le (s / 2) (t / 2)
        have hrew : |s / 2 - t / 2| = |s - t| / 2 := by
          rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hrew] at this
        linarith [abs_nonneg (s - t)]
      nlinarith [norm_nonneg (Complex.exp (-Complex.I * ((s / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))),
        norm_nonneg (Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))), abs_nonneg (s - t)]
    exact (Real.sqrt_le_sqrt hbd).trans (by rw [Real.sqrt_sq (by positivity)])
  have hry : ∀ s t : ℝ, ‖(gateRy s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (gateRy t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ≤ 2 * |s - t| := by
    intro s t
    refine (l2OpNorm_le_sqrt_sum_sq _).trans ?_
    have hbd : ∑ i : Fin 1 → Bool, ∑ j : Fin 1 → Bool,
        ‖((gateRy s : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (gateRy t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) i j‖ ^ 2 ≤
          (2 * |s - t|) ^ 2 := by
      let f0 : Fin 1 → Bool := fun _ => false
      let f1 : Fin 1 → Bool := fun _ => true
      have hfin : (Finset.univ : Finset (Fin 1 → Bool)) = {f0, f1} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hz : z 0
        · left; ext i; fin_cases i; exact hz
        · right; ext i; fin_cases i; exact hz
      have hne : f0 ≠ f1 := fun h => Bool.false_ne_true (congrFun h 0)
      rw [hfin, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
      simp only [Matrix.sub_apply, gateRy_apply, f0, f1]
      have hcos : ‖((Real.cos (s / 2) : ℂ) - (Real.cos (t / 2) : ℂ))‖ ≤ |s - t| / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := Real.abs_cos_sub_cos_le (s / 2) (t / 2)
        have hrew : |s / 2 - t / 2| = |s - t| / 2 := by
          rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsin : ‖((Real.sin (s / 2) : ℂ) - (Real.sin (t / 2) : ℂ))‖ ≤ |s - t| / 2 := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have := Real.abs_sin_sub_sin_le (s / 2) (t / 2)
        have hrew : |s / 2 - t / 2| = |s - t| / 2 := by
          rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hnsin : ‖(-(Real.sin (s / 2) : ℂ) - -(Real.sin (t / 2) : ℂ))‖ ≤ |s - t| / 2 := by
        rw [show -(Real.sin (s / 2) : ℂ) - -(Real.sin (t / 2) : ℂ) =
          -((Real.sin (s / 2) : ℂ) - (Real.sin (t / 2) : ℂ)) by ring, norm_neg]
        exact hsin
      nlinarith [norm_nonneg ((Real.cos (s / 2) : ℂ) - (Real.cos (t / 2) : ℂ)),
        norm_nonneg ((Real.sin (s / 2) : ℂ) - (Real.sin (t / 2) : ℂ)),
        norm_nonneg (-(Real.sin (s / 2) : ℂ) - -(Real.sin (t / 2) : ℂ)), abs_nonneg (s - t)]
    exact (Real.sqrt_le_sqrt hbd).trans (by rw [Real.sqrt_sq (by positivity)])
  simp only [paramU2, Submonoid.coe_mul]
  have h1 := norm_mul_sub_mul_le_of_mem_unitary
    (a := ((gateGlobalPhase α * gateRz β * gateRy γ : Gate 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (b := ((gateGlobalPhase α' * gateRz β' * gateRy γ' : Gate 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (u := (gateRz δ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (v := (gateRz δ' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (gateGlobalPhase α * gateRz β * gateRy γ).2 (gateRz δ').2
  have h2 := norm_mul_sub_mul_le_of_mem_unitary
    (a := ((gateGlobalPhase α * gateRz β : Gate 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (b := ((gateGlobalPhase α' * gateRz β' : Gate 1) :
      Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (u := (gateRy γ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (v := (gateRy γ' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (gateGlobalPhase α * gateRz β).2 (gateRy γ').2
  have h3 := norm_mul_sub_mul_le_of_mem_unitary
    (a := (gateGlobalPhase α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (b := (gateGlobalPhase α' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (u := (gateRz β : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (v := (gateRz β' : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
    (gateGlobalPhase α).2 (gateRz β').2
  simp only [Submonoid.coe_mul] at h1 h2
  linarith [hgp α α', hrz β β', hry γ γ', hrz δ δ']

/-- Placing a `1`-qubit gate preserves the operator-norm distance between two `1`-qubit gates. -/
theorem norm_place_sub_place_le {m : ℕ} (e : Fin 1 ↪ Fin m) (U V : Gate 1) :
    ‖(place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
      (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤
      ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))) x‖ ^ 2 ≤
      ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ^ 2 * ‖x‖ ^ 2 := by
    -- Split coordinates along `splitEquiv e`
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← Fintype.sum_equiv (splitEquiv e).symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    rw [← Fintype.sum_equiv (splitEquiv e).symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    let xr : EuclideanSpace ℂ (Fin 1 → Bool) :=
      WithLp.toLp 2 fun b => x.ofLp ((splitEquiv e).symm (b, r))
    have hnorm_xr : ‖xr‖ ^ 2 = ∑ b : Fin 1 → Bool, ‖x.ofLp ((splitEquiv e).symm (b, r))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hstep : ∑ b : Fin 1 → Bool,
        ‖((Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
              (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))) x).ofLp
          ((splitEquiv e).symm (b, r))‖ ^ 2 =
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
              (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) xr‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 2
      change ∑ z : Fin m → Bool,
          ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ((splitEquiv e).symm (b, r)) z -
            (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ((splitEquiv e).symm (b, r)) z) *
            x.ofLp z =
        ∑ b' : Fin 1 → Bool,
          ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b b' -
            (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b b') *
            x.ofLp ((splitEquiv e).symm (b', r))
      rw [← Fintype.sum_equiv (splitEquiv e).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hpair : ∀ r' : {j // ¬∃ i, e i = j} → Bool,
          ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
              ((splitEquiv e).symm (b, r)) ((splitEquiv e).symm (b', r')) -
            (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
              ((splitEquiv e).symm (b, r)) ((splitEquiv e).symm (b', r'))) *
            x.ofLp ((splitEquiv e).symm (b', r')) =
          if r' = r then ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b b' -
            (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) b b') *
            x.ofLp ((splitEquiv e).symm (b', r)) else 0 := by
        intro r'
        simp only [place, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply, kroneckerMap_apply,
          Equiv.apply_symm_apply, Matrix.one_apply]
        by_cases hr' : r' = r
        · subst hr'; simp
        · have hne : r ≠ r' := Ne.symm hr'
          simp [hr', hne]
      simp_rw [hpair]
      simp
    rw [hstep, ← hnorm_xr]
    have hop := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) xr
    have hnorm_uv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))‖ =
        ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ :=
      (Matrix.l2_opNorm_def _).symm
    rw [hnorm_uv] at hop
    nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) xr),
      mul_nonneg (norm_nonneg ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) (norm_nonneg xr)]
  change ‖(Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))) x‖ ≤
    ‖(U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ * ‖x‖
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((place e U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        (place e V : Matrix (Fin m → Bool) (Fin m → Bool) ℂ))) x),
    mul_nonneg (norm_nonneg ((U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
      (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))) (norm_nonneg x)]

/-! ### Part 2: Measure-Zero Box-Covering Lemma (`ℝ^d → ℝ^M` with `d < M`) -/

/-- A globally `L`-Lipschitz map `f : (Fin d → ℝ) → (Fin M → ℝ)` with `d < M` maps any bounded
cube `[0, R]^d` to a Lebesgue null set in `Fin M → ℝ`. -/
theorem measure_image_cube_eq_zero_of_lt {d M : ℕ} (hdM : d < M) {R : ℝ} (hR : 0 < R)
    {L : ℝ} (hL : 0 ≤ L) (f : (Fin d → ℝ) → (Fin M → ℝ))
    (hf : ∀ x y : Fin d → ℝ, ∀ j : Fin M,
      |f x j - f y j| ≤ L * (∑ i : Fin d, |x i - y i|)) :
    volume (f '' Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) R)) = 0 := by
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) R)
  have hle : ∀ k : ℕ, 1 ≤ k →
      volume (f '' Q) ≤ ENNReal.ofReal
        ((k : ℝ) ^ d * (2 * (L * (d : ℝ) * R / (k : ℝ))) ^ M) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    -- Cover Q by k^d sub-cubes indexed by α : Fin d → Fin k
    let center : (Fin d → Fin k) → (Fin d → ℝ) :=
      fun α i => ((α i : ℕ) : ℝ) * (R / (k : ℝ))
    let subBox : (Fin d → Fin k) → Set (Fin d → ℝ) :=
      fun α => Set.pi Set.univ fun i => Set.Icc (center α i) (center α i + R / (k : ℝ))
    have hcov : Q ⊆ ⋃ α : Fin d → Fin k, subBox α := by
      intro x hx
      have hidx : ∀ i : Fin d, ∃ a : Fin k,
          ((a : ℕ) : ℝ) * (R / (k : ℝ)) ≤ x i ∧
          x i ≤ ((a : ℕ) : ℝ) * (R / (k : ℝ)) + R / (k : ℝ) := by
        intro i
        have hxi := hx i (Set.mem_univ i)
        let m : ℕ := min (Nat.floor (x i * (k : ℝ) / R)) (k - 1)
        have hm_lt : m < k := by omega
        refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
        · have hm_le : (m : ℝ) ≤ x i * (k : ℝ) / R := by
            have h1 : (m : ℝ) ≤ (Nat.floor (x i * (k : ℝ) / R) : ℝ) :=
              Nat.cast_le.mpr (Nat.min_le_left _ _)
            exact h1.trans (Nat.floor_le (by positivity [hxi.1]))
          have := (le_div_iff₀ hR).mp hm_le
          calc ((m : ℝ) * (R / (k : ℝ))) = (m : ℝ) * R / (k : ℝ) := by ring
            _ ≤ (x i * (k : ℝ)) / (k : ℝ) := div_le_div_of_nonneg_right this hk_pos.le
            _ = x i := mul_div_cancel_right₀ _ hk_pos.ne'
        · by_cases hfl : Nat.floor (x i * (k : ℝ) / R) ≤ k - 1
          · have hm_eq : m = Nat.floor (x i * (k : ℝ) / R) := Nat.min_eq_left hfl
            have hlt : x i * (k : ℝ) / R < (m : ℝ) + 1 := by
              rw [hm_eq]; exact Nat.lt_floor_add_one _
            have hmul : x i * (k : ℝ) < ((m : ℝ) + 1) * R := (div_lt_iff₀ hR).mp hlt
            have hdiv : x i < ((m : ℝ) + 1) * R / (k : ℝ) := (lt_div_iff₀ hk_pos).mpr hmul
            linarith [show ((m : ℝ) + 1) * R / (k : ℝ) =
              (m : ℝ) * (R / (k : ℝ)) + R / (k : ℝ) by ring]
          · have hm_eq : m = k - 1 := Nat.min_eq_right (by omega)
            have hmk : ((m : ℝ) + 1) = (k : ℝ) := by
              rw [hm_eq, Nat.cast_sub hk, Nat.cast_one]; ring
            have h1 : (m : ℝ) * (R / (k : ℝ)) + R / (k : ℝ) = R := by
              calc (m : ℝ) * (R / (k : ℝ)) + R / (k : ℝ)
                  = ((m : ℝ) + 1) * (R / (k : ℝ)) := by ring
                _ = (k : ℝ) * (R / (k : ℝ)) := by rw [hmk]
                _ = R := mul_div_cancel₀ R hk_pos.ne'
            linarith [hxi.2]
      choose α hα using hidx
      exact Set.mem_iUnion.mpr ⟨α, fun i _ => hα i⟩
    -- Image of each subBox lies in an L∞-cube of half-width rad := L * d * R / k
    let rad : ℝ := L * (d : ℝ) * R / (k : ℝ)
    let imgBox : (Fin d → Fin k) → Set (Fin M → ℝ) :=
      fun α => Set.pi Set.univ fun j => Set.Icc (f (center α) j - rad) (f (center α) j + rad)
    have himg : f '' Q ⊆ ⋃ α : Fin d → Fin k, imgBox α := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨α, hα⟩
      refine Set.mem_iUnion.mpr ⟨α, fun j _ => ?_⟩
      have hdist : |f x j - f (center α) j| ≤ rad := by
        refine (hf x (center α) j).trans ?_
        have hsum : ∑ i : Fin d, |x i - center α i| ≤ (d : ℝ) * (R / (k : ℝ)) := by
          calc ∑ i : Fin d, |x i - center α i|
              ≤ ∑ _i : Fin d, (R / (k : ℝ)) := Finset.sum_le_sum fun i _ => by
                have hi := hα i (Set.mem_univ i)
                rw [abs_of_nonneg (by linarith [hi.1])]
                linarith [hi.2]
            _ = (d : ℝ) * (R / (k : ℝ)) := by simp
        calc L * ∑ i : Fin d, |x i - center α i|
            ≤ L * ((d : ℝ) * (R / (k : ℝ))) := mul_le_mul_of_nonneg_left hsum hL
          _ = rad := by simp [rad]; ring
      exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
    have hvol_box : ∀ α : Fin d → Fin k, volume (imgBox α) = ENNReal.ofReal ((2 * rad) ^ M) := by
      intro α
      rw [MeasureTheory.volume_pi_pi]
      have h1 : ∀ j : Fin M, volume (Set.Icc (f (center α) j - rad) (f (center α) j + rad)) =
          ENNReal.ofReal (2 * rad) := by
        intro j
        rw [Real.volume_Icc]
        congr 1; ring
      simp_rw [h1]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity [rad])]
    calc volume (f '' Q)
        ≤ volume (⋃ α : Fin d → Fin k, imgBox α) := measure_mono himg
      _ ≤ ∑ α : Fin d → Fin k, volume (imgBox α) := measure_iUnion_fintype_le volume imgBox
      _ = ∑ _α : Fin d → Fin k, ENNReal.ofReal ((2 * rad) ^ M) :=
          Finset.sum_congr rfl fun α _ => hvol_box α
      _ = ((Fintype.card (Fin d → Fin k) : ℕ) : ENNReal) * ENNReal.ofReal ((2 * rad) ^ M) := by
          simp
      _ = ENNReal.ofReal ((k : ℝ) ^ d * (2 * rad) ^ M) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg k),
            ← ENNReal.ofReal_mul (by positivity)]
  -- Let k → ∞; since M - d ≥ 1, the RHS → 0
  have hzero : volume (f '' Q) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hfin : volume (f '' Q) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 1 le_rfl)
    set v : ℝ := (volume (f '' Q)).toReal
    have hv_pos : 0 < v := ENNReal.toReal_pos hpos.ne' hfin
    let C : ℝ := (2 * L * (d : ℝ) * R) ^ M
    have hC_nonneg : 0 ≤ C := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt (C / v)
    let k' : ℕ := max k 1
    have hk'1 : 1 ≤ k' := le_max_right _ _
    have hk'_gt : C / v < (k' : ℝ) := lt_of_lt_of_le hk (Nat.cast_le.mpr (le_max_left _ _))
    have hbound := hle k' hk'1
    have hreal : v ≤ (k' : ℝ) ^ d * (2 * (L * (d : ℝ) * R / (k' : ℝ))) ^ M := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'1
    have hsimp : (k' : ℝ) ^ d * (2 * (L * (d : ℝ) * R / (k' : ℝ))) ^ M ≤ C / (k' : ℝ) := by
      have hpow : (2 * (L * (d : ℝ) * R / (k' : ℝ))) ^ M = C / (k' : ℝ) ^ M := by
        simp only [C]; rw [show 2 * (L * (d : ℝ) * R / (k' : ℝ)) =
          (2 * L * (d : ℝ) * R) / (k' : ℝ) by ring, div_pow]
      rw [hpow]
      have hM : d + 1 ≤ M := hdM
      have hkp : (k' : ℝ) ^ (d + 1) ≤ (k' : ℝ) ^ M :=
        pow_le_pow_right₀ (by exact_mod_cast hk'1) hM
      rw [pow_succ] at hkp
      have h1 : (k' : ℝ) ^ d * (C / (k' : ℝ) ^ M) = C * (k' : ℝ) ^ d / (k' : ℝ) ^ M := by ring
      rw [h1, div_le_div_iff₀ (pow_pos hk'_pos M) hk'_pos]
      calc C * (k' : ℝ) ^ d * (k' : ℝ) = C * ((k' : ℝ) ^ d * (k' : ℝ)) := by ring
        _ ≤ C * (k' : ℝ) ^ M := mul_le_mul_of_nonneg_left hkp hC_nonneg
    have hv_le : v ≤ C / (k' : ℝ) := hreal.trans hsimp
    have hlt : C / (k' : ℝ) < v := (div_lt_iff₀ hk'_pos).mpr
      (by have := (div_lt_iff₀ hv_pos).mp hk'_gt; linarith)
    linarith
  exact le_antisymm hzero bot_le


/-- Disjoint gates commute. -/
theorem PlacedGate.matrix_comm_of_disjoint {m : ℕ} (g₁ g₂ : PlacedGate m)
    (hdisj : ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
  by_cases hoff : ∀ k : Fin m, (¬∃ i, g₁.wires i = k) → (¬∃ j, g₂.wires j = k) → y k = x k
  · let zL : Fin m → Bool := fun k => if ∃ j, g₂.wires j = k then y k else x k
    let zR : Fin m → Bool := fun k => if ∃ i, g₁.wires i = k then y k else x k
    have hL : ∀ z : Fin m → Bool,
        (if ∀ k, (¬∃ i, g₁.wires i = k) → y k = z k then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
        (if ∀ k, (¬∃ j, g₂.wires j = k) → z k = x k then
          (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0) =
        if z = zL then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires) *
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires)
        else 0 := by
      intro z
      by_cases hz : (∀ k, (¬∃ i, g₁.wires i = k) → y k = z k) ∧
          (∀ k, (¬∃ j, g₂.wires j = k) → z k = x k)
      · have hzeq : z = zL := by
          ext k; dsimp [zL]
          split_ifs with h2
          · rcases h2 with ⟨j, rfl⟩
            exact (hz.1 _ fun ⟨i, hi⟩ => hdisj i j hi).symm
          · exact hz.2 k h2
        subst hzeq
        rw [ite_eq_left hz.1, ite_eq_left hz.2, ite_eq_left rfl]
        have h1 : zL ∘ g₁.wires = x ∘ g₁.wires := by
          ext i; dsimp [zL]; rw [ite_eq_right fun ⟨j, hj⟩ => hdisj i j hj.symm]
        have h2 : zL ∘ g₂.wires = y ∘ g₂.wires := by
          ext j; dsimp [zL]; rw [ite_eq_left ⟨j, rfl⟩]
        rw [h1, h2]
      · have hne : z ≠ zL := by
          rintro rfl; apply hz; refine ⟨?_, ?_⟩
          · intro k hk1; dsimp [zL]; split_ifs with hk2
            · rfl
            · exact hoff k hk1 hk2
          · intro k hk2; dsimp [zL]; rw [ite_eq_right hk2]
        rw [ite_eq_right hne]
        by_cases h1 : ∀ k, (¬∃ i, g₁.wires i = k) → y k = z k
        · have h2 : ¬∀ k, (¬∃ j, g₂.wires j = k) → z k = x k := fun h2 => hz ⟨h1, h2⟩
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    have hR : ∀ z : Fin m → Bool,
        (if ∀ k, (¬∃ j, g₂.wires j = k) → y k = z k then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
        (if ∀ k, (¬∃ i, g₁.wires i = k) → z k = x k then
          (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0) =
        if z = zR then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (x ∘ g₂.wires) *
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (x ∘ g₁.wires)
        else 0 := by
      intro z
      by_cases hz : (∀ k, (¬∃ j, g₂.wires j = k) → y k = z k) ∧
          (∀ k, (¬∃ i, g₁.wires i = k) → z k = x k)
      · have hzeq : z = zR := by
          ext k; dsimp [zR]
          split_ifs with h1
          · rcases h1 with ⟨i, rfl⟩
            exact (hz.1 _ fun ⟨j, hj⟩ => hdisj i j hj.symm).symm
          · exact hz.2 k h1
        subst hzeq
        rw [ite_eq_left hz.1, ite_eq_left hz.2, ite_eq_left rfl]
        have h2 : zR ∘ g₂.wires = x ∘ g₂.wires := by
          ext j; dsimp [zR]; rw [ite_eq_right fun ⟨i, hi⟩ => hdisj i j hi]
        have h1 : zR ∘ g₁.wires = y ∘ g₁.wires := by
          ext i; dsimp [zR]; rw [ite_eq_left ⟨i, rfl⟩]
        rw [h1, h2]
      · have hne : z ≠ zR := by
          rintro rfl; apply hz; refine ⟨?_, ?_⟩
          · intro k hk2; dsimp [zR]; split_ifs with hk1
            · rfl
            · exact hoff k hk1 hk2
          · intro k hk1; dsimp [zR]; rw [ite_eq_right hk1]
        rw [ite_eq_right hne]
        by_cases h1 : ∀ k, (¬∃ j, g₂.wires j = k) → y k = z k
        · have h2 : ¬∀ k, (¬∃ i, g₁.wires i = k) → z k = x k := fun h2 => hz ⟨h1, h2⟩
          rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    simp_rw [hL, hR]
    simp [mul_comm]
  · push Not at hoff
    rcases hoff with ⟨k, hk1, hk2, hyx⟩
    have hL0 : ∀ z : Fin m → Bool,
        (if ∀ k', (¬∃ i, g₁.wires i = k') → y k' = z k' then
          (g₁.gate : Matrix _ _ ℂ) (y ∘ g₁.wires) (z ∘ g₁.wires) else 0) *
        (if ∀ k', (¬∃ j, g₂.wires j = k') → z k' = x k' then
          (g₂.gate : Matrix _ _ ℂ) (z ∘ g₂.wires) (x ∘ g₂.wires) else 0) = 0 := by
      intro z
      by_cases h1 : ∀ k', (¬∃ i, g₁.wires i = k') → y k' = z k'
      · have h2 : ¬∀ k', (¬∃ j, g₂.wires j = k') → z k' = x k' := fun h2 =>
          hyx ((h1 k (not_exists.mpr hk1)).trans (h2 k (not_exists.mpr hk2)))
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    have hR0 : ∀ z : Fin m → Bool,
        (if ∀ k', (¬∃ j, g₂.wires j = k') → y k' = z k' then
          (g₂.gate : Matrix _ _ ℂ) (y ∘ g₂.wires) (z ∘ g₂.wires) else 0) *
        (if ∀ k', (¬∃ i, g₁.wires i = k') → z k' = x k' then
          (g₁.gate : Matrix _ _ ℂ) (z ∘ g₁.wires) (x ∘ g₁.wires) else 0) = 0 := by
      intro z
      by_cases h1 : ∀ k', (¬∃ j, g₂.wires j = k') → y k' = z k'
      · have h2 : ¬∀ k', (¬∃ i, g₁.wires i = k') → z k' = x k' := fun h2 =>
          hyx ((h1 k (not_exists.mpr hk2)).trans (h2 k (not_exists.mpr hk1)))
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    simp_rw [hL0, hR0]

/-- A circuit whose gates only act on ancilla wires (`≥ n`) preserves `marginalProb`. -/
theorem marginalProb_eval_of_ancilla_only {n q : ℕ} (C : Circuit (n + q))
    (hanc : ∀ g ∈ C, ∀ i : Fin g.arity, n ≤ (g.wires i).val)
    (v : Qubits (n + q)) (x : Fin n → Bool) :
    marginalProb (Circuit.eval C v) x = marginalProb v x := by
  let P : (Fin (n + q) → Bool) → Prop := fun z => ∀ i : Fin n, z (Fin.castAdd q i) = x i
  have hP : ∀ y z : Fin (n + q) → Bool,
      (Circuit.matrix C : Matrix _ _ ℂ) y z ≠ 0 → (P y ↔ P z) := by
    intro y z hne
    have hagree : ∀ i : Fin n, y (Fin.castAdd q i) = z (Fin.castAdd q i) := by
      intro i
      by_contra hdiff
      have h0 : (Circuit.matrix C : Matrix _ _ ℂ) y z = 0 :=
        Circuit.matrix_eq_zero_of_ne (j := Fin.castAdd q i)
          (fun g hg k hEq => by
            have hle := hanc g hg k
            rw [hEq] at hle
            exact not_le.mpr i.isLt hle)
          hdiff
      exact hne h0
    simp only [P]
    exact ⟨fun hy i => (hagree i) ▸ hy i, fun hz i => (hagree i).symm ▸ hz i⟩
  have hcomm := Circuit.eval_projOutcomes P hP v
  have hnorm : ‖projOutcomes P (Circuit.eval C v)‖ ^ 2 = ‖projOutcomes P v‖ ^ 2 := by
    rw [← hcomm, LinearIsometryEquiv.norm_map]
  have hproj_eq : ∀ w : Qubits (n + q), ‖projOutcomes P w‖ ^ 2 = marginalProb w x := by
    intro w
    rw [EuclideanSpace.norm_sq_eq,
      ← Fintype.sum_equiv (appendBoolEquiv n q) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hterm : ∀ x' : Fin n → Bool,
        (∑ y : Fin q → Bool, ‖(projOutcomes P w).ofLp (Fin.append x' y)‖ ^ 2) =
        if x' = x then marginalProb w x else 0 := by
      intro x'
      by_cases hx' : x' = x
      · subst hx'
        rw [ite_eq_left rfl, marginalProb]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hp : P (Fin.append x' y) := fun i => by simp [Fin.append_left]
        simp [projOutcomes_apply, hp]
      · rw [ite_eq_right hx']
        refine Finset.sum_eq_zero fun y _ => ?_
        have hnp : ¬ P (Fin.append x' y) := by
          intro hp; apply hx'; ext i; simpa [Fin.append_left] using hp i
        simp [projOutcomes_apply, hnp]
    change (∑ x' : Fin n → Bool,
      ∑ y : Fin q → Bool, ‖(projOutcomes P w).ofLp (Fin.append x' y)‖ ^ 2) = marginalProb w x
    simp_rw [hterm]
    simp
  rw [← hproj_eq, hnorm, hproj_eq]

/-- Re-indexing a circuit along an embedding `e : Fin (n + q₁) ↪ Fin (n + q₂)` that fixes the
first `n` data qubits preserves `marginalProb` on `|0⟩`. -/
theorem marginalProb_mapWires_ketZero {n q₁ q₂ : ℕ}
    (e : Fin (n + q₁) ↪ Fin (n + q₂))
    (he : ∀ i : Fin n, e (Fin.castAdd q₁ i) = Fin.castAdd q₂ i)
    (C : Circuit (n + q₁)) (x : Fin n → Bool) :
    marginalProb (Circuit.eval (C.mapWires e) (ketZero (n + q₂))) x =
      marginalProb (Circuit.eval C (ketZero (n + q₁))) x := by
  unfold marginalProb
  have hcol : ∀ y : Fin q₂ → Bool,
      ‖(Circuit.eval (C.mapWires e) (ketZero (n + q₂))).ofLp (Fin.append x y)‖ ^ 2 =
      if AgreeOff e (Fin.append x y) (fun _ => false) then
        ‖(Circuit.eval C (ketZero (n + q₁))).ofLp ((Fin.append x y) ∘ e)‖ ^ 2
      else 0 := by
    intro y
    rw [ketZero, Circuit.eval_ket_apply, Circuit.matrix_mapWires]
    split_ifs with h
    · rw [ketZero, Circuit.eval_ket_apply]; rfl
    · simp
  simp_rw [hcol]
  -- Bijection between {y : Fin q₂ → Bool | AgreeOff e (append x y) 0} and (Fin q₁ → Bool)
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun y => fun j : Fin q₁ => Fin.append x y (e (Fin.natAdd n j)))
    (fun y₁ => fun j : Fin q₂ => glue e (Fin.append x y₁) (fun _ => false) (Fin.natAdd n j))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hEq : Fin.append x (fun j : Fin q₂ =>
        glue e (Fin.append x y₁) (fun _ => false) (Fin.natAdd n j)) =
        glue e (Fin.append x y₁) (fun _ => false) := by
      ext k; refine Fin.addCases ?_ ?_ k
      · intro i; rw [Fin.append_left, ← he i, glue_apply_emb, Fin.append_left]
      · intro j; rw [Fin.append_right]
    rw [hEq]
    exact agreeOff_glue e _ _
  · intro y hy
    have hAg := (Finset.mem_filter.mp hy).2
    ext j
    by_cases hmem : ∃ a : Fin (n + q₁), e a = Fin.natAdd n j
    · rcases hmem with ⟨a, ha⟩
      rw [← ha, glue_apply_emb]
      refine Fin.addCases (m := n) (n := q₁) (motive := fun a =>
        e a = Fin.natAdd n j →
        Fin.append x (fun j₁ : Fin q₁ => Fin.append x y (e (Fin.natAdd n j₁))) a = y j)
        (fun i hi => by
          have hcontra := (he i).symm.trans hi
          exfalso; have := congrArg Fin.val hcontra; simp at this; omega)
        (fun j₁ hj₁ => by
          rw [Fin.append_right, hj₁, Fin.append_right]) a ha
    · rw [glue_of_not e _ _ (forall_not_of_not_exists hmem)]
      have := hAg (Fin.natAdd n j) (forall_not_of_not_exists hmem)
      simpa [Fin.append_right] using this.symm
  · intro y₁ _
    ext j
    have hEq : Fin.append x (fun j' : Fin q₂ =>
        glue e (Fin.append x y₁) (fun _ => false) (Fin.natAdd n j')) =
        glue e (Fin.append x y₁) (fun _ => false) := by
      ext k; refine Fin.addCases ?_ ?_ k
      · intro i; rw [Fin.append_left, ← he i, glue_apply_emb, Fin.append_left]
      · intro j'; rw [Fin.append_right]
    rw [hEq, glue_apply_emb, Fin.append_right]
  · intro y _
    congr 2
    refine congrArg (Circuit.eval C (ketZero (n + q₁))).ofLp (funext fun k => ?_)
    refine Fin.addCases ?_ ?_ k
    · intro i; simp [he i, Fin.append_left]
    · intro j; simp [Fin.append_right]

end Papers.arxiv_2303_02131
