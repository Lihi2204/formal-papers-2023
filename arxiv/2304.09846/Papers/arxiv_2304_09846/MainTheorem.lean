module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.HybridTools
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Everlasting Certified Deletion from One-Way Functions

This module formalizes Section 3 (`Main Theorem`, `main.tex`,
lines 831–955) of Bartusek–Khurana–Malavolta–Poremba–Walter (`arXiv:2304.09846`):
given any post-quantum one-way function `F : {0,1}^{n(λ)} → {0,1}^{m(λ)}` and any quantum
operation `Z_λ(z, y₀, y₁, ψ)` that is semantically secure in its first input `z`, releasing
`Z_λ(x₀ ⊕ x₁, F(x₀), F(x₁), (|x₀⟩ + (-1)^b |x₁⟩)/√2)` for uniform distinct `x₀ ≠ x₁` and
conditioning on a valid deletion certificate `F(x') ∈ {F(x₀), F(x₁)}` yields residual quantum
states whose trace distance between `b = 0` and `b = 1` is negligible (`thm:main`).

## Main definitions

* `Papers.arxiv_2304_09846.ClassicalQPTFunc`: classical function computed by a `QPTFamily`.
* `Papers.arxiv_2304_09846.QOneWayFunction`: post-quantum one-way function against `QPTFamily`.
* `Papers.arxiv_2304_09846.OWFQuantumOp`: four-argument quantum operation `Z_λ(z, y₀, y₁, ψ)`.
* `Papers.arxiv_2304_09846.SemanticSecureOWFOp`: semantic security in the first input `z`.
* `Papers.arxiv_2304_09846.owfHyb0`, `owfHyb1`, `owfHyb2`: the three hybrid states of
  Section 3 (`main.tex:880-894`).

## Main results

* `Papers.arxiv_2304_09846.claim_hyb2`: `TD(Hyb₂(0), Hyb₂(1)) = 0` (`claim:hyb2`, `L911-913`).
* `Papers.arxiv_2304_09846.claim_hyb1`: `TD(Hyb₁(0), Hyb₁(1)) = negl(λ)` (`claim:hyb1`,
  `L919-921`).
* `Papers.arxiv_2304_09846.claim_hyb0_eq_two_mul_hyb1`:
  `TD(Hyb₀(0), Hyb₀(1)) = 2 * TD(Hyb₁(0), Hyb₁(1))` (`main.tex:953`).
* `Papers.arxiv_2304_09846.main_theorem`: `TD(Hyb₀(0), Hyb₀(1)) = negl(λ)` (`thm:main`,
  `L835-873`).
* `Papers.arxiv_2304_09846.semanticSecureOWFOp_nonvacuous`: unconditional non-degenerate
  witness for `SemanticSecureOWFOp` and `owfHyb0`.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Crypto Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal

/-! ### Classical QPT functions, post-quantum OWFs, and semantic-secure quantum ops -/

/-- A classical function family `F_λ : {0,1}^{n(λ)} → {0,1}^{m(λ)}` computable by a polynomial-size
quantum circuit family. -/
structure ClassicalQPTFunc (n m : ℕ → ℕ) where
  /-- Input length is polynomially bounded. -/
  poly_n : PolynomiallyBounded n
  /-- Output length is polynomially bounded. -/
  poly_m : PolynomiallyBounded m
  /-- Underlying classical function at each security parameter `λ`. -/
  evalFn : ∀ k, (Fin (n k) → Bool) → (Fin (m k) → Bool)
  /-- Polynomial-size quantum circuit family computing `|x⟩ ↦ |F_λ(x)⟩`. -/
  circuit : QPTFamily n (fun _ ↦ 0) m
  /-- Exact functional correctness on every computational basis state. -/
  eval_correct : ∀ k (x : Fin (n k) → Bool),
    (circuit.circuit k).evalChannel (pureState (ket x)) = pureState (ket (evalFn k x))

/-- Inversion probability of a QPT adversary `A` against a classical function `F` at security
parameter `k`: `Pr_{x ← {0,1}^{n(k)}, x' ← A(F(x))}[F(x') = F(x)]`. -/
@[expose]
noncomputable def ClassicalQPTFunc.invProb {n m : ℕ → ℕ} (F : ClassicalQPTFunc n m)
    (A : QPTFamily m n (fun _ ↦ 0)) (k : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n k) *
    ∑ x : Fin (n k) → Bool,
      ∑ x' ∈ Finset.univ.filter (fun x' : Fin (n k) → Bool ↦ F.evalFn k x' = F.evalFn k x),
        (A.circuit k).outcomeProb (pureState (ket (F.evalFn k x))) x'

theorem ClassicalQPTFunc.invProb_eq_sum {n m : ℕ → ℕ} (F : ClassicalQPTFunc n m)
    (A : QPTFamily m n (fun _ ↦ 0)) (k : ℕ) :
    F.invProb A k =
      (1 / (2 : ℝ) ^ n k) *
        ∑ x : Fin (n k) → Bool,
          ∑ x' ∈ Finset.univ.filter (fun x' : Fin (n k) → Bool ↦ F.evalFn k x' = F.evalFn k x),
            (A.circuit k).outcomeProb (pureState (ket (F.evalFn k x))) x' := rfl

theorem ClassicalQPTFunc.invProb_nonneg {n m : ℕ → ℕ} (F : ClassicalQPTFunc n m)
    (A : QPTFamily m n (fun _ ↦ 0)) (k : ℕ) : 0 ≤ F.invProb A k := by
  unfold invProb
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun x' _ ↦ ?_
  exact (A.circuit k).outcomeProb_nonneg (isDensityMatrix_pureState (norm_ket _)).posSemidef x'

/-- A **post-quantum one-way function** `F : {0,1}^{n(λ)} → {0,1}^{m(λ)}` secure against all
polynomial-size quantum circuit adversaries (`main.tex:836`). -/
structure QOneWayFunction (n m : ℕ → ℕ) extends ClassicalQPTFunc n m where
  /-- Non-trivial input length `n(λ) ≥ 1` so `{0,1}^{n(λ)}` has at least two distinct strings. -/
  n_pos : ∀ k, 0 < n k
  /-- One-wayness: every QPT inverter succeeds with negligible probability. -/
  one_way : ∀ (A : QPTFamily m n (fun _ ↦ 0)),
    Negligible fun k ↦ Real.toNNReal (toClassicalQPTFunc.invProb A k)

/-- Combined four-argument input density matrix `|z⟩⟨z| ⊗ |y₀⟩⟨y₀| ⊗ |y₁⟩⟨y₁| ⊗ ρ` on
`((n + m) + m) + n` qubits. -/
@[expose]
noncomputable def owfInput {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin (((n + m) + m) + n) → Bool) (Fin (((n + m) + m) + n) → Bool) ℂ :=
  tensorBits
    (tensorBits (tensorBits (pureState (ket z)) (pureState (ket y₀))) (pureState (ket y₁))) ρ

theorem owfInput_eq_tensorBits {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    owfInput z y₀ y₁ ρ =
      tensorBits
        (tensorBits (tensorBits (pureState (ket z)) (pureState (ket y₀)))
          (pureState (ket y₁))) ρ := rfl

theorem isDensityMatrix_owfInput {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (owfInput z y₀ y₁ ρ) :=
  isDensityMatrix_tensorBits
    (isDensityMatrix_tensorBits
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket z))
        (isDensityMatrix_pureState (norm_ket y₀)))
      (isDensityMatrix_pureState (norm_ket y₁))) hρ

/-- A four-argument QPT quantum operation `Z_λ(z, y₀, y₁, ψ)` (`main.tex:836`), taking
`(z, y₀, y₁, ψ)` on `((n(λ) + m(λ)) + m(λ)) + n(λ)` qubits and outputting `outW(λ)` qubits. -/
abbrev OWFQuantumOp (n m outW : ℕ → ℕ) :=
  QPTFamily (fun k ↦ ((n k + m k) + m k) + n k) (fun _ ↦ 0) outW

/-- **Semantic security of `Z_λ` with respect to its first input** (`main.tex:838`, using
`0^{n(λ)}` as in `main.tex:942` and `main.tex:1109`): no QPT distinguisher can distinguish
`Z_λ(z, y₀, y₁, |ψ⟩)` from `Z_λ(0^{n(λ)}, y₀, y₁, |ψ⟩)` for any `z, y₀, y₁, |ψ⟩`. -/
@[expose]
def SemanticSecureOWFOp {n m outW : ℕ → ℕ} (Z : OWFQuantumOp n m outW) : Prop :=
  ∀ (B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0))
    (z : ∀ k, Fin (n k) → Bool) (y₀ y₁ : ∀ k, Fin (m k) → Bool)
    (ψ : ∀ k, Qubits (n k)), (∀ k, ‖ψ k‖ = 1) →
    Negligible fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (z k) (y₀ k) (y₁ k) (pureState (ψ k)))) -
       (B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (bitZero (n k)) (y₀ k) (y₁ k) (pureState (ψ k))))|

/-- Basis-state specialization of `SemanticSecureOWFOp`: only requires indistinguishability on
computational basis states `|x⟩` (sufficient for `claim_hyb1` and `main_theorem`, and implied
by standard classical-advice post-quantum IND-CPA). -/
@[expose]
def SemanticSecureOWFOpOnBasis {n m outW : ℕ → ℕ} (Z : OWFQuantumOp n m outW) : Prop :=
  ∀ (B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0))
    (z : ∀ k, Fin (n k) → Bool) (y₀ y₁ : ∀ k, Fin (m k) → Bool)
    (x : ∀ k, Fin (n k) → Bool),
    Negligible fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (z k) (y₀ k) (y₁ k) (pureState (ket (x k))))) -
       (B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (bitZero (n k)) (y₀ k) (y₁ k) (pureState (ket (x k)))))|

theorem SemanticSecureOWFOp.toOnBasis {n m outW : ℕ → ℕ} {Z : OWFQuantumOp n m outW}
    (hZ : SemanticSecureOWFOp Z) : SemanticSecureOWFOpOnBasis Z :=
  fun B z y₀ y₁ x ↦ hZ B z y₀ y₁ (fun k ↦ ket (x k)) (fun k ↦ norm_ket (x k))

/-! ### Explicit slot-injection circuits for `OWFQuantumOp` -/

/-- Circuit injecting `ρ` into the 4th (`ψ`) slot of `Z_k`, fixing classical `(z, y₀, y₁)`. -/
abbrev owfSlotPsi {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool) :
    QCircuit n 0 (((n + m) + m) + n) :=
  ((((QCircuit.constPrep z).tensor (QCircuit.constPrep y₀)).tensor
      (QCircuit.constPrep y₁)).tensor (QCircuit.id n)).relabelIn
    (finCongr (show n = ((0 + 0) + 0) + n by omega))

theorem evalChannel_owfSlotPsi {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (owfSlotPsi z y₀ y₁).evalChannel ρ = owfInput z y₀ y₁ ρ := by
  rw [evalChannel_relabelIn]
  have h1 :
      Matrix.of (fun u v ↦ ρ (u ∘ finCongr (show n = ((0 + 0) + 0) + n by omega))
        (v ∘ finCongr (show n = ((0 + 0) + 0) + n by omega))) =
        tensorBits
          (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
            (1 : Matrix (Fin 0 → Bool) _ ℂ)) (1 : Matrix (Fin 0 → Bool) _ ℂ)) ρ := by
    ext u v
    have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
    simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
    rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul, one_mul]
    have hu : u ∘ finCongr (show n = ((0 + 0) + 0) + n by omega) =
        (splitBits ((0 + 0) + 0) n u).2 :=
      funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
    have hv : v ∘ finCongr (show n = ((0 + 0) + 0) + n by omega) =
        (splitBits ((0 + 0) + 0) n v).2 :=
      funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
    rw [hu, hv]
  rw [h1, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
    QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep, QCircuit.evalChannel_id]
  rfl

/-- Circuit injecting `y₁` into the 3rd slot of `Z_k`, fixing `(z, y₀, |x₀⟩)`. -/
abbrev owfSlotY1 {n m : ℕ} (z : Fin n → Bool) (y₀ : Fin m → Bool) (x₀ : Fin n → Bool) :
    QCircuit m 0 (((n + m) + m) + n) :=
  ((((QCircuit.constPrep z).tensor (QCircuit.constPrep y₀)).tensor
      (QCircuit.id m)).tensor (QCircuit.constPrep x₀)).relabelIn
    (finCongr (show m = ((0 + 0) + m) + 0 by omega))

theorem evalChannel_owfSlotY1 {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (x₀ : Fin n → Bool) :
    (owfSlotY1 z y₀ x₀).evalChannel (pureState (ket y₁)) =
      owfInput z y₀ y₁ (pureState (ket x₀)) := by
  rw [evalChannel_relabelIn]
  have h1 :
      Matrix.of (fun u v ↦ (pureState (ket y₁))
          (u ∘ finCongr (show m = ((0 + 0) + m) + 0 by omega))
          (v ∘ finCongr (show m = ((0 + 0) + m) + 0 by omega))) =
        tensorBits
          (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
            (1 : Matrix (Fin 0 → Bool) _ ℂ)) (pureState (ket y₁)))
          (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
    ext u v
    have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
    simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
    rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, one_mul, mul_one]
    have hu : u ∘ finCongr (show m = ((0 + 0) + m) + 0 by omega) =
        (splitBits (0 + 0) m (splitBits ((0 + 0) + m) 0 u).1).2 :=
      funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
    have hv : v ∘ finCongr (show m = ((0 + 0) + m) + 0 by omega) =
        (splitBits (0 + 0) m (splitBits ((0 + 0) + m) 0 v).1).2 :=
      funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
    rw [hu, hv]
  rw [h1, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
    QCircuit.evalChannel_constPrep, QCircuit.evalChannel_id, QCircuit.evalChannel_constPrep]
  rfl

/-- Circuit injecting `y₀` into the 2nd slot of `Z_k`, fixing `(z, y₁, |x₁⟩)`. -/
abbrev owfSlotY0 {n m : ℕ} (z : Fin n → Bool) (y₁ : Fin m → Bool) (x₁ : Fin n → Bool) :
    QCircuit m 0 (((n + m) + m) + n) :=
  ((((QCircuit.constPrep z).tensor (QCircuit.id m)).tensor
      (QCircuit.constPrep y₁)).tensor (QCircuit.constPrep x₁)).relabelIn
    (finCongr (show m = ((0 + m) + 0) + 0 by omega))

theorem evalChannel_owfSlotY0 {n m : ℕ} (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (x₁ : Fin n → Bool) :
    (owfSlotY0 z y₁ x₁).evalChannel (pureState (ket y₀)) =
      owfInput z y₀ y₁ (pureState (ket x₁)) := by
  rw [evalChannel_relabelIn]
  have h1 :
      Matrix.of (fun u v ↦ (pureState (ket y₀))
          (u ∘ finCongr (show m = ((0 + m) + 0) + 0 by omega))
          (v ∘ finCongr (show m = ((0 + m) + 0) + 0 by omega))) =
        tensorBits
          (tensorBits (tensorBits (1 : Matrix (Fin 0 → Bool) _ ℂ)
            (pureState (ket y₀))) (1 : Matrix (Fin 0 → Bool) _ ℂ))
          (1 : Matrix (Fin 0 → Bool) _ ℂ) := by
    ext u v
    have h0 : ∀ a b : Fin 0 → Bool, a = b := fun a b ↦ funext fun i ↦ Fin.elim0 i
    simp only [Matrix.of_apply, tensorBits_apply, Matrix.one_apply]
    rw [ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), ite_eq_left (h0 _ _), one_mul, mul_one, mul_one]
    have hu : u ∘ finCongr (show m = ((0 + m) + 0) + 0 by omega) =
        (splitBits 0 m (splitBits (0 + m) 0 (splitBits ((0 + m) + 0) 0 u).1).1).2 :=
      funext fun i ↦ congrArg u (Fin.ext (by simp [finCongr]))
    have hv : v ∘ finCongr (show m = ((0 + m) + 0) + 0 by omega) =
        (splitBits 0 m (splitBits (0 + m) 0 (splitBits ((0 + m) + 0) 0 v).1).1).2 :=
      funext fun i ↦ congrArg v (Fin.ext (by simp [finCongr]))
    rw [hu, hv]
  rw [h1, QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_constPrep,
    QCircuit.evalChannel_id, QCircuit.evalChannel_constPrep, QCircuit.evalChannel_constPrep]
  rfl

/-! ### The three hybrids of Section 3 (`main.tex:864-894`) -/

/-- Composite circuit `x ↦ A(Z(z, y₀, y₁, x))` acting on the `n`-qubit deletion register. -/
noncomputable abbrev owfRunOp {n m outW resW : ℕ}
    (Z : QCircuit (((n + m) + m) + n) 0 outW) (A : QCircuit outW n resW)
    (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool) : QCircuit n n resW :=
  (owfSlotPsi z y₀ y₁).comp (Z.comp A)

theorem evalBranch_owfRunOp {n m outW resW : ℕ}
    (Z : QCircuit (((n + m) + m) + n) 0 outW) (A : QCircuit outW n resW)
    (z : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x' : Fin n → Bool) :
    (owfRunOp Z A z y₀ y₁).evalBranch ρ x' =
      A.evalBranch (Z.evalChannel (owfInput z y₀ y₁ ρ)) x' := by
  dsimp only [owfRunOp]
  rw [QCircuit.evalBranch_comp, evalChannel_owfSlotPsi, QCircuit.evalBranch_comp]

/-- Non-aborting subnormalized block of **`Hyb_0(b)`** (`main.tex:864-868, 881`):
average over distinct `x₀ ≠ x₁` of
`∑_{F(x') ∈ {y₀, y₁}} A(Z(x₀ ⊕ x₁, y₀, y₁, |ψ_{x₀,x₁,b}⟩))_{x'}`. -/
@[expose]
noncomputable def owfHyb0Main {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
        (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
          (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
          (pureState (deletionState p.1 p.2 b)) x'

theorem owfHyb0Main_eq_sum {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    owfHyb0Main F Z A k b =
      (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
        ∑ p ∈ distinctPairs (n k),
          ∑ x' ∈ Finset.univ.filter (fun x' ↦
              F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
            (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
              (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
              (pureState (deletionState p.1 p.2 b)) x' := rfl

/-- **Hybrid 0** (`\widetilde{\mathcal{Z}}_\lambda^{\mathcal{A}_\lambda}(b)`,
`main.tex:864-868, 881`): outputs `A'` if `F(x') ∈ {y₀, y₁}` and `⊥` (`none`) otherwise. -/
@[expose]
noncomputable def owfHyb0 {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owfHyb0Main F Z A k b) ((1 - (owfHyb0Main F Z A k b).trace.re : ℝ) : ℂ)

theorem owfHyb0_eq_optionBlock {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    owfHyb0 F Z A k b =
      optionBlock (owfHyb0Main F Z A k b)
        ((1 - (owfHyb0Main F Z A k b).trace.re : ℝ) : ℂ) := rfl

/-- Purified joint branch state on `Bool × (Fin (resW k) → Bool)` after running `A ∘ Z` on
register `A` of `purifiedDeletionState p.1 p.2` and obtaining classical output `x'`. -/
noncomputable def owfPurifiedBranch {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (x' : Fin (n k) → Bool) :
    Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
  (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
    (F.evalFn k p.1) (F.evalFn k p.2)).evalBranchWithRef
    (pureState (purifiedDeletionState p.1 p.2)) x'

/-- Non-aborting subnormalized block of **`Hyb_1(b)`** (`main.tex:882-887`): measures the
reference register `C` in the computational basis and aborts unless the outcome is `b`. -/
noncomputable def owfHyb1Main {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
        sliceLeft b (owfPurifiedBranch F Z A k p x')

/-- **Hybrid 1** (`main.tex:882-887`): purified experiment aborting unless `F(x') ∈ {y₀, y₁}`
and computational-basis measurement of `C` yields `b`. -/
noncomputable def owfHyb1 {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owfHyb1Main F Z A k b) ((1 - (owfHyb1Main F Z A k b).trace.re : ℝ) : ℂ)

/-- Non-aborting subnormalized block of **`Hyb_2(b)`** (`main.tex:888-893`): before the
computational-basis measurement of `C`, projects `C` onto `hadamardProj c'` where
`c' = pickBit (F p.1) (F p.2) (F x')`. -/
noncomputable def owfHyb2Main {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ :=
  (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) •
    ∑ p ∈ distinctPairs (n k),
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
        let c' := pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')
        let Hc : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
          hadamardProj c' ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)
        sliceLeft b (Hc * owfPurifiedBranch F Z A k p x' * Hc)

/-- **Hybrid 2** (`main.tex:888-893`). -/
noncomputable def owfHyb2 {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    Matrix (Option (Fin (resW k) → Bool)) (Option (Fin (resW k) → Bool)) ℂ :=
  optionBlock (owfHyb2Main F Z A k b) ((1 - (owfHyb2Main F Z A k b).trace.re : ℝ) : ℂ)

/-! ### Density-matrix validity of `owfHyb0` -/

/-- `owfHyb0 F Z A k b` is a genuine density matrix whenever `0 < n k`. -/
theorem owfHyb0_isDensityMatrix {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (hn : 0 < n k) (b : Bool) :
    IsDensityMatrix (owfHyb0 F Z A k b) := by
  have hcard_pos : 0 < (distinctPairs (n k)).card := (card_distinctPairs hn).1
  set w : ℝ := ((distinctPairs (n k)).card : ℝ)⁻¹
  have hw_nn : 0 ≤ w := by positivity
  have hpsd_branch (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) :
      ((owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
          (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
          (pureState (deletionState p.1 p.2 b)) x').PosSemidef := by
    have hne : p.1 ≠ p.2 := mem_distinctPairs.mp hp
    exact QCircuit.evalBranch_posSemidef _
      (isDensityMatrix_pureState (norm_deletionState hne b)).posSemidef x'
  have hM_psd : (owfHyb0Main F Z A k b).PosSemidef := by
    unfold owfHyb0Main
    have hw_cast : (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) = (w : ℂ) := by simp [w]
    rw [hw_cast]
    have hsmul : (w : ℂ) •
        (∑ p ∈ distinctPairs (n k),
          ∑ x' ∈ Finset.univ.filter (fun x' ↦
              F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
            (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
              (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
              (pureState (deletionState p.1 p.2 b)) x') =
        w • (∑ p ∈ distinctPairs (n k),
          ∑ x' ∈ Finset.univ.filter (fun x' ↦
              F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
            (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
              (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
              (pureState (deletionState p.1 p.2 b)) x') := by
      ext i j; simp [Complex.real_smul]
    rw [hsmul]
    exact (posSemidef_sum fun p hp ↦ posSemidef_sum fun x' _ ↦
      hpsd_branch p hp x').smul hw_nn
  have htr_le : (owfHyb0Main F Z A k b).trace.re ≤ 1 := by
    unfold owfHyb0Main
    have hw_cast : (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) = (w : ℂ) := by simp [w]
    rw [hw_cast, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_sum,
      Complex.re_sum]
    have hper (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k)) :
        (∑ x' ∈ Finset.univ.filter (fun x' ↦
            F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
          (owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
            (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
            (pureState (deletionState p.1 p.2 b)) x').trace.re ≤ 1 := by
      have hne : p.1 ≠ p.2 := mem_distinctPairs.mp hp
      rw [Matrix.trace_sum, Complex.re_sum]
      calc
        _ ≤ ∑ x' : Fin (n k) → Bool,
            ((owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2)
              (F.evalFn k p.1) (F.evalFn k p.2)).evalBranch
              (pureState (deletionState p.1 p.2 b)) x').trace.re :=
          Finset.sum_le_univ_sum_of_nonneg fun x' ↦
            (Complex.nonneg_iff.mp (hpsd_branch p hp x').trace_nonneg).1
        _ = 1 := by
          rw [← Complex.re_sum, QCircuit.sum_trace_evalBranch,
            (isDensityMatrix_pureState (norm_deletionState hne b)).trace_eq_one, Complex.one_re]
    calc
      w * ∑ p ∈ distinctPairs (n k), _
        ≤ w * ∑ _p ∈ distinctPairs (n k), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) hw_nn
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos))
  have hM_im : (owfHyb0Main F Z A k b).trace.im = 0 :=
    (Complex.nonneg_iff.mp hM_psd.trace_nonneg).2.symm
  refine isDensityMatrix_optionBlock hM_psd (by linarith) ?_
  rw [Complex.ext_iff]
  simp [hM_im]

/-! ### Claim 1 (`claim:hyb2`, `main.tex:911-917`) -/

/-- **Claim 1** (`claim:hyb2`, `main.tex:911-913`): `TD(Hyb₂(0), Hyb₂(1)) = 0`. -/
theorem claim_hyb2 {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) :
    traceDistance (owfHyb2 F Z A k false) (owfHyb2 F Z A k true) = 0 := by
  have heq : owfHyb2Main F Z A k false = owfHyb2Main F Z A k true := by
    unfold owfHyb2Main
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    exact sliceLeft_hadamardProj_indep _ _
  simp [owfHyb2, heq, traceDistance_self]

/-! ### Claim 3 (`main.tex:948-954`): exact `Hyb₁`–`Hyb₀` factor-of-2 relation -/

/-- Exact factor-`1/2` identity between `owfHyb1Main` and `owfHyb0Main`. -/
theorem owfHyb1Main_eq_half_owfHyb0Main {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (b : Bool) :
    owfHyb1Main F Z A k b = ((1 / 2 : ℝ) : ℂ) • owfHyb0Main F Z A k b := by
  unfold owfHyb1Main owfHyb0Main
  rw [smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  unfold owfPurifiedBranch
  set C := owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
  rw [sliceLeft_eq_partialTraceLeft]
  have hPb : (pureState (ket b))ᴴ = pureState (ket b) :=
    (IsProjector.pureState (norm_ket b)).isHermitian.eq
  have hcomm := C.evalBranchWithRef_comm_ref (pureState (ket b))
    (pureState (purifiedDeletionState p.1 p.2)) x'
  rw [hPb] at hcomm
  rw [hcomm, projComp_purifiedDeletionState, QCircuit.partialTraceLeft_evalBranchWithRef]
  have hpt : partialTraceLeft (((1 / 2 : ℝ) : ℂ) •
      (pureState (ket b) ⊗ₖ pureState (deletionState p.1 p.2 b))) =
      ((1 / 2 : ℝ) : ℂ) • pureState (deletionState p.1 p.2 b) := by
    ext q₁ q₂
    simp only [partialTraceLeft_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply,
      pureState_apply, ket_apply, Fintype.sum_bool]
    cases b <;> simp
  rw [hpt]
  simp only [QCircuit.evalBranch_eq_sum, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

/-- **Exact factor-of-2 relation** (`main.tex:953`):
`TD(Hyb₀(0), Hyb₀(1)) = 2 * TD(Hyb₁(0), Hyb₁(1))`. -/
theorem claim_hyb0_eq_two_mul_hyb1 {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) :
    traceDistance (owfHyb0 F Z A k false) (owfHyb0 F Z A k true) =
      2 * traceDistance (owfHyb1 F Z A k false) (owfHyb1 F Z A k true) := by
  unfold owfHyb1 owfHyb0
  rw [owfHyb1Main_eq_half_owfHyb0Main, owfHyb1Main_eq_half_owfHyb0Main,
    traceDistance_optionBlock, traceDistance_optionBlock]
  unfold traceDistance
  rw [← smul_sub, Matrix.traceNorm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have habs :
      |(1 - 1 / 2 * (owfHyb0Main F Z A k false).trace.re) -
        (1 - 1 / 2 * (owfHyb0Main F Z A k true).trace.re)| =
        (1 / 2 : ℝ) * |(1 - (owfHyb0Main F Z A k false).trace.re) -
          (1 - (owfHyb0Main F Z A k true).trace.re)| := by
    rw [show (1 - 1 / 2 * (owfHyb0Main F Z A k false).trace.re) -
          (1 - 1 / 2 * (owfHyb0Main F Z A k true).trace.re) =
        (1 / 2 : ℝ) * ((1 - (owfHyb0Main F Z A k false).trace.re) -
          (1 - (owfHyb0Main F Z A k true).trace.re)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [habs]
  ring

/-! ### Claim 2 (`claim:hyb1`, `main.tex:919-946`): Gentle Measurement + Commutation + OWF -/

/-- Expected abort probability of the Hadamard-basis measurement introduced in `Hyb_2`
(`main.tex:926-932`):
`w_k * ∑_{p ∈ S_k} ∑_{F(x') ∈ {y₀, y₁}} Tr((hadamardProj (!c') ⊗ I) * σ_{p, x'})`. -/
noncomputable def owfAbortProb {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) : ℝ :=
  ((distinctPairs (n k)).card : ℝ)⁻¹ *
    ∑ p ∈ distinctPairs (n k),
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2),
        let c' := pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')
        (((hadamardProj (!c') ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
            owfPurifiedBranch F Z A k p x').trace).re

theorem owfAbortProb_nonneg {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) : 0 ≤ owfAbortProb F Z A k := by
  unfold owfAbortProb
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun x' _ ↦ ?_)
  set c' := pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')
  set Q : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
    hadamardProj (!c') ⊗ₖ 1
  have hQ : IsProjector Q := (isProjector_hadamardProj (!c')).kronecker IsProjector.one
  have hσ : (owfPurifiedBranch F Z A k p x').PosSemidef :=
    QCircuit.evalBranchWithRef_posSemidef _
      (isDensityMatrix_pureState (norm_purifiedDeletionState (mem_distinctPairs.mp hp))).posSemidef
      x'
  have h1 : (Q * owfPurifiedBranch F Z A k p x' * Q).PosSemidef := by
    simpa only [hQ.isHermitian.eq] using hσ.mul_mul_conjTranspose_same Q
  have htr : (Q * owfPurifiedBranch F Z A k p x' * Q).trace =
      (Q * owfPurifiedBranch F Z A k p x').trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ.mul_self]
  dsimp only
  change 0 ≤ (Q * owfPurifiedBranch F Z A k p x').trace.re
  rw [← htr]
  exact (Complex.nonneg_iff.mp h1.trace_nonneg).1

/-- **Step 2a (Gentle Measurement + Cauchy–Schwarz, `main.tex:924`)**:
`TD(Hyb₁(b), Hyb₂(b)) ≤ 2 * √(owfAbortProb F Z A k)`. -/
theorem traceDistance_owfHyb1_owfHyb2_le {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (hn : 0 < n k) (b : Bool) :
    traceDistance (owfHyb1 F Z A k b) (owfHyb2 F Z A k b) ≤
      2 * Real.sqrt (owfAbortProb F Z A k) := by
  have hcard_pos : 0 < (distinctPairs (n k)).card := (card_distinctPairs hn).1
  set w : ℝ := ((distinctPairs (n k)).card : ℝ)⁻¹
  have hw_nn : 0 ≤ w := by positivity
  unfold owfHyb1 owfHyb2
  rw [traceDistance_optionBlock]
  have hre_diff :
      |(1 - (owfHyb1Main F Z A k b).trace.re) - (1 - (owfHyb2Main F Z A k b).trace.re)| ≤
        (owfHyb1Main F Z A k b - owfHyb2Main F Z A k b).traceNorm := by
    rw [show (1 - (owfHyb1Main F Z A k b).trace.re) - (1 - (owfHyb2Main F Z A k b).trace.re) =
        -((owfHyb1Main F Z A k b - owfHyb2Main F Z A k b).trace.re) by
          simp [Matrix.trace_sub, Complex.sub_re],
      abs_neg]
    exact abs_re_trace_le_traceNorm _
  have htd_le :
      traceDistance (owfHyb1Main F Z A k b) (owfHyb2Main F Z A k b) +
        |(1 - (owfHyb1Main F Z A k b).trace.re) - (1 - (owfHyb2Main F Z A k b).trace.re)| / 2 ≤
        (owfHyb1Main F Z A k b - owfHyb2Main F Z A k b).traceNorm := by
    unfold traceDistance
    linarith
  refine le_trans htd_le ?_
  -- Expand the difference and apply triangle inequality, `traceNorm_sliceLeft_le`, and gentle
  -- measurement.
  let validSet (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) : Finset (Fin (n k) → Bool) :=
    Finset.univ.filter fun x' ↦ F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2
  let Δ_term (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (x' : Fin (n k) → Bool) :
      Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
    let c' := pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')
    let Hc : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
      hadamardProj c' ⊗ₖ 1
    owfPurifiedBranch F Z A k p x' - Hc * owfPurifiedBranch F Z A k p x' * Hc
  have hdiff_eq :
      owfHyb1Main F Z A k b - owfHyb2Main F Z A k b =
        (w : ℂ) • ∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p, sliceLeft b (Δ_term p x') := by
    unfold owfHyb1Main owfHyb2Main
    have hw_cast : (((distinctPairs (n k)).card : ℝ)⁻¹ : ℂ) = (w : ℂ) := by simp [w]
    rw [hw_cast, ← smul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    exact (sliceLeft_sub b _ _).symm
  have hsum_norm_le {ι α : Type} [Fintype ι] [DecidableEq ι] (s : Finset α)
      (f : α → Matrix ι ι ℂ) : (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Matrix.traceNorm_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (Matrix.traceNorm_add_le _ _) (add_le_add le_rfl ih)
  rw [hdiff_eq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
  have h1 :
      w * (∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p, sliceLeft b (Δ_term p x')).traceNorm ≤
        w * ∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p, (Δ_term p x').traceNorm := by
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    refine le_trans (hsum_norm_le _ _) (Finset.sum_le_sum fun p _ ↦ ?_)
    exact le_trans (hsum_norm_le _ _) (Finset.sum_le_sum fun x' _ ↦ traceNorm_sliceLeft_le b _)
  refine le_trans h1 ?_
  have hσ_psd (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) (hp : p ∈ distinctPairs (n k))
      (x' : Fin (n k) → Bool) : (owfPurifiedBranch F Z A k p x').PosSemidef :=
    QCircuit.evalBranchWithRef_posSemidef _
      (isDensityMatrix_pureState (norm_purifiedDeletionState (mem_distinctPairs.mp hp))).posSemidef
      x'
  have h2 :
      w * ∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p, (Δ_term p x').traceNorm ≤
        2 * (w * ∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p,
          Real.sqrt ((owfPurifiedBranch F Z A k p x').trace.re *
            (((hadamardProj (!(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))) ⊗ₖ
                (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
              owfPurifiedBranch F Z A k p x').trace).re)) := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    set c' := pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')
    set Hc : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
      hadamardProj c' ⊗ₖ 1
    have hHc : IsProjector Hc := (isProjector_hadamardProj c').kronecker IsProjector.one
    have hσ : (owfPurifiedBranch F Z A k p x').PosSemidef := hσ_psd p hp x'
    have hcompl : (1 : Matrix (Bool × (Fin (resW k) → Bool)) _ ℂ) - Hc =
        hadamardProj (!c') ⊗ₖ 1 := by
      have hadd : hadamardProj c' + hadamardProj (!c') = 1 := by
        cases c'
        · exact hadamardProj_false_add_true
        · rw [add_comm]; exact hadamardProj_false_add_true
      rw [show (1 : Matrix (Bool × (Fin (resW k) → Bool)) _ ℂ) = (1 : Matrix Bool Bool ℂ) ⊗ₖ 1
          from Matrix.one_kronecker_one.symm, ← hadd, Matrix.add_kronecker]
      dsimp only [Hc]; abel
    have hgm := gentle_measurement_posSemidef hσ hHc
    rwa [hcompl] at hgm
  refine le_trans h2 ?_
  -- Apply Cauchy–Schwarz over the sigma-finset `S = {(p, x') | p ∈ distinctPairs, x' ∈ validSet}`.
  let S := (distinctPairs (n k)).sigma validSet
  let tVal : (Σ _ : (Fin (n k) → Bool) × (Fin (n k) → Bool), Fin (n k) → Bool) → ℝ := fun q ↦
    w * (owfPurifiedBranch F Z A k q.1 q.2).trace.re
  let aVal : (Σ _ : (Fin (n k) → Bool) × (Fin (n k) → Bool), Fin (n k) → Bool) → ℝ := fun q ↦
    w * (((hadamardProj (!(pickBit (F.evalFn k q.1.1) (F.evalFn k q.1.2) (F.evalFn k q.2))) ⊗ₖ
      (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
        owfPurifiedBranch F Z A k q.1 q.2).trace).re
  have ht_nn : ∀ q ∈ S, 0 ≤ tVal q := fun q hq ↦
    mul_nonneg hw_nn
      (Complex.nonneg_iff.mp (hσ_psd q.1 (Finset.mem_sigma.mp hq).1 q.2).trace_nonneg).1
  have ha_nn : ∀ q ∈ S, 0 ≤ aVal q := by
    intro q hq
    refine mul_nonneg hw_nn ?_
    set c' := pickBit (F.evalFn k q.1.1) (F.evalFn k q.1.2) (F.evalFn k q.2)
    set Q : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ :=
      hadamardProj (!c') ⊗ₖ 1
    have hQ : IsProjector Q := (isProjector_hadamardProj (!c')).kronecker IsProjector.one
    have hσ : (owfPurifiedBranch F Z A k q.1 q.2).PosSemidef :=
      hσ_psd q.1 (Finset.mem_sigma.mp hq).1 q.2
    have h1 : (Q * owfPurifiedBranch F Z A k q.1 q.2 * Q).PosSemidef := by
      simpa only [hQ.isHermitian.eq] using hσ.mul_mul_conjTranspose_same Q
    have htr : (Q * owfPurifiedBranch F Z A k q.1 q.2 * Q).trace =
        (Q * owfPurifiedBranch F Z A k q.1 q.2).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ.mul_self]
    change 0 ≤ (Q * owfPurifiedBranch F Z A k q.1 q.2).trace.re
    rw [← htr]
    exact (Complex.nonneg_iff.mp h1.trace_nonneg).1
  have hsum_t : ∑ q ∈ S, tVal q ≤ 1 := by
    dsimp only [S, tVal]
    rw [Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hper (p : _) (hp : p ∈ distinctPairs (n k)) :
        ∑ x' ∈ validSet p, (owfPurifiedBranch F Z A k p x').trace.re ≤ 1 := by
      have hne : p.1 ≠ p.2 := mem_distinctPairs.mp hp
      calc
        _ ≤ ∑ x' : Fin (n k) → Bool, (owfPurifiedBranch F Z A k p x').trace.re :=
          Finset.sum_le_univ_sum_of_nonneg fun x' ↦
            (Complex.nonneg_iff.mp (hσ_psd p hp x').trace_nonneg).1
        _ = 1 := by
          unfold owfPurifiedBranch
          rw [← Complex.re_sum, QCircuit.sum_trace_evalBranchWithRef,
            (isDensityMatrix_pureState (norm_purifiedDeletionState hne)).trace_eq_one,
            Complex.one_re]
    calc
      w * ∑ p ∈ distinctPairs (n k), _
        ≤ w * ∑ _p ∈ distinctPairs (n k), (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) hw_nn
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos))
  have hsum_a : ∑ q ∈ S, aVal q = owfAbortProb F Z A k := by
    dsimp only [S, aVal]
    rw [Finset.sum_sigma]
    simp_rw [← Finset.mul_sum]
    rfl
  have hlhs_eq :
      w * ∑ p ∈ distinctPairs (n k), ∑ x' ∈ validSet p,
          Real.sqrt ((owfPurifiedBranch F Z A k p x').trace.re *
            (((hadamardProj (!(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))) ⊗ₖ
                (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
              owfPurifiedBranch F Z A k p x').trace).re) =
        ∑ q ∈ S, Real.sqrt (tVal q) * Real.sqrt (aVal q) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    set r1 : ℝ := (owfPurifiedBranch F Z A k p x').trace.re
    set r2 : ℝ := (((hadamardProj (!(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x')))
        ⊗ₖ (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
        owfPurifiedBranch F Z A k p x').trace).re
    have h1 : 0 ≤ r1 := (Complex.nonneg_iff.mp (hσ_psd p hp x').trace_nonneg).1
    dsimp only [tVal, aVal]
    change w * Real.sqrt (r1 * r2) = Real.sqrt (w * r1) * Real.sqrt (w * r2)
    rw [Real.sqrt_mul hw_nn, Real.sqrt_mul hw_nn, Real.sqrt_mul h1]
    calc
      w * (Real.sqrt r1 * Real.sqrt r2)
        = (Real.sqrt w * Real.sqrt w) * (Real.sqrt r1 * Real.sqrt r2) := by
          rw [Real.mul_self_sqrt hw_nn]
      _ = Real.sqrt w * Real.sqrt r1 * (Real.sqrt w * Real.sqrt r2) := by ring
  rw [hlhs_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun q ↦ Real.sqrt (tVal q)) (fun q ↦ Real.sqrt (aVal q))
  have hsq_t : ∑ q ∈ S, Real.sqrt (tVal q) ^ 2 = ∑ q ∈ S, tVal q :=
    Finset.sum_congr rfl fun q hq ↦ Real.sq_sqrt (ht_nn q hq)
  have hsq_a : ∑ q ∈ S, Real.sqrt (aVal q) ^ 2 = owfAbortProb F Z A k := by
    rw [← hsum_a]
    exact Finset.sum_congr rfl fun q hq ↦ Real.sq_sqrt (ha_nn q hq)
  rw [hsq_t, hsq_a] at hcs
  have hprod_le :
      (∑ q ∈ S, Real.sqrt (tVal q) * Real.sqrt (aVal q)) ^ 2 ≤ owfAbortProb F Z A k := by
    calc
      _ ≤ (∑ q ∈ S, tVal q) * owfAbortProb F Z A k := hcs
      _ ≤ 1 * owfAbortProb F Z A k :=
        mul_le_mul_of_nonneg_right hsum_t (owfAbortProb_nonneg F Z A k)
      _ = owfAbortProb F Z A k := one_mul _
  have hle_sqrt : ∑ q ∈ S, Real.sqrt (tVal q) * Real.sqrt (aVal q) ≤
      Real.sqrt (owfAbortProb F Z A k) := by
    have hnn : 0 ≤ ∑ q ∈ S, Real.sqrt (tVal q) * Real.sqrt (aVal q) :=
      Finset.sum_nonneg fun q _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hprod_le
  linarith

/-- Per-instance wrong-preimage probability when `A` receives `Z_k(z, F(x₀), F(x₁), |x_{c''}⟩)`
(`main.tex:937-940`): probability that `F(x') ∈ {y₀, y₁}` AND `pickBit y₀ y₁ (F(x')) = !c''`. -/
noncomputable def owfWrongProb {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) (z : Fin (n k) → Bool) (x₀ x₁ : Fin (n k) → Bool) (c'' : Bool) : ℝ :=
  ∑ x' ∈ Finset.univ.filter (fun x' ↦
      (F.evalFn k x' = F.evalFn k x₀ ∨ F.evalFn k x' = F.evalFn k x₁) ∧
      pickBit (F.evalFn k x₀) (F.evalFn k x₁) (F.evalFn k x') = !c''),
    (A.circuit k).outcomeProb
      ((Z.circuit k).evalChannel
        (owfInput z (F.evalFn k x₀) (F.evalFn k x₁) (pureState (ket (if c'' then x₁ else x₀))))) x'

/-- **Step 2b (Commutation of Hadamard measurement to before `A`, `main.tex:934-940`)**:
`owfAbortProb F Z A k` equals the uniform average over `p ∈ S_k` and `c'' ∈ Bool` of
`owfWrongProb F Z A k (p.1 ⊕ p.2) p.1 p.2 c''`. -/
theorem owfAbortProb_eq_avg_wrongProb {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (Z : OWFQuantumOp n m outW) (A : QPTFamily outW n resW)
    (k : ℕ) :
    owfAbortProb F Z A k =
      ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) *
        ∑ p ∈ distinctPairs (n k),
          (owfWrongProb F Z A k (bitXor p.1 p.2) p.1 p.2 false +
            owfWrongProb F Z A k (bitXor p.1 p.2) p.1 p.2 true) := by
  unfold owfAbortProb
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set C := owfRunOp (Z.circuit k) (A.circuit k) (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
  have hterm (x' : Fin (n k) → Bool) :
      (((hadamardProj (!(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))) ⊗ₖ
          (1 : Matrix (Fin (resW k) → Bool) (Fin (resW k) → Bool) ℂ)) *
          owfPurifiedBranch F Z A k p x').trace).re =
        (1 / 2 : ℝ) *
          (A.circuit k).outcomeProb
            ((Z.circuit k).evalChannel
              (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
                (pureState (ket (if !(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))
                  then p.2 else p.1))))) x' := by
    set c'' := !(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))
    set H : Matrix Bool Bool ℂ := hadamardProj c''
    have hH : IsProjector H := isProjector_hadamardProj c''
    set Q : Matrix (Bool × (Fin (resW k) → Bool)) (Bool × (Fin (resW k) → Bool)) ℂ := H ⊗ₖ 1
    have hQ : IsProjector Q := hH.kronecker IsProjector.one
    have htr1 : (Q * owfPurifiedBranch F Z A k p x').trace =
        (Q * owfPurifiedBranch F Z A k p x' * Q).trace := by
      symm
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ.mul_self]
    rw [htr1]
    unfold owfPurifiedBranch
    have hcomm := C.evalBranchWithRef_comm_ref H (pureState (purifiedDeletionState p.1 p.2)) x'
    rw [hH.isHermitian.eq] at hcomm
    rw [hcomm, projHadamard_purifiedDeletionState]
    have hlin : C.evalBranchWithRef (((1 / 2 : ℝ) : ℂ) •
          (H ⊗ₖ pureState (ket (if c'' then p.2 else p.1)))) x' =
        ((1 / 2 : ℝ) : ℂ) •
          (H ⊗ₖ C.evalBranch (pureState (ket (if c'' then p.2 else p.1))) x') := by
      rw [← C.evalBranchWithRef_kronecker H _ x']
      simp only [QCircuit.evalBranchWithRef_eq_sum, Matrix.mul_smul, Matrix.smul_mul,
        ← Finset.smul_sum]
    rw [hlin, Matrix.trace_smul, smul_eq_mul, Matrix.trace_kronecker]
    have htrH : H.trace = 1 := by
      simp only [H, Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, hadamardProj_diag]
      norm_num
    rw [htrH, one_mul, Complex.re_ofReal_mul]
    congr 1
    have hprob : (C.evalBranch (pureState (ket (if c'' then p.2 else p.1))) x').trace.re =
        C.outcomeProb (pureState (ket (if c'' then p.2 else p.1))) x' :=
      (C.outcomeProb_eq_re_trace _ x').symm
    rw [hprob]
    dsimp only [C, owfRunOp]
    rw [QCircuit.outcomeProb_comp, evalChannel_owfSlotPsi, QCircuit.outcomeProb_comp]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  unfold owfWrongProb
  let f : (Fin (n k) → Bool) → ℝ := fun x' ↦
    (A.circuit k).outcomeProb
      ((Z.circuit k).evalChannel
        (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
          (pureState (ket (if !(pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x'))
            then p.2 else p.1))))) x'
  have hfalse :
      (∑ x' ∈ Finset.univ.filter (fun x' ↦
          (F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2) ∧
          pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x') = !false),
        (A.circuit k).outcomeProb
          ((Z.circuit k).evalChannel
            (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
              (pureState (ket (if false then p.2 else p.1))))) x') =
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          (F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2) ∧
          pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x') = !false), f x' :=
    Finset.sum_congr rfl fun x' hx' ↦ by
      have hp' := (Finset.mem_filter.mp hx').2.2
      dsimp only [f]
      simp [hp']
  have htrue :
      (∑ x' ∈ Finset.univ.filter (fun x' ↦
          (F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2) ∧
          pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x') = !true),
        (A.circuit k).outcomeProb
          ((Z.circuit k).evalChannel
            (owfInput (bitXor p.1 p.2) (F.evalFn k p.1) (F.evalFn k p.2)
              (pureState (ket (if true then p.2 else p.1))))) x') =
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          (F.evalFn k x' = F.evalFn k p.1 ∨ F.evalFn k x' = F.evalFn k p.2) ∧
          pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x') = !true), f x' :=
    Finset.sum_congr rfl fun x' hx' ↦ by
      have hp' := (Finset.mem_filter.mp hx').2.2
      dsimp only [f]
      simp [hp']
  rw [hfalse, htrue, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
    have := h1.2.symm.trans h2.2; simp at this)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases pickBit (F.evalFn k p.1) (F.evalFn k p.2) (F.evalFn k x') <;> simp

/-- Operational QPT test circuit for `owfWrongProb`: given `A`, `F`, `(y₀, y₁)`, and `c''`,
outputs `1` with probability `owfWrongProb` on any PSD input state `ρ`. -/
noncomputable abbrev owfWrongTester {n m outW resW : ℕ}
    (F_circ : QCircuit n 0 m) (A_circ : QCircuit outW n resW)
    (y₀ y₁ : Fin m → Bool) (c'' : Bool) : QCircuit outW 1 0 :=
  if c'' = false ∧ y₀ = y₁ then
    QCircuit.constFalse outW
  else
    A_circ.decohClassical.comp (F_circ.comp (QCircuit.eqConst (if c'' then y₀ else y₁)))

theorem acceptProb_owfWrongTester {n m outW resW : ℕ → ℕ}
    (F : ClassicalQPTFunc n m) (A : QPTFamily outW n resW) (k : ℕ)
    (x₀ x₁ : Fin (n k) → Bool) (c'' : Bool)
    {ρ : Matrix (Fin (outW k) → Bool) (Fin (outW k) → Bool) ℂ} (hρ : ρ.PosSemidef) :
    (owfWrongTester (F.circuit.circuit k) (A.circuit k)
        (F.evalFn k x₀) (F.evalFn k x₁) c'').acceptProb ρ =
      ∑ x' ∈ Finset.univ.filter (fun x' ↦
          (F.evalFn k x' = F.evalFn k x₀ ∨ F.evalFn k x' = F.evalFn k x₁) ∧
          pickBit (F.evalFn k x₀) (F.evalFn k x₁) (F.evalFn k x') = !c''),
        (A.circuit k).outcomeProb ρ x' := by
  by_cases hcoll : c'' = false ∧ F.evalFn k x₀ = F.evalFn k x₁
  · rcases hcoll with ⟨rfl, hy⟩
    have hdef : owfWrongTester (F.circuit.circuit k) (A.circuit k)
        (F.evalFn k x₀) (F.evalFn k x₁) false = QCircuit.constFalse (outW k) := by
      simp [owfWrongTester, hy]
    rw [hdef, QCircuit.acceptProb_constFalse]
    symm
    refine Finset.sum_eq_zero fun x' hx' ↦ ?_
    rcases (Finset.mem_filter.mp hx').2 with ⟨hor, hpick⟩
    exfalso
    have heq : F.evalFn k x' = F.evalFn k x₀ := by
      rcases hor with h | h
      · exact h
      · exact h.trans hy.symm
    exact (pickBit_eq_true.mp hpick) heq
  · have hdef : owfWrongTester (F.circuit.circuit k) (A.circuit k)
        (F.evalFn k x₀) (F.evalFn k x₁) c'' =
        (A.circuit k).decohClassical.comp
          ((F.circuit.circuit k).comp
            (QCircuit.eqConst (if c'' then F.evalFn k x₀ else F.evalFn k x₁))) := by
      simp [owfWrongTester, hcoll]
    rw [hdef, QCircuit.acceptProb_decohClassical_comp _ _ hρ]
    simp_rw [QCircuit.acceptProb_comp, F.eval_correct, QCircuit.acceptProb_eqConst]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    have hiff :
        F.evalFn k x' = (if c'' then F.evalFn k x₀ else F.evalFn k x₁) ↔
          ((F.evalFn k x' = F.evalFn k x₀ ∨ F.evalFn k x' = F.evalFn k x₁) ∧
            pickBit (F.evalFn k x₀) (F.evalFn k x₁) (F.evalFn k x') = !c'') := by
      cases c''
      · have hne : F.evalFn k x₀ ≠ F.evalFn k x₁ := fun h ↦ hcoll ⟨rfl, h⟩
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, pickBit_eq_true]
        constructor
        · intro h; exact ⟨Or.inr h, h.symm ▸ hne.symm⟩
        · rintro ⟨h | h, hne'⟩
          · exact (hne' h).elim
          · exact h
      · simp only [↓reduceIte, Bool.not_true, pickBit_eq_false]
        constructor
        · intro h; exact ⟨Or.inl h, h⟩
        · rintro ⟨_, h⟩; exact h
    by_cases h : F.evalFn k x' = (if c'' then F.evalFn k x₀ else F.evalFn k x₁)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), mul_zero]

/-- **Claim 2** (`claim:hyb1`, `main.tex:919-946`), basis-state version: assuming `F` is a
post-quantum OWF and `Z` is semantically secure on computational basis states,
`TD(Hyb₁(0), Hyb₁(1)) = negl(λ)`. -/
theorem claim_hyb1_onBasis {n m outW resW : ℕ → ℕ}
    (F : QOneWayFunction n m) (Z : OWFQuantumOp n m outW) (hZ : SemanticSecureOWFOpOnBasis Z)
    (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal
      (traceDistance (owfHyb1 F.toClassicalQPTFunc Z A k false)
        (owfHyb1 F.toClassicalQPTFunc Z A k true)) := by
  -- Step 1: Bound `owfAbortProb` as `|real - zero| + zero`.
  let zeroAvg (k : ℕ) : ℝ :=
    ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) *
      ∑ p ∈ distinctPairs (n k),
        (owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 false +
          owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 true)
  -- Step 1a: Semantic security replaces `x₀ ⊕ x₁` by `0^{n(k)}` via worst-case `(x₀*, x₁*, c''*)`.
  have hsem : Negligible fun k ↦ Real.toNNReal
      |owfAbortProb F.toClassicalQPTFunc Z A k - zeroAvg k| := by
    have hne_pair (k : ℕ) : (distinctPairs (n k)).Nonempty :=
      Finset.card_pos.mp (card_distinctPairs (F.n_pos k)).1
    let S (k : ℕ) := distinctPairs (n k) ×ˢ (Finset.univ : Finset Bool)
    have hS_ne (k : ℕ) : (S k).Nonempty := (hne_pair k).product ⟨false, Finset.mem_univ _⟩
    let gap (k : ℕ) (q : ((Fin (n k) → Bool) × (Fin (n k) → Bool)) × Bool) : ℝ :=
      |owfWrongProb F.toClassicalQPTFunc Z A k (bitXor q.1.1 q.1.2) q.1.1 q.1.2 q.2 -
        owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) q.1.1 q.1.2 q.2|
    let best (k : ℕ) : ((Fin (n k) → Bool) × (Fin (n k) → Bool)) × Bool :=
      Classical.choose (Finset.exists_max_image (S k) (gap k) (hS_ne k))
    have hbest_max (k : ℕ) : ∀ q ∈ S k, gap k q ≤ gap k (best k) :=
      (Classical.choose_spec (Finset.exists_max_image (S k) (gap k) (hS_ne k))).2
    have havg_le (k : ℕ) :
        |owfAbortProb F.toClassicalQPTFunc Z A k - zeroAvg k| ≤ gap k (best k) := by
      rw [owfAbortProb_eq_avg_wrongProb]
      dsimp only [zeroAvg]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ)), ← Finset.sum_sub_distrib]
      have hcard_S : ((S k).card : ℝ) = ((distinctPairs (n k)).card : ℝ) * 2 := by
        simp [S, Finset.card_product]
      have hsum_eq :
          (∑ p ∈ distinctPairs (n k),
              ((owfWrongProb F.toClassicalQPTFunc Z A k (bitXor p.1 p.2) p.1 p.2 false +
                owfWrongProb F.toClassicalQPTFunc Z A k (bitXor p.1 p.2) p.1 p.2 true) -
               (owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 false +
                owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 true))) =
            ∑ q ∈ S k,
              (owfWrongProb F.toClassicalQPTFunc Z A k (bitXor q.1.1 q.1.2) q.1.1 q.1.2 q.2 -
                owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) q.1.1 q.1.2 q.2) := by
        dsimp only [S]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Fintype.sum_bool]
        ring
      rw [hsum_eq]
      have htri : |∑ q ∈ S k, _| ≤ ∑ q ∈ S k, gap k q := Finset.abs_sum_le_sum_abs _ _
      have hle_sum : ∑ q ∈ S k, gap k q ≤ ∑ _q ∈ S k, gap k (best k) :=
        Finset.sum_le_sum fun q hq ↦ hbest_max k q hq
      have hpos : (0 : ℝ) < (distinctPairs (n k)).card :=
        Nat.cast_pos.mpr (card_distinctPairs (F.n_pos k)).1
      calc
        ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) * |∑ q ∈ S k, _|
          ≤ ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) *
              ∑ _q ∈ S k, gap k (best k) :=
            mul_le_mul_of_nonneg_left (le_trans htri hle_sum) (by positivity)
        _ = gap k (best k) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_S]
            field_simp [ne_of_gt hpos]
    -- Build the concrete QPT distinguisher `B` hardcoding `(F x₀*, F x₁*, c''*)`.
    have houtW_poly : PolynomiallyBounded outW :=
      A.poly_width.mono_of_le fun k ↦ by
        simpa [Fintype.card_fin] using
          Fintype.card_le_of_injective _ (A.circuit k).inWires.injective
    let B : QPTFamily outW (fun _ ↦ 1) (fun _ ↦ 0) :=
      { circuit := fun k ↦
          owfWrongTester (F.circuit.circuit k) (A.circuit k)
            (F.evalFn k (best k).1.1) (F.evalFn k (best k).1.2) (best k).2
        poly_width := by
          have hbound : PolynomiallyBounded (fun k ↦
              ((A.circuit k).width + n k) +
                ((F.circuit.circuit k).width + (2 * m k + 1)) + (outW k + 1)) :=
            (((A.poly_width.add F.poly_n).add
              (F.circuit.poly_width.add
                (((PolynomiallyBounded.const 2).mul F.poly_m).add
                  (PolynomiallyBounded.const 1))))).add
              (houtW_poly.add (PolynomiallyBounded.const 1))
          refine hbound.mono_of_le fun k ↦ ?_
          by_cases hcoll : (best k).2 = false ∧ F.evalFn k (best k).1.1 = F.evalFn k (best k).1.2
          · simp only [owfWrongTester, hcoll, and_self, ↓reduceIte]
            change outW k + 1 ≤ _
            omega
          · simp only [owfWrongTester, hcoll, ↓reduceIte]
            have h1 : (A.circuit k).decohClassical.width = (A.circuit k).width + n k :=
              QCircuit.decohClassical_width _
            have h2 : (QCircuit.eqConst (if (best k).2 then F.evalFn k (best k).1.1
                else F.evalFn k (best k).1.2)).width = 2 * m k + 1 :=
              QCircuit.eqConst_width _
            change (A.circuit k).decohClassical.width +
                ((F.circuit.circuit k).width +
                  (QCircuit.eqConst (if (best k).2 then F.evalFn k (best k).1.1
                    else F.evalFn k (best k).1.2)).width) ≤ _
            omega
        poly_gates := by
          have hbound : PolynomiallyBounded (fun k ↦
              ((A.circuit k).gates.length + n k) +
                ((F.circuit.circuit k).gates.length + (2 * m k + 1))) :=
            (A.poly_gates.add F.poly_n).add
              (F.circuit.poly_gates.add
                (((PolynomiallyBounded.const 2).mul F.poly_m).add (PolynomiallyBounded.const 1)))
          refine hbound.mono_of_le fun k ↦ ?_
          by_cases hcoll : (best k).2 = false ∧ F.evalFn k (best k).1.1 = F.evalFn k (best k).1.2
          · simp only [owfWrongTester, hcoll, and_self, ↓reduceIte]
            change 0 ≤ _
            omega
          · simp only [owfWrongTester, hcoll, ↓reduceIte, List.length_append, List.length_map,
              QCircuit.cnotCopyLayer_length]
            have h2 := QCircuit.eqConst_gates_length_le
              (if (best k).2 then F.evalFn k (best k).1.1 else F.evalFn k (best k).1.2)
            omega }
    have hB_sem := hZ B
      (fun k ↦ bitXor (best k).1.1 (best k).1.2)
      (fun k ↦ F.evalFn k (best k).1.1)
      (fun k ↦ F.evalFn k (best k).1.2)
      (fun k ↦ if (best k).2 then (best k).1.2 else (best k).1.1)
    refine negligible_toNNReal_of_le hB_sem fun k ↦ (havg_le k).trans_eq ?_
    have hpsd1 : ((Z.circuit k).evalChannel
        (owfInput (bitXor (best k).1.1 (best k).1.2) (F.evalFn k (best k).1.1)
          (F.evalFn k (best k).1.2)
          (pureState (ket (if (best k).2 then (best k).1.2 else (best k).1.1))))).PosSemidef :=
      (QCircuit.isDensityMatrix_evalChannel _
        (isDensityMatrix_owfInput _ _ _ (isDensityMatrix_pureState (norm_ket _)))).posSemidef
    have hpsd2 : ((Z.circuit k).evalChannel
        (owfInput (bitZero (n k)) (F.evalFn k (best k).1.1) (F.evalFn k (best k).1.2)
          (pureState (ket (if (best k).2 then (best k).1.2 else (best k).1.1))))).PosSemidef :=
      (QCircuit.isDensityMatrix_evalChannel _
        (isDensityMatrix_owfInput _ _ _ (isDensityMatrix_pureState (norm_ket _)))).posSemidef
    dsimp only [gap, B]
    rw [acceptProb_owfWrongTester F.toClassicalQPTFunc A k _ _ _ hpsd1,
      acceptProb_owfWrongTester F.toClassicalQPTFunc A k _ _ _ hpsd2]
    rfl
  -- Step 1b: Bound `zeroAvg k` by one-wayness of `F` via two explicit QPT inverters `I₀, I₁`.
  have hzero : Negligible fun k ↦ Real.toNNReal (zeroAvg k) := by
    let p₀ (k : ℕ) (x₀ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₁ : Fin (n k) → Bool,
          ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k x₁),
            (A.circuit k).outcomeProb
              ((Z.circuit k).evalChannel
                (owfInput (bitZero (n k)) (F.evalFn k x₀) (F.evalFn k x₁)
                  (pureState (ket x₀)))) x'
    let p₁ (k : ℕ) (x₁ : Fin (n k) → Bool) : ℝ :=
      (1 / (2 : ℝ) ^ n k) *
        ∑ x₀ : Fin (n k) → Bool,
          ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k x₀),
            (A.circuit k).outcomeProb
              ((Z.circuit k).evalChannel
                (owfInput (bitZero (n k)) (F.evalFn k x₀) (F.evalFn k x₁)
                  (pureState (ket x₁)))) x'
    have hne_fin (k : ℕ) : (Finset.univ : Finset (Fin (n k) → Bool)).Nonempty :=
      ⟨bitZero (n k), Finset.mem_univ _⟩
    let x₀Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (p₀ k) (hne_fin k))
    have hx0_max (k : ℕ) : ∀ x₀, p₀ k x₀ ≤ p₀ k (x₀Star k) := fun x₀ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (p₀ k) (hne_fin k))).2
        x₀ (Finset.mem_univ _)
    let x₁Star (k : ℕ) : Fin (n k) → Bool :=
      Classical.choose (Finset.exists_max_image Finset.univ (p₁ k) (hne_fin k))
    have hx1_max (k : ℕ) : ∀ x₁, p₁ k x₁ ≤ p₁ k (x₁Star k) := fun x₁ ↦
      (Classical.choose_spec (Finset.exists_max_image Finset.univ (p₁ k) (hne_fin k))).2
        x₁ (Finset.mem_univ _)
    have hzero_le (k : ℕ) : zeroAvg k ≤ p₀ k (x₀Star k) + p₁ k (x₁Star k) := by
      have hw_le := (card_distinctPairs (F.n_pos k)).2
      have hterm0 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 false ≤
            ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
              (A.circuit k).outcomeProb
                ((Z.circuit k).evalChannel
                  (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                    (pureState (ket p.1)))) x' := by
        unfold owfWrongProb
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x' hx' ↦ ?_) (fun x' _ _ ↦ ?_)
        · rcases (Finset.mem_filter.mp hx').2 with ⟨h | h, hpick⟩
          · exact ((pickBit_eq_true.mp hpick) h).elim
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact (A.circuit k).outcomeProb_nonneg
            (QCircuit.isDensityMatrix_evalChannel _
              (isDensityMatrix_owfInput _ _ _
                (isDensityMatrix_pureState (norm_ket _)))).posSemidef _
      have hterm1 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 true ≤
            ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
              (A.circuit k).outcomeProb
                ((Z.circuit k).evalChannel
                  (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                    (pureState (ket p.2)))) x' := by
        unfold owfWrongProb
        simp only [↓reduceIte, Bool.not_true]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x' hx' ↦ ?_) (fun x' _ _ ↦ ?_)
        · rcases (Finset.mem_filter.mp hx').2 with ⟨_, hpick⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pickBit_eq_false.mp hpick⟩
        · exact (A.circuit k).outcomeProb_nonneg
            (QCircuit.isDensityMatrix_evalChannel _
              (isDensityMatrix_owfInput _ _ _
                (isDensityMatrix_pureState (norm_ket _)))).posSemidef _
      have hnn0 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
            (A.circuit k).outcomeProb
              ((Z.circuit k).evalChannel
                (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                  (pureState (ket p.1)))) x' :=
        Finset.sum_nonneg fun x' _ ↦ (A.circuit k).outcomeProb_nonneg
          (QCircuit.isDensityMatrix_evalChannel _
            (isDensityMatrix_owfInput _ _ _ (isDensityMatrix_pureState (norm_ket _)))).posSemidef _
      have hnn1 (p : (Fin (n k) → Bool) × (Fin (n k) → Bool)) :
          0 ≤ ∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
            (A.circuit k).outcomeProb
              ((Z.circuit k).evalChannel
                (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                  (pureState (ket p.2)))) x' :=
        Finset.sum_nonneg fun x' _ ↦ (A.circuit k).outcomeProb_nonneg
          (QCircuit.isDensityMatrix_evalChannel _
            (isDensityMatrix_owfInput _ _ _ (isDensityMatrix_pureState (norm_ket _)))).posSemidef _
      have hsum_le :
          (∑ p ∈ distinctPairs (n k),
              (owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 false +
                owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 true)) ≤
            ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
        calc
          _ ≤ ∑ p ∈ distinctPairs (n k),
                ((∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.2),
                    (A.circuit k).outcomeProb
                      ((Z.circuit k).evalChannel
                        (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                          (pureState (ket p.1)))) x') +
                 (∑ x' ∈ Finset.univ.filter (fun x' ↦ F.evalFn k x' = F.evalFn k p.1),
                    (A.circuit k).outcomeProb
                      ((Z.circuit k).evalChannel
                        (owfInput (bitZero (n k)) (F.evalFn k p.1) (F.evalFn k p.2)
                          (pureState (ket p.2)))) x')) :=
            Finset.sum_le_sum fun p _ ↦ add_le_add (hterm0 p) (hterm1 p)
          _ ≤ ∑ p : (Fin (n k) → Bool) × (Fin (n k) → Bool), _ :=
            Finset.sum_le_univ_sum_of_nonneg fun p ↦ add_nonneg (hnn0 p) (hnn1 p)
          _ = (∑ x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k x₀) +
              (∑ x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k x₁) := by
            rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
            congr 1
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [p₀]
              rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              dsimp only [p₁]
              rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
          _ ≤ (∑ _x₀ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₀ k (x₀Star k)) +
              (∑ _x₁ : Fin (n k) → Bool, (2 : ℝ) ^ n k * p₁ k (x₁Star k)) :=
            add_le_add
              (Finset.sum_le_sum fun x₀ _ ↦
                mul_le_mul_of_nonneg_left (hx0_max k x₀) (by positivity))
              (Finset.sum_le_sum fun x₁ _ ↦
                mul_le_mul_of_nonneg_left (hx1_max k x₁) (by positivity))
          _ = ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
      have hfactor : ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) ≤
          1 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) := by
        calc
          ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ)
            ≤ (2 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hw_le (by norm_num)
          _ = 1 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) := by ring
      have hsum_nn : 0 ≤ ∑ p ∈ distinctPairs (n k),
          (owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 false +
            owfWrongProb F.toClassicalQPTFunc Z A k (bitZero (n k)) p.1 p.2 true) :=
        Finset.sum_nonneg fun p _ ↦ add_nonneg
          (Finset.sum_nonneg fun x' _ ↦ (A.circuit k).outcomeProb_nonneg
            (QCircuit.isDensityMatrix_evalChannel _
              (isDensityMatrix_owfInput _ _ _
                (isDensityMatrix_pureState (norm_ket _)))).posSemidef _)
          (Finset.sum_nonneg fun x' _ ↦ (A.circuit k).outcomeProb_nonneg
            (QCircuit.isDensityMatrix_evalChannel _
              (isDensityMatrix_owfInput _ _ _
                (isDensityMatrix_pureState (norm_ket _)))).posSemidef _)
      dsimp only [zeroAvg]
      calc
        ((distinctPairs (n k)).card : ℝ)⁻¹ * (1 / 2 : ℝ) * _
          ≤ (1 / ((2 : ℝ) ^ n k * (2 : ℝ) ^ n k)) *
              (((2 : ℝ) ^ n k * (2 : ℝ) ^ n k) * (p₀ k (x₀Star k) + p₁ k (x₁Star k))) :=
            mul_le_mul hfactor hsum_le hsum_nn (by positivity)
        _ = p₀ k (x₀Star k) + p₁ k (x₁Star k) := by
            rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    -- Build the two explicit QPT inverters `I₀` and `I₁`!
    let I₀ : QPTFamily m n (fun _ ↦ 0) :=
      { circuit := fun k ↦ (owfSlotY1 (bitZero (n k)) (F.evalFn k (x₀Star k)) (x₀Star k)).comp
            ((Z.circuit k).comp (A.circuit k).dropQuantum)
        poly_width :=
          ((((F.poly_n.add F.poly_m).add F.poly_m).add F.poly_n).add
            (Z.poly_width.add A.poly_width)).mono_of_le fun k ↦ by
            change (((n k + m k) + m k) + n k) + ((Z.circuit k).width + (A.circuit k).width) ≤ _
            exact le_rfl
        poly_gates :=
          ((((F.poly_n.add F.poly_m).add F.poly_n).add (Z.poly_gates.add A.poly_gates))).mono_of_le
            fun k ↦ by
              simp only [owfSlotY1, List.length_append, List.length_map]
              have h1 := QCircuit.constPrep_gates_length_le (bitZero (n k))
              have h2 := QCircuit.constPrep_gates_length_le (F.evalFn k (x₀Star k))
              have h3 := QCircuit.constPrep_gates_length_le (x₀Star k)
              have hid : (QCircuit.id (m k)).gates.length = 0 := rfl
              have hdrop : (A.circuit k).dropQuantum.gates.length = (A.circuit k).gates.length :=
                rfl
              have hrel : ∀ {a b c d : ℕ} (C : QCircuit a c d) (e : Fin b ≃ Fin a),
                  (C.relabelIn e).gates.length = C.gates.length := fun _ _ ↦ rfl
              rw [hrel, QCircuit.tensor_gates_length, QCircuit.tensor_gates_length,
                QCircuit.tensor_gates_length, hid, hdrop]
              omega }
    let I₁ : QPTFamily m n (fun _ ↦ 0) :=
      { circuit := fun k ↦ (owfSlotY0 (bitZero (n k)) (F.evalFn k (x₁Star k)) (x₁Star k)).comp
            ((Z.circuit k).comp (A.circuit k).dropQuantum)
        poly_width :=
          ((((F.poly_n.add F.poly_m).add F.poly_m).add F.poly_n).add
            (Z.poly_width.add A.poly_width)).mono_of_le fun k ↦ by
            change (((n k + m k) + m k) + n k) + ((Z.circuit k).width + (A.circuit k).width) ≤ _
            exact le_rfl
        poly_gates :=
          ((((F.poly_n.add F.poly_m).add F.poly_n).add (Z.poly_gates.add A.poly_gates))).mono_of_le
            fun k ↦ by
              simp only [owfSlotY0, List.length_append, List.length_map]
              have h1 := QCircuit.constPrep_gates_length_le (bitZero (n k))
              have h2 := QCircuit.constPrep_gates_length_le (F.evalFn k (x₁Star k))
              have h3 := QCircuit.constPrep_gates_length_le (x₁Star k)
              have hid : (QCircuit.id (m k)).gates.length = 0 := rfl
              have hdrop : (A.circuit k).dropQuantum.gates.length = (A.circuit k).gates.length :=
                rfl
              have hrel : ∀ {a b c d : ℕ} (C : QCircuit a c d) (e : Fin b ≃ Fin a),
                  (C.relabelIn e).gates.length = C.gates.length := fun _ _ ↦ rfl
              rw [hrel, QCircuit.tensor_gates_length, QCircuit.tensor_gates_length,
                QCircuit.tensor_gates_length, hid, hdrop]
              omega }
    have hI0_eq (k : ℕ) : F.toClassicalQPTFunc.invProb I₀ k = p₀ k (x₀Star k) := by
      unfold ClassicalQPTFunc.invProb
      dsimp only [p₀, I₀]
      congr 1
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [QCircuit.outcomeProb_comp, evalChannel_owfSlotY1, QCircuit.outcomeProb_comp,
        QCircuit.outcomeProb_dropQuantum]
    have hI1_eq (k : ℕ) : F.toClassicalQPTFunc.invProb I₁ k = p₁ k (x₁Star k) := by
      unfold ClassicalQPTFunc.invProb
      dsimp only [p₁, I₁]
      congr 1
      refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [QCircuit.outcomeProb_comp, evalChannel_owfSlotY0, QCircuit.outcomeProb_comp,
        QCircuit.outcomeProb_dropQuantum]
    refine negligible_toNNReal_of_le (negligible_toNNReal_add (F.one_way I₀) (F.one_way I₁))
      fun k ↦ ?_
    rw [hI0_eq k, hI1_eq k]
    exact hzero_le k
  -- Step 2: Combine `hsem` and `hzero` so `owfAbortProb` and `4 √(owfAbortProb)` are negligible.
  have habort_negl : Negligible fun k ↦ Real.toNNReal (owfAbortProb F.toClassicalQPTFunc Z A k) :=
    negligible_toNNReal_of_le (negligible_toNNReal_add hsem hzero) fun k ↦ by
      have h := le_abs_self (owfAbortProb F.toClassicalQPTFunc Z A k - zeroAvg k)
      linarith
  have hsqrt_negl : Negligible fun k ↦
      Real.toNNReal (4 * Real.sqrt (owfAbortProb F.toClassicalQPTFunc Z A k)) :=
    negligible_toNNReal_const_mul (by norm_num) (negligible_toNNReal_sqrt habort_negl)
  refine negligible_toNNReal_of_le hsqrt_negl fun k ↦ ?_
  have htri1 := traceDistance_triangle
    (owfHyb1 F.toClassicalQPTFunc Z A k false)
    (owfHyb2 F.toClassicalQPTFunc Z A k false)
    (owfHyb1 F.toClassicalQPTFunc Z A k true)
  have htri2 := traceDistance_triangle
    (owfHyb2 F.toClassicalQPTFunc Z A k false)
    (owfHyb2 F.toClassicalQPTFunc Z A k true)
    (owfHyb1 F.toClassicalQPTFunc Z A k true)
  rw [claim_hyb2 F.toClassicalQPTFunc Z A k, zero_add] at htri2
  rw [traceDistance_comm (owfHyb2 F.toClassicalQPTFunc Z A k true)
      (owfHyb1 F.toClassicalQPTFunc Z A k true)] at htri2
  have hb0 := traceDistance_owfHyb1_owfHyb2_le F.toClassicalQPTFunc Z A k (F.n_pos k) false
  have hb1 := traceDistance_owfHyb1_owfHyb2_le F.toClassicalQPTFunc Z A k (F.n_pos k) true
  linarith

/-- **Claim 2** (`claim:hyb1`, `main.tex:919-946`): assuming `F` is a post-quantum OWF and `Z` is
semantically secure in its first input, `TD(Hyb₁(0), Hyb₁(1)) = negl(λ)`. -/
theorem claim_hyb1 {n m outW resW : ℕ → ℕ}
    (F : QOneWayFunction n m) (Z : OWFQuantumOp n m outW) (hZ : SemanticSecureOWFOp Z)
    (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal
      (traceDistance (owfHyb1 F.toClassicalQPTFunc Z A k false)
        (owfHyb1 F.toClassicalQPTFunc Z A k true)) :=
  claim_hyb1_onBasis F Z hZ.toOnBasis A

/-! ### Main Theorem (`thm:main`, `main.tex:835-873`) -/

/-- **Main Theorem** (`thm:main`, `main.tex:835-873`), basis-state version: requires semantic
security of `Z_λ` only on computational basis states `|x⟩`. -/
theorem main_theorem_onBasis {n m outW resW : ℕ → ℕ}
    (F : QOneWayFunction n m) (Z : OWFQuantumOp n m outW) (hZ : SemanticSecureOWFOpOnBasis Z)
    (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal
      (traceDistance (owfHyb0 F.toClassicalQPTFunc Z A k false)
        (owfHyb0 F.toClassicalQPTFunc Z A k true)) := by
  have h1 := negligible_toNNReal_const_mul (by norm_num : (0 : ℝ) ≤ 2)
    (claim_hyb1_onBasis F Z hZ A)
  refine negligible_toNNReal_of_le h1 fun k ↦ ?_
  rw [claim_hyb0_eq_two_mul_hyb1]

/-- **Main Theorem** (`thm:main`, `main.tex:835-873`):
If `F : {0,1}^{n(λ)} → {0,1}^{m(λ)}` is a post-quantum one-way function and
`Z_λ(z, y₀, y₁, ψ)` is semantically secure with respect to its first input `z`, then for every
QPT adversary `A_λ`, the post-deletion residual states `owfHyb0 F Z A λ 0` and
`owfHyb0 F Z A λ 1` have negligible trace distance. -/
theorem main_theorem {n m outW resW : ℕ → ℕ}
    (F : QOneWayFunction n m) (Z : OWFQuantumOp n m outW) (hZ : SemanticSecureOWFOp Z)
    (A : QPTFamily outW n resW) :
    Negligible fun k ↦ Real.toNNReal
      (traceDistance (owfHyb0 F.toClassicalQPTFunc Z A k false)
        (owfHyb0 F.toClassicalQPTFunc Z A k true)) :=
  main_theorem_onBasis F Z hZ.toOnBasis A

/-! ### Unconditional non-degenerate witnesses -/

/-- Concrete zero-gate quantum operation discarding its first input `z` and passing `(y₀, y₁, ψ)`
untouched (`((0 + m) + m) + n` output qubits). -/
abbrev discardFirstOp {n m : ℕ} : QCircuit (((n + m) + m) + n) 0 (((0 + m) + m) + n) :=
  ((((QCircuit.id n).dropQuantum.tensor (QCircuit.id m)).tensor (QCircuit.id m)).tensor
    (QCircuit.id n))

/-- `discardFirstOp` produces identical output regardless of the first classical input `z`. -/
theorem evalChannel_discardFirstOp_indep {n m : ℕ} (z₁ z₂ : Fin n → Bool) (y₀ y₁ : Fin m → Bool)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (discardFirstOp (n := n) (m := m)).evalChannel (owfInput z₁ y₀ y₁ ρ) =
      (discardFirstOp (n := n) (m := m)).evalChannel (owfInput z₂ y₀ y₁ ρ) := by
  unfold discardFirstOp owfInput
  rw [QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits,
    QCircuit.evalChannel_tensor_tensorBits, QCircuit.evalChannel_tensor_tensorBits]
  have hdrop (z : Fin n → Bool) :
      ((QCircuit.id n).dropQuantum).evalChannel (pureState (ket z)) = 1 := by
    ext u v
    have hu : u = default := Subsingleton.elim _ _
    have hv : v = default := Subsingleton.elim _ _
    subst hu; subst hv
    have htr := (QCircuit.isDensityMatrix_evalChannel (QCircuit.id n).dropQuantum
      (isDensityMatrix_pureState (norm_ket z))).trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at htr
    rw [Matrix.one_apply_eq]
    convert htr
  rw [hdrop z₁, hdrop z₂]

/-- **Unconditional non-degenerate witness**: for polynomially bounded `n, m` (`n k = m k = k + 1`),
`discardFirstOp` yields an explicit non-trivial `OWFQuantumOp` that unconditionally satisfies
`SemanticSecureOWFOp`. -/
theorem semanticSecureOWFOp_nonvacuous :
    ∃ (Z : OWFQuantumOp (fun k ↦ k + 1) (fun k ↦ k + 1)
        (fun k ↦ ((0 + (k + 1)) + (k + 1)) + (k + 1))),
      SemanticSecureOWFOp Z := by
  let Z : OWFQuantumOp (fun k ↦ k + 1) (fun k ↦ k + 1)
      (fun k ↦ ((0 + (k + 1)) + (k + 1)) + (k + 1)) :=
    { circuit := fun k ↦ discardFirstOp (n := k + 1) (m := k + 1)
      poly_width := by
        have h : PolynomiallyBounded (fun k ↦ k + 1) :=
          PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
        exact ((h.add h).add h).add h
      poly_gates := by
        have h0 : (fun k ↦ (discardFirstOp (n := k + 1) (m := k + 1)).gates.length) = fun _ ↦ 0 :=
          funext fun _ ↦ rfl
        rw [h0]
        exact PolynomiallyBounded.const 0 }
  refine ⟨Z, fun B z y₀ y₁ ψ _ ↦ ?_⟩
  have hzero : (fun k ↦ Real.toNNReal
      |(B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (z k) (y₀ k) (y₁ k) (pureState (ψ k)))) -
       (B.circuit k).acceptProb ((Z.circuit k).evalChannel
          (owfInput (bitZero (k + 1)) (y₀ k) (y₁ k) (pureState (ψ k))))|) = fun _ ↦ 0 := by
    funext k
    dsimp only [Z]
    rw [evalChannel_discardFirstOp_indep (z k) (bitZero (k + 1)), sub_self, abs_zero,
      Real.toNNReal_zero]
  rw [hzero]
  exact negligible_zero

end Papers.arxiv_2304_09846
