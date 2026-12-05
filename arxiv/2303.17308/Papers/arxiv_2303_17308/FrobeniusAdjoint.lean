module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import Mathlib.LinearAlgebra.Matrix.StdBasis

import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Frobenius Adjoints and Heisenberg GKSL Superoperators

Frobenius adjoints of matrix superoperators, coincidence with the Heisenberg GKSL adjoint form,
and commutation with the superoperator semigroup exponential.

## Main declarations

- `Papers.«arxiv-2303.17308».frobeniusAdjoint`, `Papers.«arxiv-2303.17308».gklsAdjoint`,
  `Papers.«arxiv-2303.17308».frobeniusAdjoint_gklsGenerator`,
  `Papers.«arxiv-2303.17308».superopExp_frobeniusAdjoint`: Frobenius adjoint of matrix
  superoperators, coincidence with the Heisenberg GKSL form, and semigroup commutation.

## Source correspondence

Cites Section 2.2 (`\label{sec:slowfastdyn}`, lines 187–220) of
`main.tex` (`arXiv:2303.17308v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder

section ExposedSuperoperators
variable {n : Type*} [Fintype n]

/-- The Frobenius adjoint $\Phi^*$ of a matrix superoperator $\Phi \in \mathrm{End}_{\mathbb{C}}
(M_n(\mathbb{C}))$, characterized by $\mathrm{Tr}(\Phi^*(A)^* B) = \mathrm{Tr}(A^* \Phi(B))$. -/
@[expose] def frobeniusAdjoint (Φ : Module.End ℂ (Matrix n n ℂ)) : Module.End ℂ (Matrix n n ℂ) where
  toFun A := by
    classical
    exact Matrix.of fun i j ↦ ((Φ (Matrix.single i j (1 : ℂ)))ᴴ * A).trace
  map_add' A₁ A₂ := by classical ext i j; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c A := by classical ext i j; simp [Matrix.trace_smul]

theorem frobeniusAdjoint_def (Φ : Module.End ℂ (Matrix n n ℂ)) :
    ⇑(frobeniusAdjoint Φ) = fun A ↦ by
      classical
      exact Matrix.of fun i j ↦ ((Φ (Matrix.single i j (1 : ℂ)))ᴴ * A).trace := rfl

/-- The Heisenberg (Frobenius-adjoint) GKSL superoperator
$\mathcal{L}_{H,L}^*(A) = \mathrm{i}[H, A] + \sum_k \bigl(L_k^* A L_k -
\tfrac{1}{2}(L_k^* L_k A + A L_k^* L_k)\bigr)$. -/
@[expose] def gklsAdjoint {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    Module.End ℂ (Matrix n n ℂ) where
  toFun A := Complex.I • (H * A - A * H) +
    ∑ k : ι, ((L k)ᴴ * A * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * A + A * (L k)ᴴ * L k))
  map_add' A₁ A₂ := by
    have h1 : Complex.I • (H * (A₁ + A₂) - (A₁ + A₂) * H) =
        Complex.I • (H * A₁ - A₁ * H) + Complex.I • (H * A₂ - A₂ * H) := by
      simp only [mul_add, add_mul, smul_sub, smul_add]; abel
    have h2 : (∑ k : ι, ((L k)ᴴ * (A₁ + A₂) * L k -
          (1 / 2 : ℂ) • ((L k)ᴴ * L k * (A₁ + A₂) + (A₁ + A₂) * (L k)ᴴ * L k))) =
        (∑ k : ι, ((L k)ᴴ * A₁ * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * A₁ + A₁ * (L k)ᴴ * L k))) +
        ∑ k : ι, ((L k)ᴴ * A₂ * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * A₂ + A₂ * (L k)ᴴ * L k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_add, add_mul, smul_add]; abel
    rw [h1, h2]; abel
  map_smul' c _ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, RingHom.id_apply,
      Finset.smul_sum, smul_comm Complex.I c, smul_comm (1 / 2 : ℂ) c]

theorem gklsAdjoint_def {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ) :
    ⇑(gklsAdjoint H L) = fun A ↦ Complex.I • (H * A - A * H) +
      ∑ k : ι, ((L k)ᴴ * A * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * A + A * (L k)ᴴ * L k)) := rfl

@[simp, grind =]
theorem gklsAdjoint_apply {ι : Type*} [Fintype ι] (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ)
    (A : Matrix n n ℂ) :
    gklsAdjoint H L A = Complex.I • (H * A - A * H) +
      ∑ k : ι, ((L k)ᴴ * A * L k - (1 / 2 : ℂ) • ((L k)ᴴ * L k * A + A * (L k)ᴴ * L k)) := rfl

end ExposedSuperoperators

section CPTPFrobeniusHelper
open scoped Matrix.Norms.Frobenius

private lemma isCPTP_frobenius_norm_le {n : Type*} [Fintype n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) (W : Matrix n n ℂ) :
    √(∑ i : n, ∑ j : n, Complex.normSq (Φ W i j)) ≤
      2 * (Fintype.card n : ℝ) * √(∑ i : n, ∑ j : n, Complex.normSq (W i j)) := by
  have h := hΦ.frobenius_norm_apply_le W
  rwa [← Real.sqrt_sq (norm_nonneg (Φ W)), ← Real.sqrt_sq (norm_nonneg W),
    Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq] at h

end CPTPFrobeniusHelper

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

private lemma frobenius_norm_eq_sqrt_sum_normSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ‖A‖ = √(∑ i : n, ∑ j : n, Complex.normSq (A i j)) := by
  rw [← Real.sqrt_sq (norm_nonneg A), Matrix.frobenius_norm_sq_eq_sum_normSq]

/-- Uniform Frobenius norm bound $\|\Phi(W)\|_F \le 2|n|\,\|W\|_F$ for CPTP superoperators. -/
theorem cptp_norm_apply_le {n : Type*} [Fintype n]
    {Φ : Module.End ℂ (Matrix n n ℂ)} (hΦ : Matrix.IsCPTP Φ) (W : Matrix n n ℂ) :
    ‖Φ W‖ ≤ 2 * (Fintype.card n : ℝ) * ‖W‖ := by
  rw [frobenius_norm_eq_sqrt_sum_normSq, frobenius_norm_eq_sqrt_sum_normSq]
  exact isCPTP_frobenius_norm_le hΦ W

/-! ### Frobenius trace, Cauchy–Schwarz, and linear-operator helpers -/

section FrobeniusHelpers

/-- Identity $\mathrm{Tr}(A^* A) = \|A\|_F^2$. -/
theorem trace_conjTranspose_mul_self_eq_norm_sq {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) : (Aᴴ * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Frobenius Cauchy–Schwarz inequality $|\mathrm{Tr}(A^* B)| \le \|A\|_F \|B\|_F$. -/
theorem norm_trace_conjTranspose_mul_le {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) : ‖(Aᴴ * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have h1 : ‖(Aᴴ * B).trace‖ ≤ ∑ p : n × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [norm_mul, RCLike.star_def, Complex.norm_conj]
    exact le_rfl
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (n × n))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖B p.1 p.2‖)
  have hA : √(∑ p : n × n, ‖A p.1 p.2‖ ^ 2) = ‖A‖ := by
    rw [← Real.sqrt_sq (norm_nonneg A), Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fintype.sum_prod_type]
    simp_rw [Complex.normSq_eq_norm_sq]
  have hB : √(∑ p : n × n, ‖B p.1 p.2‖ ^ 2) = ‖B‖ := by
    rw [← Real.sqrt_sq (norm_nonneg B), Matrix.frobenius_norm_sq_eq_sum_normSq,
      Fintype.sum_prod_type]
    simp_rw [Complex.normSq_eq_norm_sq]
  exact h1.trans (hcs.trans_eq (by rw [hA, hB]))

/-- For Hermitian $A$, $\mathrm{Tr}(A^2) = \|A\|_F^2$. -/
theorem trace_mul_self_eq_norm_sq_of_isHermitian {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := trace_conjTranspose_mul_self_eq_norm_sq A
  rwa [hA.eq] at h1

/-- Any vector annihilated by $\mathcal{L}$ is fixed by $\exp(t\mathcal{L})$. -/
theorem superopExp_eq_of_eq_zero {n : Type*} [Fintype n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} {ρ : Matrix n n ℂ} (hρ : ℒ ρ = 0) (t : ℝ) :
    Matrix.superopExp t ℒ ρ = ρ := by
  have hsm : ℒ ρ = (0 : ℂ) • ρ := by simp [hρ]
  simpa using Matrix.superopExp_apply_of_eq_smul hsm t

private def traceConjMulLeftCLM {n : Type*} [Fintype n] (B : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (Xᴴ * B).trace
      map_add' := fun X Y ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        have hsm : (r • X)ᴴ = (r : ℂ) • Xᴴ := by ext i j; simp [Complex.real_smul]
        rw [hsm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul] }

private def traceConjMulRightCLM {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ (Aᴴ * Y).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r Y ↦ by
        have hsm : r • Y = (r : ℂ) • Y := by ext i j; simp [Complex.real_smul]
        rw [hsm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul] }

end FrobeniusHelpers

/-! ### Frobenius adjoints and GKSL adjoints -/

section FrobeniusAndAdjoints
variable {n : Type*} [Fintype n]

private lemma matrix_eq_sum_single [DecidableEq n] (B : Matrix n n ℂ) :
    B = ∑ i : n, ∑ j : n, B i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi],
    Fintype.sum_eq_single b fun j hj ↦ by simp [hj]]
  simp

/-- Fundamental adjointness identity for `frobeniusAdjoint`:
$\mathrm{Tr}(\Phi^*(A)^* B) = \mathrm{Tr}(A^* \Phi(B))$. -/
theorem trace_conjTranspose_mul_frobeniusAdjoint (Φ : Module.End ℂ (Matrix n n ℂ))
    (A B : Matrix n n ℂ) :
    ((frobeniusAdjoint Φ A)ᴴ * B).trace = (Aᴴ * Φ B).trace := by
  classical
  have hleft : ((frobeniusAdjoint Φ A)ᴴ * B).trace =
      ∑ i : n, ∑ j : n, star (((Φ (Matrix.single i j (1 : ℂ)))ᴴ * A).trace) * B i j := by
    simp only [frobeniusAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact Finset.sum_comm
  have hstar (i j : n) : star (((Φ (Matrix.single i j (1 : ℂ)))ᴴ * A).trace) =
      (Aᴴ * Φ (Matrix.single i j (1 : ℂ))).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hright : (Aᴴ * Φ B).trace =
      ∑ i : n, ∑ j : n, (Aᴴ * Φ (Matrix.single i j (1 : ℂ))).trace * B i j := by
    conv_lhs => rw [matrix_eq_sum_single B]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, mul_comm (B _ _)]
  rw [hleft, hright]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hstar i j]

/-- Extensionality characterization of `frobeniusAdjoint`: $\Psi = \Phi^*$ iff
$\mathrm{Tr}(\Psi(A)^* B) = \mathrm{Tr}(A^* \Phi(B))$ for all $A, B$. -/
theorem eq_frobeniusAdjoint_iff (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    Ψ = frobeniusAdjoint Φ ↔
      ∀ A B : Matrix n n ℂ, ((Ψ A)ᴴ * B).trace = (Aᴴ * Φ B).trace := by
  refine ⟨fun h A B ↦ h ▸ trace_conjTranspose_mul_frobeniusAdjoint Φ A B, fun h ↦ ?_⟩
  classical
  ext A i j
  have h1 := h A (Matrix.single i j (1 : ℂ))
  have h2 := trace_conjTranspose_mul_frobeniusAdjoint Φ A (Matrix.single i j (1 : ℂ))
  have heq : (((Ψ A - frobeniusAdjoint Φ A)ᴴ) * Matrix.single i j (1 : ℂ)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, h1, h2, sub_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
    mul_ite, mul_one, mul_zero, Matrix.conjTranspose_apply] at heq
  rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm]) (by simp),
    Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy.symm]) (by simp)] at heq
  simp only at heq
  exact sub_eq_zero.mp (star_eq_zero.mp heq)

@[simp]
theorem frobeniusAdjoint_id :
    frobeniusAdjoint (LinearMap.id : Module.End ℂ (Matrix n n ℂ)) = LinearMap.id := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B; rfl

@[simp]
theorem frobeniusAdjoint_zero :
    frobeniusAdjoint (0 : Module.End ℂ (Matrix n n ℂ)) = 0 := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B; simp

@[simp]
theorem frobeniusAdjoint_add (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (Φ + Ψ) = frobeniusAdjoint Φ + frobeniusAdjoint Ψ := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B
  simp [Matrix.add_mul, Matrix.mul_add, trace_conjTranspose_mul_frobeniusAdjoint]

@[simp]
theorem frobeniusAdjoint_neg (Φ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (-Φ) = -frobeniusAdjoint Φ := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B; simp [trace_conjTranspose_mul_frobeniusAdjoint]

@[simp]
theorem frobeniusAdjoint_sub (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (Φ - Ψ) = frobeniusAdjoint Φ - frobeniusAdjoint Ψ := by
  rw [sub_eq_add_neg, frobeniusAdjoint_add, frobeniusAdjoint_neg, ← sub_eq_add_neg]

@[simp]
theorem frobeniusAdjoint_smul (c : ℂ) (Φ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (c • Φ) = star c • frobeniusAdjoint Φ := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B
  simp [Matrix.smul_mul, Matrix.mul_smul, trace_conjTranspose_mul_frobeniusAdjoint]

theorem frobeniusAdjoint_comp (Φ Ψ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (Φ.comp Ψ) = (frobeniusAdjoint Ψ).comp (frobeniusAdjoint Φ) := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B
  simp only [LinearMap.comp_apply, trace_conjTranspose_mul_frobeniusAdjoint]

@[simp]
theorem frobeniusAdjoint_frobeniusAdjoint (Φ : Module.End ℂ (Matrix n n ℂ)) :
    frobeniusAdjoint (frobeniusAdjoint Φ) = Φ := by
  symm; rw [eq_frobeniusAdjoint_iff]; intro A B
  have h1 : ((Φ A)ᴴ * B).trace = star ((Bᴴ * Φ A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  have h2 : (Aᴴ * frobeniusAdjoint Φ B).trace = star (((frobeniusAdjoint Φ B)ᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.trace_mul_comm]
  rw [h1, h2, trace_conjTranspose_mul_frobeniusAdjoint]

/-- Any linear endomorphism commuting with `conjTranspose` has a Frobenius adjoint commuting with
`conjTranspose`. -/
theorem frobeniusAdjoint_conjTranspose {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : ∀ ρ, Φ (ρᴴ) = (Φ ρ)ᴴ) (A : Matrix n n ℂ) :
    frobeniusAdjoint Φ (Aᴴ) = (frobeniusAdjoint Φ A)ᴴ := by
  classical
  ext i j
  have h1 : frobeniusAdjoint Φ (Aᴴ) i j = ((Φ (Matrix.single i j (1 : ℂ)))ᴴ * Aᴴ).trace := by
    rw [frobeniusAdjoint_def]; rfl
  have h2 : (frobeniusAdjoint Φ A)ᴴ i j =
      star (((Φ (Matrix.single j i (1 : ℂ)))ᴴ * A).trace) := by
    rw [Matrix.conjTranspose_apply, frobeniusAdjoint_def]; rfl
  have hsingle : Matrix.single j i (1 : ℂ) = (Matrix.single i j (1 : ℂ))ᴴ := by
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [h1, h2, hsingle, hΦ (Matrix.single i j (1 : ℂ)), Matrix.conjTranspose_conjTranspose,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]

/-- Any linear endomorphism commuting with `conjTranspose` has a Frobenius adjoint preserving
Hermiticity. -/
theorem isHermitian_frobeniusAdjoint {Φ : Module.End ℂ (Matrix n n ℂ)}
    (hΦ : ∀ ρ, Φ (ρᴴ) = (Φ ρ)ᴴ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (frobeniusAdjoint Φ A).IsHermitian := by
  rw [Matrix.IsHermitian, ← frobeniusAdjoint_conjTranspose hΦ, hA.eq]

/-- Operator bound $\|\Phi^*(A)\|_F \le \|\Phi\|_{\mathrm{op}} \|A\|_F$. -/
theorem norm_frobeniusAdjoint_apply_le (Φ : Module.End ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    ‖frobeniusAdjoint Φ A‖ ≤ ‖LinearMap.toContinuousLinearMap Φ‖ * ‖A‖ := by
  set Y := frobeniusAdjoint Φ A
  by_cases hY0 : ‖Y‖ = 0
  · rw [hY0]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hY_pos : 0 < ‖Y‖ := lt_of_le_of_ne (norm_nonneg Y) (Ne.symm hY0)
    have hsq : ‖Y‖ ^ 2 ≤ ‖LinearMap.toContinuousLinearMap Φ‖ * ‖A‖ * ‖Y‖ := by
      have hre : ‖Y‖ ^ 2 = ((Yᴴ * Y).trace).re := by
        rw [trace_conjTranspose_mul_self_eq_norm_sq, Complex.ofReal_re]
      rw [hre, trace_conjTranspose_mul_frobeniusAdjoint]
      calc ((Aᴴ * Φ Y).trace).re
          ≤ ‖(Aᴴ * Φ Y).trace‖ := Complex.re_le_norm _
        _ ≤ ‖A‖ * ‖Φ Y‖ := norm_trace_conjTranspose_mul_le A (Φ Y)
        _ ≤ ‖A‖ * (‖LinearMap.toContinuousLinearMap Φ‖ * ‖Y‖) :=
            mul_le_mul_of_nonneg_left ((LinearMap.toContinuousLinearMap Φ).le_opNorm Y)
              (norm_nonneg A)
        _ = ‖LinearMap.toContinuousLinearMap Φ‖ * ‖A‖ * ‖Y‖ := by ring
    nlinarith

/-- When $H$ is Hermitian, `gklsAdjoint H L` is the Frobenius adjoint of `gklsGenerator H L`. -/
theorem frobeniusAdjoint_gklsGenerator {ι : Type*} [Fintype ι] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) :
    frobeniusAdjoint (Matrix.gklsGenerator H L) = gklsAdjoint H L := by
  symm
  rw [eq_frobeniusAdjoint_iff]
  intro A B
  simp only [gklsAdjoint_apply, Matrix.gklsGenerator_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum, hH.eq, RCLike.star_def,
    Complex.conj_I, map_div₀, map_one, map_ofNat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  congr 1
  · have htr1 : ((Aᴴ * H - H * Aᴴ) * B).trace = (Aᴴ * H * B).trace - (H * Aᴴ * B).trace := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
    have htr2 : (Aᴴ * (H * B - B * H)).trace = (Aᴴ * H * B).trace - (Aᴴ * B * H).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    have hcyc : (H * Aᴴ * B).trace = (Aᴴ * B * H).trace :=
      (Matrix.trace_mul_cycle (Aᴴ) B H).symm
    rw [htr1, htr2, hcyc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : ((L k)ᴴ * Aᴴ * L k * B).trace = (Aᴴ * (L k * B * (L k)ᴴ)).trace := by
      calc ((L k)ᴴ * Aᴴ * L k * B).trace
          = ((L k)ᴴ * (Aᴴ * L k * B)).trace := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * L k * B * (L k)ᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (Aᴴ * (L k * B * (L k)ᴴ)).trace := by simp only [Matrix.mul_assoc]
    have hk2 : (Aᴴ * (L k)ᴴ * L k * B).trace = (Aᴴ * ((L k)ᴴ * L k * B)).trace := by
      simp only [Matrix.mul_assoc]
    have hk3 : ((L k)ᴴ * L k * Aᴴ * B).trace = (Aᴴ * (B * (L k)ᴴ * L k)).trace := by
      calc ((L k)ᴴ * L k * Aᴴ * B).trace
          = (((L k)ᴴ * L k) * (Aᴴ * B)).trace := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * B * ((L k)ᴴ * L k)).trace := Matrix.trace_mul_comm _ _
        _ = (Aᴴ * (B * (L k)ᴴ * L k)).trace := by simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      ← Matrix.mul_assoc, hk1, hk2, hk3]

/-- The superoperator semigroup exponential commutes with taking Frobenius adjoints:
$\exp(t\mathcal{L}^*) = (\exp(t\mathcal{L}))^*$. -/
theorem superopExp_frobeniusAdjoint (t : ℝ) (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    Matrix.superopExp t (frobeniusAdjoint ℒ) = frobeniusAdjoint (Matrix.superopExp t ℒ) := by
  let +nondep : CompleteSpace (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ
    _
  rw [eq_frobeniusAdjoint_iff]
  intro A B
  let Lc := LinearMap.toContinuousLinearMap ℒ
  let LadjC := LinearMap.toContinuousLinearMap (frobeniusAdjoint ℒ)
  have hpow (k : ℕ) : ∀ X : Matrix n n ℂ,
      (((LadjC ^ k) A)ᴴ * X).trace = (Aᴴ * (Lc ^ k) X).trace := by
    induction k with
    | zero => intro X; rfl
    | succ k ih =>
      intro X
      have hL1 : (LadjC ^ (k + 1)) A = frobeniusAdjoint ℒ ((LadjC ^ k) A) := by
        rw [pow_succ']; rfl
      have hL2 : (Lc ^ (k + 1)) X = (Lc ^ k) (ℒ X) := by
        rw [pow_succ]; rfl
      rw [hL1, hL2, trace_conjTranspose_mul_frobeniusAdjoint ℒ ((LadjC ^ k) A) X, ih (ℒ X)]
  have hsumL : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • LadjC) ^ k) A)
      (Matrix.superopExp t (frobeniusAdjoint ℒ) A) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • LadjC)).map
      (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) A) (ContinuousLinearMap.apply ℂ _ A).continuous
    rw [Matrix.superopExp_def]
    exact hs.congr_fun fun _ ↦ rfl
  have hsumR : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • Lc) ^ k) B)
      (Matrix.superopExp t ℒ B) := by
    have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • Lc)).map
      (ContinuousLinearMap.apply ℂ (Matrix n n ℂ) B) (ContinuousLinearMap.apply ℂ _ B).continuous
    rw [Matrix.superopExp_def]
    exact hs.congr_fun fun _ ↦ rfl
  refine (hsumL.map (traceConjMulLeftCLM B) (traceConjMulLeftCLM B).continuous).unique
    ((hsumR.map (traceConjMulRightCLM A) (traceConjMulRightCLM A).continuous).congr_fun fun k ↦ ?_)
  simp only [traceConjMulLeftCLM, traceConjMulRightCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, smul_apply,
    smul_pow, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    RCLike.star_def, map_inv₀, map_natCast, map_pow, Complex.conj_ofReal, hpow k B]

end FrobeniusAndAdjoints

end Papers.arxiv_2303_17308
