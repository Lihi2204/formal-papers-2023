module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Mocherla, Lingling Lao, Dan E.
   Browne, "Extending Matchgate Simulation Methods to Universal Quantum Circuits",
   arXiv:2302.02654v1, https://arxiv.org/abs/2302.02654v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2302_02654.Defs
public import Papers.arxiv_2302_02654.SpecialOrthogonalExp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Gaussian Conjugation and Compound Matrices (Sections 1.2–1.3)

This module formalizes Sections 1.2–1.3 of *Extending Matchgate Simulation Methods to Universal
Quantum Circuits* (`arXiv:2302.02654`):

* **Theorem 1** (`Theorem: Josza Proof`, `main.tex:150-172`):
  `gaussianUnitary_conj_majorana` ($U(\alpha)^\dagger c_\mu U(\alpha) = \sum_\nu R_{\mu\nu} c_\nu$
  with $R = \exp(4\alpha) \in SO(2n)$) and `exists_gaussianUnitary_conj_majorana_eq` (every
  $R \in SO(2n)$ arises in this way).
* **Equation (7)** (`piso_expectation_matchgate`, `main.tex:180-182`): PI-SO expectation formula
  $\mathrm{Tr}(U^\dagger Z_j U \rho) = -i \sum_{\mu,\nu} R_{2j,\mu} R_{2j+1,\nu}
  \mathrm{Tr}(c_\mu c_\nu \rho)$.
* **Definition 2 property** (`compoundMatrix_mem_specialOrthogonalGroup`, `main.tex:261-264`):
  for $R \in SO(2n)$, the order-$k$ compound matrix $\mathcal{R}^{(k)}_{2n}$ lies in
  $SO(\binom{2n}{k})$.
* **Theorem 2** (`Theorem: General Matchgate Conjugation`, `main.tex:267-283`):
  `gaussianUnitary_conj_monomial`, `gaussianUnitary_conj_mem_majoranaSpan`, and
  `gaussianConjLinearMap`, showing that conjugation by $U(\alpha)$ maps $\mathcal{L}_n^{(k)}$ into
  itself via the compound matrix $\mathcal{R}^{(k)}_{2n}$.
* Orthogonality of the Pauli transfer matrix (`pauliTransferMatrixReal_mem_orthogonalGroup`).
-/

public section

namespace Papers.arxiv_2302_02654

open scoped Matrix ComplexConjugate

/-! ### Theorem 1 (Jozsa–Miyake Gaussian conjugation, `main.tex:150-172`) -/

private theorem majoranaOp_pair_commutator (n : ℕ) (a b μ : Fin (2 * n)) :
    (majoranaOp n a * majoranaOp n b) * majoranaOp n μ -
      majoranaOp n μ * (majoranaOp n a * majoranaOp n b) =
      if a = b then 0
      else if μ = a then (-2 : ℂ) • majoranaOp n b
      else if μ = b then (2 : ℂ) • majoranaOp n a
      else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [majoranaOp_mul_self]
  · simp only [hab, ↓reduceIte]
    by_cases hμa : μ = a
    · subst hμa
      simp only [↓reduceIte]
      rw [Matrix.mul_assoc, majoranaOp_mul_comm_of_ne n (Ne.symm hab), Matrix.mul_neg,
        ← Matrix.mul_assoc, majoranaOp_mul_self, Matrix.one_mul]
      rw [neg_smul, two_smul]
      abel
    · simp only [hμa, ↓reduceIte]
      by_cases hμb : μ = b
      · subst hμb
        simp only [↓reduceIte]
        rw [Matrix.mul_assoc, majoranaOp_mul_self, Matrix.mul_one, ← Matrix.mul_assoc,
          majoranaOp_mul_comm_of_ne n (Ne.symm hab), Matrix.neg_mul, Matrix.mul_assoc,
          majoranaOp_mul_self, Matrix.mul_one, sub_neg_eq_add, two_smul]
      · simp only [hμb, ↓reduceIte]
        rw [Matrix.mul_assoc, majoranaOp_mul_comm_of_ne n (Ne.symm hμb), Matrix.mul_neg,
          ← Matrix.mul_assoc, majoranaOp_mul_comm_of_ne n (Ne.symm hμa), Matrix.neg_mul,
          neg_neg, Matrix.mul_assoc, sub_self]

/-- Commutator identity $[H(\alpha), c_\mu] = 4i \sum_\nu \alpha_{\mu\nu} c_\nu$ for real
skew-symmetric $\alpha$ (`main.tex:163-166`). -/
theorem quadraticHamiltonian_commutator_majorana (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α) (μ : Fin (2 * n)) :
    quadraticHamiltonian n α * majoranaOp n μ - majoranaOp n μ * quadraticHamiltonian n α =
      (4 * Complex.I) • ∑ ν : Fin (2 * n), (α μ ν : ℂ) • majoranaOp n ν := by
  have hα' : ∀ a b, α b a = -α a b := fun a b ↦ by
    have h := congr_fun (congr_fun hα a) b
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ a, α a a = 0 := fun a ↦ by linarith [hα' a a]
  rw [quadraticHamiltonian_eq_sum, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsum :
      ∑ a : Fin (2 * n),
        ((∑ b : Fin (2 * n), (α a b : ℂ) • (majoranaOp n a * majoranaOp n b)) * majoranaOp n μ -
          majoranaOp n μ * ∑ b : Fin (2 * n), (α a b : ℂ) • (majoranaOp n a * majoranaOp n b)) =
        (-4 : ℂ) • ∑ ν : Fin (2 * n), (α μ ν : ℂ) • majoranaOp n ν := by
    have hinner : ∀ a : Fin (2 * n),
        (∑ b : Fin (2 * n), (α a b : ℂ) • (majoranaOp n a * majoranaOp n b)) * majoranaOp n μ -
          majoranaOp n μ * ∑ b : Fin (2 * n), (α a b : ℂ) • (majoranaOp n a * majoranaOp n b) =
        ∑ b : Fin (2 * n), (α a b : ℂ) •
          ((majoranaOp n a * majoranaOp n b) * majoranaOp n μ -
            majoranaOp n μ * (majoranaOp n a * majoranaOp n b)) := by
      intro a
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    simp_rw [hinner, majoranaOp_pair_commutator]
    have hsplit : ∀ a b : Fin (2 * n),
        (α a b : ℂ) •
          (if a = b then (0 : QubitMat n)
            else if μ = a then (-2 : ℂ) • majoranaOp n b
            else if μ = b then (2 : ℂ) • majoranaOp n a
            else 0) =
        (if μ = a then (-2 * (α μ b : ℂ)) • majoranaOp n b else 0) +
        (if μ = b then (2 * (α a μ : ℂ)) • majoranaOp n a else 0) := by
      intro a b
      by_cases hab : a = b
      · subst hab
        by_cases hμa : μ = a
        · subst hμa; simp [hdiag μ]
        · simp [hμa]
      · simp only [hab, ↓reduceIte]
        by_cases hμa : μ = a
        · subst hμa
          have hμb : μ ≠ b := hab
          simp [hμb, smul_smul, mul_comm]
        · by_cases hμb : μ = b
          · subst hμb
            simp [hμa, smul_smul, mul_comm]
          · simp [hμa, hμb]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 :
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          (if μ = a then (-2 * (α μ b : ℂ)) • majoranaOp n b else 0) =
          (-2 : ℂ) • ∑ ν : Fin (2 * n), (α μ ν : ℂ) • majoranaOp n ν := by
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul]
    have h2 :
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          (if μ = b then (2 * (α a μ : ℂ)) • majoranaOp n a else 0) =
          (-2 : ℂ) • ∑ ν : Fin (2 * n), (α μ ν : ℂ) • majoranaOp n ν := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hα' μ ν, Complex.ofReal_neg,
        smul_smul]
      congr 1
      ring
    rw [h1, h2, ← add_smul]
    norm_num
  rw [hsum, smul_smul]
  congr 1
  ring

/-- **Theorem 1 (forward direction)** (`Theorem: Josza Proof`, `main.tex:150-172`): for any real
skew-symmetric $\alpha \in M_{2n}(\mathbb{R})$ with $H = H(\alpha)$ and $U = e^{iH}$, the matrix
$R = \exp(4\alpha)$ lies in $SO(2n)$ and
$$U^\dagger c_\mu U = \sum_{\nu} R_{\mu\nu} c_\nu.$$ -/
theorem gaussianUnitary_conj_majorana (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α) :
    NormedSpace.exp ((4 : ℝ) • α) ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ ∧
      ∀ μ : Fin (2 * n),
        (gaussianUnitary n α)ᴴ * majoranaOp n μ * gaussianUnitary n α =
          ∑ ν : Fin (2 * n), ((NormedSpace.exp ((4 : ℝ) • α) μ ν : ℝ) : ℂ) • majoranaOp n ν := by
  have h4α_so : (4 : ℝ) • α ∈ LieAlgebra.Orthogonal.so (Fin (2 * n)) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_smul, hα, smul_neg]
  refine ⟨Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ h4α_so, ?_⟩
  let X : QubitMat n := Complex.I • quadraticHamiltonian n α
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := (4 : ℝ) • α
  have hX_comm : ∀ μ : Fin (2 * n),
      majoranaOp n μ * X - X * majoranaOp n μ =
        ∑ ν : Fin (2 * n), ((A μ ν : ℝ) : ℂ) • majoranaOp n ν := by
    intro μ
    have hc := quadraticHamiltonian_commutator_majorana n hα μ
    calc
      majoranaOp n μ * X - X * majoranaOp n μ
        = (-Complex.I) • (quadraticHamiltonian n α * majoranaOp n μ -
            majoranaOp n μ * quadraticHamiltonian n α) := by
          simp only [X, Matrix.mul_smul, Matrix.smul_mul, smul_sub, neg_smul]
          abel
      _ = (-Complex.I) • ((4 * Complex.I) •
            ∑ ν : Fin (2 * n), (α μ ν : ℂ) • majoranaOp n ν) := by
          rw [hc]
      _ = ∑ ν : Fin (2 * n), ((A μ ν : ℝ) : ℂ) • majoranaOp n ν := by
          rw [smul_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [smul_smul]
          congr 1
          simp only [A, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          calc
            -Complex.I * (4 * Complex.I) * (α μ ν : ℂ)
              = -(4 * (Complex.I * Complex.I)) * (α μ ν : ℂ) := by ring
            _ = 4 * (α μ ν : ℂ) := by rw [Complex.I_mul_I]; ring
  let f : ℝ → Fin (2 * n) → QubitMat n := fun t ν ↦
    NormedSpace.exp (t • (-X)) * majoranaOp n ν * NormedSpace.exp (t • X)
  have hf_deriv : ∀ (t : ℝ) (ν : Fin (2 * n)) (x y : Fin n → Bool),
      HasDerivAt (fun u ↦ f u ν x y)
        ((NormedSpace.exp (t • (-X)) *
          (∑ lam : Fin (2 * n), ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
          NormedSpace.exp (t • X)) x y) t := by
    intro t ν x y
    have hfun : (fun u ↦ f u ν x y) = fun u ↦
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (NormedSpace.exp (u • (-X)) x a * majoranaOp n ν a b) *
            NormedSpace.exp (u • X) b y := by
      ext u
      simp only [f, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun]
    have hd : HasDerivAt
        (fun u ↦ ∑ a, ∑ b, (NormedSpace.exp (u • (-X)) x a * majoranaOp n ν a b) *
          NormedSpace.exp (u • X) b y)
        (∑ a, ∑ b,
          (((NormedSpace.exp (t • (-X)) * (-X)) x a * majoranaOp n ν a b) *
              NormedSpace.exp (t • X) b y +
            (NormedSpace.exp (t • (-X)) x a * majoranaOp n ν a b) *
              (NormedSpace.exp (t • X) * X) b y)) t := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
      have hL := (hasDerivAt_matrix_exp_smul (-X) t x a).mul_const (majoranaOp n ν a b)
      have hR := hasDerivAt_matrix_exp_smul X t b y
      exact hL.mul hR
    have hval :
        (∑ a, ∑ b,
          (((NormedSpace.exp (t • (-X)) * (-X)) x a * majoranaOp n ν a b) *
              NormedSpace.exp (t • X) b y +
            (NormedSpace.exp (t • (-X)) x a * majoranaOp n ν a b) *
              (NormedSpace.exp (t • X) * X) b y)) =
        (NormedSpace.exp (t • (-X)) *
          (∑ lam : Fin (2 * n), ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
          NormedSpace.exp (t • X)) x y := by
      have hX_comm_exp : X * NormedSpace.exp (t • X) = NormedSpace.exp (t • X) * X :=
        matrix_mul_exp_smul_comm X t
      have h1 :
          ∑ a, ∑ b, ((NormedSpace.exp (t • (-X)) * (-X)) x a * majoranaOp n ν a b) *
              NormedSpace.exp (t • X) b y =
            (NormedSpace.exp (t • (-X)) * (-X) * majoranaOp n ν * NormedSpace.exp (t • X)) x y := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have h2 :
          ∑ a, ∑ b, (NormedSpace.exp (t • (-X)) x a * majoranaOp n ν a b) *
              (NormedSpace.exp (t • X) * X) b y =
            (NormedSpace.exp (t • (-X)) * majoranaOp n ν * (NormedSpace.exp (t • X) * X)) x y := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      simp_rw [Finset.sum_add_distrib]
      rw [h1, h2, ← hX_comm_exp, ← hX_comm ν]
      have hmat :
          NormedSpace.exp (t • (-X)) * (-X) * majoranaOp n ν * NormedSpace.exp (t • X) +
            NormedSpace.exp (t • (-X)) * majoranaOp n ν * (X * NormedSpace.exp (t • X)) =
          NormedSpace.exp (t • (-X)) * (majoranaOp n ν * X - X * majoranaOp n ν) *
            NormedSpace.exp (t • X) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        abel
      exact congr_fun (congr_fun hmat x) y
    exact hval ▸ hd
  let h : ℝ → Fin (2 * n) → QubitMat n := fun t μ ↦
    ∑ ν : Fin (2 * n), ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) • f t ν
  have hh_deriv : ∀ (t : ℝ) (μ : Fin (2 * n)) (x y : Fin n → Bool),
      HasDerivAt (fun u ↦ h u μ x y) 0 t := by
    intro t μ x y
    have hfun : (fun u ↦ h u μ x y) = fun u ↦
        ∑ ν : Fin (2 * n), ((NormedSpace.exp (u • (-A)) μ ν : ℝ) : ℂ) * f u ν x y := by
      ext u
      simp [h, Matrix.sum_apply]
    rw [hfun]
    have hd : HasDerivAt
        (fun u ↦ ∑ ν : Fin (2 * n), ((NormedSpace.exp (u • (-A)) μ ν : ℝ) : ℂ) * f u ν x y)
        (∑ ν : Fin (2 * n),
          ((((NormedSpace.exp (t • (-A)) * (-A)) μ ν : ℝ) : ℂ) * f t ν x y +
            ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) *
              (NormedSpace.exp (t • (-X)) *
                (∑ lam, ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
                NormedSpace.exp (t • X)) x y)) t := by
      refine HasDerivAt.fun_sum fun ν _ ↦ ?_
      have hA_d : HasDerivAt (fun u : ℝ ↦ ((NormedSpace.exp (u • (-A)) μ ν : ℝ) : ℂ))
          (((NormedSpace.exp (t • (-A)) * (-A)) μ ν : ℝ) : ℂ) t :=
        (hasDerivAt_matrix_exp_smul (-A) t μ ν).ofReal_comp
      exact hA_d.mul (hf_deriv t ν x y)
    have hzero :
        (∑ ν : Fin (2 * n),
          ((((NormedSpace.exp (t • (-A)) * (-A)) μ ν : ℝ) : ℂ) * f t ν x y +
            ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) *
              (NormedSpace.exp (t • (-X)) *
                (∑ lam, ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
                NormedSpace.exp (t • X)) x y)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hterm1 :
          ∑ lam : Fin (2 * n),
            (((NormedSpace.exp (t • (-A)) * (-A)) μ lam : ℝ) : ℂ) * f t lam x y =
          -(∑ lam : Fin (2 * n), ∑ ν : Fin (2 * n),
            ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) * ((A ν lam : ℝ) : ℂ) * f t lam x y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg,
          Complex.ofReal_sum, Complex.ofReal_mul, neg_mul, Finset.sum_mul]
      have hterm2 :
          ∑ ν : Fin (2 * n),
            ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) *
              (NormedSpace.exp (t • (-X)) *
                (∑ lam, ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
                NormedSpace.exp (t • X)) x y =
          ∑ lam : Fin (2 * n), ∑ ν : Fin (2 * n),
            ((NormedSpace.exp (t • (-A)) μ ν : ℝ) : ℂ) * ((A ν lam : ℝ) : ℂ) * f t lam x y := by
        have hlin : ∀ ν : Fin (2 * n),
            (NormedSpace.exp (t • (-X)) *
              (∑ lam, ((A ν lam : ℝ) : ℂ) • majoranaOp n lam) *
              NormedSpace.exp (t • X)) x y =
            ∑ lam : Fin (2 * n), ((A ν lam : ℝ) : ℂ) * f t lam x y := by
          intro ν
          rw [Matrix.mul_sum, Matrix.sum_mul]
          simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
            smul_eq_mul, f]
        simp_rw [hlin, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      rw [hterm1, hterm2, neg_add_cancel]
    exact hzero ▸ hd
  have hh_const : ∀ μ : Fin (2 * n), h 1 μ = h 0 μ := by
    intro μ
    ext x y
    exact is_const_of_deriv_eq_zero
      (fun t ↦ (hh_deriv t μ x y).differentiableAt)
      (fun t ↦ (hh_deriv t μ x y).deriv) 1 0
  have h1_eq : ∀ μ : Fin (2 * n),
      ∑ ν : Fin (2 * n), ((NormedSpace.exp (-A) μ ν : ℝ) : ℂ) • f 1 ν = majoranaOp n μ := by
    intro μ
    have hc := hh_const μ
    simpa [h, f, Matrix.one_apply] using hc
  have hconj : (gaussianUnitary n α)ᴴ = NormedSpace.exp (-X) := by
    rw [gaussianUnitary_eq_exp, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      (quadraticHamiltonian_isHermitian n hα).eq]
    simp [X]
  intro μ
  have hf1 : ∀ ν, f 1 ν = (gaussianUnitary n α)ᴴ * majoranaOp n ν * gaussianUnitary n α := by
    intro ν
    rw [hconj]
    simp [f, gaussianUnitary_eq_exp, X]
  calc
    (gaussianUnitary n α)ᴴ * majoranaOp n μ * gaussianUnitary n α
      = f 1 μ := (hf1 μ).symm
    _ = ∑ lam : Fin (2 * n), (((NormedSpace.exp A * NormedSpace.exp (-A)) μ lam : ℝ) : ℂ) •
          f 1 lam := by
        rw [Matrix.exp_mul_exp_neg]
        simp [Matrix.one_apply]
    _ = ∑ ν : Fin (2 * n), ((NormedSpace.exp A μ ν : ℝ) : ℂ) •
          (∑ lam : Fin (2 * n), ((NormedSpace.exp (-A) ν lam : ℝ) : ℂ) • f 1 lam) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [← Finset.sum_smul]
        congr 1
        simp [Matrix.mul_apply]
    _ = ∑ ν : Fin (2 * n), ((NormedSpace.exp A μ ν : ℝ) : ℂ) • majoranaOp n ν := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [h1_eq ν]

/-- **Theorem 1 (surjectivity)** (`Theorem: Josza Proof`, `main.tex:150-156`): every special
orthogonal matrix $R \in SO(2n)$ arises from conjugation of Majorana spinors by a Gaussian
unitary $U(\alpha) = e^{i H(\alpha)}$ with real skew-symmetric $\alpha$. -/
theorem exists_gaussianUnitary_conj_majorana_eq (n : ℕ)
    {R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ) :
    ∃ α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      αᵀ = -α ∧
      ∀ μ : Fin (2 * n),
        (gaussianUnitary n α)ᴴ * majoranaOp n μ * gaussianUnitary n α =
          ∑ ν : Fin (2 * n), (R μ ν : ℂ) • majoranaOp n ν := by
  obtain ⟨A, hA_skew, hA_exp⟩ := exists_skewSymm_exp_eq_of_mem_specialOrthogonalGroup hR
  refine ⟨(1 / 4 : ℝ) • A, ?_, ?_⟩
  · rw [Matrix.transpose_smul, hA_skew, smul_neg]
  · have h4 : (4 : ℝ) • ((1 / 4 : ℝ) • A) = A := by
      rw [smul_smul]
      norm_num
    have hconj := (gaussianUnitary_conj_majorana n (α := (1 / 4 : ℝ) • A) (by
      rw [Matrix.transpose_smul, hA_skew, smul_neg])).2
    intro μ
    simpa [h4, hA_exp] using hconj μ

/-- **Equation (7)** (`Equation: PISO-matchgate`, `main.tex:180-182`): for a Gaussian unitary
$U(\alpha)$ with rotation matrix $R = \exp(4\alpha)$,
$\mathrm{Tr}(U^\dagger Z_j U \rho) = -i \sum_{\mu,\nu} R_{2j,\mu} R_{2j+1,\nu}
\mathrm{Tr}(c_\mu c_\nu \rho)$. -/
theorem piso_expectation_matchgate (n : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α)
    (j : Fin n) (ρ : QubitMat n) :
    ((gaussianUnitary n α)ᴴ * qubitZ n j * gaussianUnitary n α * ρ).trace =
      (-Complex.I) * ∑ μ : Fin (2 * n), ∑ ν : Fin (2 * n),
        ((NormedSpace.exp ((4 : ℝ) • α) ⟨2 * j.val, by omega⟩ μ : ℝ) : ℂ) *
        ((NormedSpace.exp ((4 : ℝ) • α) ⟨2 * j.val + 1, by omega⟩ ν : ℝ) : ℂ) *
        (majoranaOp n μ * majoranaOp n ν * ρ).trace := by
  have hU : gaussianUnitary n α ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    gaussianUnitary_mem_unitaryGroup n hα
  have hUU : gaussianUnitary n α * (gaussianUnitary n α)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hconj := (gaussianUnitary_conj_majorana n hα).2
  have hZ : (gaussianUnitary n α)ᴴ * qubitZ n j * gaussianUnitary n α =
      (-Complex.I) •
        (((gaussianUnitary n α)ᴴ * majoranaOp n ⟨2 * j.val, by omega⟩ * gaussianUnitary n α) *
          ((gaussianUnitary n α)ᴴ * majoranaOp n ⟨2 * j.val + 1, by omega⟩ *
            gaussianUnitary n α)) := by
    rw [qubitZ_eq_majorana n j, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      (gaussianUnitary n α)ᴴ * (majoranaOp n ⟨2 * j.val, by omega⟩ *
          majoranaOp n ⟨2 * j.val + 1, by omega⟩) * gaussianUnitary n α
        = (gaussianUnitary n α)ᴴ * majoranaOp n ⟨2 * j.val, by omega⟩ *
            (gaussianUnitary n α * (gaussianUnitary n α)ᴴ) *
            majoranaOp n ⟨2 * j.val + 1, by omega⟩ * gaussianUnitary n α := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = ((gaussianUnitary n α)ᴴ * majoranaOp n ⟨2 * j.val, by omega⟩ * gaussianUnitary n α) *
            ((gaussianUnitary n α)ᴴ * majoranaOp n ⟨2 * j.val + 1, by omega⟩ *
              gaussianUnitary n α) := by
          simp only [Matrix.mul_assoc]
  rw [hZ, hconj, hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-! ### Definition 2 property and Theorem 2 (Compound matrix conjugation, `main.tex:261-283`) -/

/-- **Definition 2 property** (`main.tex:261-264`): for any $R \in SO(2n)$, the order-$k$ compound
matrix $\mathcal{R}^{(k)}_{2n}$ lies in $SO(\binom{2n}{k})$. -/
theorem compoundMatrix_mem_specialOrthogonalGroup (k n : ℕ)
    {R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ) :
    compoundMatrix k n R ∈ Matrix.specialOrthogonalGroup (Fin ((2 * n).choose k)) ℝ := by
  have hOrth : ∀ M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ,
      M ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ →
        compoundMatrix k n M ∈ Matrix.orthogonalGroup (Fin ((2 * n).choose k)) ℝ := by
    intro M hM
    rw [Matrix.mem_orthogonalGroup_iff]
    change Matrix.compound k M * (Matrix.compound k M)ᵀ = 1
    rw [← Matrix.compound_transpose, ← Matrix.compound_mul,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hM, Matrix.compound_one]
  refine ⟨hOrth R hR.1, ?_⟩
  obtain ⟨A, hA_skew, hA_exp⟩ := exists_skewSymm_exp_eq_of_mem_specialOrthogonalGroup hR
  let φ : ℝ → ℝ := fun t ↦ (compoundMatrix k n (NormedSpace.exp (t • A))).det
  have hcont_exp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_matrix_exp_smul A t i j).continuousAt
  have hcont_comp : Continuous (fun t : ℝ ↦ compoundMatrix k n (NormedSpace.exp (t • A))) := by
    refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    simp_rw [compoundMatrix_eq_compound, Matrix.compound_apply]
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) _ _
    exact (continuous_apply _).comp ((continuous_apply _).comp hcont_exp)
  have hcont_φ : Continuous φ := hcont_comp.matrix_det
  have hval_pm : ∀ t : ℝ, φ t = 1 ∨ φ t = -1 := by
    intro t
    have ht_so : t • A ∈ LieAlgebra.Orthogonal.so (Fin (2 * n)) ℝ := by
      rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_smul, hA_skew, smul_neg]
    have ht_orth := hOrth _ (Matrix.exp_mem_orthogonalGroup_of_mem_so _ ht_so)
    have hsq : φ t * φ t = 1 := by
      have h := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp ht_orth)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      exact h
    exact sq_eq_one_iff.mp (by simpa [sq] using hsq)
  have hφ0 : φ 0 = 1 := by
    simp [φ, compoundMatrix_eq_compound]
  have hφ1 : φ 1 = 1 := by
    by_contra hne
    have hneg1 : φ 1 = -1 := (hval_pm 1).resolve_left hne
    have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := by
      rw [hneg1, hφ0]
      norm_num
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      hcont_φ.continuousOn hmem
    rcases hval_pm t₀ with h1 | h2 <;> linarith
  simpa [φ, one_smul, hA_exp] using hφ1

/-- Subset of `Fin (2 * n)` of cardinality `k` corresponding to the canonical index
`r : Fin ((2 * n).choose k)` used in `Matrix.compound`. -/
noncomputable def compoundIdxFinset (k n : ℕ) (r : Fin ((2 * n).choose k)) :
    Finset (Fin (2 * n)) :=
  ((Set.powersetCard.finChooseEquiv (2 * n) k).symm r).1

/-- Cardinality of `compoundIdxFinset k n r`. -/
theorem compoundIdxFinset_card (k n : ℕ) (r : Fin ((2 * n).choose k)) :
    (compoundIdxFinset k n r).card = k :=
  ((Set.powersetCard.finChooseEquiv (2 * n) k).symm r).2

private theorem exteriorAlgebra_map_basis_eq_sum_compound {m k : ℕ}
    (R : Matrix (Fin m) (Fin m) ℝ) (r : Fin (m.choose k)) :
    ExteriorAlgebra.map (Rᵀ.map Complex.ofReal).mulVecLin
      ((Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
        (((Set.powersetCard.finChooseEquiv m k).symm r).1)) =
      ∑ c : Fin (m.choose k),
        ((Matrix.compound k R r c : ℝ) : ℂ) •
          (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra
            (((Set.powersetCard.finChooseEquiv m k).symm c).1) := by
  let b := Pi.basisFun ℂ (Fin m)
  let f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) := (Rᵀ.map Complex.ofReal).mulVecLin
  let e : Set.powersetCard (Fin m) k ≃ Fin (m.choose k) :=
    Set.powersetCard.finChooseEquiv m k
  let s : Set.powersetCard (Fin m) k := e.symm r
  let x : ⋀[ℂ]^k (Fin m → ℂ) := exteriorPower.map k f (b.exteriorPower k s)
  have hx_coe : (x : ExteriorAlgebra ℂ (Fin m → ℂ)) =
      ExteriorAlgebra.map f (b.ExteriorAlgebra s.1) := by
    rw [exteriorPower.coe_map, ExteriorAlgebra.basis_eq_coe_basis]
  have hx_sum : x = ∑ t : Set.powersetCard (Fin m) k,
      ((b.exteriorPower k).repr x t) • b.exteriorPower k t :=
    ((b.exteriorPower k).sum_repr x).symm
  have hrepr : ∀ t : Set.powersetCard (Fin m) k,
      (b.exteriorPower k).repr x t = ((Matrix.compound k R r (e t) : ℝ) : ℂ) := by
    intro t
    dsimp only [x]
    rw [exteriorPower.basis_repr_apply, exteriorPower.basis_apply,
      exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family,
      exteriorPower.ιMultiDual_apply_ιMulti, Matrix.compound_apply, Equiv.symm_apply_apply]
    have hdet_map :
        (Matrix.of fun i j : Fin k ↦
            b.coord (Set.powersetCard.ofFinEmbEquiv.symm t j)
              (((f ∘ b) ∘ Set.powersetCard.ofFinEmbEquiv.symm s) i)).det =
          ((Matrix.submatrix R (Set.powersetCard.ofFinEmbEquiv.symm s)
              (Set.powersetCard.ofFinEmbEquiv.symm t)).map Complex.ofReal).det := by
      congr 1
      ext i j
      simp [b, f]
    rw [hdet_map]
    exact (Complex.ofRealHom.map_det _).symm
  rw [← hx_coe, hx_sum, Submodule.coe_sum]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Submodule.coe_smul_of_tower, hrepr t, Equiv.symm_apply_apply,
    ExteriorAlgebra.basis_eq_coe_basis]

/-- **Theorem 2 (basis action)** (`Theorem: General Matchgate Conjugation`, `main.tex:267-283`):
for any real skew-symmetric $\alpha \in M_{2n}(\mathbb{R})$ with $R = \exp(4\alpha) \in SO(2n)$
and any degree-$k$ Majorana monomial $c_{S_r}$ ($r : \mathrm{Fin}(\binom{2n}{k})$),
$$U(\alpha)^\dagger c_{S_r} U(\alpha) = \sum_{c} (\mathcal{R}^{(k)}_{2n})_{r, c} \, c_{S_c}.$$ -/
theorem gaussianUnitary_conj_monomial (n k : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α)
    (r : Fin ((2 * n).choose k)) :
    (gaussianUnitary n α)ᴴ * majoranaMonomial n (compoundIdxFinset k n r) * gaussianUnitary n α =
      ∑ c : Fin ((2 * n).choose k),
        ((compoundMatrix k n (NormedSpace.exp ((4 : ℝ) • α)) r c : ℝ) : ℂ) •
          majoranaMonomial n (compoundIdxFinset k n c) := by
  let R : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := NormedSpace.exp ((4 : ℝ) • α)
  have hR_so : R ∈ Matrix.specialOrthogonalGroup (Fin (2 * n)) ℝ :=
    (gaussianUnitary_conj_majorana n hα).1
  have hR_conj := (gaussianUnitary_conj_majorana n hα).2
  have hU : gaussianUnitary n α ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    gaussianUnitary_mem_unitaryGroup n hα
  let eR_lin : (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin (2 * n) → ℂ) := (Rᵀ.map Complex.ofReal).mulVecLin
  have heR_iso : ∀ v : Fin (2 * n) → ℂ,
      TauCeti.TemperleyLieb.cliffordForm (2 * n) (eR_lin v) =
        TauCeti.TemperleyLieb.cliffordForm (2 * n) v := by
    intro v
    rw [TauCeti.TemperleyLieb.cliffordForm_apply, TauCeti.TemperleyLieb.cliffordForm_apply]
    simp only [eR_lin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.transpose_apply]
    have hRR : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR_so.1
    calc
      ∑ j : Fin (2 * n), (∑ a, (R a j : ℂ) * v a) * (∑ b, (R b j : ℂ) * v b)
        = ∑ a, ∑ b, (∑ j, ((R a j * R b j : ℝ) : ℂ)) * (v a * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Complex.ofReal_mul]
          ring
      _ = ∑ a, ∑ b, (((R * Rᵀ) a b : ℝ) : ℂ) * (v a * v b) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          simp [Matrix.mul_apply]
      _ = ∑ a, v a * v a := by
          rw [hRR]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [Matrix.one_apply, apply_ite]
  let fIso : TauCeti.TemperleyLieb.cliffordForm (2 * n) →qᵢ
      TauCeti.TemperleyLieb.cliffordForm (2 * n) :=
    ⟨eR_lin, heR_iso⟩
  let conjHom : CliffordAlgebra (TauCeti.TemperleyLieb.cliffordForm (2 * n)) →ₐ[ℂ] QubitMat n :=
    { toFun := fun x ↦ (gaussianUnitary n α)ᴴ * jordanWignerHom n x * gaussianUnitary n α
      map_one' := by
        simp only [map_one, Matrix.mul_one]
        exact Matrix.mem_unitaryGroup_iff'.mp hU
      map_mul' := fun x y ↦ by
        have hUU : gaussianUnitary n α * (gaussianUnitary n α)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp hU
        rw [map_mul]
        calc
          (gaussianUnitary n α)ᴴ * (jordanWignerHom n x * jordanWignerHom n y) *
              gaussianUnitary n α
            = (gaussianUnitary n α)ᴴ * jordanWignerHom n x *
                (gaussianUnitary n α * (gaussianUnitary n α)ᴴ) *
                jordanWignerHom n y * gaussianUnitary n α := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ((gaussianUnitary n α)ᴴ * jordanWignerHom n x * gaussianUnitary n α) *
                ((gaussianUnitary n α)ᴴ * jordanWignerHom n y * gaussianUnitary n α) := by
              simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        congr 1
        exact Matrix.mem_unitaryGroup_iff'.mp hU }
  have hhom_eq : conjHom = (jordanWignerHom n).comp (CliffordAlgebra.map fIso) := by
    refine CliffordAlgebra.hom_ext ((Pi.basisFun ℂ (Fin (2 * n))).ext fun μ ↦ ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      CliffordAlgebra.map_apply_ι, Pi.basisFun_apply]
    change (gaussianUnitary n α)ᴴ *
        jordanWignerHom n (CliffordAlgebra.ι _ (Pi.single μ 1)) * gaussianUnitary n α =
      jordanWignerHom n (CliffordAlgebra.ι _ (eR_lin (Pi.single μ 1)))
    rw [← TauCeti.TemperleyLieb.majorana_def, jordanWignerHom_majorana, hR_conj μ]
    have hvec : eR_lin (Pi.single μ 1) = ∑ ν : Fin (2 * n), (R μ ν : ℂ) • Pi.single ν 1 := by
      ext ν
      simp [eR_lin, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hvec, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, map_smul, ← TauCeti.TemperleyLieb.majorana_def, jordanWignerHom_majorana]
  set b := Pi.basisFun ℂ (Fin (2 * n))
  set S_r := compoundIdxFinset k n r
  have h1 := AlgHom.congr_fun hhom_eq
    (CliffordAlgebra.basis (TauCeti.TemperleyLieb.cliffordForm (2 * n)) b S_r)
  simp only [conjHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    AlgHom.comp_apply] at h1
  rw [← jordanWignerHom_basis n S_r, h1]
  have h2 : CliffordAlgebra.map fIso
      (CliffordAlgebra.basis (TauCeti.TemperleyLieb.cliffordForm (2 * n)) b S_r) =
      (CliffordAlgebra.equivExterior (TauCeti.TemperleyLieb.cliffordForm (2 * n))).symm
        (ExteriorAlgebra.map eR_lin (b.ExteriorAlgebra S_r)) := by
    apply (CliffordAlgebra.equivExterior (TauCeti.TemperleyLieb.cliffordForm (2 * n))).injective
    rw [CliffordAlgebra.equivExterior_map, CliffordAlgebra.equivExterior_basis,
      LinearEquiv.apply_symm_apply]
  rw [h2]
  have h3 : ExteriorAlgebra.map eR_lin (b.ExteriorAlgebra S_r) =
      ∑ c : Fin ((2 * n).choose k),
        ((compoundMatrix k n (NormedSpace.exp ((4 : ℝ) • α)) r c : ℝ) : ℂ) •
          b.ExteriorAlgebra (compoundIdxFinset k n c) :=
    exteriorAlgebra_map_basis_eq_sum_compound R r
  rw [h3, map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  rw [← CliffordAlgebra.basis_apply, jordanWignerHom_basis]

/-- **Theorem 2 (subspace invariance)** (`Theorem: General Matchgate Conjugation`,
`main.tex:267-269`): conjugation by a Gaussian operation $U(\alpha) = e^{i H(\alpha)}$ preserves
every graded Majorana subspace $\mathcal{L}_n^{(k)}$. -/
theorem gaussianUnitary_conj_mem_majoranaSpan (n k : ℕ)
    {α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hα : αᵀ = -α)
    {M : QubitMat n} (hM : M ∈ majoranaSpan n k) :
    (gaussianUnitary n α)ᴴ * M * gaussianUnitary n α ∈ majoranaSpan n k := by
  rw [majoranaSpan_eq_span] at hM
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
  · rintro _ ⟨S, hSk, rfl⟩
    let r : Fin ((2 * n).choose k) := Set.powersetCard.finChooseEquiv (2 * n) k ⟨S, hSk⟩
    have hSr : compoundIdxFinset k n r = S := by
      simp [compoundIdxFinset, r]
    rw [← hSr, gaussianUnitary_conj_monomial n k hα r]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    have hc := compoundIdxFinset_card k n c
    simpa [hc] using majoranaMonomial_mem_majoranaSpan n (compoundIdxFinset k n c)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.add_mul]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c hx

/-- **Theorem 2 (linear map)** (`Theorem: General Matchgate Conjugation`, `main.tex:267-269`):
conjugation by a Gaussian unitary $U(\alpha)$ restricts to a linear map
$\mathcal{L}_n^{(k)} \to \mathcal{L}_n^{(k)}$. -/
noncomputable def gaussianConjLinearMap (n k : ℕ)
    (α : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hα : αᵀ = -α) :
    majoranaSpan n k →ₗ[ℂ] majoranaSpan n k where
  toFun M := ⟨(gaussianUnitary n α)ᴴ * M.1 * gaussianUnitary n α,
    gaussianUnitary_conj_mem_majoranaSpan n k hα M.2⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)

/-! ### Orthogonality of the Pauli transfer matrix (Section 1.3, `main.tex:240`) -/

/-- For any unitary matrix $U \in U(2^n)$, the real Pauli transfer matrix $R(U)$ is orthogonal:
$R(U) \in O(4^n)$ (`main.tex:240`). -/
theorem pauliTransferMatrixReal_mem_orthogonalGroup (n : ℕ) {U : QubitMat n}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    pauliTransferMatrixReal n U ∈ Matrix.orthogonalGroup (Fin n → PauliLabel) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hC : pauliTransferMatrix n U * (pauliTransferMatrix n U)ᵀ = 1 := by
    ext p r
    rw [Matrix.mul_apply]
    have hconj_decomp :
        Uᴴ * pauliString n p * U =
          ∑ q : Fin n → PauliLabel, pauliTransferMatrix n U p q • pauliString n q := by
      conv_lhs => rw [eq_sum_pauliString n (Uᴴ * pauliString n p * U)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [pauliTransferMatrix_apply, Matrix.trace_mul_comm (pauliString n q)]
    have htr :
        ((2 : ℂ) ^ n)⁻¹ * ((Uᴴ * pauliString n p * U) * (Uᴴ * pauliString n r * U)).trace =
          ∑ q : Fin n → PauliLabel, pauliTransferMatrix n U p q * pauliTransferMatrix n U r q := by
      conv_lhs => rw [hconj_decomp]
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliTransferMatrix_apply,
        pauliTransferMatrix_apply, Matrix.trace_mul_comm (pauliString n q)]
      ring
    have htr_lhs :
        ((2 : ℂ) ^ n)⁻¹ * ((Uᴴ * pauliString n p * U) * (Uᴴ * pauliString n r * U)).trace =
          if p = r then 1 else 0 := by
      have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      have hprod : (Uᴴ * pauliString n p * U) * (Uᴴ * pauliString n r * U) =
          Uᴴ * (pauliString n p * pauliString n r) * U := by
        calc
          (Uᴴ * pauliString n p * U) * (Uᴴ * pauliString n r * U)
            = Uᴴ * pauliString n p * (U * Uᴴ) * pauliString n r * U := by
              simp only [Matrix.mul_assoc]
          _ = Uᴴ * (pauliString n p * pauliString n r) * U := by
              rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hprod, Matrix.trace_mul_comm (Uᴴ * _), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hUU, Matrix.one_mul, trace_pauliString_mul]
      by_cases hpr : p = r
      · subst hpr; simp
      · simp [hpr]
    simpa [Matrix.transpose_apply, Matrix.one_apply] using htr.symm.trans htr_lhs
  ext p r
  have h1 := congr_fun (congr_fun hC p) r
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply, Matrix.one_apply, ← pauliTransferMatrixReal_map_ofReal,
    Complex.ofReal_sum, Complex.ofReal_mul, apply_ite] using h1

end Papers.arxiv_2302_02654
