module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.ScatteringPreliminaries
import Papers.arxiv_2301_04588.SolitonScattering
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Section 4: Lax Operator Representation and Lemma 1

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4
  (`main.tex`, lines 301–333).
- Eq. (31) (`\label{ZEqnNum767561}`, line 307): Extended source vectors
  $F_{N+n} = (f_{2,n}^*, f_{1,n}^*)^T = \sigma_1 \overline{F_n}$ and
  $G_{N+n} = (g_{2,n}^*, g_{1,n}^*)^T = \sigma_1 \overline{G_n}$ (`extSourceVec`, `extEigenvalue`,
  `satisfiesSpectralVecAt_vecInvolution`, `satisfiesAdjointSpectralVecAt_vecInvolution`).
- Operator zero-curvature representation (lines 310–314):
  $\frac{\partial L}{\partial t} + [L, A] = i \sum_{n=1}^{2N} [\sigma_3, F_n G_n^T]$ where
  $A = \begin{pmatrix} i|u|^2 + 2i\xi^2 & -iu_x^* - 2\xi u^* \\
  iu_x - 2\xi u & -i|u|^2 - 2i\xi^2 \end{pmatrix}$ (`zsTimeMatrix`, `sourceCommutatorSum`,
  `laxCurvatureMatrix`, `laxCurvatureMatrix_eq_sourceCommutatorSum_iff`).
- **Lemma 1** (`\label{eqlem1}`, lines 316–330):
  1. If $f(x, \xi, t)$ solves Eq. (10) and $\frac{\partial \phi_n}{\partial x} = G_n^T f$
     (Eq. (32)), then
     $\frac{\partial}{\partial x}(G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n) = 0$, and with
     vanishing asymptotic limit Eq. (33) holds:
     $G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n = 0$ (`hasDerivAt_sigma3Pairing_of_spectral`,
     `hasDerivAt_lemma1_rel_zero`, `lemma1_eq30_of_tendsto_zero`).
  2. The function $H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$
     (Eq. (34)) satisfies the Zakharov–Shabat equation (10)
     $(L(t) - \xi I)H = 0$ (`laxEvolutionVec`, `laxEvolutionMat`,
     `lemma1_laxEvolutionVec_satisfiesSpectralVecAt`,
     `lemma1_laxEvolutionMat_satisfiesSpectralMatAt`).

## Mathematical summary
This module formalizes the opening of Section 4 and proves Lemma 1 of `arXiv:2301.04588v1` both for
2-component vector solutions and for $2 \times 2$ matrix Jost solutions of the Zakharov–Shabat
equation. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix

public section
noncomputable section

/-! ### Equation (31): Extended source vectors $F_{1..2N}$ and $G_{1..2N}$ -/

/-- Extended $2N$-indexed source family $\{F_1, \dots, F_{2N}\}$ where index `Sum.inl n` represents
$F_n$ ($n = 1, \dots, N$) and index `Sum.inr n` represents
$F_{N+n} = (f_{2,n}^*, f_{1,n}^*)^T = \sigma_1 \overline{F_n}$
(Section 4, Eq. (31), line 307). -/
def extSourceVec {N : ℕ} (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (k : Fin N ⊕ Fin N) (x t : ℝ) :
    Fin 2 → ℂ :=
  Sum.elim (fun n ↦ F n x t) (fun n ↦ vecInvolution (F n x t)) k

@[simp]
theorem extSourceVec_inl {N : ℕ} (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (n : Fin N) (x t : ℝ) :
    extSourceVec F (Sum.inl n) x t = F n x t := by rfl

@[simp]
theorem extSourceVec_inr {N : ℕ} (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (n : Fin N) (x t : ℝ) :
    extSourceVec F (Sum.inr n) x t = vecInvolution (F n x t) := by rfl

/-- Extended $2N$-indexed eigenvalue family $\xi_k(t)$ with $\xi_{N+n}(t) = \xi_n(t)$ for
$n = 1, \dots, N$ (Section 4, lines 307–329). -/
def extEigenvalue {N : ℕ} (ξ : Fin N → ℝ → ℝ) (k : Fin N ⊕ Fin N) (t : ℝ) : ℝ :=
  Sum.elim (fun n ↦ ξ n t) (fun n ↦ ξ n t) k

@[simp]
theorem extEigenvalue_inl {N : ℕ} (ξ : Fin N → ℝ → ℝ) (n : Fin N) (t : ℝ) :
    extEigenvalue ξ (Sum.inl n) t = ξ n t := by rfl

@[simp]
theorem extEigenvalue_inr {N : ℕ} (ξ : Fin N → ℝ → ℝ) (n : Fin N) (t : ℝ) :
    extEigenvalue ξ (Sum.inr n) t = ξ n t := by rfl

private theorem hasDerivAt_star_comp {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ star (g y)) (star g') x := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt x hg
  simpa [Function.comp_def, Complex.star_def] using h

private theorem differentiableAt_star_comp {g : ℝ → ℂ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ star (g y)) x :=
  (hasDerivAt_star_comp hg.hasDerivAt).differentiableAt

private theorem deriv_star_comp {g : ℝ → ℂ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ star (g y)) x = star (deriv g x) :=
  (hasDerivAt_star_comp hg.hasDerivAt).deriv

private theorem star_I : star (I : ℂ) = -I := by
  rw [Complex.star_def, conj_I]

private theorem star_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, conj_ofReal]

private theorem ofReal_norm_sq_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- If $F_n$ satisfies the spectral equation Eq. (3) with a real eigenvalue
$\xi_n \in \mathbb{R}$, then $F_{N+n} = (f_{2,n}^*, f_{1,n}^*)^T$ also satisfies Eq. (3) with the
same real eigenvalue $\xi_n$ (Section 3, line 280, and Section 4, Eq. (31)). -/
theorem satisfiesSpectralVecAt_vecInvolution (u : ℝ → ℝ → ℂ) (ξ : ℝ) (F : ℝ → Fin 2 → ℂ)
    (x t : ℝ) (hF : SatisfiesSpectralVecAt u (ξ : ℂ) F x t) :
    SatisfiesSpectralVecAt u (ξ : ℂ) (fun y ↦ vecInvolution (F y)) x t := by
  rw [satisfiesSpectralVecAt_iff] at hF ⊢
  rcases hF with ⟨hdiff, h0, h1⟩
  have hd0 : DifferentiableAt ℝ (fun y ↦ star (F y 1)) x :=
    differentiableAt_star_comp (hdiff 1)
  have hd1 : DifferentiableAt ℝ (fun y ↦ star (F y 0)) x :=
    differentiableAt_star_comp (hdiff 0)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · simpa only [Fin.zero_eta, vecInvolution_zero] using hd0
    · simpa only [Fin.mk_one, vecInvolution_one] using hd1
  · simp only [vecInvolution_zero, vecInvolution_one, deriv_star_comp (hdiff 1)]
    have h1_star := congrArg star h1
    simp only [star_sub, star_mul, star_zero, star_I, star_ofReal] at h1_star
    linear_combination h1_star
  · simp only [vecInvolution_zero, vecInvolution_one, deriv_star_comp (hdiff 0)]
    have h0_star := congrArg star h0
    simp only [star_add, star_sub, star_mul, star_zero, star_star, star_I, star_ofReal] at h0_star
    linear_combination h0_star

/-- If $G_n$ satisfies the adjoint spectral equation Eq. (4) with a real
eigenvalue $\xi_n \in \mathbb{R}$, then $G_{N+n} = (g_{2,n}^*, g_{1,n}^*)^T$ also satisfies
Eq. (4) with the same real eigenvalue $\xi_n$ (Section 4, Eq. (31)). -/
theorem satisfiesAdjointSpectralVecAt_vecInvolution (u : ℝ → ℝ → ℂ) (ξ : ℝ)
    (G : ℝ → Fin 2 → ℂ) (x t : ℝ) (hG : SatisfiesAdjointSpectralVecAt u (ξ : ℂ) G x t) :
    SatisfiesAdjointSpectralVecAt u (ξ : ℂ) (fun y ↦ vecInvolution (G y)) x t := by
  rw [satisfiesAdjointSpectralVecAt_iff] at hG ⊢
  rcases hG with ⟨hdiff, h0, h1⟩
  have hd0 : DifferentiableAt ℝ (fun y ↦ star (G y 1)) x :=
    differentiableAt_star_comp (hdiff 1)
  have hd1 : DifferentiableAt ℝ (fun y ↦ star (G y 0)) x :=
    differentiableAt_star_comp (hdiff 0)
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · simpa only [Fin.zero_eta, vecInvolution_zero] using hd0
    · simpa only [Fin.mk_one, vecInvolution_one] using hd1
  · simp only [vecInvolution_zero, vecInvolution_one, deriv_star_comp (hdiff 1)]
    have h1_star := congrArg star h1
    simp only [star_add, star_sub, star_mul, star_zero, star_star, star_I, star_ofReal] at h1_star
    linear_combination h1_star
  · simp only [vecInvolution_zero, vecInvolution_one, deriv_star_comp (hdiff 0)]
    have h0_star := congrArg star h0
    simp only [star_sub, star_mul, star_zero, star_I, star_ofReal] at h0_star
    linear_combination h0_star

/-- Every extended vector $F_k$ ($k \in \{1, \dots, 2N\}$) satisfies Eq. (3) with eigenvalue
$\xi_k(t)$ whenever $F_1, \dots, F_N$ do. -/
theorem satisfiesSpectralVecAt_extSourceVec {N : ℕ} (u : ℝ → ℝ → ℂ) (ξ : Fin N → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ)
    (hF : ∀ n : Fin N, SatisfiesSpectralVecAt u (ξ n t : ℂ) (fun y ↦ F n y t) x t)
    (k : Fin N ⊕ Fin N) :
    SatisfiesSpectralVecAt u (extEigenvalue ξ k t : ℂ) (fun y ↦ extSourceVec F k y t) x t := by
  cases k with
  | inl n => exact hF n
  | inr n => exact satisfiesSpectralVecAt_vecInvolution u (ξ n t) (fun y ↦ F n y t) x t (hF n)

/-- Every extended vector $G_k$ ($k \in \{1, \dots, 2N\}$) satisfies Eq. (4) with eigenvalue
$\xi_k(t)$ whenever $G_1, \dots, G_N$ do. -/
theorem satisfiesAdjointSpectralVecAt_extSourceVec {N : ℕ} (u : ℝ → ℝ → ℂ)
    (ξ : Fin N → ℝ → ℝ) (G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ)
    (hG : ∀ n : Fin N, SatisfiesAdjointSpectralVecAt u (ξ n t : ℂ) (fun y ↦ G n y t) x t)
    (k : Fin N ⊕ Fin N) :
    SatisfiesAdjointSpectralVecAt u (extEigenvalue ξ k t : ℂ)
      (fun y ↦ extSourceVec G k y t) x t := by
  cases k with
  | inl n => exact hG n
  | inr n =>
      exact satisfiesAdjointSpectralVecAt_vecInvolution u (ξ n t) (fun y ↦ G n y t) x t (hG n)

/-! ### Lax time-evolution matrix $A(x, \xi, t)$ and operator zero-curvature identity -/

/-- The time-evolution Lax matrix
$A(x, \xi, t) = \begin{pmatrix} i|u|^2 + 2i\xi^2 & -iu_x^* - 2\xi u^* \\
iu_x - 2\xi u & -i|u|^2 - 2i\xi^2 \end{pmatrix}$ (Section 4, line 314). -/
def zsTimeMatrix (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  matrixTwo (I * (‖u x t‖ : ℂ) ^ 2 + 2 * I * ξ ^ 2)
    (-I * star (deriv (fun y ↦ u y t) x) - 2 * ξ * star (u x t))
    (I * deriv (fun y ↦ u y t) x - 2 * ξ * u x t)
    (-I * (‖u x t‖ : ℂ) ^ 2 - 2 * I * ξ ^ 2)

theorem zsTimeMatrix_def (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) :
    zsTimeMatrix u ξ x t =
      matrixTwo (I * (‖u x t‖ : ℂ) ^ 2 + 2 * I * ξ ^ 2)
        (-I * star (deriv (fun y ↦ u y t) x) - 2 * ξ * star (u x t))
        (I * deriv (fun y ↦ u y t) x - 2 * ξ * u x t)
        (-I * (‖u x t‖ : ℂ) ^ 2 - 2 * I * ξ ^ 2) := by rfl

/-- The commutator
$[\sigma_3, F G^T] = \begin{pmatrix} 0 & 2 f_1 g_2 \\ -2 f_2 g_1 & 0 \end{pmatrix}$
(Section 4, line 311). -/
theorem adCommutator_pauli3_outerMatrix (F G : Fin 2 → ℂ) :
    adCommutator pauli3 (outerMatrix F G) =
      matrixTwo 0 (2 * F 0 * G 1) (-2 * F 1 * G 0) 0 := by
  rw [pauli3_eq_matrixTwo, outerMatrix_def, adCommutator_matrixTwo]
  rw [matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The source commutator sum $i \sum_{n=1}^{2N} [\sigma_3, F_n G_n^T]$ on the right-hand side of
the operator zero-curvature equation (Section 4, line 311). -/
def sourceCommutatorSum (N : ℕ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  I • ∑ k : Fin N ⊕ Fin N,
    adCommutator pauli3 (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))

theorem sourceCommutatorSum_def (N : ℕ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    sourceCommutatorSum N F G x t =
      I • ∑ k : Fin N ⊕ Fin N,
        adCommutator pauli3 (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t)) := by rfl

/-- Exact matrix form of the source commutator sum $i \sum_{n=1}^{2N} [\sigma_3, F_n G_n^T]$ in
terms of the self-consistent source right-hand side `nlsSourceTerm` of Eq. (2) (`\label{eq11}`,
Section 4, line 311). -/
theorem sourceCommutatorSum_eq_matrixTwo (N : ℕ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    sourceCommutatorSum N F G x t =
      matrixTwo 0 (star (nlsSourceTerm N F G x t)) (nlsSourceTerm N F G x t) 0 := by
  rw [sourceCommutatorSum_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      adCommutator_pauli3_outerMatrix, matrixTwo_zero_zero, add_zero, Finset.sum_const_zero,
      smul_zero]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      adCommutator_pauli3_outerMatrix, extSourceVec_inl, extSourceVec_inr, vecInvolution_zero,
      vecInvolution_one, matrixTwo_zero_one, nlsSourceTerm_def, smul_eq_mul, Finset.mul_sum,
      star_mul, star_neg, star_ofNat, star_sum, star_add, star_star, star_I]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      adCommutator_pauli3_outerMatrix, extSourceVec_inl, extSourceVec_inr, vecInvolution_zero,
      vecInvolution_one, matrixTwo_one_zero, nlsSourceTerm_def, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  · simp only [Fin.mk_one, Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply,
      adCommutator_pauli3_outerMatrix, matrixTwo_one_one, add_zero, Finset.sum_const_zero,
      smul_zero]

/-- The operator matrix $\frac{\partial L}{\partial t} + [L, A]$ evaluated on solutions of
$(L(t) - \xi I)f = 0$ (Section 4, line 311). -/
def laxCurvatureMatrix (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  entrywiseDeriv (fun s ↦ zsPotentialMatrix u x s) t +
    (I • pauli3) *
      (entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x +
        adCommutator (zsTimeMatrix u ξ x t) (zsSpatialMatrix u ξ x t))

theorem laxCurvatureMatrix_def (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) :
    laxCurvatureMatrix u ξ x t =
      entrywiseDeriv (fun s ↦ zsPotentialMatrix u x s) t +
        (I • pauli3) *
          (entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x +
            adCommutator (zsTimeMatrix u ξ x t) (zsSpatialMatrix u ξ x t)) := by rfl

/-- Algebraic calculation of $\partial_x A + [A, U]$ for the defocusing NLS Lax pair
(Section 4, lines 311–314). -/
theorem entrywiseDeriv_zsTimeMatrix_add_adCommutator (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) :
    entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x +
      adCommutator (zsTimeMatrix u ξ x t) (zsSpatialMatrix u ξ x t) =
      matrixTwo 0
        (-I * star (deriv (deriv (fun y ↦ u y t)) x) +
          2 * I * (‖u x t‖ : ℂ) ^ 2 * star (u x t))
        (I * deriv (deriv (fun y ↦ u y t)) x -
          2 * I * (‖u x t‖ : ℂ) ^ 2 * u x t)
        0 := by
  have hnorm_eq : (fun y ↦ (‖u y t‖ : ℂ) ^ 2) = fun y ↦ u y t * star (u y t) := by
    funext y
    exact ofReal_norm_sq_eq_mul_star (u y t)
  have hd_ustar : HasDerivAt (fun y ↦ star (u y t)) (star (deriv (fun y ↦ u y t) x)) x :=
    hasDerivAt_star_comp hu_x.hasDerivAt
  have hd_uxstar :
      HasDerivAt (fun y ↦ star (deriv (fun z ↦ u z t) y))
        (star (deriv (deriv (fun y ↦ u y t)) x)) x :=
    hasDerivAt_star_comp hu_xx.hasDerivAt
  have hd_norm :
      HasDerivAt (fun y ↦ (‖u y t‖ : ℂ) ^ 2)
        (deriv (fun y ↦ u y t) x * star (u x t) +
          u x t * star (deriv (fun y ↦ u y t) x)) x := by
    rw [hnorm_eq]
    exact hu_x.hasDerivAt.mul hd_ustar
  have hd00 :
      deriv (fun y ↦ I * (‖u y t‖ : ℂ) ^ 2 + 2 * I * ξ ^ 2) x =
        I * (deriv (fun y ↦ u y t) x * star (u x t) +
          u x t * star (deriv (fun y ↦ u y t) x)) :=
    ((hd_norm.const_mul I).add_const (2 * I * ξ ^ 2)).deriv
  have hd11 :
      deriv (fun y ↦ -I * (‖u y t‖ : ℂ) ^ 2 - 2 * I * ξ ^ 2) x =
        -I * (deriv (fun y ↦ u y t) x * star (u x t) +
          u x t * star (deriv (fun y ↦ u y t) x)) :=
    ((hd_norm.const_mul (-I)).sub_const (2 * I * ξ ^ 2)).deriv
  have hd01 :
      deriv (fun y ↦ -I * star (deriv (fun z ↦ u z t) y) - 2 * ξ * star (u y t)) x =
        -I * star (deriv (deriv (fun y ↦ u y t)) x) -
          2 * ξ * star (deriv (fun y ↦ u y t) x) :=
    ((hd_uxstar.const_mul (-I)).sub (hd_ustar.const_mul (2 * ξ))).deriv
  have hd10 :
      deriv (fun y ↦ I * deriv (fun z ↦ u z t) y - 2 * ξ * u y t) x =
        I * deriv (deriv (fun y ↦ u y t)) x -
          2 * ξ * deriv (fun y ↦ u y t) x :=
    ((hu_xx.hasDerivAt.const_mul I).sub (hu_x.hasDerivAt.const_mul (2 * ξ))).deriv
  have hderiv :
      entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x =
        matrixTwo
          (I * (deriv (fun y ↦ u y t) x * star (u x t) +
            u x t * star (deriv (fun y ↦ u y t) x)))
          (-I * star (deriv (deriv (fun y ↦ u y t)) x) -
            2 * ξ * star (deriv (fun y ↦ u y t) x))
          (I * deriv (deriv (fun y ↦ u y t)) x -
            2 * ξ * deriv (fun y ↦ u y t) x)
          (-I * (deriv (fun y ↦ u y t) x * star (u x t) +
            u x t * star (deriv (fun y ↦ u y t) x))) := by
    have hfun :
        (fun y ↦ zsTimeMatrix u ξ y t) =
          fun y ↦ matrixTwo (I * (‖u y t‖ : ℂ) ^ 2 + 2 * I * ξ ^ 2)
            (-I * star (deriv (fun z ↦ u z t) y) - 2 * ξ * star (u y t))
            (I * deriv (fun z ↦ u z t) y - 2 * ξ * u y t)
            (-I * (‖u y t‖ : ℂ) ^ 2 - 2 * I * ξ ^ 2) := by
      funext y
      exact zsTimeMatrix_def u ξ y t
    rw [hfun, entrywiseDeriv_matrixTwo, hd00, hd01, hd10, hd11]
  rw [hderiv, zsTimeMatrix_def, zsSpatialMatrix_def, adCommutator_matrixTwo, matrixTwo_add,
    matrixTwo_inj]
  refine ⟨by ring, ?_, ?_, by ring⟩
  · linear_combination (-2 * ξ * star (deriv (fun y ↦ u y t) x)) * I_mul_I
  · linear_combination (-2 * ξ * deriv (fun y ↦ u y t) x) * I_mul_I

/-- Evaluation of $\frac{\partial L}{\partial t} + [L, A]$ in terms of the defocusing NLS
left-hand side `nlsLHS u x t` (Section 4, line 311). -/
theorem laxCurvatureMatrix_eq_matrixTwo (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) :
    laxCurvatureMatrix u ξ x t =
      matrixTwo 0 (star (nlsLHS u x t)) (nlsLHS u x t) 0 := by
  have hQ :
      entrywiseDeriv (fun s ↦ zsPotentialMatrix u x s) t =
        matrixTwo 0 (-I * star (deriv (fun s ↦ u x s) t))
          (I * deriv (fun s ↦ u x s) t) 0 := by
    have hfun :
        (fun s ↦ zsPotentialMatrix u x s) =
          fun s ↦ matrixTwo 0 (-I * star (u x s)) (I * u x s) 0 := by
      funext s
      exact zsPotentialMatrix_def u x s
    have hd01 : deriv (fun s ↦ -I * star (u x s)) t = -I * star (deriv (fun s ↦ u x s) t) :=
      ((hasDerivAt_star_comp hu_t.hasDerivAt).const_mul (-I)).deriv
    have hd10 : deriv (fun s ↦ I * u x s) t = I * deriv (fun s ↦ u x s) t :=
      (hu_t.hasDerivAt.const_mul I).deriv
    rw [hfun, entrywiseDeriv_matrixTwo, deriv_const, hd01, hd10]
  rw [laxCurvatureMatrix_def, hQ,
    entrywiseDeriv_zsTimeMatrix_add_adCommutator u ξ x t hu_x hu_xx,
    pauli3_eq_matrixTwo, matrixTwo_smul, matrixTwo_mul, matrixTwo_add, matrixTwo_inj]
  rw [nlsLHS_def]
  have hstar_norm : star ((‖u x t‖ : ℂ) ^ 2) = (‖u x t‖ : ℂ) ^ 2 := by
    rw [star_pow, star_ofReal]
  simp only [smul_eq_mul, star_add, star_sub, star_mul, star_ofNat, star_I, hstar_norm]
  refine ⟨by ring, ?_, ?_, by ring⟩
  · linear_combination
      (-star (deriv (deriv (fun y ↦ u y t)) x) + 2 * star (u x t) * (‖u x t‖ : ℂ) ^ 2) * I_mul_I
  · linear_combination
      (-deriv (deriv (fun y ↦ u y t)) x + 2 * u x t * (‖u x t‖ : ℂ) ^ 2) * I_mul_I

/-- **Zero-curvature operator representation** (Section 4, line 311):
The operator identity
$\frac{\partial L}{\partial t} + [L, A] = i \sum_{n=1}^{2N} [\sigma_3, F_n G_n^T]$
holds at $(x, t)$ if and only if $u, F_n, G_n$ satisfy the defocusing NLS equation with
self-consistent source Eq. (2). -/
theorem laxCurvatureMatrix_eq_sourceCommutatorSum_iff (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x) :
    laxCurvatureMatrix u ξ x t = sourceCommutatorSum N F G x t ↔
      SatisfiesNLSWithSourceAt N u F G x t := by
  rw [laxCurvatureMatrix_eq_matrixTwo u ξ x t hu_t hu_x hu_xx,
    sourceCommutatorSum_eq_matrixTwo, matrixTwo_inj, satisfiesNLSWithSourceAt_iff]
  constructor
  · rintro ⟨_, _, h10, _⟩
    exact h10
  · intro h
    refine ⟨rfl, ?_, h, rfl⟩
    rw [h]

/-! ### Lemma 1 (lines 316–330) -/

/-- **Lemma 1, Part 1a** (`\label{eqlem1}`, Section 4, lines 316–324):
If $f$ solves Eq. (3) with spectral parameter $\xi$ and $G_n$ solves Eq. (4) with eigenvalue
$\xi_n$, then $\frac{\partial}{\partial x}(G_n^T \sigma_3 f) = -i(\xi - \xi_n) G_n^T f$. -/
theorem hasDerivAt_sigma3Pairing_of_spectral (u : ℝ → ℝ → ℂ) (ξ ξn : ℂ)
    (G f : ℝ → Fin 2 → ℂ) (x t : ℝ)
    (hG : SatisfiesAdjointSpectralVecAt u ξn G x t)
    (hf : SatisfiesSpectralVecAt u ξ f x t) :
    HasDerivAt (fun y ↦ sigma3Pairing (G y) (f y))
      (-I * (ξ - ξn) * vecDot (G x) (f x)) x := by
  rw [satisfiesAdjointSpectralVecAt_iff_deriv_eq] at hG
  rw [satisfiesSpectralVecAt_iff_deriv_eq] at hf
  rcases hG with ⟨hGd, hG0, hG1⟩
  rcases hf with ⟨hfd, hf0, hf1⟩
  have hGd0 : HasDerivAt (fun y ↦ G y 0) (I * ξn * G x 0 + u x t * G x 1) x := by
    rw [← hG0]; exact (hGd 0).hasDerivAt
  have hGd1 : HasDerivAt (fun y ↦ G y 1) (star (u x t) * G x 0 - I * ξn * G x 1) x := by
    rw [← hG1]; exact (hGd 1).hasDerivAt
  have hfd0 : HasDerivAt (fun y ↦ f y 0) (-I * ξ * f x 0 + star (u x t) * f x 1) x := by
    rw [← hf0]; exact (hfd 0).hasDerivAt
  have hfd1 : HasDerivAt (fun y ↦ f y 1) (u x t * f x 0 + I * ξ * f x 1) x := by
    rw [← hf1]; exact (hfd 1).hasDerivAt
  have hfun : (fun y ↦ sigma3Pairing (G y) (f y)) = fun y ↦ G y 0 * f y 0 - G y 1 * f y 1 := by
    funext y
    exact sigma3Pairing_def (G y) (f y)
  rw [hfun]
  have hcomb := (hGd0.mul hfd0).sub (hGd1.mul hfd1)
  convert hcomb using 1
  rw [vecDot_def]
  ring

/-- **Lemma 1, Part 1b** (`\label{eqlem1}`, Section 4, lines 316–324):
If $f$ solves Eq. (3) with parameter $\xi$, $G_n$ solves Eq. (4) with parameter $\xi_n$, and
$\frac{\partial \phi_n}{\partial x} = G_n^T f$ (Eq. (32)), then
$\frac{\partial}{\partial x}(G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n) = 0$. -/
theorem hasDerivAt_lemma1_rel_zero (u : ℝ → ℝ → ℂ) (ξ ξn : ℂ)
    (G f : ℝ → Fin 2 → ℂ) (φn : ℝ → ℂ) (x t : ℝ)
    (hG : SatisfiesAdjointSpectralVecAt u ξn G x t)
    (hf : SatisfiesSpectralVecAt u ξ f x t)
    (hφn : HasDerivAt φn (vecDot (G x) (f x)) x) :
    HasDerivAt (fun y ↦ sigma3Pairing (G y) (f y) + I * (ξ - ξn) * φn y) 0 x := by
  have h1 := hasDerivAt_sigma3Pairing_of_spectral u ξ ξn G f x t hG hf
  have h2 := hφn.const_mul (I * (ξ - ξn))
  convert h1.add h2 using 1
  ring

/-- **Lemma 1, Equation (33)** (`\label{ZEqnNum867917}`, Section 4, line 323):
If $f$ solves Eq. (3), $G_n$ solves Eq. (4), $\frac{\partial \phi_n}{\partial x} = G_n^T f$
(Eq. (32)), and $G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n \to 0$ along a
non-trivial filter $l$ (e.g. $x \to \pm\infty$), then
$G_n^T(x, t) \sigma_3 f(x, \xi, t) + i(\xi - \xi_n)\phi_n(x, \xi, t) = 0$
for all $x \in \mathbb{R}$. -/
theorem lemma1_eq30_of_tendsto_zero (u : ℝ → ℝ → ℂ) (ξ ξn : ℂ)
    (G f : ℝ → Fin 2 → ℂ) (φn : ℝ → ℂ) (t : ℝ) (l : Filter ℝ) [l.NeBot]
    (hG : ∀ x : ℝ, SatisfiesAdjointSpectralVecAt u ξn G x t)
    (hf : ∀ x : ℝ, SatisfiesSpectralVecAt u ξ f x t)
    (hφn : ∀ x : ℝ, HasDerivAt φn (vecDot (G x) (f x)) x)
    (hlim : Filter.Tendsto (fun y ↦ sigma3Pairing (G y) (f y) + I * (ξ - ξn) * φn y) l (nhds 0)) :
    ∀ x : ℝ, sigma3Pairing (G x) (f x) + I * (ξ - ξn) * φn x = 0 := by
  intro x
  have hconst : ∀ y : ℝ,
      sigma3Pairing (G y) (f y) + I * (ξ - ξn) * φn y =
        sigma3Pairing (G x) (f x) + I * (ξ - ξn) * φn x := by
    intro y
    apply is_const_of_deriv_eq_zero
      (f := fun z ↦ sigma3Pairing (G z) (f z) + I * (ξ - ξn) * φn z)
    · intro z
      exact (hasDerivAt_lemma1_rel_zero u ξ ξn G f φn z t (hG z) (hf z) (hφn z)).differentiableAt
    · intro z
      exact (hasDerivAt_lemma1_rel_zero u ξ ξn G f φn z t (hG z) (hf z) (hφn z)).deriv
  have hfun :
      (fun y ↦ sigma3Pairing (G y) (f y) + I * (ξ - ξn) * φn y) =
        fun _ ↦ sigma3Pairing (G x) (f x) + I * (ξ - ξn) * φn x := by
    funext y
    exact hconst y
  rw [hfun] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-- Converse differential identity for **Lemma 1, Equations (32)–(33)**: when $\xi \ne \xi_n$,
the algebraic definition $\phi_n = \frac{i}{\xi - \xi_n} G_n^T \sigma_3 f$ from Eq. (33)
automatically satisfies both Eq. (33) and the differential equation Eq. (32)
$\frac{\partial \phi_n}{\partial x} = G_n^T f$. -/
theorem hasDerivAt_phi_of_eq30 (u : ℝ → ℝ → ℂ) {ξ ξn : ℂ} (hξ : ξ - ξn ≠ 0)
    (G f : ℝ → Fin 2 → ℂ) (x t : ℝ)
    (hG : SatisfiesAdjointSpectralVecAt u ξn G x t)
    (hf : SatisfiesSpectralVecAt u ξ f x t) :
    HasDerivAt (fun y ↦ I / (ξ - ξn) * sigma3Pairing (G y) (f y)) (vecDot (G x) (f x)) x ∧
      sigma3Pairing (G x) (f x) +
        I * (ξ - ξn) * (I / (ξ - ξn) * sigma3Pairing (G x) (f x)) = 0 := by
  constructor
  · have h := (hasDerivAt_sigma3Pairing_of_spectral u ξ ξn G f x t hG hf).const_mul (I / (ξ - ξn))
    convert h using 1
    have hcalc :
        I / (ξ - ξn) * (-I * (ξ - ξn) * vecDot (G x) (f x)) =
          -(I * I) * ((ξ - ξn) / (ξ - ξn)) * vecDot (G x) (f x) := by ring
    rw [hcalc, I_mul_I, div_self hξ]
    ring
  · have hcalc :
        sigma3Pairing (G x) (f x) +
          I * (ξ - ξn) * (I / (ξ - ξn) * sigma3Pairing (G x) (f x)) =
        (1 + (I * I) * ((ξ - ξn) / (ξ - ξn))) * sigma3Pairing (G x) (f x) := by ring
    rw [hcalc, I_mul_I, div_self hξ]
    ring

/-- The vector auxiliary function
$H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$
from **Lemma 1, Equation (34)** (`\label{ZEqnNum416287}`, Section 4, line 327). -/
def laxEvolutionVec (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t) -
    zsTimeMatrix u ξ x t *ᵥ f x t +
    ∑ k : Fin N ⊕ Fin N, φ k x t • extSourceVec F k x t

theorem laxEvolutionVec_def (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (x t : ℝ) :
    laxEvolutionVec N u ξ F f φ x t =
      vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t) -
        zsTimeMatrix u ξ x t *ᵥ f x t +
        ∑ k : Fin N ⊕ Fin N, φ k x t • extSourceVec F k x t := by rfl

/-- The $2 \times 2$ matrix auxiliary function
$H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$
from **Lemma 1, Equation (34)** (`\label{ZEqnNum416287}`, Section 4, lines 327, 357, 361). -/
def laxEvolutionMat (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  entrywiseDeriv (fun s ↦ f x s) t -
    zsTimeMatrix u ξ x t * f x t +
    ∑ k : Fin N ⊕ Fin N, outerMatrix (extSourceVec F k x t) (φ k x t)

theorem laxEvolutionMat_def (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    laxEvolutionMat N u ξ F f φ x t =
      entrywiseDeriv (fun s ↦ f x s) t -
        zsTimeMatrix u ξ x t * f x t +
        ∑ k : Fin N ⊕ Fin N, outerMatrix (extSourceVec F k x t) (φ k x t) := by rfl

private theorem hasDerivAt_source_summand_vec_rem (u : ℝ → ℝ → ℂ) (ξ ξk : ℂ)
    (Fk Gk f : ℝ → Fin 2 → ℂ) (φk : ℝ → ℂ) (x t : ℝ)
    (hFk : SatisfiesSpectralVecAt u ξk Fk x t)
    (hφk : HasDerivAt φk (vecDot (Gk x) (f x)) x) :
    (∀ i, HasDerivAt (fun y ↦ (φk y • Fk y) i)
      ((zsSpatialMatrix u ξ x t *ᵥ (φk x • Fk x) +
        (pauli3 * adCommutator pauli3 (outerMatrix (Fk x) (Gk x))) *ᵥ f x +
        (sigma3Pairing (Gk x) (f x) + I * (ξ - ξk) * φk x) • (pauli3 *ᵥ Fk x)) i) x) := by
  rw [satisfiesSpectralVecAt_iff_deriv_eq] at hFk
  rcases hFk with ⟨hFd, hF0, hF1⟩
  have hFd0 : HasDerivAt (fun y ↦ Fk y 0) (-I * ξk * Fk x 0 + star (u x t) * Fk x 1) x := by
    rw [← hF0]; exact (hFd 0).hasDerivAt
  have hFd1 : HasDerivAt (fun y ↦ Fk y 1) (u x t * Fk x 0 + I * ξk * Fk x 1) x := by
    rw [← hF1]; exact (hFd 1).hasDerivAt
  intro i
  fin_cases i
  · have hprod : HasDerivAt (fun y ↦ (φk y • Fk y) 0)
        (vecDot (Gk x) (f x) * Fk x 0 +
          φk x * (-I * ξk * Fk x 0 + star (u x t) * Fk x 1)) x :=
      hφk.mul hFd0
    simp only [Fin.zero_eta]
    convert hprod using 1
    rw [adCommutator_pauli3_outerMatrix, zsSpatialMatrix_def, pauli3_eq_matrixTwo, matrixTwo_mul,
      ← eta_vecTwo (Fk x), ← eta_vecTwo (f x)]
    simp only [vecTwo_smul, matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one,
      vecDot_def, sigma3Pairing_def]
    ring
  · have hprod : HasDerivAt (fun y ↦ (φk y • Fk y) 1)
        (vecDot (Gk x) (f x) * Fk x 1 +
          φk x * (u x t * Fk x 0 + I * ξk * Fk x 1)) x :=
      hφk.mul hFd1
    simp only [Fin.mk_one]
    convert hprod using 1
    rw [adCommutator_pauli3_outerMatrix, zsSpatialMatrix_def, pauli3_eq_matrixTwo, matrixTwo_mul,
      ← eta_vecTwo (Fk x), ← eta_vecTwo (f x)]
    simp only [vecTwo_smul, matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one,
      vecDot_def, sigma3Pairing_def]
    ring

/-- Key local spatial derivative calculation for each source summand $F_k \phi_k$ in Lemma 1:
if $F_k$ solves Eq. (3) with parameter $\xi_k$, $\partial_x \phi_k = G_k^T f$ (Eq. (32)), and
$G_k^T \sigma_3 f + i(\xi - \xi_k)\phi_k = 0$ (Eq. (33)), then
$\partial_x(F_k \phi_k) - U(x, \xi, t)(F_k \phi_k) = \sigma_3 [\sigma_3, F_k G_k^T] f$. -/
theorem hasDerivAt_source_summand_vec (u : ℝ → ℝ → ℂ) (ξ ξk : ℂ)
    (Fk Gk f : ℝ → Fin 2 → ℂ) (φk : ℝ → ℂ) (x t : ℝ)
    (hFk : SatisfiesSpectralVecAt u ξk Fk x t)
    (hφk : HasDerivAt φk (vecDot (Gk x) (f x)) x)
    (heq30 : sigma3Pairing (Gk x) (f x) + I * (ξ - ξk) * φk x = 0) :
    (∀ i, HasDerivAt (fun y ↦ (φk y • Fk y) i)
      ((zsSpatialMatrix u ξ x t *ᵥ (φk x • Fk x) +
        (pauli3 * adCommutator pauli3 (outerMatrix (Fk x) (Gk x))) *ᵥ f x) i) x) := by
  intro i
  simpa only [heq30, zero_smul, add_zero] using
    hasDerivAt_source_summand_vec_rem u ξ ξk Fk Gk f φk x t hFk hφk i

/-- **Lemma 1, Part 2 (Vector Form with Cancelling Eq. (33) Sum)** (`\label{ZEqnNum416287}`,
Section 4, lines 316–330 and 532–539): generalizes `lemma1_laxEvolutionVec_satisfiesSpectralVecAt`
to the case where the weighted Eq. (33) remainders cancel in the sum over $k = 1, \dots, 2N$
(as occurs at discrete eigenvalues $\xi = \xi_m$ under Condition (B)). -/
theorem lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (ξn : Fin N → ℝ → ℝ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Fin 2 → ℂ) (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hnls : SatisfiesNLSWithSourceAt N u F G x t)
    (hF : ∀ n : Fin N, SatisfiesSpectralVecAt u (ξn n t : ℂ) (fun y ↦ F n y t) x t)
    (hf : SatisfiesSpectralVecAt u ξ (fun y ↦ f y t) x t)
    (hft_x : ∀ i, HasDerivAt (fun y ↦ deriv (fun s ↦ f y s i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t +
        zsSpatialMatrix u ξ x t *ᵥ
          vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i) x)
    (hφ_deriv : ∀ k : Fin N ⊕ Fin N,
      HasDerivAt (fun y ↦ φ k y t) (vecDot (extSourceVec G k x t) (f x t)) x)
    (hφ_sum : (∑ k : Fin N ⊕ Fin N,
      (sigma3Pairing (extSourceVec G k x t) (f x t) +
        I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) • extSourceVec F k x t) = 0) :
    SatisfiesSpectralVecAt u ξ (fun y ↦ laxEvolutionVec N u ξ F f φ y t) x t := by
  have hzc := (laxCurvatureMatrix_eq_sourceCommutatorSum_iff N u ξ F G x t hu_t hu_x hu_xx).mpr hnls
  have hU_t :
      entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t =
        matrixTwo 0 (star (deriv (fun s ↦ u x s) t)) (deriv (fun s ↦ u x s) t) 0 := by
    have hfun :
        (fun s ↦ zsSpatialMatrix u ξ x s) =
          fun s ↦ matrixTwo (-I * ξ) (star (u x s)) (u x s) (I * ξ) := by
      funext s
      exact zsSpatialMatrix_def u ξ x s
    rw [hfun, entrywiseDeriv_matrixTwo, deriv_const, deriv_const, deriv_star_comp hu_t]
  have hA_diff :
      HasEntryDerivAt (fun y ↦ zsTimeMatrix u ξ y t)
        (entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x) x := by
    have hnorm_eq : (fun y ↦ (‖u y t‖ : ℂ) ^ 2) = fun y ↦ u y t * star (u y t) := by
      funext y
      exact ofReal_norm_sq_eq_mul_star (u y t)
    have hd_norm : DifferentiableAt ℝ (fun y ↦ (‖u y t‖ : ℂ) ^ 2) x := by
      rw [hnorm_eq]
      exact hu_x.mul (differentiableAt_star_comp hu_x)
    apply hasEntryDerivAt_entrywiseDeriv
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [zsTimeMatrix_def, Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero,
        matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one]
    · exact (hd_norm.const_mul I).add_const (2 * I * ξ ^ 2)
    · exact ((differentiableAt_star_comp hu_xx).const_mul (-I)).sub
        ((differentiableAt_star_comp hu_x).const_mul (2 * ξ))
    · exact (hu_xx.const_mul I).sub (hu_x.const_mul (2 * ξ))
    · exact (hd_norm.const_mul (-I)).sub_const (2 * I * ξ ^ 2)
  have hf_deriv :
      ∀ i, HasDerivAt (fun y ↦ f y t i) ((zsSpatialMatrix u ξ x t *ᵥ f x t) i) x := by
    rw [satisfiesSpectralVecAt_iff_deriv_eq] at hf
    rcases hf with ⟨hfd, hf0, hf1⟩
    intro i
    fin_cases i
    · rw [zsSpatialMatrix_def, ← eta_vecTwo (f x t), matrixTwo_mulVec_vecTwo, Fin.zero_eta,
        vecTwo_zero, ← hf0]
      exact (hfd 0).hasDerivAt
    · rw [zsSpatialMatrix_def, ← eta_vecTwo (f x t), matrixTwo_mulVec_vecTwo, Fin.mk_one,
        vecTwo_one, ← hf1]
      exact (hfd 1).hasDerivAt
  have hAf := hA_diff.mulVec hf_deriv
  have hsum :
      ∀ i, HasDerivAt
        (fun y ↦ (∑ k : Fin N ⊕ Fin N, φ k y t • extSourceVec F k y t) i)
        ((∑ k : Fin N ⊕ Fin N,
          (zsSpatialMatrix u ξ x t *ᵥ (φ k x t • extSourceVec F k x t) +
            (pauli3 * adCommutator pauli3
              (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))) *ᵥ f x t)) i) x := by
    intro i
    have hstep := HasDerivAt.sum (u := Finset.univ)
      (A := fun (k : Fin N ⊕ Fin N) y ↦ (φ k y t • extSourceVec F k y t) i)
      (A' := fun k ↦
        (zsSpatialMatrix u ξ x t *ᵥ (φ k x t • extSourceVec F k x t) +
          (pauli3 * adCommutator pauli3
            (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))) *ᵥ f x t +
          (sigma3Pairing (extSourceVec G k x t) (f x t) +
            I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) •
            (pauli3 *ᵥ extSourceVec F k x t)) i)
      (x := x) (fun k _ ↦
        hasDerivAt_source_summand_vec_rem u ξ (extEigenvalue ξn k t : ℂ)
          (fun y ↦ extSourceVec F k y t) (fun y ↦ extSourceVec G k y t) (fun y ↦ f y t)
          (fun y ↦ φ k y t) x t
          (satisfiesSpectralVecAt_extSourceVec u ξn F x t hF k) (hφ_deriv k) i)
    have hfun :
        (∑ k : Fin N ⊕ Fin N, fun y ↦ (φ k y t • extSourceVec F k y t) i) =
          fun y ↦ (∑ k : Fin N ⊕ Fin N, φ k y t • extSourceVec F k y t) i := by
      funext y
      simp only [Finset.sum_apply]
    rw [hfun] at hstep
    have hrem : (∑ k : Fin N ⊕ Fin N,
        ((sigma3Pairing (extSourceVec G k x t) (f x t) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) •
          (pauli3 *ᵥ extSourceVec F k x t)) i) = 0 := by
      have hvec : (∑ k : Fin N ⊕ Fin N,
          (sigma3Pairing (extSourceVec G k x t) (f x t) +
            I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) •
            (pauli3 *ᵥ extSourceVec F k x t)) = 0 := by
        have hlin : (∑ k : Fin N ⊕ Fin N,
            (sigma3Pairing (extSourceVec G k x t) (f x t) +
              I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) •
              (pauli3 *ᵥ extSourceVec F k x t)) =
            pauli3 *ᵥ (∑ k : Fin N ⊕ Fin N,
              (sigma3Pairing (extSourceVec G k x t) (f x t) +
                I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t) • extSourceVec F k x t) := by
          ext j
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hlin, hφ_sum, mulVec_zero]
      simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hvec i
    convert hstep using 1
    simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_add_distrib, hrem, add_zero]
  have hH_deriv :
      ∀ i, HasDerivAt (fun y ↦ laxEvolutionVec N u ξ F f φ y t i)
        ((zsSpatialMatrix u ξ x t *ᵥ laxEvolutionVec N u ξ F f φ x t) i) x := by
    intro i
    have hcomb :
        HasDerivAt (fun y ↦ laxEvolutionVec N u ξ F f φ y t i)
          (((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t +
            zsSpatialMatrix u ξ x t *ᵥ
              vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i -
            (entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x *ᵥ f x t +
              zsTimeMatrix u ξ x t *ᵥ (zsSpatialMatrix u ξ x t *ᵥ f x t)) i) +
            (∑ k : Fin N ⊕ Fin N,
              (zsSpatialMatrix u ξ x t *ᵥ (φ k x t • extSourceVec F k x t) +
                (pauli3 * adCommutator pauli3
                  (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))) *ᵥ f x t)) i) x := by
      have hc := ((hft_x i).sub (hAf i)).add (hsum i)
      have hfun :
          (((fun y ↦ deriv (fun s ↦ f y s i) t) - fun s ↦ (zsTimeMatrix u ξ s t *ᵥ f s t) i) +
            fun y ↦ (∑ k : Fin N ⊕ Fin N, φ k y t • extSourceVec F k y t) i) =
          fun y ↦ laxEvolutionVec N u ξ F f φ y t i := by
        funext y
        fin_cases i <;> simp [laxEvolutionVec]
      rwa [hfun] at hc
    convert hcomb using 1
    have hcurv :
        entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t -
          (entrywiseDeriv (fun y ↦ zsTimeMatrix u ξ y t) x +
            adCommutator (zsTimeMatrix u ξ x t) (zsSpatialMatrix u ξ x t)) +
          ∑ k : Fin N ⊕ Fin N,
            pauli3 * adCommutator pauli3
              (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t)) = 0 := by
      have hQ :
          entrywiseDeriv (fun s ↦ zsPotentialMatrix u x s) t =
            -(I • pauli3) * entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t := by
        have hfun :
            (fun s ↦ zsPotentialMatrix u x s) =
              fun s ↦ matrixTwo 0 (-I * star (u x s)) (I * u x s) 0 := by
          funext s
          exact zsPotentialMatrix_def u x s
        have hd01 : deriv (fun s ↦ -I * star (u x s)) t = -I * star (deriv (fun s ↦ u x s) t) :=
          ((hasDerivAt_star_comp hu_t.hasDerivAt).const_mul (-I)).deriv
        have hd10 : deriv (fun s ↦ I * u x s) t = I * deriv (fun s ↦ u x s) t :=
          (hu_t.hasDerivAt.const_mul I).deriv
        rw [hfun, entrywiseDeriv_matrixTwo, deriv_const, hd01, hd10, hU_t, pauli3_eq_matrixTwo,
          matrixTwo_smul, matrixTwo_neg, matrixTwo_mul, matrixTwo_inj]
        refine ⟨by ring, by ring, by ring, by ring⟩
      have hsub : laxCurvatureMatrix u ξ x t - sourceCommutatorSum N F G x t = 0 :=
        sub_eq_zero.mpr hzc
      rw [laxCurvatureMatrix_def, hQ, sourceCommutatorSum_def] at hsub
      have hmul := congrArg (fun M ↦ ((-I) • pauli3) * M) hsub
      have hI : (-I * I : ℂ) = 1 := by
        calc -I * I = -(I * I) := by ring
        _ = 1 := by rw [I_mul_I]; ring
      simp only [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg,
        ← Matrix.mul_assoc, smul_mul_smul_comm, hI, one_smul, pauli3_mul_pauli3, one_mul,
        neg_mul, Matrix.mul_sum] at hmul
      have hneg := congrArg Neg.neg hmul
      rw [neg_zero] at hneg
      rw [← hneg]
      abel
    have hcurv_vec := congrFun (congrArg (fun M ↦ M *ᵥ f x t) hcurv) i
    have hsum_mulVec :
        ((∑ k : Fin N ⊕ Fin N,
          pauli3 * adCommutator pauli3
            (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))) *ᵥ f x t) i =
        ∑ k : Fin N ⊕ Fin N,
          ((pauli3 * adCommutator pauli3
            (outerMatrix (extSourceVec F k x t) (extSourceVec G k x t))) *ᵥ f x t) i := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply, Finset.sum_mul,
        Finset.sum_add_distrib]
    have hU_sum :
        (zsSpatialMatrix u ξ x t *ᵥ
          ∑ k : Fin N ⊕ Fin N, φ k x t • extSourceVec F k x t) i =
        ∑ k : Fin N ⊕ Fin N,
          (zsSpatialMatrix u ξ x t *ᵥ (φ k x t • extSourceVec F k x t)) i := by
      simp only [mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_apply, Finset.mul_sum,
        Finset.sum_add_distrib]
    simp only [sub_mulVec, add_mulVec, zero_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, hsum_mulVec] at hcurv_vec
    simp only [laxEvolutionVec, adCommutator_apply, sub_mulVec, mulVec_sub,
      mulVec_add, mulVec_mulVec, Pi.add_apply, Pi.sub_apply, hU_sum, Finset.sum_apply,
      Finset.sum_add_distrib] at hcurv_vec ⊢
    linear_combination -hcurv_vec
  rw [satisfiesSpectralVecAt_iff_deriv_eq]
  refine ⟨fun i ↦ (hH_deriv i).differentiableAt, ?_, ?_⟩
  · have h0 := (hH_deriv 0).deriv
    rw [zsSpatialMatrix_def, ← eta_vecTwo (laxEvolutionVec N u ξ F f φ x t),
      matrixTwo_mulVec_vecTwo, vecTwo_zero] at h0
    exact h0
  · have h1 := (hH_deriv 1).deriv
    rw [zsSpatialMatrix_def, ← eta_vecTwo (laxEvolutionVec N u ξ F f φ x t),
      matrixTwo_mulVec_vecTwo, vecTwo_one] at h1
    exact h1

/-- **Lemma 1, Part 2 (Vector Form)** (`\label{ZEqnNum416287}`, Section 4, lines 316–330):
Let $u, F_n, G_n$ satisfy the defocusing NLS equation with self-consistent source Eqs. (2)–(3),
let $f(x, t)$ be a solution of Eq. (10) $(L(t) - \xi I)f = 0$, and let $\phi_n$ satisfy
Eqs. (32)–(33) ($\frac{\partial \phi_n}{\partial x} = G_n^T f$ and
$G_n^T \sigma_3 f + i(\xi - \xi_n)\phi_n = 0$). Then
$H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$
satisfies the Zakharov–Shabat spectral equation (10) $(L(t) - \xi I)H = 0$. -/
theorem lemma1_laxEvolutionVec_satisfiesSpectralVecAt (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (ξn : Fin N → ℝ → ℝ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Fin 2 → ℂ) (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → ℂ) (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hnls : SatisfiesNLSWithSourceAt N u F G x t)
    (hF : ∀ n : Fin N, SatisfiesSpectralVecAt u (ξn n t : ℂ) (fun y ↦ F n y t) x t)
    (hf : SatisfiesSpectralVecAt u ξ (fun y ↦ f y t) x t)
    (hft_x : ∀ i, HasDerivAt (fun y ↦ deriv (fun s ↦ f y s i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t +
        zsSpatialMatrix u ξ x t *ᵥ
          vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i) x)
    (hφ : ∀ k : Fin N ⊕ Fin N,
      HasDerivAt (fun y ↦ φ k y t) (vecDot (extSourceVec G k x t) (f x t)) x ∧
        sigma3Pairing (extSourceVec G k x t) (f x t) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t = 0) :
    SatisfiesSpectralVecAt u ξ (fun y ↦ laxEvolutionVec N u ξ F f φ y t) x t :=
  lemma1_laxEvolutionVec_satisfiesSpectralVecAt_of_sum_zero N u ξ ξn F G f φ x t
    hu_t hu_x hu_xx hnls hF hf hft_x (fun k ↦ (hφ k).1)
    (Finset.sum_eq_zero fun k _ ↦ by rw [(hφ k).2, zero_smul])

/-- Column projection of `laxEvolutionMat`: the two columns of the matrix auxiliary function
$H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$ coincide with
`laxEvolutionVec` applied to each column of $f$ and each component of $\phi_n$. -/
theorem col_laxEvolutionMat (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (F : Fin N → ℝ → ℝ → Fin 2 → ℂ) (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ) (x t : ℝ) :
    col0 (laxEvolutionMat N u ξ F f φ x t) =
      laxEvolutionVec N u ξ F (fun y s ↦ col0 (f y s)) (fun k y s ↦ φ k y s 0) x t ∧
    col1 (laxEvolutionMat N u ξ F f φ x t) =
      laxEvolutionVec N u ξ F (fun y s ↦ col1 (f y s)) (fun k y s ↦ φ k y s 1) x t := by
  constructor
  · ext i
    fin_cases i <;>
    · simp only [laxEvolutionMat, laxEvolutionVec, zsTimeMatrix_def, outerMatrix_def,
        col0_zero, col0_one, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
        Matrix.sum_apply, entrywiseDeriv_apply, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, vecTwo_zero, vecTwo_one, matrixTwo_zero_zero, matrixTwo_zero_one,
        matrixTwo_one_zero, matrixTwo_one_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
  · ext i
    fin_cases i <;>
    · simp only [laxEvolutionMat, laxEvolutionVec, zsTimeMatrix_def, outerMatrix_def,
        col1_zero, col1_one, Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.sub_apply,
        Matrix.sum_apply, entrywiseDeriv_apply, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, vecTwo_zero, vecTwo_one, matrixTwo_zero_zero, matrixTwo_zero_one,
        matrixTwo_one_zero, matrixTwo_one_one]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- **Lemma 1, Part 2 (Matrix Form)** (`\label{ZEqnNum416287}`, Section 4, lines 316–330):
For any $2 \times 2$ matrix solution $f(x, \xi, t)$ of Eq. (10) $(L(t) - \xi I)f = 0$ and
row-vector auxiliary functions $\phi_n(x, \xi, t)$ satisfying Eqs. (32)–(33), the $2 \times 2$
matrix $H = \frac{\partial f}{\partial t} - A f + \sum_{n=1}^{2N} F_n \phi_n$
satisfies the Zakharov–Shabat equation (10) $(L(t) - \xi I)H = 0$. -/
theorem lemma1_laxEvolutionMat_satisfiesSpectralMatAt (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (ξn : Fin N → ℝ → ℝ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (φ : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ)
    (x t : ℝ)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_xx : DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hnls : SatisfiesNLSWithSourceAt N u F G x t)
    (hF : ∀ n : Fin N, SatisfiesSpectralVecAt u (ξn n t : ℂ) (fun y ↦ F n y t) x t)
    (hf : SatisfiesSpectralMatAt u ξ (fun y ↦ f y t) x t)
    (hft0 : ∀ i, HasDerivAt (fun y ↦ deriv (fun s ↦ col0 (f y s) i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ col0 (f x t) +
        zsSpatialMatrix u ξ x t *ᵥ
          vecTwo (deriv (fun s ↦ col0 (f x s) 0) t) (deriv (fun s ↦ col0 (f x s) 1) t)) i) x)
    (hft1 : ∀ i, HasDerivAt (fun y ↦ deriv (fun s ↦ col1 (f y s) i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ col1 (f x t) +
        zsSpatialMatrix u ξ x t *ᵥ
          vecTwo (deriv (fun s ↦ col1 (f x s) 0) t) (deriv (fun s ↦ col1 (f x s) 1) t)) i) x)
    (hφ0 : ∀ k : Fin N ⊕ Fin N,
      HasDerivAt (fun y ↦ φ k y t 0) (vecDot (extSourceVec G k x t) (col0 (f x t))) x ∧
        sigma3Pairing (extSourceVec G k x t) (col0 (f x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t 0 = 0)
    (hφ1 : ∀ k : Fin N ⊕ Fin N,
      HasDerivAt (fun y ↦ φ k y t 1) (vecDot (extSourceVec G k x t) (col1 (f x t))) x ∧
        sigma3Pairing (extSourceVec G k x t) (col1 (f x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φ k x t 1 = 0) :
    SatisfiesSpectralMatAt u ξ (fun y ↦ laxEvolutionMat N u ξ F f φ y t) x t := by
  rw [satisfiesSpectralMatAt_iff_cols] at hf ⊢
  have hcol0 :
      (fun y ↦ col0 (laxEvolutionMat N u ξ F f φ y t)) =
        fun y ↦ laxEvolutionVec N u ξ F (fun z s ↦ col0 (f z s)) (fun k z s ↦ φ k z s 0) y t := by
    funext y
    exact (col_laxEvolutionMat N u ξ F f φ y t).1
  have hcol1 :
      (fun y ↦ col1 (laxEvolutionMat N u ξ F f φ y t)) =
        fun y ↦ laxEvolutionVec N u ξ F (fun z s ↦ col1 (f z s)) (fun k z s ↦ φ k z s 1) y t := by
    funext y
    exact (col_laxEvolutionMat N u ξ F f φ y t).2
  rw [hcol0, hcol1]
  exact ⟨lemma1_laxEvolutionVec_satisfiesSpectralVecAt N u ξ ξn F G
      (fun y s ↦ col0 (f y s)) (fun k y s ↦ φ k y s 0) x t hu_t hu_x hu_xx hnls hF hf.1 hft0 hφ0,
    lemma1_laxEvolutionVec_satisfiesSpectralVecAt N u ξ ξn F G
      (fun y s ↦ col1 (f y s)) (fun k y s ↦ φ k y s 1) x t hu_t hu_x hu_xx hnls hF hf.2 hft1 hφ1⟩

/-! ### Counterexample to the literal unnormalized statement of Lemma 1 (`main.tex:316–330`) -/

private theorem diff_t_cd {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ (2 : ℕ) f) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ f (x, s)) t :=
  ((hf.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt t (by
    simpa [Prod.mk_add_mk] using (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
      (x := t)).const_add (x, (0 : ℝ))).hasDerivAt)).differentiableAt

private theorem hasMixedDerivAt_zs_of_contDiff {u : ℝ → ℝ → ℂ} {ξ : ℂ}
    {f : ℝ → ℝ → Fin 2 → ℂ} {x t : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u x s) t)
    (hspec : ∀ s, SatisfiesSpectralVecAt u ξ (fun y ↦ f y s) x s)
    (hsm : ∀ i : Fin 2, ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ f p.1 p.2 i)) :
    ∀ i : Fin 2, HasDerivAt (fun y ↦ deriv (fun s ↦ f y s i) t)
      ((entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t *ᵥ f x t +
        zsSpatialMatrix u ξ x t *ᵥ
          vecTwo (deriv (fun s ↦ f x s 0) t) (deriv (fun s ↦ f x s 1) t)) i) x := by
  have hfd := fun i ↦ diff_t_cd (hsm i) x t
  have huS : HasDerivAt (fun s ↦ star (u x s)) (star (deriv (fun s ↦ u x s) t)) t :=
    hasDerivAt_star_comp hu.hasDerivAt
  have hUt : entrywiseDeriv (fun s ↦ zsSpatialMatrix u ξ x s) t =
      matrixTwo 0 (star (deriv (fun s ↦ u x s) t)) (deriv (fun s ↦ u x s) t) 0 := by
    rw [show (fun s ↦ zsSpatialMatrix u ξ x s) = _ from funext (zsSpatialMatrix_def u ξ x),
      entrywiseDeriv_matrixTwo, deriv_const, deriv_const, huS.deriv]
  have hpr : ∀ a b : ℝ, HasDerivAt (fun r : ℝ ↦ (a, r)) ((0 : ℝ), 1) b := fun a b ↦ by
    simpa [Prod.mk_add_mk] using
      (((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt (x := b)).const_add (a, (0 : ℝ))).hasDerivAt
  have hpl : ∀ a b : ℝ, HasDerivAt (fun r : ℝ ↦ (r, b)) ((1 : ℝ), 0) a := fun a b ↦ by
    simpa [Prod.mk_add_mk] using
      (((ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt (x := a)).const_add ((0 : ℝ), b)).hasDerivAt
  have hswap : ∀ {h : ℝ × ℝ → ℂ}, ContDiff ℝ (2 : ℕ) h →
      HasDerivAt (fun y ↦ deriv (fun s ↦ h (y, s)) t)
        (deriv (fun s ↦ deriv (fun y ↦ h (y, s)) x) t) x := fun {h} hh ↦ by
    have hd1 := hh.differentiable (by decide)
    have hd2 := (hh.fderiv_right (m := (1 : ℕ)) (by decide)).differentiable (by decide)
    have hxy : HasDerivAt (fun y ↦ deriv (fun s ↦ h (y, s)) t)
        (fderiv ℝ (fderiv ℝ h) (x, t) (1, 0) (0, 1)) x := by
      rw [show (fun y ↦ deriv (fun s ↦ h (y, s)) t) = fun y ↦ fderiv ℝ h (y, t) (0, 1) from
        funext fun y ↦ ((hd1 (y, t)).hasFDerivAt.comp_hasDerivAt t (hpr y t)).deriv]
      exact (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), 1)).hasFDerivAt.comp_hasDerivAt x
        ((hd2 (x, t)).hasFDerivAt.comp_hasDerivAt x (hpl x t))
    have hyx : HasDerivAt (fun s ↦ deriv (fun y ↦ h (y, s)) x)
        (fderiv ℝ (fderiv ℝ h) (x, t) (0, 1) (1, 0)) t := by
      rw [show (fun s ↦ deriv (fun y ↦ h (y, s)) x) = fun s ↦ fderiv ℝ h (x, s) (1, 0) from
        funext fun s ↦ ((hd1 (x, s)).hasFDerivAt.comp_hasDerivAt x (hpl x s)).deriv]
      exact (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), 0)).hasFDerivAt.comp_hasDerivAt t
        ((hd2 (x, t)).hasFDerivAt.comp_hasDerivAt t (hpr x t))
    rwa [hyx.deriv, ← (hh.contDiffAt (x := (x, t)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; rfl)).eq (1, 0) (0, 1)]
  intro i; have hs := hswap (hsm i)
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hs ⊢
  · rw [show (fun s ↦ deriv (fun y ↦ f y s 0) x) =
        fun s ↦ star (u x s) * f x s 1 - I * ξ * f x s 0 from funext fun s ↦ by
      linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.1,
      ((huS.fun_mul (hfd 1).hasDerivAt).fun_sub ((hfd 0).hasDerivAt.const_mul (I * ξ))).deriv] at hs
    convert hs using 1; rw [hUt, zsSpatialMatrix_def, ← eta_vecTwo (f x t)]
    simp only [matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one]; ring
  · rw [show (fun s ↦ deriv (fun y ↦ f y s 1) x) =
        fun s ↦ u x s * f x s 0 + I * ξ * f x s 1 from funext fun s ↦ by
      linear_combination ((satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hspec s)).2.2,
      ((hu.hasDerivAt.fun_mul (hfd 0).hasDerivAt).fun_add
        ((hfd 1).hasDerivAt.const_mul (I * ξ))).deriv] at hs
    convert hs using 1; rw [hUt, zsSpatialMatrix_def, ← eta_vecTwo (f x t)]
    simp only [matrixTwo_mulVec_vecTwo, Pi.add_apply, vecTwo_zero, vecTwo_one]; ring

private theorem contDiff_solitonPhiVec (S : SolitonParams) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (2 : ℕ) g) (ξ : ℂ) (i : Fin 2) :
    ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦ solitonPhiVec S g ξ q.1 q.2 i) := by
  have hEp : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦ (Real.exp (S.ν * q.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))
  have hEm : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦
      (S.c : ℂ) * (Real.exp (-S.ν * q.1 + 4 * S.zeta * S.ν * q.2 - g q.2) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).sub
        (hg.comp contDiff_snd))))
  have hD : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦ (solitonDenom S g q.1 q.2 : ℂ)) := by
    simpa only [solitonDenom_def, Complex.ofReal_add, Complex.ofReal_mul] using hEp.add hEm
  have hDInv : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦ (solitonDenom S g q.1 q.2 : ℂ)⁻¹) :=
    hD.inv fun q ↦ solitonDenom_ne_zero S g q.1 q.2
  have hexpC : ContDiff ℝ (2 : ℕ) Complex.exp := Complex.contDiff_exp (𝕜 := ℝ)
  have hphase : ∀ α : ℝ, ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦
      Complex.exp (I * (α : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (q.2 : ℂ))) := fun α ↦
    hexpC.comp (contDiff_const.sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
  have hexpX : ContDiff ℝ (2 : ℕ) (fun q : ℝ × ℝ ↦
      Complex.exp (-I * (solitonSpectralZ S.P.ρ ξ - ξ) * (q.1 : ℂ))) :=
    hexpC.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hcmul : ∀ (c : ℂ) {k : ℝ × ℝ → ℂ},
      ContDiff ℝ (2 : ℕ) k → ContDiff ℝ (2 : ℕ) (fun q ↦ c * k q) :=
    fun _ {_} hk ↦ contDiff_const.mul hk
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · rw [show (fun q : ℝ × ℝ ↦ solitonPhiVec S g ξ q.1 q.2 0) = _ from
      funext fun q ↦ by rw [solitonPhiVec_def, vecTwo_zero, div_eq_mul_inv]]
    exact (((hcmul _ hEp).add hEm).mul hDInv).mul hexpX
  · rw [show (fun q : ℝ × ℝ ↦ solitonPhiVec S g ξ q.1 q.2 1) = _ from
      funext fun q ↦ by rw [solitonPhiVec_def, vecTwo_one, div_eq_mul_inv]]
    exact ((hcmul _ (((hcmul _ (hphase S.P.αPlus)).mul hEp).add
      ((hphase S.P.αMinus).mul hEm))).mul hDInv).mul hexpX

/-- Counterexample refuting the literal statement of Lemma 1 (`main.tex:316–330`), which quantifies
over *any* functions $\phi_n$ satisfying Eq. (32) ($\partial_x \phi_n = G_n^T f$) without fixing the
integration constant via Eq. (33) or asymptotic boundary conditions. Instantiated on the genuine
$L^2(\mathbb{R})$ one-soliton solution of Example 1, Case (A) (`exampleSolitonParams` with
$\rho = 1$, $\nu = 4/5$, $\zeta = 3/5$, $c = 1$, $A_1 \equiv 1$, $\alpha_1 \equiv 1$, $g(t) = 2t$,
$\xi = 2\rho = 2 \in \Sigma$, $\xi_1 = 3/5 \in (-1, 1)$), satisfying all standing potential-class,
initial decay, NLS-with-source, Condition (A), and spectral hypotheses, shifting $\phi_1$ by $+1$
preserves Eq. (32) identically while violating both Eq. (33) and $(L(t) - \xi I)H = 0$ for
Eq. (34). -/
theorem lemma1_literal_counterexample :
    ∃ (P : BoundaryParams) (u : ℝ → ℝ → ℂ) (ξ : ℝ) (ξn : Fin 1 → ℝ → ℝ)
      (F G : Fin 1 → ℝ → ℝ → Fin 2 → ℂ) (A : Fin 1 → ℝ → ℂ) (f : ℝ → ℝ → Fin 2 → ℂ)
      (φ : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → ℂ),
      InPotentialClass P u ∧
      SatisfiesInitialDecay P (fun x ↦ u x 0) ∧
      ξ ∈ continuousSpectrum P.ρ ∧
      (∀ t : ℝ, 0 ≤ t → ξn 0 t ∈ Set.Ioo (-P.ρ) P.ρ) ∧
      (∀ x t : ℝ, 0 ≤ t → SatisfiesNLSWithSourceAt 1 u F G x t) ∧
      SatisfiesConditionA 1 u (fun n t ↦ (ξn n t : ℂ)) F G A ∧
      (∀ x t : ℝ, SatisfiesSpectralVecAt u (ξ : ℂ) (fun y ↦ f y t) x t) ∧
      (∀ (k : Fin 1 ⊕ Fin 1) (x t : ℝ),
        HasDerivAt (fun y ↦ φ k y t) (vecDot (extSourceVec G k x t) (f x t)) x) ∧
      (sigma3Pairing (extSourceVec G (Sum.inl 0) 0 0) (f 0 0) +
        I * ((ξ : ℂ) - (extEigenvalue ξn (Sum.inl 0) 0 : ℂ)) * φ (Sum.inl 0) 0 0 ≠ 0) ∧
      ¬ SatisfiesSpectralVecAt u (ξ : ℂ) (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ y 0) 0 0 := by
  let S : SolitonParams := exampleSolitonParams
  let A₁ : ℝ → ℂ := fun _ ↦ 1
  let α₁ : ℝ → ℂ := fun _ ↦ 1
  let g : ℝ → ℝ := solitonGA A₁
  let u : ℝ → ℝ → ℂ := solitonU S g
  let ξ : ℝ := 2 * S.P.ρ
  let ξn : Fin 1 → ℝ → ℝ := fun _ _ ↦ S.zeta
  let F : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonFA S A₁ α₁
  let G : Fin 1 → ℝ → ℝ → Fin 2 → ℂ := fun _ ↦ solitonGVecA S A₁ α₁
  let A : Fin 1 → ℝ → ℂ := fun _ ↦ A₁
  let f : ℝ → ℝ → Fin 2 → ℂ := solitonPhiVec S g (ξ : ℂ)
  let φ₀ : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → ℂ := fun k x t ↦
    (I / ((ξ : ℂ) - (S.zeta : ℂ))) * sigma3Pairing (extSourceVec G k x t) (f x t)
  let φ : (Fin 1 ⊕ Fin 1) → ℝ → ℝ → ℂ := fun k x t ↦
    match k with
    | Sum.inl 0 => φ₀ (Sum.inl 0) x t + 1
    | k => φ₀ k x t
  have hξ_mem : ξ ∈ continuousSpectrum S.P.ρ :=
    mem_continuousSpectrum_iff.mpr (Or.inr (by linarith [S.P.hρ]))
  have hg0 : g 0 = 0 := by
    rw [show g 0 = solitonGA A₁ 0 from rfl, solitonGA_def, intervalIntegral.integral_same]
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦
    (hasDerivAt_solitonGA continuous_const t).differentiableAt
  have hg_cd : ContDiff ℝ (2 : ℕ) g := by
    have hg_eq : g = fun t ↦ 2 * t := funext fun t ↦ by
      have hconst := is_const_of_deriv_eq_zero (f := fun τ ↦ g τ - 2 * τ)
        (fun τ ↦ (hg_diff τ).sub (differentiableAt_id.const_mul 2))
        (fun τ ↦ by
          have hd : HasDerivAt (fun s ↦ g s - 2 * s) 0 τ :=
            ((hasDerivAt_solitonGA (A₁ := A₁) continuous_const τ).fun_sub
              ((hasDerivAt_id τ).const_mul 2)).congr_deriv (by simp [A₁])
          exact hd.deriv) t 0
      change g t - 2 * t = g 0 - 2 * 0 at hconst
      linarith [hconst, hg0]
    rw [hg_eq]
    exact contDiff_const.mul contDiff_id
  have hξzeta : (ξ : ℂ) - (S.zeta : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [S.P.hρ, S.zeta_lt_rho]
  have hF : ∀ x t : ℝ, SatisfiesSpectralVecAt u (S.zeta : ℂ) (fun y ↦ F 0 y t) x t :=
    fun x t ↦ solitonFA_satisfiesSpectralVecAt S A₁ α₁ x t
  have hG : ∀ x t : ℝ, SatisfiesAdjointSpectralVecAt u (S.zeta : ℂ) (fun y ↦ G 0 y t) x t :=
    fun x t ↦ solitonGVecA_satisfiesAdjointSpectralVecAt S A₁ α₁ x t
  have hf : ∀ x t : ℝ, SatisfiesSpectralVecAt u (ξ : ℂ) (fun y ↦ f y t) x t := fun x t ↦
    solitonPhiVec_satisfiesSpectralVecAt_cont S g hξ_mem x t
  have hφ₀_spec : ∀ (k : Fin 1 ⊕ Fin 1) (x t : ℝ),
      HasDerivAt (fun y ↦ φ₀ k y t) (vecDot (extSourceVec G k x t) (f x t)) x ∧
        sigma3Pairing (extSourceVec G k x t) (f x t) +
          I * ((ξ : ℂ) - (extEigenvalue ξn k t : ℂ)) * φ₀ k x t = 0 := fun k x t ↦ by
    have hξk : (extEigenvalue ξn k t : ℂ) = (S.zeta : ℂ) := by
      cases k <;> simp [extEigenvalue, ξn]
    have hG_ext : SatisfiesAdjointSpectralVecAt u (S.zeta : ℂ)
        (fun y ↦ extSourceVec G k y t) x t := by
      have := satisfiesAdjointSpectralVecAt_extSourceVec u ξn G x t (fun n ↦ by
        fin_cases n; exact hG x t) k
      rwa [hξk] at this
    simpa only [φ₀, hξk] using hasDerivAt_phi_of_eq30 u hξzeta
      (fun y ↦ extSourceVec G k y t) (fun y ↦ f y t) x t hG_ext (hf x t)
  have hφ_deriv : ∀ (k : Fin 1 ⊕ Fin 1) (x t : ℝ),
      HasDerivAt (fun y ↦ φ k y t) (vecDot (extSourceVec G k x t) (f x t)) x := fun k x t ↦ by
    cases k with
    | inl n =>
      fin_cases n
      simpa [φ] using (hφ₀_spec (Sum.inl 0) x t).1.add_const (1 : ℂ)
    | inr n =>
      fin_cases n
      exact (hφ₀_spec (Sum.inr 0) x t).1
  refine ⟨S.P, u, ξ, ξn, F, G, A, f, φ, solitonU_inPotentialClass S g,
    solitonU0_satisfiesInitialDecay S g, hξ_mem,
    fun _ _ ↦ ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩,
    fun x t _ ↦ solitonCaseA_satisfiesNLSWithSourceAt S continuous_const x t one_ne_zero,
    solitonCaseA_satisfiesConditionA S continuous_const fun _ _ ↦ one_ne_zero,
    hf, hφ_deriv, ?_, ?_⟩
  · have h0 := (hφ₀_spec (Sum.inl 0) 0 0).2
    have hξ0 : (extEigenvalue ξn (Sum.inl 0) 0 : ℂ) = (S.zeta : ℂ) := by
      simp [extEigenvalue, ξn]
    have hval : sigma3Pairing (extSourceVec G (Sum.inl 0) 0 0) (f 0 0) +
        I * ((ξ : ℂ) - (extEigenvalue ξn (Sum.inl 0) 0 : ℂ)) * φ (Sum.inl 0) 0 0 =
        I * ((ξ : ℂ) - (S.zeta : ℂ)) := by
      change sigma3Pairing (extSourceVec G (Sum.inl 0) 0 0) (f 0 0) +
        I * ((ξ : ℂ) - (extEigenvalue ξn (Sum.inl 0) 0 : ℂ)) * (φ₀ (Sum.inl 0) 0 0 + 1) =
        I * ((ξ : ℂ) - (S.zeta : ℂ))
      rw [hξ0] at h0 ⊢; linear_combination h0
    rw [hval]
    exact mul_ne_zero I_ne_zero hξzeta
  · have hreg := solitonU_reg S 0 0 (hg_diff 0)
    have hft_x := hasMixedDerivAt_zs_of_contDiff hreg.1 (fun s ↦ hf 0 s)
      (fun i ↦ contDiff_solitonPhiVec S hg_cd (ξ : ℂ) i)
    have hH₀ : SatisfiesSpectralVecAt u (ξ : ℂ)
        (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ₀ y 0) 0 0 :=
      lemma1_laxEvolutionVec_satisfiesSpectralVecAt 1 u (ξ : ℂ) ξn F G f φ₀ 0 0
        hreg.1 hreg.2.1 hreg.2.2
        (solitonCaseA_satisfiesNLSWithSourceAt S continuous_const 0 0 one_ne_zero)
        (fun n ↦ by fin_cases n; exact hF 0 0) (hf 0 0) hft_x (fun k ↦ hφ₀_spec k 0 0)
    have hH_eq : (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ y 0) =
        fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ₀ y 0 + F 0 y 0 := funext fun y ↦ by
      simp only [laxEvolutionVec_def, Fintype.sum_sum_type, Fin.sum_univ_one, φ,
        extSourceVec_inl, extSourceVec_inr, add_smul, one_smul]
      abel
    intro hH
    have hH' := (satisfiesSpectralVecAt_iff _ _ _ _ _).mp hH
    have hH₀' := (satisfiesSpectralVecAt_iff _ _ _ _ _).mp hH₀
    have hF' := (satisfiesSpectralVecAt_iff _ _ _ _ _).mp (hF 0 0)
    have hd0 : deriv (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ y 0 0) 0 =
        deriv (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ₀ y 0 0) 0 +
          deriv (fun y ↦ F 0 y 0 0) 0 := by
      have hfun : (fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ y 0 0) =
          fun y ↦ laxEvolutionVec 1 u (ξ : ℂ) F f φ₀ y 0 0 + F 0 y 0 0 :=
        funext fun y ↦ by rw [congrFun (congrFun hH_eq y) 0]; rfl
      rw [hfun]
      exact ((hH₀'.1 0).hasDerivAt.add (hF'.1 0).hasDerivAt).deriv
    have h0 := hH'.2.1
    rw [hd0, congrFun (congrFun hH_eq 0) 0, congrFun (congrFun hH_eq 0) 1] at h0
    simp only [Pi.add_apply] at h0
    have hcontra : I * ((ξ : ℂ) - (S.zeta : ℂ)) * F 0 0 0 0 = 0 := by
      linear_combination h0 - hH₀'.2.1 - hF'.2.1
    have hF0_ne : F 0 0 0 0 ≠ 0 := by
      simp only [F, solitonFA_def, α₁, vecTwo_smul, vecTwo_zero, one_mul]
      exact mul_ne_zero (inv_ne_zero (solitonDenom_ne_zero S g 0 0))
        (mul_ne_zero (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
          S.zeta_sub_I_nu_ne_zero) S.rho_ne_zero) (Complex.exp_ne_zero _))
    exact mul_ne_zero (mul_ne_zero I_ne_zero hξzeta) hF0_ne hcontra

end
end

end Papers.arxiv_2301_04588
