module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Gomez Llorente, I. Gomez-Ojeda, J.
   Plata, "Decoherence reduction via continuous dynamical decoupling: Analytical study of the
   role of the noise spectrum", arXiv:2311.08508, https://arxiv.org/abs/2311.08508, DOI:
   https://doi.org/10.1103/PhysRevA.108.052412. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin-1 Angular Momentum Algebra and Rotating-Frame Transformations

This module formalizes the $F = 1$ Zeeman-multiplet angular momentum algebra and unitary frame
transformations used throughout Sections II–IV of Gomez Llorente, Gomez-Ojeda, and Plata,
*Decoherence reduction via continuous dynamical decoupling: Analytical study of the role of the
noise spectrum* (`arXiv:2311.08508`).

## Main definitions

* `Papers.arxiv_2311_08508.Spin1State`: the three Zeeman basis states $|1, m_F\rangle$ with
  $m_F \in \{+1, 0, -1\}$.
* `Papers.arxiv_2311_08508.spinJx`, `spinJy`, `spinJz` and `spinFx`, `spinFy`, `spinFz`:
  dimensionless and $\hbar$-scaled spin-1 angular momentum matrices.
* `Papers.arxiv_2311_08508.zeemanHamiltonian`, `cddLabHamiltonian`, `cddRwaHamiltonian`,
  `cddDressedHamiltonian`: the bare Zeeman Hamiltonian (Eq. (1)), driven CDD Hamiltonian
  (Eq. (22)), resonant RWA Hamiltonian (Eq. (24)), and dressed Hamiltonian (Eq. (26)).
* `Papers.arxiv_2311_08508.rotFrameZ`, `frameRotY`, `frameSwapXZ`: the unitary transformations
  $U_1(t) = e^{-i\omega_d t F_z/\hbar}$ (Eq. (23)), $U_2 = e^{-i(\pi/2)F_y/\hbar}$ (Eq. (25)),
  and the $\pi$-rotation $U_{xz}$ about $(e_x + e_z)/\sqrt{2}$.

## Main results

* Canonical angular momentum commutation relations, Hermiticity, and Casimir identity
  $F_x^2 + F_y^2 + F_z^2 = 2\hbar^2 I$.
* Exact closed-form evaluation and unitarity of `rotFrameZ`, `frameRotY`, and `frameSwapXZ`.
* Exact rotating-frame Hamiltonian identity under `rotFrameZ` (isolating the RWA term and the
  counter-rotating $2\omega_d t$ remainder) and Schrödinger-equation covariance in
  `EuclideanSpace ℂ Spin1State`.
* Exact conjugation under `frameRotY`: $U_2^\dagger (\delta\omega_0 F_z + \Omega_d F_x) U_2 =
  \Omega_d F_z - \delta\omega_0 F_x$, together with a counterexample showing that Eq. (26) in the
  source carries a sign flip on the noise term under $U_2$ (whereas `frameSwapXZ` realizes the
  exact positive sign).
-/

public section

noncomputable section

open Complex Matrix Real

namespace Papers.arxiv_2311_08508

/-- The three magnetic sublevels $m_F \in \{+1, 0, -1\}$ of the $F = 1$ ground-state hyperfine
Zeeman multiplet of $^{87}\mathrm{Rb}$. -/
inductive Spin1State : Type
  | plus
  | zero
  | minus
  deriving DecidableEq, Repr

namespace Spin1State

/-- Equivalence between `Spin1State` and `Fin 3`, ordered $(+1, 0, -1)$. -/
def equivFin3 : Spin1State ≃ Fin 3 where
  toFun
    | plus => 0
    | zero => 1
    | minus => 2
  invFun
    | ⟨0, _⟩ => plus
    | ⟨1, _⟩ => zero
    | ⟨2, _⟩ => minus
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype Spin1State := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Magnetic quantum number $m_F \in \{1, 0, -1\}$ of a Zeeman sublevel. -/
def mF : Spin1State → ℝ
  | plus => 1
  | zero => 0
  | minus => -1

/-- The magnetic quantum number of $|1, +1\rangle$ is $1$. -/
@[simp] theorem mF_plus : mF plus = 1 := by unfold mF; rfl

/-- The magnetic quantum number of $|1, 0\rangle$ is $0$. -/
@[simp] theorem mF_zero : mF zero = 0 := by unfold mF; rfl

/-- The magnetic quantum number of $|1, -1\rangle$ is $-1$. -/
@[simp] theorem mF_minus : mF minus = -1 := by unfold mF; rfl

/-- Sum over `Spin1State` expanded explicitly over `plus`, `zero`, and `minus`. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : Spin1State → M) :
    ∑ s : Spin1State, f s = f plus + f zero + f minus := by
  rw [Fintype.sum_equiv equivFin3 _ (fun i => f (equivFin3.symm i)) (fun s => by simp)]
  simp [Fin.sum_univ_three, equivFin3, add_assoc]

end Spin1State

/-- Dimensionless spin-1 operator $J_z = F_z / \hbar = \mathrm{diag}(1, 0, -1)$. -/
def spinJz : Matrix Spin1State Spin1State ℂ :=
  Matrix.diagonal fun s => (s.mF : ℂ)

/-- Dimensionless spin-1 operator $J_x = F_x / \hbar$. -/
def spinJx : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | .plus, .zero | .zero, .plus | .zero, .minus | .minus, .zero =>
        ((Real.sqrt 2 : ℂ)⁻¹)
    | _, _ => 0

/-- Dimensionless spin-1 operator $J_y = F_y / \hbar$. -/
def spinJy : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | .plus, .zero | .zero, .minus => -Complex.I * (Real.sqrt 2 : ℂ)⁻¹
    | .zero, .plus | .minus, .zero => Complex.I * (Real.sqrt 2 : ℂ)⁻¹
    | _, _ => 0

/-- Spin-1 angular momentum operator $F_z = \hbar J_z$. -/
def spinFz (ℏ : ℝ) : Matrix Spin1State Spin1State ℂ := (ℏ : ℂ) • spinJz

/-- Spin-1 angular momentum operator $F_x = \hbar J_x$. -/
def spinFx (ℏ : ℝ) : Matrix Spin1State Spin1State ℂ := (ℏ : ℂ) • spinJx

/-- Spin-1 angular momentum operator $F_y = \hbar J_y$. -/
def spinFy (ℏ : ℝ) : Matrix Spin1State Spin1State ℂ := (ℏ : ℂ) • spinJy

/-- Matrix entry formula for $J_z$. -/
@[simp] theorem spinJz_apply (i j : Spin1State) :
    spinJz i j = if i = j then (i.mF : ℂ) else 0 := by
  simp [spinJz, Matrix.diagonal]

/-- Matrix entry formula for $J_x$. -/
theorem spinJx_apply (i j : Spin1State) :
    spinJx i j = match i, j with
      | .plus, .zero | .zero, .plus | .zero, .minus | .minus, .zero =>
          (Real.sqrt 2 : ℂ)⁻¹
      | _, _ => 0 := by
  unfold spinJx; rfl

/-- Matrix entry formula for $J_y$. -/
theorem spinJy_apply (i j : Spin1State) :
    spinJy i j = match i, j with
      | .plus, .zero | .zero, .minus => -Complex.I * (Real.sqrt 2 : ℂ)⁻¹
      | .zero, .plus | .minus, .zero => Complex.I * (Real.sqrt 2 : ℂ)⁻¹
      | _, _ => 0 := by
  unfold spinJy; rfl

/-- Matrix entry formula for $F_z = \hbar J_z$. -/
theorem spinFz_apply (ℏ : ℝ) (i j : Spin1State) :
    spinFz ℏ i j = (ℏ : ℂ) * spinJz i j := by
  unfold spinFz; rfl

/-- Matrix entry formula for $F_x = \hbar J_x$. -/
theorem spinFx_apply (ℏ : ℝ) (i j : Spin1State) :
    spinFx ℏ i j = (ℏ : ℂ) * spinJx i j := by
  unfold spinFx; rfl

/-- Matrix entry formula for $F_y = \hbar J_y$. -/
theorem spinFy_apply (ℏ : ℝ) (i j : Spin1State) :
    spinFy ℏ i j = (ℏ : ℂ) * spinJy i j := by
  unfold spinFy; rfl

/-- Scalar-multiple characterization $F_z = \hbar J_z$. -/
theorem spinFz_eq_smul (ℏ : ℝ) : spinFz ℏ = (ℏ : ℂ) • spinJz := by unfold spinFz; rfl

/-- Scalar-multiple characterization $F_x = \hbar J_x$. -/
theorem spinFx_eq_smul (ℏ : ℝ) : spinFx ℏ = (ℏ : ℂ) • spinJx := by unfold spinFx; rfl

/-- Scalar-multiple characterization $F_y = \hbar J_y$. -/
theorem spinFy_eq_smul (ℏ : ℝ) : spinFy ℏ = (ℏ : ℂ) • spinJy := by unfold spinFy; rfl

private theorem ofReal_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, ofReal_sqrt_two_sq]

/-- Coordinatewise characterization of `HasDerivAt` in `EuclideanSpace ℂ Spin1State`. -/
theorem hasDerivAt_euclideanSpace_iff {f : ℝ → EuclideanSpace ℂ Spin1State}
    {f' : EuclideanSpace ℂ Spin1State} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Spin1State, HasDerivAt (fun s => (f s).ofLp i) (f'.ofLp i) t := by
  let fwd : EuclideanSpace ℂ Spin1State →L[ℝ] (Spin1State → ℂ) :=
    (EuclideanSpace.equiv Spin1State ℂ).toContinuousLinearMap.restrictScalars ℝ
  let bwd : (Spin1State → ℂ) →L[ℝ] EuclideanSpace ℂ Spin1State :=
    (EuclideanSpace.equiv Spin1State ℂ).symm.toContinuousLinearMap.restrictScalars ℝ
  constructor
  · intro hf i
    have hpi : HasDerivAt (fun s => fwd (f s)) (fwd f') t :=
      fwd.hasFDerivAt.comp_hasDerivAt t hf
    exact (hasDerivAt_pi.mp hpi) i
  · intro h
    have hpi : HasDerivAt (fun s => fwd (f s)) (fwd f') t := hasDerivAt_pi.mpr h
    have hback := bwd.hasFDerivAt.comp_hasDerivAt t hpi
    have hfun : (fun s => bwd (fwd (f s))) = f :=
      funext fun s => (EuclideanSpace.equiv Spin1State ℂ).symm_apply_apply (f s)
    have hpt : bwd (fwd f') = f' :=
      (EuclideanSpace.equiv Spin1State ℂ).symm_apply_apply f'
    simpa only [Function.comp_def, hfun, hpt] using hback

/-- $J_z$ is Hermitian. -/
theorem isHermitian_spinJz : spinJz.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply]

/-- $J_x$ is Hermitian. -/
theorem isHermitian_spinJx : spinJx.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, spinJx]

/-- $J_y$ is Hermitian. -/
theorem isHermitian_spinJy : spinJy.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [Matrix.conjTranspose_apply, spinJy]

/-- $F_z$ is Hermitian for any real $\hbar$. -/
theorem isHermitian_spinFz (ℏ : ℝ) : (spinFz ℏ).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [spinFz, Matrix.conjTranspose_apply]

/-- $F_x$ is Hermitian for any real $\hbar$. -/
theorem isHermitian_spinFx (ℏ : ℝ) : (spinFx ℏ).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [spinFx, spinJx, Matrix.conjTranspose_apply]

/-- $F_y$ is Hermitian for any real $\hbar$. -/
theorem isHermitian_spinFy (ℏ : ℝ) : (spinFy ℏ).IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [spinFy, spinJy, Matrix.conjTranspose_apply]

/-- Canonical commutation relation $[J_x, J_y] = i J_z$. -/
theorem comm_spinJx_spinJy : spinJx * spinJy - spinJy * spinJx = Complex.I • spinJz := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Spin1State.sum_univ,
      spinJx, spinJy, spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, smul_eq_mul] <;>
    ring_nf <;> norm_num [ofReal_sqrt_two_sq] <;> ring

/-- Canonical commutation relation $[J_y, J_z] = i J_x$. -/
theorem comm_spinJy_spinJz : spinJy * spinJz - spinJz * spinJy = Complex.I • spinJx := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Spin1State.sum_univ, spinJx, spinJy, spinJz]

/-- Canonical commutation relation $[J_z, J_x] = i J_y$. -/
theorem comm_spinJz_spinJx : spinJz * spinJx - spinJx * spinJz = Complex.I • spinJy := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Spin1State.sum_univ,
      spinJx, spinJy, spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Canonical commutation relation $[F_x, F_y] = i\hbar F_z$. -/
theorem comm_spinFx_spinFy (ℏ : ℝ) :
    spinFx ℏ * spinFy ℏ - spinFy ℏ * spinFx ℏ = (Complex.I * ℏ) • spinFz ℏ := by
  simp only [spinFx, spinFy, spinFz, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    comm_spinJx_spinJy, smul_smul]
  congr 1; ring

/-- Canonical commutation relation $[F_y, F_z] = i\hbar F_x$. -/
theorem comm_spinFy_spinFz (ℏ : ℝ) :
    spinFy ℏ * spinFz ℏ - spinFz ℏ * spinFy ℏ = (Complex.I * ℏ) • spinFx ℏ := by
  simp only [spinFx, spinFy, spinFz, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    comm_spinJy_spinJz, smul_smul]
  congr 1; ring

/-- Canonical commutation relation $[F_z, F_x] = i\hbar F_y$. -/
theorem comm_spinFz_spinFx (ℏ : ℝ) :
    spinFz ℏ * spinFx ℏ - spinFx ℏ * spinFz ℏ = (Complex.I * ℏ) • spinFy ℏ := by
  simp only [spinFx, spinFy, spinFz, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    comm_spinJz_spinJx, smul_smul]
  congr 1; ring

/-- Explicit matrix entries of $J_x^2$. -/
theorem spinJx_sq_apply (i j : Spin1State) :
    (spinJx ^ 2) i j = match i, j with
      | .plus, .plus | .plus, .minus | .minus, .plus | .minus, .minus => (2 : ℂ)⁻¹
      | .zero, .zero => 1
      | _, _ => 0 := by
  rw [sq]
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Spin1State.sum_univ, spinJx, inv_sqrt_two_mul_self]
  norm_num

/-- Explicit matrix entries of $J_z^2$. -/
theorem spinJz_sq_apply (i j : Spin1State) :
    (spinJz ^ 2) i j = match i, j with
      | .plus, .plus | .minus, .minus => 1
      | _, _ => 0 := by
  rw [sq]
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Spin1State.sum_univ, spinJz]

/-- Spin-1 Casimir identity $J_x^2 + J_y^2 + J_z^2 = 2 I$. -/
theorem casimir_spinJ :
    spinJx ^ 2 + spinJy ^ 2 + spinJz ^ 2 = (2 : ℂ) • (1 : Matrix Spin1State Spin1State ℂ) := by
  ext i j
  rw [sq, sq, sq]
  cases i <;> cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Spin1State.sum_univ, spinJx, spinJy, spinJz, Matrix.of_apply, Matrix.diagonal_apply,
      Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte,
      smul_eq_mul] <;>
    ring_nf <;> norm_num [Complex.I_sq, ofReal_sqrt_two_sq]

/-- Spin-1 Casimir identity $F_x^2 + F_y^2 + F_z^2 = 2\hbar^2 I$. -/
theorem casimir_spinF (ℏ : ℝ) :
    spinFx ℏ ^ 2 + spinFy ℏ ^ 2 + spinFz ℏ ^ 2 =
      (2 * (ℏ : ℂ) ^ 2) • (1 : Matrix Spin1State Spin1State ℂ) := by
  simp only [spinFx, spinFy, spinFz, smul_pow, ← smul_add, casimir_spinJ, smul_smul]
  congr 1; ring

/-- Diagonalizing unitary matrix $V_y$ satisfying $V_y J_z V_y^\dagger = J_y$. -/
private def diagUy : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | .plus, .plus | .plus, .minus => (2 : ℂ)⁻¹
    | .plus, .zero | .minus, .zero => (Real.sqrt 2 : ℂ)⁻¹
    | .zero, .plus => Complex.I * (Real.sqrt 2 : ℂ)⁻¹
    | .zero, .zero => 0
    | .zero, .minus => -Complex.I * (Real.sqrt 2 : ℂ)⁻¹
    | .minus, .plus | .minus, .minus => -(2 : ℂ)⁻¹

private theorem diagUy_mul_conjTranspose : diagUy * diagUyᴴ = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Spin1State.sum_univ, diagUy, Matrix.of_apply, reduceCtorEq, ↓reduceIte,
      Complex.star_def, map_neg, map_mul, map_inv₀, map_zero, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [Complex.I_sq, ofReal_sqrt_two_sq]

private theorem conjTranspose_diagUy_mul : diagUyᴴ * diagUy = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Spin1State.sum_univ, diagUy, Matrix.of_apply, reduceCtorEq, ↓reduceIte,
      Complex.star_def, map_neg, map_mul, map_inv₀, map_zero, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [Complex.I_sq, ofReal_sqrt_two_sq]

private theorem isUnit_diagUy : IsUnit diagUy :=
  ⟨⟨diagUy, diagUyᴴ, diagUy_mul_conjTranspose, conjTranspose_diagUy_mul⟩, rfl⟩

private theorem diagUy_inv : diagUy⁻¹ = diagUyᴴ :=
  Matrix.inv_eq_right_inv diagUy_mul_conjTranspose

private theorem diagUy_conj_spinJz : diagUy * spinJz * diagUyᴴ = spinJy := by
  ext i j
  cases i <;> cases j <;>
    (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Spin1State.sum_univ, diagUy,
      spinJz, spinJy, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def,
      map_neg, map_mul, map_inv₀, map_zero, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg];
     ring)

/-- Matrix exponential of any diagonal complex matrix on `Spin1State`. -/
theorem exp_diagonal_spin1 (v : Spin1State → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal fun s => Complex.exp (v s) := by
  rw [Matrix.exp_diagonal]
  have hpi : NormedSpace.exp v = fun s => Complex.exp (v s) := by
    have hsum : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹ : ℚ) • v ^ n)
        (fun s => Complex.exp (v s)) := by
      rw [Pi.hasSum]
      intro s
      have hs : HasSum (fun n : ℕ => (v s) ^ n / (n.factorial : ℂ)) (Complex.exp (v s)) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.expSeries_div_hasSum_exp (v s)
      refine hs.congr_fun fun n => ?_
      simp [Pi.smul_apply, Pi.pow_apply, Rat.smul_def, div_eq_inv_mul]
    rw [NormedSpace.exp_eq_tsum_rat]
    exact hsum.tsum_eq
  rw [hpi]

/-- Matrix exponential of $c J_z$: $\exp(c J_z) = \mathrm{diag}(e^c, 1, e^{-c})$. -/
theorem exp_smul_spinJz (c : ℂ) :
    NormedSpace.exp (c • spinJz) =
      Matrix.diagonal fun s : Spin1State => Complex.exp (c * s.mF) := by
  have hdiag : c • spinJz = Matrix.diagonal fun s : Spin1State => c * (s.mF : ℂ) := by
    ext i j
    cases i <;> cases j <;> simp [spinJz]
  rw [hdiag, exp_diagonal_spin1]

/-- Matrix exponential of $c J_y$ via unitary diagonalization $J_y = V_y J_z V_y^\dagger$. -/
private theorem exp_smul_spinJy_eq (c : ℂ) :
    NormedSpace.exp (c • spinJy) =
      diagUy * (Matrix.diagonal fun s : Spin1State => Complex.exp (c * s.mF)) * diagUyᴴ := by
  have hconj : c • spinJy = diagUy * (c • spinJz) * diagUy⁻¹ := by
    rw [diagUy_inv, Matrix.mul_smul, Matrix.smul_mul, diagUy_conj_spinJz]
  rw [hconj, Matrix.exp_conj _ _ isUnit_diagUy, diagUy_inv, exp_smul_spinJz]

/-- Rotating-frame unitary transformation $U_1(t) = e^{-i\omega t F_z / \hbar}$ (Eqs. (2) and (23)
of `arXiv:2311.08508`, where $F_z/\hbar = J_z$). -/
def rotFrameZ (ω t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • spinJz)

/-- Explicit diagonal form of `rotFrameZ`. -/
theorem rotFrameZ_eq_diagonal (ω t : ℝ) :
    rotFrameZ ω t =
      Matrix.diagonal fun s : Spin1State =>
        Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ) * (s.mF : ℂ))) := by
  unfold rotFrameZ
  rw [exp_smul_spinJz]
  congr 1; funext s; congr 1; ring

/-- `rotFrameZ ω t` is unitary. -/
theorem rotFrameZ_mem_unitaryGroup (ω t : ℝ) :
    rotFrameZ ω t ∈ Matrix.unitaryGroup Spin1State ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, rotFrameZ_eq_diagonal]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Spin1State.sum_univ, ← Complex.exp_conj, ← Complex.exp_add]

/-- Entrywise time derivative $\dot{U}_1(t) = -i\omega J_z U_1(t)$ of `rotFrameZ`. -/
theorem hasDerivAt_rotFrameZ_entry (ω t : ℝ) (i j : Spin1State) :
    HasDerivAt (fun s : ℝ => rotFrameZ ω s i j)
      (((-(Complex.I * (ω : ℂ))) • (spinJz * rotFrameZ ω t)) i j) t := by
  have hfun : (fun s : ℝ => rotFrameZ ω s i j) =
      fun s : ℝ => if i = j then
        Complex.exp (-(Complex.I * (ω : ℂ) * (i.mF : ℂ)) * (s : ℂ)) else 0 := by
    funext s
    rw [rotFrameZ_eq_diagonal]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]; congr 1; ring
    · simp only [Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte]
  rw [hfun]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.mul_apply, Spin1State.sum_univ,
      rotFrameZ_eq_diagonal, spinJz_apply]
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    have hderiv : HasDerivAt
        (fun s : ℝ => Complex.exp (-(Complex.I * (ω : ℂ) * (i.mF : ℂ)) * (s : ℂ)))
        (Complex.exp (-(Complex.I * (ω : ℂ) * (i.mF : ℂ)) * (t : ℂ)) *
          (-(Complex.I * (ω : ℂ) * (i.mF : ℂ)) * 1)) t :=
      (hofReal.const_mul _).cexp
    convert hderiv using 1
    cases i <;> simp <;> ring_nf
  · simp only [hij, ↓reduceIte]
    have hzero : (((-(Complex.I * (ω : ℂ))) • (spinJz * rotFrameZ ω t)) i j) = 0 := by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Spin1State.sum_univ,
        rotFrameZ_eq_diagonal, spinJz_apply]
      cases i <;> cases j <;> simp_all
    rw [hzero]
    exact hasDerivAt_const t (0 : ℂ)

/-- Conjugate action of `rotFrameZ` on $J_z$: $U_1(t)^\dagger J_z U_1(t) = J_z$. -/
theorem rotFrameZ_conj_spinJz (ω t : ℝ) :
    (rotFrameZ ω t)ᴴ * spinJz * rotFrameZ ω t = spinJz := by
  rw [rotFrameZ_eq_diagonal]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Spin1State.sum_univ, spinJz, ← Complex.exp_conj, ← Complex.exp_add]

/-- Conjugate action of `rotFrameZ` on $J_x$:
$U_1(t)^\dagger J_x U_1(t) = \cos(\omega t) J_x - \sin(\omega t) J_y$. -/
theorem rotFrameZ_conj_spinJx (ω t : ℝ) :
    (rotFrameZ ω t)ᴴ * spinJx * rotFrameZ ω t =
      (Real.cos (ω * t) : ℂ) • spinJx - (Real.sin (ω * t) : ℂ) • spinJy := by
  have heplus : Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      (Real.cos (ω * t) : ℂ) + (Real.sin (ω * t) : ℂ) * Complex.I := by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have heminus : Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) =
      (Real.cos (ω * t) : ℂ) - (Real.sin (ω * t) : ℂ) * Complex.I := by
    rw [show -(Complex.I * (ω : ℂ) * (t : ℂ)) = ((-(ω * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [rotFrameZ_eq_diagonal]
  ext i j
  cases i <;> cases j <;>
    (simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Spin1State.sum_univ, Spin1State.mF_plus, Spin1State.mF_zero,
      Spin1State.mF_minus, spinJx, spinJy, Matrix.of_apply, reduceCtorEq, ↓reduceIte,
      Complex.star_def, smul_eq_mul, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_neg,
      mul_zero, zero_mul, mul_one, mul_neg, neg_neg, neg_zero, Complex.exp_zero, map_zero,
      map_one, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      heplus, heminus];
     ring)

/-- The bare Zeeman Hamiltonian $H = [\omega_0 + \delta\omega_0(t)] F_z$ (Eq. (1) of
`arXiv:2311.08508`). -/
def zeemanHamiltonian (ℏ ω₀ : ℝ) (δω : ℝ → ℝ) (t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  ((ω₀ + δω t : ℝ) : ℂ) • spinFz ℏ

/-- The laboratory-frame CDD Hamiltonian
$H(t) = [\omega_0 + \delta\omega_0(t)] F_z + 2\Omega_d \cos(\omega_d t) F_x$
(Eq. (22) / `eq:HamiltonianCDD` of `arXiv:2311.08508`). -/
def cddLabHamiltonian (ℏ ω₀ Ωd ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) :
    Matrix Spin1State Spin1State ℂ :=
  ((ω₀ + δω t : ℝ) : ℂ) • spinFz ℏ + ((2 * Ωd * Real.cos (ωd * t) : ℝ) : ℂ) • spinFx ℏ

/-- The resonant RWA Hamiltonian in the first rotating frame
$H_{\mathrm{RWA}}(t) = \delta\omega_0(t) F_z + \Omega_d F_x$
(Eq. (24) of `arXiv:2311.08508`). -/
def cddRwaHamiltonian (ℏ Ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  ((δω t : ℝ) : ℂ) • spinFz ℏ + (Ωd : ℂ) • spinFx ℏ

/-- The dressed-state Hamiltonian written in Eq. (26) (`eq:RotatedHamiltCDD`) of
`arXiv:2311.08508`, $H = \Omega_d F_z + \delta\omega_0(t) F_x$. -/
def cddDressedHamiltonian (ℏ Ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) : Matrix Spin1State Spin1State ℂ :=
  (Ωd : ℂ) • spinFz ℏ + ((δω t : ℝ) : ℂ) • spinFx ℏ

/-- The exact rotating-frame Hamiltonian $U_1^\dagger H U_1 - i\hbar U_1^\dagger \dot{U}_1$
computed from Eq. (22) under $U_1(t) = e^{-i\omega_d t F_z/\hbar}$ (Eq. (23)): at resonance
$\omega_d = \omega_0$ it splits identically into the RWA Hamiltonian Eq. (24) plus the
counter-rotating $2\omega_d t$ term. -/
theorem cddLabHamiltonian_rotFrameZ (ℏ ω₀ Ωd ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) :
    (rotFrameZ ωd t)ᴴ * cddLabHamiltonian ℏ ω₀ Ωd ωd δω t * rotFrameZ ωd t -
      (ωd : ℂ) • spinFz ℏ =
      ((ω₀ - ωd + δω t : ℝ) : ℂ) • spinFz ℏ + (Ωd : ℂ) • spinFx ℏ +
        ((Ωd * Real.cos (2 * ωd * t) : ℝ) : ℂ) • spinFx ℏ -
        ((Ωd * Real.sin (2 * ωd * t) : ℝ) : ℂ) • spinFy ℏ := by
  have hcos : 2 * Real.cos (ωd * t) * Real.cos (ωd * t) = 1 + Real.cos (2 * ωd * t) := by
    have h2 : Real.cos (2 * (ωd * t)) = 2 * Real.cos (ωd * t) ^ 2 - 1 := Real.cos_two_mul _
    rw [show 2 * ωd * t = 2 * (ωd * t) by ring, h2]; ring
  have hsin : 2 * Real.cos (ωd * t) * Real.sin (ωd * t) = Real.sin (2 * ωd * t) := by
    rw [show 2 * ωd * t = 2 * (ωd * t) by ring, Real.sin_two_mul]; ring
  simp only [cddLabHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    spinFz, spinFx, spinFy]
  rw [rotFrameZ_conj_spinJz, rotFrameZ_conj_spinJx]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcosC : ((2 * Real.cos (ωd * t) * Real.cos (ωd * t) : ℝ) : ℂ) =
      ((1 + Real.cos (2 * ωd * t) : ℝ) : ℂ) := by rw [hcos]
  have hsinC : ((2 * Real.cos (ωd * t) * Real.sin (ωd * t) : ℝ) : ℂ) =
      ((Real.sin (2 * ωd * t) : ℝ) : ℂ) := by rw [hsin]
  push_cast at hcosC hsinC ⊢
  linear_combination
    (Ωd : ℂ) * (ℏ : ℂ) * spinJx i j * hcosC -
    (Ωd : ℂ) * (ℏ : ℂ) * spinJy i j * hsinC

/-- Specialization of `cddLabHamiltonian_rotFrameZ` to exact resonance $\omega_d = \omega_0$,
matching Eq. (24) up to the counter-rotating $2\omega_0 t$ terms dropped in the RWA. -/
theorem cddLabHamiltonian_rotFrameZ_resonant (ℏ ω₀ Ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) :
    (rotFrameZ ω₀ t)ᴴ * cddLabHamiltonian ℏ ω₀ Ωd ω₀ δω t * rotFrameZ ω₀ t -
      (ω₀ : ℂ) • spinFz ℏ =
      cddRwaHamiltonian ℏ Ωd δω t +
        ((Ωd * Real.cos (2 * ω₀ * t) : ℝ) : ℂ) • spinFx ℏ -
        ((Ωd * Real.sin (2 * ω₀ * t) : ℝ) : ℂ) • spinFy ℏ := by
  rw [cddLabHamiltonian_rotFrameZ]
  simp [cddRwaHamiltonian]

/-- Schrödinger-equation covariance in the rotating frame `rotFrameZ`: if $\psi_{\mathrm{lab}}(t)$
solves $i\hbar \dot{\psi}_{\mathrm{lab}} = H(t)\psi_{\mathrm{lab}}$, then
$\psi_{\mathrm{rot}}(t) = U_1(t)^\dagger \psi_{\mathrm{lab}}(t)$ solves
$i\hbar \dot{\psi}_{\mathrm{rot}} = (U_1^\dagger H U_1 - \omega F_z) \psi_{\mathrm{rot}}$. -/
theorem hasDerivAt_rotFrameZ_schrodinger (ℏ ω : ℝ) (H : ℝ → Matrix Spin1State Spin1State ℂ)
    (ψ : ℝ → EuclideanSpace ℂ Spin1State) (t : ℝ)
    (hψ : HasDerivAt ψ
      ((-(Complex.I / (ℏ : ℂ))) •
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (H t) (ψ t)) t)
    (hℏ : ℏ ≠ 0) :
    HasDerivAt
      (fun s => Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω s)ᴴ (ψ s))
      ((-(Complex.I / (ℏ : ℂ))) •
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          ((rotFrameZ ω t)ᴴ * H t * rotFrameZ ω t - (ω : ℂ) • spinFz ℏ)
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω t)ᴴ (ψ t))) t := by
  rw [hasDerivAt_euclideanSpace_iff] at hψ ⊢
  intro i
  have hcoord : ∀ s,
      (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω s)ᴴ (ψ s)).ofLp i =
        Complex.exp (Complex.I * (ω : ℂ) * (i.mF : ℂ) * (s : ℂ)) * (ψ s).ofLp i := by
    intro s
    rw [Matrix.toEuclideanCLM_apply_apply, rotFrameZ_eq_diagonal, Matrix.diagonal_conjTranspose]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    congr 2; ring
  simp_rw [hcoord]
  have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hexp : HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (i.mF : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (ω : ℂ) * (i.mF : ℂ) * (t : ℂ)) *
        (Complex.I * (ω : ℂ) * (i.mF : ℂ) * 1)) t :=
    (hofReal.const_mul _).cexp
  have hprod := hexp.mul (hψ i)
  convert hprod using 1
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hU : (rotFrameZ ω t) * (rotFrameZ ω t)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (rotFrameZ_mem_unitaryGroup ω t)
  have hmul :
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          ((rotFrameZ ω t)ᴴ * H t * rotFrameZ ω t)
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω t)ᴴ (ψ t)) =
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) ((rotFrameZ ω t)ᴴ * H t) (ψ t) := by
    have hcomp :
        (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
            ((rotFrameZ ω t)ᴴ * H t * rotFrameZ ω t))
          ((Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω t)ᴴ) (ψ t)) =
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
            (((rotFrameZ ω t)ᴴ * H t * rotFrameZ ω t) * (rotFrameZ ω t)ᴴ)) (ψ t) := by
      exact (congrArg (fun f => f (ψ t))
        (map_mul (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ))
          ((rotFrameZ ω t)ᴴ * H t * rotFrameZ ω t) (rotFrameZ ω t)ᴴ)).symm
    rw [hcomp, Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hmul]
  rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply,
    Matrix.toEuclideanCLM_apply_apply]
  have hrow1 :
      ∑ j : Spin1State, ((rotFrameZ ω t)ᴴ * H t) i j * (ψ t).ofLp j =
        Complex.exp (Complex.I * (ω : ℂ) * (i.mF : ℂ) * (t : ℂ)) *
          ∑ j : Spin1State, H t i j * (ψ t).ofLp j := by
    have hmat : (((rotFrameZ ω t)ᴴ * H t) *ᵥ (ψ t).ofLp) i =
        ((rotFrameZ ω t)ᴴ *ᵥ (H t *ᵥ (ψ t).ofLp)) i := by
      rw [Matrix.mulVec_mulVec]
    change (((rotFrameZ ω t)ᴴ * H t) *ᵥ (ψ t).ofLp) i = _
    rw [hmat, rotFrameZ_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
    simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Matrix.mulVec, dotProduct]
    congr 2; ring
  have hrow2 :
      ∑ j : Spin1State, ((ω : ℂ) • spinFz ℏ) i j *
          (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω t)ᴴ (ψ t)).ofLp j =
        (ω : ℂ) * (ℏ : ℂ) * (i.mF : ℂ) *
          (Complex.exp (Complex.I * (ω : ℂ) * (i.mF : ℂ) * (t : ℂ)) * (ψ t).ofLp i) := by
    change (((ω : ℂ) • spinFz ℏ) *ᵥ
      (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (rotFrameZ ω t)ᴴ (ψ t)).ofLp) i = _
    rw [spinFz, smul_smul, spinJz, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
      smul_eq_mul, hcoord t]
    ring
  rw [hrow1, hrow2, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply]
  field_simp [hℏC]
  ring_nf

/-- The second unitary transformation $U_2 = e^{-i(\pi/2)F_y/\hbar}$ (Eq. (25) / `eq:U2` of
`arXiv:2311.08508`). -/
def frameRotY : Matrix Spin1State Spin1State ℂ :=
  NormedSpace.exp (-(Complex.I * ((Real.pi : ℂ) / 2)) • spinJy)

/-- Explicit real-orthogonal matrix entries of $U_2 = e^{-i(\pi/2)F_y/\hbar}$. -/
theorem frameRotY_eq :
    frameRotY = Matrix.of fun i j : Spin1State =>
      match i, j with
      | .plus, .plus | .plus, .minus | .minus, .plus | .minus, .minus => (2 : ℂ)⁻¹
      | .plus, .zero | .zero, .minus => -((Real.sqrt 2 : ℂ)⁻¹)
      | .zero, .plus | .minus, .zero => (Real.sqrt 2 : ℂ)⁻¹
      | .zero, .zero => 0 := by
  unfold frameRotY
  rw [exp_smul_spinJy_eq]
  have h1 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 2)) = -((Real.pi : ℂ) / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  have h2 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Spin1State.sum_univ, diagUy, Matrix.of_apply, Spin1State.mF_plus, Spin1State.mF_zero,
      Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def, map_neg, map_mul,
      map_inv₀, map_zero, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_neg, mul_one, mul_zero, mul_neg, neg_neg,
      Complex.exp_zero, h1, h2] <;>
    ring_nf <;> norm_num [Complex.I_sq, ofReal_sqrt_two_sq]

/-- `frameRotY` is unitary. -/
theorem frameRotY_mem_unitaryGroup : frameRotY ∈ Matrix.unitaryGroup Spin1State ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, frameRotY_eq]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Spin1State.sum_univ,
      Matrix.of_apply, reduceCtorEq, ↓reduceIte, Complex.star_def, map_neg, map_inv₀,
      map_zero, map_ofNat, Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [ofReal_sqrt_two_sq]

/-- Under $U_2 = e^{-i(\pi/2)F_y/\hbar}$, $U_2^\dagger J_x U_2 = J_z$. -/
theorem frameRotY_conj_spinJx : frameRotYᴴ * spinJx * frameRotY = spinJz := by
  rw [frameRotY_eq]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Spin1State.sum_univ, spinJx,
      spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus, Spin1State.mF_zero,
      Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def, map_neg, map_inv₀,
      map_zero, map_ofNat, Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [ofReal_sqrt_two_sq]

/-- Under $U_2 = e^{-i(\pi/2)F_y/\hbar}$, $U_2^\dagger J_z U_2 = -J_x$. -/
theorem frameRotY_conj_spinJz : frameRotYᴴ * spinJz * frameRotY = -spinJx := by
  rw [frameRotY_eq]
  ext i j
  cases i <;> cases j <;>
    (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.neg_apply, Spin1State.sum_univ,
      spinJx, spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def,
      map_neg, map_inv₀, map_zero, map_ofNat, Complex.conj_ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_neg];
     ring)

/-- Under $U_2 = e^{-i(\pi/2)F_y/\hbar}$, $U_2^\dagger J_z^2 U_2 = J_x^2$. -/
theorem frameRotY_conj_spinJz_sq : frameRotYᴴ * (spinJz ^ 2) * frameRotY = spinJx ^ 2 := by
  have hU : frameRotY * frameRotYᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp frameRotY_mem_unitaryGroup
  calc
    frameRotYᴴ * (spinJz ^ 2) * frameRotY
        = (frameRotYᴴ * spinJz * frameRotY) * (frameRotYᴴ * spinJz * frameRotY) := by
            rw [sq]
            simp only [Matrix.mul_assoc]
            conv_rhs =>
              rw [← Matrix.mul_assoc frameRotY frameRotYᴴ, hU, Matrix.one_mul]
    _ = (-spinJx) * (-spinJx) := by rw [frameRotY_conj_spinJz]
    _ = spinJx ^ 2 := by rw [neg_mul_neg, sq]

/-- Exact transformation of the resonant RWA Hamiltonian (Eq. (24)) under
$U_2 = e^{-i(\pi/2)F_y/\hbar}$ (Eq. (25)):
$U_2^\dagger (\delta\omega_0(t) F_z + \Omega_d F_x) U_2 = \Omega_d F_z - \delta\omega_0(t) F_x$.
Note the minus sign on the noise term relative to Eq. (26) (`eq:RotatedHamiltCDD`) of
`arXiv:2311.08508`, which leaves all first-order transition probabilities
$|W_{\tilde m_F', \tilde m_F}|^2$ invariant. -/
theorem cddRwaHamiltonian_conj_frameRotY (ℏ Ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) :
    frameRotYᴴ * cddRwaHamiltonian ℏ Ωd δω t * frameRotY =
      (Ωd : ℂ) • spinFz ℏ - ((δω t : ℝ) : ℂ) • spinFx ℏ := by
  simp only [cddRwaHamiltonian, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    spinFz, spinFx]
  rw [frameRotY_conj_spinJz, frameRotY_conj_spinJx]
  simp [sub_eq_add_neg, add_comm]

/-- Counterexample documenting the sign discrepancy in Eq. (26) (`eq:RotatedHamiltCDD`,
`main.tex:575`) of `arXiv:2311.08508`: applying $U_2^\dagger (\cdot) U_2$ with
$U_2 = e^{-i(\pi/2)F_y/\hbar}$ to the resonant RWA Hamiltonian
$\delta\omega_0(t) F_z + \Omega_d F_x$ does not produce
$\Omega_d F_z + \delta\omega_0(t) F_x$ whenever $\hbar \neq 0$ and $\delta\omega_0(t) \neq 0$. -/
theorem frameRotY_conj_cddRwaHamiltonian_ne_cddDressedHamiltonian
    {ℏ Ωd : ℝ} {δω : ℝ → ℝ} {t : ℝ} (hℏ : ℏ ≠ 0) (hδω : δω t ≠ 0) :
    frameRotYᴴ * cddRwaHamiltonian ℏ Ωd δω t * frameRotY ≠ cddDressedHamiltonian ℏ Ωd δω t := by
  rw [cddRwaHamiltonian_conj_frameRotY]
  intro heq
  have hentry := congr_fun (congr_fun heq .plus) .zero
  simp only [cddDressedHamiltonian, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, spinFz_apply, spinFx_apply, spinJz_apply, spinJx_apply] at hentry
  have hsqrt : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hδωC : ((δω t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδω
  have h2 : (2 : ℂ) * ((δω t : ℝ) : ℂ) * (ℏ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
    linear_combination -hentry
  have hne : (2 : ℂ) * ((δω t : ℝ) : ℂ) * (ℏ : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hδωC) hℏC) hsqrt
  exact hne h2

/-- The $\pi$-rotation about $(e_x + e_z)/\sqrt{2}$, which belongs to $SO(3)$ and swaps
$F_x \leftrightarrow F_z$ with positive signs (reversing $F_y \mapsto -F_y$). -/
def frameSwapXZ : Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j : Spin1State =>
    match i, j with
    | .plus, .plus | .plus, .minus | .minus, .plus | .minus, .minus => -(2 : ℂ)⁻¹
    | .plus, .zero | .zero, .plus => -((Real.sqrt 2 : ℂ)⁻¹)
    | .zero, .minus | .minus, .zero => (Real.sqrt 2 : ℂ)⁻¹
    | .zero, .zero => 0

/-- `frameSwapXZ` is unitary. -/
theorem frameSwapXZ_mem_unitaryGroup : frameSwapXZ ∈ Matrix.unitaryGroup Spin1State ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Spin1State.sum_univ,
      frameSwapXZ, Matrix.of_apply, reduceCtorEq, ↓reduceIte, Complex.star_def, map_neg,
      map_inv₀, map_zero, map_ofNat, Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [ofReal_sqrt_two_sq]

/-- Under `frameSwapXZ`, $U_{xz}^\dagger J_x U_{xz} = J_z$. -/
theorem frameSwapXZ_conj_spinJx : frameSwapXZᴴ * spinJx * frameSwapXZ = spinJz := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Spin1State.sum_univ, frameSwapXZ,
      spinJx, spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def,
      map_neg, map_inv₀, map_zero, map_ofNat, Complex.conj_ofReal] <;>
    ring_nf <;> norm_num [ofReal_sqrt_two_sq]

/-- Under `frameSwapXZ`, $U_{xz}^\dagger J_z U_{xz} = J_x$. -/
theorem frameSwapXZ_conj_spinJz : frameSwapXZᴴ * spinJz * frameSwapXZ = spinJx := by
  ext i j
  cases i <;> cases j <;>
    (simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Spin1State.sum_univ, frameSwapXZ,
      spinJx, spinJz, Matrix.of_apply, Matrix.diagonal_apply, Spin1State.mF_plus,
      Spin1State.mF_zero, Spin1State.mF_minus, reduceCtorEq, ↓reduceIte, Complex.star_def,
      map_neg, map_inv₀, map_zero, map_ofNat, Complex.conj_ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, Complex.ofReal_neg];
     ring)

/-- `frameSwapXZ` realizes the exact positive-sign transformation
$U_{xz}^\dagger (\delta\omega_0(t) F_z + \Omega_d F_x) U_{xz} =
\Omega_d F_z + \delta\omega_0(t) F_x$ (Eq. (26) of `arXiv:2311.08508`). -/
theorem cddRwaHamiltonian_conj_frameSwapXZ (ℏ Ωd : ℝ) (δω : ℝ → ℝ) (t : ℝ) :
    frameSwapXZᴴ * cddRwaHamiltonian ℏ Ωd δω t * frameSwapXZ =
      cddDressedHamiltonian ℏ Ωd δω t := by
  simp only [cddRwaHamiltonian, cddDressedHamiltonian, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, spinFz, spinFx]
  rw [frameSwapXZ_conj_spinJz, frameSwapXZ_conj_spinJx, add_comm]

end Papers.arxiv_2311_08508
