module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuhei Kudo, Yusaku Yamamoto, Takeo Hoshi,
   "A fast and accurate computation method for reflective diffraction simulations",
   arXiv:2306.00271, https://arxiv.org/abs/2306.00271. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00271.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Companion Matrix ODE, Similarity Conjugacy, and Economical $2n \times n$ Reduction

Formalizes Section 3.1 (and the similarity conjugacy of Section 3.3) of Kudo, Yamamoto, and Hoshi
(`arXiv:2306.00271`): reformulating the coupled second-order Schrödinger system in companion form
$\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{y}(z) = B(z)\mathbf{y}(z)$, establishing similarity
conjugacy $A(z) = S B(z) S^{-1}$, reducing the $2n \times 2n$ fundamental matrix IVP to the
economical $2n \times n$ matrix IVP, and deriving the Cayley-type reflection formula
$\hat{\boldsymbol{\rho}}(0) = (\Gamma + \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})
(\Gamma - \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})^{-1}\boldsymbol{\tau}(0)$.

## Main declarations

- `companionGen`, `companionState`, `deriv_companionState_eq_companionGen_mulVec`: companion
  block matrix $B(z) = \begin{pmatrix} O_n & I_n \\ -(U(z) + \Gamma^2) & O_n \end{pmatrix}$ and
  first-order companion ODE $\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{y}(z) = B(z)\mathbf{y}(z)$.
- `waveToCompanionTransform`, `waveToCompanionTransformInv`,
  `waveToCompanionTransform_mul_inv`, `inv_mul_waveToCompanionTransform`,
  `isUnit_waveToCompanionTransform`, `waveState_eq_transform_mulVec_companionState`,
  `scatteringGen_eq_conj_companionGen`, `exp_smul_scatteringGen_eq_conj`: similarity matrix
  $S = \begin{pmatrix} \Gamma & -\mathrm{i}I_n \\ \Gamma & \mathrm{i}I_n \end{pmatrix}$, its
  explicit inverse $S^{-1}$, coordinate relation $(\boldsymbol{\tau}, \boldsymbol{\rho})^\top =
  S\mathbf{y}$, and similarity conjugacy $A(z) = S B(z) S^{-1}$.
- `topIdentityBlock`, `economicalInitBasis`, `economicalInitBasis_eq`,
  `economical_reduce_from_fundamental`, `economicalUpperBlock`, `economicalLowerBlock`,
  `economical_reflection_formula`: reduction from $2n \times 2n$ to $2n \times n$ initial value
  matrices and the explicit reflection formula (`eq:vrhocomp`).

## Source correspondence

- `trhepd3.tex` (`arXiv:2306.00271`):
  - Section 3.1: `companionGen`, `companionState`,
    `deriv_companionState_eq_companionGen_mulVec`.
  - Section 3.1 & Section 3.3 (similarity transform $S$ and $A(z) = S B(z) S^{-1}$):
    `waveToCompanionTransform`, `waveToCompanionTransformInv`,
    `waveToCompanionTransform_mul_inv`, `inv_mul_waveToCompanionTransform`,
    `isUnit_waveToCompanionTransform`, `waveState_eq_transform_mulVec_companionState`,
    `scatteringGen_eq_conj_companionGen`, `exp_smul_scatteringGen_eq_conj`.
  - Section 3.1:
    `topIdentityBlock`, `economicalInitBasis`, `economicalInitBasis_eq`,
    `economical_reduce_from_fundamental`, `economicalUpperBlock`, `economicalLowerBlock`,
    `economical_reflection_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_00271

open Complex Matrix

/-! ### 1. Companion-Form First-Order Matrix ODE -/

section CompanionODE

variable {n : Type*} [Fintype n]

/-- Companion-form $2n \times 2n$ block generator matrix
$B = \begin{pmatrix} O_n & I_n \\ -(U + \Gamma^2) & O_n \end{pmatrix}$ (`eq:ode2`). -/
@[expose] def companionGen [DecidableEq n] (U Γ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks 0 1 (-(U + Γ ^ 2)) 0

/-- Definitional expansion of `companionGen`. -/
lemma companionGen_def [DecidableEq n] (U Γ : Matrix n n ℂ) :
    companionGen U Γ = Matrix.fromBlocks 0 1 (-(U + Γ ^ 2)) 0 := rfl

/-- Companion-form state vector $\mathbf{y}(z) = \begin{pmatrix} \mathbf{c}(z) \\
\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{c}(z) \end{pmatrix} \in \mathbb{C}^{n \oplus n}$. -/
@[expose] noncomputable def companionState (c : ℝ → n → ℂ) (z : ℝ) : n ⊕ n → ℂ :=
  Sum.elim (c z) (deriv c z)

omit [Fintype n] in
/-- Definitional expansion of `companionState`. -/
lemma companionState_def (c : ℝ → n → ℂ) (z : ℝ) :
    companionState c z = Sum.elim (c z) (deriv c z) := rfl

omit [Fintype n] in
@[simp, grind =]
lemma companionState_inl (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    companionState c z (Sum.inl j) = c z j := rfl

omit [Fintype n] in
@[simp, grind =]
lemma companionState_inr (c : ℝ → n → ℂ) (z : ℝ) (j : n) :
    companionState c z (Sum.inr j) = deriv c z j := rfl

private lemma deriv_pi_apply' {ι : Type*} {f : ℝ → ι → ℂ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (j : ι) :
    deriv f z j = deriv (fun t ↦ f t j) z :=
  congr_fun (deriv_pi fun i ↦ differentiableAt_pi.mp hf i) j

/-- Equivalence of the coupled second-order ODE (`eq:sch3`) and the companion first-order
matrix ODE $\frac{\mathrm{d}}{\mathrm{d}z}\mathbf{y}(z) = B(z)\mathbf{y}(z)$ (`eq:ode2`). -/
theorem deriv_companionState_eq_companionGen_mulVec [DecidableEq n]
    {U : ℝ → Matrix n n ℂ} {Γ : Matrix n n ℂ}
    {c : ℝ → n → ℂ} {z : ℝ} (hc : DifferentiableAt ℝ c z) (hc' : DifferentiableAt ℝ (deriv c) z)
    (hode : coupledSchrodingerResidual U Γ c z = 0) :
    deriv (companionState c) z = companionGen (U z) Γ *ᵥ companionState c z := by
  have hy_diff : DifferentiableAt ℝ (companionState c) z := by
    rw [differentiableAt_pi]
    rintro (j | j)
    · exact differentiableAt_pi.mp hc j
    · exact differentiableAt_pi.mp hc' j
  have hc'' : deriv (deriv c) z = -((U z + Γ ^ 2) *ᵥ c z) :=
    eq_neg_of_add_eq_zero_left hode
  rw [companionGen_def, companionState_def, Matrix.fromBlocks_mulVec]
  ext (j | j)
  · rw [deriv_pi_apply' hy_diff (Sum.inl j)]
    have hcomp : (fun t ↦ companionState c t (Sum.inl j)) = fun t ↦ c t j := rfl
    rw [hcomp, ← deriv_pi_apply' hc j]
    simp [Function.comp_def]
  · rw [deriv_pi_apply' hy_diff (Sum.inr j)]
    have hcomp : (fun t ↦ companionState c t (Sum.inr j)) = fun t ↦ deriv c t j := rfl
    rw [hcomp, ← deriv_pi_apply' hc' j, hc'']
    simp [Function.comp_def, Matrix.add_mulVec, Matrix.neg_mulVec]

end CompanionODE

/-! ### 2. Similarity Transformation $S$ and Conjugacy $A(z) = S B(z) S^{-1}$ -/

section SimilarityTransform

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Similarity transformation matrix
$S = \begin{pmatrix} \Gamma & -\mathrm{i}I_n \\ \Gamma & \mathrm{i}I_n \end{pmatrix}$
mapping companion coordinates $\mathbf{y}(z)$ to wave coordinates
$(\boldsymbol{\tau}(z), \boldsymbol{\rho}(z))^\top$. -/
@[expose] def waveToCompanionTransform (Γ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks Γ ((-I) • (1 : Matrix n n ℂ)) Γ (I • (1 : Matrix n n ℂ))

omit [Fintype n] in
/-- Definitional expansion of `waveToCompanionTransform`. -/
lemma waveToCompanionTransform_def (Γ : Matrix n n ℂ) :
    waveToCompanionTransform Γ =
      Matrix.fromBlocks Γ ((-I) • (1 : Matrix n n ℂ)) Γ (I • (1 : Matrix n n ℂ)) := rfl

/-- Explicit inverse
$S^{-1} = \begin{pmatrix} \frac{1}{2}\Gamma^{-1} & \frac{1}{2}\Gamma^{-1} \\
\frac{\mathrm{i}}{2}I_n & -\frac{\mathrm{i}}{2}I_n \end{pmatrix}$ of `waveToCompanionTransform`
when $\Gamma$ is invertible. -/
@[expose] noncomputable def waveToCompanionTransformInv (Γ : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks ((1 / 2 : ℂ) • Γ⁻¹) ((1 / 2 : ℂ) • Γ⁻¹)
    ((I / 2) • (1 : Matrix n n ℂ)) (-(I / 2) • (1 : Matrix n n ℂ))

/-- Definitional expansion of `waveToCompanionTransformInv`. -/
lemma waveToCompanionTransformInv_def (Γ : Matrix n n ℂ) :
    waveToCompanionTransformInv Γ =
      Matrix.fromBlocks ((1 / 2 : ℂ) • Γ⁻¹) ((1 / 2 : ℂ) • Γ⁻¹)
        ((I / 2) • (1 : Matrix n n ℂ)) (-(I / 2) • (1 : Matrix n n ℂ)) := rfl

/-- Right-inverse identity $S S^{-1} = I_{2n}$ whenever $\Gamma$ is invertible. -/
theorem waveToCompanionTransform_mul_inv {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ) :
    waveToCompanionTransform Γ * waveToCompanionTransformInv Γ = 1 := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  rw [waveToCompanionTransform_def, waveToCompanionTransformInv_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · rw [mul_smul_comm, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, mul_smul_comm,
      Matrix.mul_one, smul_smul, ← add_smul]
    have h0 : (1 / 2 : ℂ) + (-I) * (I / 2) = 1 := by
      calc (1 / 2 : ℂ) + (-I) * (I / 2) = (1 / 2 : ℂ) - (I * I) / 2 := by ring
        _ = 1 := by simp; norm_num
    rw [h0, one_smul]
  · rw [mul_smul_comm, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, mul_smul_comm,
      Matrix.mul_one, smul_smul, ← add_smul]
    have h1 : (1 / 2 : ℂ) + (-I) * (-(I / 2)) = 0 := by
      calc (1 / 2 : ℂ) + (-I) * (-(I / 2)) = (1 / 2 : ℂ) + (I * I) / 2 := by ring
        _ = 0 := by simp; norm_num
    rw [h1, zero_smul]
  · rw [mul_smul_comm, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, mul_smul_comm,
      Matrix.mul_one, smul_smul, ← add_smul]
    have h2 : (1 / 2 : ℂ) + I * (I / 2) = 0 := by
      calc (1 / 2 : ℂ) + I * (I / 2) = (1 / 2 : ℂ) + (I * I) / 2 := by ring
        _ = 0 := by simp; norm_num
    rw [h2, zero_smul]
  · rw [mul_smul_comm, Matrix.mul_nonsing_inv _ hdet, Matrix.smul_mul, mul_smul_comm,
      Matrix.mul_one, smul_smul, ← add_smul]
    have h3 : (1 / 2 : ℂ) + I * (-(I / 2)) = 1 := by
      calc (1 / 2 : ℂ) + I * (-(I / 2)) = (1 / 2 : ℂ) - (I * I) / 2 := by ring
        _ = 1 := by simp; norm_num
    rw [h3, one_smul]

/-- Left-inverse identity $S^{-1} S = I_{2n}$ whenever $\Gamma$ is invertible. -/
theorem inv_mul_waveToCompanionTransform {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ) :
    waveToCompanionTransformInv Γ * waveToCompanionTransform Γ = 1 := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  rw [waveToCompanionTransformInv_def, waveToCompanionTransform_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hdet, ← add_smul]
    norm_num
  · rw [Matrix.smul_mul, mul_smul_comm, Matrix.mul_one, Matrix.smul_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, smul_smul, ← add_smul]
    have h1 : (1 / 2 : ℂ) * (-I) + (1 / 2 : ℂ) * I = 0 := by ring
    rw [h1, zero_smul]
  · rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, ← add_smul]
    have h2 : (I / 2) + -(I / 2) = 0 := by ring
    rw [h2, zero_smul]
  · rw [Matrix.smul_mul, mul_smul_comm, Matrix.one_mul, Matrix.smul_mul,
      mul_smul_comm, Matrix.one_mul, smul_smul, smul_smul, ← add_smul]
    have h3 : (I / 2) * (-I) + -(I / 2) * I = 1 := by
      calc (I / 2) * (-I) + -(I / 2) * I = -(I * I) := by ring
        _ = 1 := by simp
    rw [h3, one_smul]

/-- Invertibility (`IsUnit`) of `waveToCompanionTransform Γ` when `IsUnit Γ`. -/
theorem isUnit_waveToCompanionTransform {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ) :
    IsUnit (waveToCompanionTransform Γ) :=
  ⟨⟨waveToCompanionTransform Γ, waveToCompanionTransformInv Γ,
    waveToCompanionTransform_mul_inv hΓ, inv_mul_waveToCompanionTransform hΓ⟩, rfl⟩

/-- Coordinate relation $\begin{pmatrix} \boldsymbol{\tau}(z) \\ \boldsymbol{\rho}(z)
\end{pmatrix} = S \mathbf{y}(z)$. -/
theorem waveState_eq_transform_mulVec_companionState (Γ : Matrix n n ℂ) (c : ℝ → n → ℂ) (z : ℝ) :
    waveState Γ c z = waveToCompanionTransform Γ *ᵥ companionState c z := by
  rw [waveState_def, waveToCompanionTransform_def, companionState_def, Matrix.fromBlocks_mulVec]
  ext (j | j)
  · simp [Function.comp_def, incidentWave_def, Matrix.smul_mulVec, Matrix.neg_mulVec, add_comm]
  · simp [Function.comp_def, reflectedWave_def, Matrix.smul_mulVec, add_comm]

/-- Similarity conjugacy $A(z) = S B(z) S^{-1}$ between the scattering-wave generator $A(z)$
(`eq:tr1`) and the companion-form generator $B(z)$ (`eq:ode2`). -/
theorem scatteringGen_eq_conj_companionGen (U : Matrix n n ℂ) {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ) :
    scatteringGen U Γ =
      waveToCompanionTransform Γ * companionGen U Γ * waveToCompanionTransformInv Γ := by
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ
  rw [scatteringGen_def, waveToCompanionTransform_def, companionGen_def,
    waveToCompanionTransformInv_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hΓ2 : Γ ^ 2 * Γ⁻¹ = Γ := by
    rw [sq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hΓ2]
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hΓ2]
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hΓ2]
    ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hΓ2]
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Similarity conjugacy of slice matrix exponentials:
$\exp(h A) = S \exp(h B) S^{-1}$. -/
theorem exp_smul_scatteringGen_eq_conj (h : ℂ) (U : Matrix n n ℂ) {Γ : Matrix n n ℂ}
    (hΓ : IsUnit Γ) :
    NormedSpace.exp (h • scatteringGen U Γ) =
      waveToCompanionTransform Γ * NormedSpace.exp (h • companionGen U Γ) *
        waveToCompanionTransformInv Γ := by
  let u : Units (Matrix (n ⊕ n) (n ⊕ n) ℂ) :=
    ⟨waveToCompanionTransform Γ, waveToCompanionTransformInv Γ,
      waveToCompanionTransform_mul_inv hΓ, inv_mul_waveToCompanionTransform hΓ⟩
  have hconj : h • scatteringGen U Γ =
      (u : Matrix (n ⊕ n) (n ⊕ n) ℂ) * (h • companionGen U Γ) *
        ((u⁻¹ : Units _) : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
    change h • scatteringGen U Γ =
      waveToCompanionTransform Γ * (h • companionGen U Γ) * waveToCompanionTransformInv Γ
    rw [scatteringGen_eq_conj_companionGen U hΓ, Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj]
  exact Matrix.exp_units_conj u (h • companionGen U Γ)

end SimilarityTransform

/-! ### 3. Economical $2n \times n$ Matrix ODE Reduction and Reflection Formula -/

section EconomicalMatrixODE

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Rectangular $2n \times n$ upper-identity block $\begin{pmatrix} I_n \\ O_n \end{pmatrix}$. -/
@[expose] def topIdentityBlock : Matrix (n ⊕ n) n ℂ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl r => (1 : Matrix n n ℂ) r j
    | Sum.inr _ => 0

omit [Fintype n] in
/-- Definitional expansion of `topIdentityBlock`. -/
lemma topIdentityBlock_def :
    (topIdentityBlock : Matrix (n ⊕ n) n ℂ) =
      Matrix.of fun i j ↦ match i with
        | Sum.inl r => (1 : Matrix n n ℂ) r j
        | Sum.inr _ => 0 := rfl

omit [Fintype n] in
@[simp, grind =]
lemma topIdentityBlock_inl (r j : n) :
    (topIdentityBlock : Matrix (n ⊕ n) n ℂ) (Sum.inl r) j = (1 : Matrix n n ℂ) r j := rfl

omit [Fintype n] in
@[simp, grind =]
lemma topIdentityBlock_inr (r j : n) :
    (topIdentityBlock : Matrix (n ⊕ n) n ℂ) (Sum.inr r) j = 0 := rfl

/-- Economical $2n \times n$ initial matrix $Z(z_e) = S^{-1}\begin{pmatrix} I_n \\ O_n
\end{pmatrix}$ (`eq:mateq2`). -/
@[expose] noncomputable def economicalInitBasis (Γ : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ :=
  waveToCompanionTransformInv Γ * topIdentityBlock

/-- Definitional expansion of `economicalInitBasis`. -/
lemma economicalInitBasis_def (Γ : Matrix n n ℂ) :
    economicalInitBasis Γ = waveToCompanionTransformInv Γ * topIdentityBlock := rfl

/-- Explicit block entries of $Z(z_e) = \begin{pmatrix} \frac{1}{2}\Gamma^{-1} \\
\frac{\mathrm{i}}{2}I_n \end{pmatrix}$. -/
theorem economicalInitBasis_eq (Γ : Matrix n n ℂ) :
    economicalInitBasis Γ =
      Matrix.of fun i j ↦ match i with
        | Sum.inl r => ((1 / 2 : ℂ) • Γ⁻¹) r j
        | Sum.inr r => ((I / 2) • (1 : Matrix n n ℂ)) r j := by
  ext (r | r) j
  · simp [economicalInitBasis_def, waveToCompanionTransformInv_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply]
  · simp [economicalInitBasis_def, waveToCompanionTransformInv_def, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.one_apply]

/-- Reduction from the $2n \times 2n$ fundamental matrix formula (`eq:mateq`) to the economical
$2n \times n$ matrix formula (`eq:mateq2`) via $Z = Y S^{-1}\begin{pmatrix} I_n \\ O_n
\end{pmatrix}$. -/
theorem economical_reduce_from_fundamental (Γ : Matrix n n ℂ)
    (YHat : Matrix (n ⊕ n) (n ⊕ n) ℂ) (τe : n → ℂ) :
    (waveToCompanionTransform Γ * YHat * waveToCompanionTransformInv Γ * topIdentityBlock) *ᵥ τe =
      (waveToCompanionTransform Γ * (YHat * economicalInitBasis Γ)) *ᵥ τe := by
  rw [economicalInitBasis_def, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Upper $n \times n$ block $\hat{Q}$ of a $2n \times n$ matrix $\hat{Z}$. -/
@[expose] def economicalUpperBlock (ZHat : Matrix (n ⊕ n) n ℂ) : Matrix n n ℂ :=
  ZHat.submatrix Sum.inl id

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `economicalUpperBlock`. -/
lemma economicalUpperBlock_def (ZHat : Matrix (n ⊕ n) n ℂ) :
    economicalUpperBlock ZHat = ZHat.submatrix Sum.inl id := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma economicalUpperBlock_apply (ZHat : Matrix (n ⊕ n) n ℂ) (i j : n) :
    economicalUpperBlock ZHat i j = ZHat (Sum.inl i) j := rfl

/-- Lower $n \times n$ block $\hat{P}$ of a $2n \times n$ matrix $\hat{Z}$. -/
@[expose] def economicalLowerBlock (ZHat : Matrix (n ⊕ n) n ℂ) : Matrix n n ℂ :=
  ZHat.submatrix Sum.inr id

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `economicalLowerBlock`. -/
lemma economicalLowerBlock_def (ZHat : Matrix (n ⊕ n) n ℂ) :
    economicalLowerBlock ZHat = ZHat.submatrix Sum.inr id := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma economicalLowerBlock_apply (ZHat : Matrix (n ⊕ n) n ℂ) (i j : n) :
    economicalLowerBlock ZHat i j = ZHat (Sum.inr i) j := rfl

/-- Explicit Cayley-type reflection formula (`eq:vrhocomp`):
from $\begin{pmatrix} \hat{\boldsymbol{\tau}}(0) \\ \hat{\boldsymbol{\rho}}(0) \end{pmatrix} =
S \begin{pmatrix} \hat{Q}_L \\ \hat{P}_L \end{pmatrix} \boldsymbol{\tau}(z_e)$, whenever
$\hat{Q}_L$ and $\Gamma - \mathrm{i}\hat{P}_L\hat{Q}_L^{-1}$ are invertible,
$\hat{\boldsymbol{\rho}}(0) = (\Gamma + \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})
(\Gamma - \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})^{-1}\hat{\boldsymbol{\tau}}(0)$. -/
theorem economical_reflection_formula (Γ : Matrix n n ℂ) (ZHat : Matrix (n ⊕ n) n ℂ)
    {τ₀ ρ₀ τe : n → ℂ}
    (hbc : Sum.elim τ₀ ρ₀ = (waveToCompanionTransform Γ * ZHat) *ᵥ τe)
    (hQ : IsUnit (economicalUpperBlock ZHat))
    (hCayley : IsUnit (Γ - I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹))) :
    ρ₀ = ((Γ + I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹)) *
      (Γ - I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹))⁻¹) *ᵥ τ₀ := by
  have hdetQ : IsUnit (economicalUpperBlock ZHat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hdetC : IsUnit (Γ - I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hCayley
  set Q := economicalUpperBlock ZHat
  set P := economicalLowerBlock ZHat
  have h1 : Γ * Q - I • P = (Γ - I • (P * Q⁻¹)) * Q := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetQ,
      Matrix.mul_one]
  have h2 : Γ * Q + I • P = (Γ + I • (P * Q⁻¹)) * Q := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetQ,
      Matrix.mul_one]
  have hτ : τ₀ = (Γ - I • (P * Q⁻¹)) *ᵥ (Q *ᵥ τe) := by
    ext i
    have hi : τ₀ i = ((waveToCompanionTransform Γ * ZHat) *ᵥ τe) (Sum.inl i) :=
      congr_fun hbc (Sum.inl i)
    rw [hi]
    have hrow : ((waveToCompanionTransform Γ * ZHat) *ᵥ τe) (Sum.inl i) =
        ((Γ * Q - I • P) *ᵥ τe) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        waveToCompanionTransform_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul,
        neg_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_mul, Q, P,
        economicalUpperBlock_apply, economicalLowerBlock_apply]
    rw [hrow, h1, Matrix.mulVec_mulVec]
  have hρ : ρ₀ = (Γ + I • (P * Q⁻¹)) *ᵥ (Q *ᵥ τe) := by
    ext i
    have hi : ρ₀ i = ((waveToCompanionTransform Γ * ZHat) *ᵥ τe) (Sum.inr i) :=
      congr_fun hbc (Sum.inr i)
    rw [hi]
    have hrow : ((waveToCompanionTransform Γ * ZHat) *ᵥ τe) (Sum.inr i) =
        ((Γ * Q + I • P) *ᵥ τe) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
        waveToCompanionTransform_def, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul, Q, P, economicalUpperBlock_apply,
        economicalLowerBlock_apply]
    rw [hrow, h2, Matrix.mulVec_mulVec]
  rw [hρ, hτ, Matrix.mulVec_mulVec (Q *ᵥ τe), Matrix.mulVec_mulVec τe,
    Matrix.mul_assoc _ _ (Γ - I • (P * Q⁻¹)), Matrix.nonsing_inv_mul _ hdetC, Matrix.mul_one]
  exact (Matrix.mulVec_mulVec τe _ _).symm

end EconomicalMatrixODE

end Papers.arxiv_2306_00271
