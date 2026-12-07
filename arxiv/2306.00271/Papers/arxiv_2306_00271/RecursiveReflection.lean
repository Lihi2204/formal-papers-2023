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

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Slice Discretization and Ichimiya's Recursive Reflection Technique

Formalizes the piecewise-constant midpoint discretization and Ichimiya's recursive reflection
recurrence for RHEED/TRHEPD simulations from Section 2.2 of Kudo, Yamamoto, and Hoshi
(`arXiv:2306.00271`).

## Main declarations

- `sliceMidpoint`, `sliceTransferMatrix`, `isUnit_sliceTransferMatrix`, `totalTransferMatrix`:
  midpoint evaluation $A_i = A((z_i + z_{i+1})/2)$, matrix-exponential slice transfer matrices
  $\hat{A}_i = \exp((z_{i+1} - z_i)A_i)$, and their bottom-to-top product
  $\hat{A}_{L-1}\cdots\hat{A}_0$.
- `blockTransferSolve`: elimination of the bottom transmitted wave $\hat{\boldsymbol{\tau}}(z_e)$
  under the boundary condition $\hat{\boldsymbol{\rho}}(z_e) = \mathbf{0}$ to yield
  $\hat{\boldsymbol{\rho}}(0) = \hat{Z}\hat{X}^{-1}\hat{\boldsymbol{\tau}}(0)$.
- `recursiveReflectionMatrix`, `recursiveReflection_wave_rel`,
  `recursiveReflectionMatrix_eq_totalTransfer_mul_inv`: inductive construction of the slice
  reflection matrices $\hat{R}_0 = \hat{Z}_0\hat{X}_0^{-1}$ and
  $\hat{R}_i = (\hat{Z}_i + \hat{W}_i\hat{R}_{i-1})(\hat{X}_i + \hat{Y}_i\hat{R}_{i-1})^{-1}$,
  proving $\hat{\boldsymbol{\rho}}(z_{i+1}) = \hat{R}_i\hat{\boldsymbol{\tau}}(z_{i+1})$ and
  $\hat{R}_{L-1} = \hat{Z}\hat{X}^{-1}$.

## Source correspondence

- `trhepd3.tex` (`arXiv:2306.00271`):
  - Section 2.2: `sliceMidpoint`, `sliceTransferMatrix`, `isUnit_sliceTransferMatrix`,
    `totalTransferMatrix`, `blockTransferSolve`.
  - Section 2.2: `recursiveReflectionMatrix`,
    `recursiveReflection_wave_rel`, `recursiveReflectionMatrix_eq_totalTransfer_mul_inv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_00271

open Complex Matrix

section SliceDiscretization

variable {n : Type*} [Fintype n]

/-- Midpoint $\frac{z_i + z_{i+1}}{2}$ of slice `i` in the piecewise-constant approximation. -/
@[expose] noncomputable def sliceMidpoint (z : ℕ → ℝ) (i : ℕ) : ℝ :=
  (z i + z (i + 1)) / 2

/-- Definitional expansion of `sliceMidpoint`. -/
lemma sliceMidpoint_def (z : ℕ → ℝ) (i : ℕ) :
    sliceMidpoint z i = (z i + z (i + 1)) / 2 := rfl

/-- Slice transfer matrix $\hat{A}_i = \exp((z_{i+1} - z_i) A((z_i + z_{i+1})/2))$ for slice `i`. -/
@[expose] noncomputable def sliceTransferMatrix [DecidableEq n] (U : ℝ → Matrix n n ℂ)
    (Γ : Matrix n n ℂ) (z : ℕ → ℝ) (i : ℕ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  NormedSpace.exp (((z (i + 1) - z i : ℝ) : ℂ) • scatteringGen (U (sliceMidpoint z i)) Γ)

/-- Definitional expansion of `sliceTransferMatrix`. -/
lemma sliceTransferMatrix_def [DecidableEq n] (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ)
    (z : ℕ → ℝ) (i : ℕ) :
    sliceTransferMatrix U Γ z i =
      NormedSpace.exp (((z (i + 1) - z i : ℝ) : ℂ) • scatteringGen (U (sliceMidpoint z i)) Γ) := rfl

/-- Every matrix-exponential slice transfer matrix $\hat{A}_i$ is invertible. -/
theorem isUnit_sliceTransferMatrix [DecidableEq n] (U : ℝ → Matrix n n ℂ) (Γ : Matrix n n ℂ)
    (z : ℕ → ℝ) (i : ℕ) : IsUnit (sliceTransferMatrix U Γ z i) :=
  Matrix.isUnit_exp _

/-- Cumulative bottom-to-top transfer matrix product
$\hat{A}_{k-1} \hat{A}_{k-2} \cdots \hat{A}_0$ across the first `k` slices (`1` when `k = 0`). -/
@[expose] def totalTransferMatrix [DecidableEq n] (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ
  | 0 => 1
  | k + 1 => Ahat k * totalTransferMatrix Ahat k

/-- Base case `totalTransferMatrix Ahat 0 = 1`. -/
@[simp, grind =]
lemma totalTransferMatrix_zero [DecidableEq n] (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    totalTransferMatrix Ahat 0 = 1 := rfl

/-- Inductive step `totalTransferMatrix Ahat (k + 1) = Ahat k * totalTransferMatrix Ahat k`. -/
@[simp, grind =]
lemma totalTransferMatrix_succ [DecidableEq n] (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (k : ℕ) :
    totalTransferMatrix Ahat (k + 1) = Ahat k * totalTransferMatrix Ahat k := rfl

/-- Elimination of the bottom transmitted wave $\hat{\boldsymbol{\tau}}(z_e)$ from
$\begin{pmatrix} \hat{\boldsymbol{\tau}}(0) \\ \hat{\boldsymbol{\rho}}(0) \end{pmatrix} =
\begin{pmatrix} \hat{X} & \hat{Y} \\ \hat{Z} & \hat{W} \end{pmatrix}
\begin{pmatrix} \hat{\boldsymbol{\tau}}(z_e) \\ \mathbf{0} \end{pmatrix}$, yielding
$\hat{\boldsymbol{\rho}}(0) = \hat{Z}\hat{X}^{-1}\hat{\boldsymbol{\tau}}(0)$ when $\hat{X}$ is
invertible (`eq:ichimiya4`). -/
theorem blockTransferSolve [DecidableEq n] {Xhat Yhat Zhat What : Matrix n n ℂ} {τ₀ ρ₀ τe : n → ℂ}
    (hX : IsUnit Xhat)
    (hbc : Sum.elim τ₀ ρ₀ = Matrix.fromBlocks Xhat Yhat Zhat What *ᵥ Sum.elim τe 0) :
    ρ₀ = (Zhat * Xhat⁻¹) *ᵥ τ₀ := by
  have hdetX : IsUnit Xhat.det := (Matrix.isUnit_iff_isUnit_det Xhat).mp hX
  rw [Matrix.fromBlocks_mulVec] at hbc
  have hτ : τ₀ = Xhat *ᵥ τe := by
    ext j
    have h1 := congr_fun hbc (Sum.inl j)
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Matrix.mulVec_zero, add_zero] at h1
    exact h1
  have hρ : ρ₀ = Zhat *ᵥ τe := by
    ext j
    have h2 := congr_fun hbc (Sum.inr j)
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_def, Matrix.mulVec_zero, add_zero] at h2
    exact h2
  rw [hρ, hτ, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetX,
    Matrix.mul_one]

/-- Cumulative transfer matrix product expresses the top-slice wave state in terms of the
bottom-slice wave state (`eq:ichimiya3`). -/
theorem totalTransferMatrix_mulVec_eq [DecidableEq n]
    (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (state : ℕ → n ⊕ n → ℂ)
    (hstep : ∀ k, state (k + 1) = Ahat k *ᵥ state k) :
    ∀ k, state k = totalTransferMatrix Ahat k *ᵥ state 0
  | 0 => by simp
  | k + 1 => by
    rw [hstep k, totalTransferMatrix_mulVec_eq Ahat state hstep k, totalTransferMatrix_succ,
      Matrix.mulVec_mulVec]

/-- Direct block-transfer solution across `L` slices (`eq:ichimiya4`): if `state 0 = (τe, 0)ᵀ` and
the `(1,1)` block $\hat{X}$ of $\hat{A}_{L-1}\cdots\hat{A}_0$ is invertible, then
$\hat{\boldsymbol{\rho}}(0) = \hat{Z}\hat{X}^{-1}\hat{\boldsymbol{\tau}}(0)$. -/
theorem totalTransferMatrix_wave_rel [DecidableEq n]
    (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (state : ℕ → n ⊕ n → ℂ) (τe : n → ℂ)
    (h0 : state 0 = Sum.elim τe 0)
    (hstep : ∀ k, state (k + 1) = Ahat k *ᵥ state k)
    (L : ℕ) (hX : IsUnit (totalTransferMatrix Ahat L).toBlocks₁₁) :
    (fun j ↦ state L (Sum.inr j)) =
      ((totalTransferMatrix Ahat L).toBlocks₂₁ *
        ((totalTransferMatrix Ahat L).toBlocks₁₁)⁻¹) *ᵥ
          (fun j ↦ state L (Sum.inl j)) := by
  have hsplit : state L =
      Sum.elim (fun j ↦ state L (Sum.inl j)) (fun j ↦ state L (Sum.inr j)) := by
    ext (j | j) <;> rfl
  have hbc : Sum.elim (fun j ↦ state L (Sum.inl j)) (fun j ↦ state L (Sum.inr j)) =
      Matrix.fromBlocks (totalTransferMatrix Ahat L).toBlocks₁₁
        (totalTransferMatrix Ahat L).toBlocks₁₂
        (totalTransferMatrix Ahat L).toBlocks₂₁
        (totalTransferMatrix Ahat L).toBlocks₂₂ *ᵥ Sum.elim τe 0 := by
    rw [← hsplit, totalTransferMatrix_mulVec_eq Ahat state hstep L, h0, Matrix.fromBlocks_toBlocks]
  exact blockTransferSolve hX hbc

end SliceDiscretization

/-! ### Recursive Reflection Technique -/

section RecursiveReflection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ichimiya's recursive reflection matrices $\hat{R}_i$:
$\hat{R}_0 = \hat{Z}_0 \hat{X}_0^{-1}$ and
$\hat{R}_{i+1} = (\hat{Z}_{i+1} + \hat{W}_{i+1}\hat{R}_i)
(\hat{X}_{i+1} + \hat{Y}_{i+1}\hat{R}_i)^{-1}$ (`eq:ri1`). -/
@[expose] noncomputable def recursiveReflectionMatrix (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => (Ahat 0).toBlocks₂₁ * ((Ahat 0).toBlocks₁₁)⁻¹
  | i + 1 =>
    let R := recursiveReflectionMatrix Ahat i
    ((Ahat (i + 1)).toBlocks₂₁ + (Ahat (i + 1)).toBlocks₂₂ * R) *
      ((Ahat (i + 1)).toBlocks₁₁ + (Ahat (i + 1)).toBlocks₁₂ * R)⁻¹

/-- Base case $\hat{R}_0 = \hat{Z}_0 \hat{X}_0^{-1}$. -/
@[simp, grind =]
lemma recursiveReflectionMatrix_zero (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) :
    recursiveReflectionMatrix Ahat 0 = (Ahat 0).toBlocks₂₁ * ((Ahat 0).toBlocks₁₁)⁻¹ := rfl

/-- Inductive step $\hat{R}_{i+1} = (\hat{Z}_{i+1} + \hat{W}_{i+1}\hat{R}_i)
(\hat{X}_{i+1} + \hat{Y}_{i+1}\hat{R}_i)^{-1}$. -/
@[simp, grind =]
lemma recursiveReflectionMatrix_succ (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (i : ℕ) :
    recursiveReflectionMatrix Ahat (i + 1) =
      ((Ahat (i + 1)).toBlocks₂₁ +
        (Ahat (i + 1)).toBlocks₂₂ * recursiveReflectionMatrix Ahat i) *
      ((Ahat (i + 1)).toBlocks₁₁ +
        (Ahat (i + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat i)⁻¹ := rfl

/-- Inductive relation $\hat{\boldsymbol{\rho}}(z_{i+1}) = \hat{R}_i
\hat{\boldsymbol{\tau}}(z_{i+1})$ along a multi-slice wave trajectory starting at
$\hat{\boldsymbol{\rho}}(z_0) = \mathbf{0}$ (`eq:ri2`). -/
theorem recursiveReflection_wave_rel (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (state : ℕ → n ⊕ n → ℂ) (τe : n → ℂ)
    (h0 : state 0 = Sum.elim τe 0)
    (hstep : ∀ k, state (k + 1) = Ahat k *ᵥ state k)
    (hX₀ : IsUnit (Ahat 0).toBlocks₁₁)
    (hinv : ∀ k, IsUnit ((Ahat (k + 1)).toBlocks₁₁ +
      (Ahat (k + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat k)) :
    ∀ i, (fun j ↦ state (i + 1) (Sum.inr j)) =
      recursiveReflectionMatrix Ahat i *ᵥ (fun j ↦ state (i + 1) (Sum.inl j))
  | 0 => by
    have hsplit1 : state 1 =
        Sum.elim (fun j ↦ state 1 (Sum.inl j)) (fun j ↦ state 1 (Sum.inr j)) := by
      ext (j | j) <;> rfl
    have hs1 : Sum.elim (fun j ↦ state 1 (Sum.inl j)) (fun j ↦ state 1 (Sum.inr j)) =
        Matrix.fromBlocks (Ahat 0).toBlocks₁₁ (Ahat 0).toBlocks₁₂
          (Ahat 0).toBlocks₂₁ (Ahat 0).toBlocks₂₂ *ᵥ Sum.elim τe 0 := by
      rw [← hsplit1, hstep 0, h0, Matrix.fromBlocks_toBlocks]
    exact blockTransferSolve hX₀ hs1
  | i + 1 => by
    have ih := recursiveReflection_wave_rel Ahat state τe h0 hstep hX₀ hinv i
    have hdet_i : IsUnit ((Ahat (i + 1)).toBlocks₁₁ +
        (Ahat (i + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat i).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hinv i)
    let τᵢ : n → ℂ := fun j ↦ state (i + 1) (Sum.inl j)
    let ρᵢ : n → ℂ := fun j ↦ state (i + 1) (Sum.inr j)
    have hsplit : state (i + 1) = Sum.elim τᵢ ρᵢ := by
      ext (j | j) <;> rfl
    have hs : state (i + 2) =
        Matrix.fromBlocks (Ahat (i + 1)).toBlocks₁₁ (Ahat (i + 1)).toBlocks₁₂
          (Ahat (i + 1)).toBlocks₂₁ (Ahat (i + 1)).toBlocks₂₂ *ᵥ Sum.elim τᵢ ρᵢ := by
      rw [hstep (i + 1), ← hsplit, Matrix.fromBlocks_toBlocks]
    rw [Matrix.fromBlocks_mulVec] at hs
    have hτ_next : (fun j ↦ state (i + 2) (Sum.inl j)) =
        ((Ahat (i + 1)).toBlocks₁₁ +
          (Ahat (i + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat i) *ᵥ τᵢ := by
      ext j
      have hj : state (i + 2) (Sum.inl j) =
          ((Ahat (i + 1)).toBlocks₁₁ *ᵥ τᵢ + (Ahat (i + 1)).toBlocks₁₂ *ᵥ ρᵢ) j := by
        simpa [Function.comp_def] using congr_fun hs (Sum.inl j)
      rw [hj]
      have hρᵢ : ρᵢ = recursiveReflectionMatrix Ahat i *ᵥ τᵢ := ih
      simp only [hρᵢ, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply]
    have hρ_next : (fun j ↦ state (i + 2) (Sum.inr j)) =
        ((Ahat (i + 1)).toBlocks₂₁ +
          (Ahat (i + 1)).toBlocks₂₂ * recursiveReflectionMatrix Ahat i) *ᵥ τᵢ := by
      ext j
      have hj : state (i + 2) (Sum.inr j) =
          ((Ahat (i + 1)).toBlocks₂₁ *ᵥ τᵢ + (Ahat (i + 1)).toBlocks₂₂ *ᵥ ρᵢ) j := by
        simpa [Function.comp_def] using congr_fun hs (Sum.inr j)
      rw [hj]
      have hρᵢ : ρᵢ = recursiveReflectionMatrix Ahat i *ᵥ τᵢ := ih
      simp only [hρᵢ, Matrix.add_mulVec, Matrix.mulVec_mulVec, Pi.add_apply]
    rw [recursiveReflectionMatrix_succ, hρ_next, hτ_next, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet_i, Matrix.mul_one]

/-- Block-product factorization along the slice tower: for every `i`, the `(2,1)` block of
$P^{(i)} = \hat{A}_i \cdots \hat{A}_0$ satisfies
$(P^{(i)})_{21} = \hat{R}_i (P^{(i)})_{11}$. -/
theorem totalTransferMatrix_toBlocks₂₁_eq (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (hX₀ : IsUnit (Ahat 0).toBlocks₁₁)
    (hinv : ∀ k, IsUnit ((Ahat (k + 1)).toBlocks₁₁ +
      (Ahat (k + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat k)) :
    ∀ i, (totalTransferMatrix Ahat (i + 1)).toBlocks₂₁ =
      recursiveReflectionMatrix Ahat i * (totalTransferMatrix Ahat (i + 1)).toBlocks₁₁
  | 0 => by
    have hdet₀ : IsUnit (Ahat 0).toBlocks₁₁.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hX₀
    simp only [totalTransferMatrix_succ, totalTransferMatrix_zero, Matrix.mul_one,
      recursiveReflectionMatrix_zero, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet₀,
      Matrix.mul_one]
  | i + 1 => by
    have ih := totalTransferMatrix_toBlocks₂₁_eq Ahat hX₀ hinv i
    have hdet_i : IsUnit ((Ahat (i + 1)).toBlocks₁₁ +
        (Ahat (i + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat i).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hinv i)
    set P := totalTransferMatrix Ahat (i + 1)
    set M := Ahat (i + 1)
    have hmul : totalTransferMatrix Ahat (i + 2) =
        Matrix.fromBlocks (M.toBlocks₁₁ * P.toBlocks₁₁ + M.toBlocks₁₂ * P.toBlocks₂₁)
          (M.toBlocks₁₁ * P.toBlocks₁₂ + M.toBlocks₁₂ * P.toBlocks₂₂)
          (M.toBlocks₂₁ * P.toBlocks₁₁ + M.toBlocks₂₂ * P.toBlocks₂₁)
          (M.toBlocks₂₁ * P.toBlocks₁₂ + M.toBlocks₂₂ * P.toBlocks₂₂) := by
      rw [totalTransferMatrix_succ]
      change M * P = _
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks P]
      exact Matrix.fromBlocks_multiply _ _ _ _ _ _ _ _
    have h11 : (totalTransferMatrix Ahat (i + 2)).toBlocks₁₁ =
        (M.toBlocks₁₁ + M.toBlocks₁₂ * recursiveReflectionMatrix Ahat i) * P.toBlocks₁₁ := by
      rw [hmul, Matrix.toBlocks_fromBlocks₁₁, ih, Matrix.add_mul, Matrix.mul_assoc]
    have h21 : (totalTransferMatrix Ahat (i + 2)).toBlocks₂₁ =
        (M.toBlocks₂₁ + M.toBlocks₂₂ * recursiveReflectionMatrix Ahat i) * P.toBlocks₁₁ := by
      rw [hmul, Matrix.toBlocks_fromBlocks₂₁, ih, Matrix.add_mul, Matrix.mul_assoc]
    rw [h21, h11, recursiveReflectionMatrix_succ]
    dsimp only [M] at hdet_i ⊢
    rw [Matrix.mul_assoc _ _ (_ * P.toBlocks₁₁), ← Matrix.mul_assoc _ _ P.toBlocks₁₁,
      Matrix.nonsing_inv_mul _ hdet_i, Matrix.one_mul]

/-- Algebraic equivalence between Ichimiya's recursive reflection matrix $\hat{R}_i$ and the
direct block ratio $(P^{(i)})_{21} ((P^{(i)})_{11})^{-1}$ of the cumulative transfer matrix
product $P^{(i)} = \hat{A}_i \cdots \hat{A}_0$ (`\hat{R}_{L-1} = \hat{Z}\hat{X}^{-1}`). -/
theorem recursiveReflectionMatrix_eq_totalTransfer_mul_inv
    (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (hX₀ : IsUnit (Ahat 0).toBlocks₁₁)
    (hinv : ∀ k, IsUnit ((Ahat (k + 1)).toBlocks₁₁ +
      (Ahat (k + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat k))
    (i : ℕ) (hP₁₁ : IsUnit (totalTransferMatrix Ahat (i + 1)).toBlocks₁₁) :
    recursiveReflectionMatrix Ahat i =
      (totalTransferMatrix Ahat (i + 1)).toBlocks₂₁ *
        ((totalTransferMatrix Ahat (i + 1)).toBlocks₁₁)⁻¹ := by
  have hdetP : IsUnit (totalTransferMatrix Ahat (i + 1)).toBlocks₁₁.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP₁₁
  rw [totalTransferMatrix_toBlocks₂₁_eq Ahat hX₀ hinv i, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdetP, Matrix.mul_one]

end RecursiveReflection

end Papers.arxiv_2306_00271
