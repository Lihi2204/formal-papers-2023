module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13616.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Population Real Watanabe-Strogatz Dynamics, Reduced 3-ODE System, and Invariants

This module formalizes Section 5 (`sec:real_system`) and Appendix C (`append:derivation2`) of
`arXiv:2306.13616v1`:

1. **Coupling matrix algebra**: orthogonality $\mathbf{K}^\top \mathbf{K} = I$ and
   skew-symmetric phase-lag decomposition $\mathbf{K} + \mathbf{K}^\top = 2\cos\alpha\,I$ for
   `evenCouplingMatrix`, together with the induced inner-product identities for $\mathbf{K}$,
   $\mathbf{K}^\top$, and $\mathbf{K}^2$.
2. **Appendix C derivative identities (`eq:derv1`)**: exact time derivatives of
   $\|\boldsymbol{\psi}_1\|^2$, $\|\boldsymbol{\psi}_2\|^2$, and
   $\langle \boldsymbol{\psi}_1, \mathbf{K}\boldsymbol{\psi}_2 \rangle$ along solutions of the
   two-population real Watanabe-Strogatz ODE `twoPopRealRHS` (using the corrected factor
   $h_1 = h(\|\boldsymbol{\psi}_1\|^2, M)$ in the first term of
   $\partial_t \langle \boldsymbol{\psi}_1, \mathbf{K}\boldsymbol{\psi}_2 \rangle$).
3. **Trigonometric closure (`eq:derv2`) and reduced 3-ODE system (`eq:magnitude_dynamics_real`)**:
   closed-form evolution equations for $(\rho_1, \rho_2, \xi) = (\|\boldsymbol{\psi}_1\|,
   \|\boldsymbol{\psi}_2\|, \langle \boldsymbol{\psi}_1, \mathbf{K}\boldsymbol{\psi}_2 \rangle)$
   on the branch $\sin\theta \ge 0$.
4. **$\mathbb{R}^4$ block-rotation symmetry and conserved quantities
   (`eq:con1_real`–`eq:con2_real`)**:
   commutation of `blockRot4 θ₁ θ₂` with `evenCouplingMatrix 2 α`, equivariance of
   `twoPopRealRHS`, the Cauchy-Schwarz sum-of-squares factorization
   $C_2(\mathbf{x}, \mathbf{y}) \ge 0$, and the polar alignment identity
   $\langle \mathbf{x}, \mathbf{y} \rangle = \|\mathbf{x}\|\|\mathbf{y}\|\cos\Theta$ when
   $C_1 = C_2 = 0$.

## Source correspondence

Formalizes Section 5 (`sec:real_system`, Eqs. `eq:WS_two_population_real`,
`eq:magnitude_dynamics_real`, `eq:con1_real`, `eq:con2_real`) and Appendix C
(`append:derivation2`, Eqs. `eq:derv1`, `eq:derv2`) of
`IOPLaTeXGuidelines.tex` (`arXiv:2306.13616v1`).

## Formalization Notes

See `README.md#formalization-notes` (items 2–5 and 7: corrected $h_1$ factor in Eq.
`eq:derv1`, $\phi_2 = \arctan(y_4 / y_3)$ in $\mathbb{R}^4$, branch condition $\sin\theta \ge 0$ in
Eq. `eq:derv2`, missing $\xi$ factor in Eq. `eq:magnitude_dynamics_real`, and $\sup |C_2(t)|$).
-/

public section

namespace Papers.arxiv_2306_13616

open scoped Matrix InnerProductSpace

/-! ### Coupling matrix identities and inner-product relations -/

/-- The $2 \times 2$ phase-lag rotation block `evenRotBlock α` is orthogonal. -/
theorem evenRotBlock_transpose_mul_self (α : ℝ) :
    (evenRotBlock α)ᵀ * evenRotBlock α = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, evenRotBlock_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  · linear_combination Real.cos_sq_add_sin_sq α
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq α

/-- The symmetric part of `evenRotBlock α` equals $(2\cos\alpha) I_2$. -/
theorem evenRotBlock_add_transpose (α : ℝ) :
    evenRotBlock α + (evenRotBlock α)ᵀ = (2 * Real.cos α) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      evenRotBlock_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, smul_eq_mul] <;>
    ring

/-- The even-dimensional coupling matrix `evenCouplingMatrix p α` is orthogonal. -/
theorem evenCouplingMatrix_transpose_mul_self (p : ℕ) (α : ℝ) :
    (evenCouplingMatrix p α)ᵀ * evenCouplingMatrix p α = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hblk : i.val / 2 = j.val / 2
  · set b := i.val / 2
    have hb2 : 2 * b + 1 < 2 * p := by omega
    let k₀ : Fin (2 * p) := ⟨2 * b, by omega⟩
    let k₁ : Fin (2 * p) := ⟨2 * b + 1, hb2⟩
    have hsum :
        (∑ k : Fin (2 * p), evenCouplingMatrix p α k i * evenCouplingMatrix p α k j) =
          evenCouplingMatrix p α k₀ i * evenCouplingMatrix p α k₀ j +
            evenCouplingMatrix p α k₁ i * evenCouplingMatrix p α k₁ j := by
      have hne : k₀ ≠ k₁ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [k₀, k₁] at hv
        omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₁⟩)]
      have hzero :
          ∑ x ∈ (Finset.univ.erase k₀).erase k₁,
            evenCouplingMatrix p α x i * evenCouplingMatrix p α x j = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        have hxk₁ : x.val ≠ 2 * b + 1 := fun hv ↦ hx.1 (Fin.ext hv)
        have hxk₀ : x.val ≠ 2 * b := fun hv ↦ hx.2.1 (Fin.ext hv)
        have hxb : x.val / 2 ≠ i.val / 2 := by omega
        simp [evenCouplingMatrix_apply, hxb]
      rw [hzero, add_zero]
    rw [hsum]
    have hk₀_div : k₀.val / 2 = b := by dsimp [k₀]; omega
    have hk₁_div : k₁.val / 2 = b := by dsimp [k₁]; omega
    have hk₀_mod : k₀.val % 2 = 0 := by dsimp [k₀]; omega
    have hk₁_mod : k₁.val % 2 = 1 := by dsimp [k₁]; omega
    simp only [evenCouplingMatrix_apply, hk₀_div, hk₁_div, hk₀_mod, hk₁_mod, hblk,
      ↓reduceIte, one_ne_zero]
    split_ifs <;> simp_all only [mul_neg, neg_mul, neg_neg, not_true_eq_false]
    all_goals try exact False.elim (‹i ≠ j› (Fin.ext (by omega)))
    · linear_combination Real.cos_sq_add_sin_sq α
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq α
  · have hij : i ≠ j := fun h ↦ hblk (by rw [h])
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k.val / 2 = i.val / 2
    · have hkj : ¬ k.val / 2 = j.val / 2 := by omega
      simp [evenCouplingMatrix_apply, hkj]
    · simp [evenCouplingMatrix_apply, hki]

/-- The symmetric part of `evenCouplingMatrix p α` equals $(2\cos\alpha) I_{2p}$. -/
theorem evenCouplingMatrix_add_transpose (p : ℕ) (α : ℝ) :
    evenCouplingMatrix p α + (evenCouplingMatrix p α)ᵀ =
      (2 * Real.cos α) • (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    evenCouplingMatrix_apply, smul_eq_mul]
  by_cases hblk : i.val / 2 = j.val / 2
  · simp only [hblk, ↓reduceIte]
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · have hij : i = j := Fin.ext (by omega)
      simp only [hj, hij, ↓reduceIte]
      ring
    · have hij : i ≠ j := fun h ↦ by subst h; contradiction
      simp only [hi, hj, hij, ↓reduceIte]
      ring
    · have hij : i ≠ j := fun h ↦ by subst h; contradiction
      simp only [hi, hj, hij, ↓reduceIte]
      ring
    · have hij : i = j := Fin.ext (by omega)
      simp only [hj, hij, ↓reduceIte]
      ring
  · have hij : i ≠ j := fun h ↦ hblk (by rw [h])
    simp [hblk, Ne.symm hblk, hij]

/-- If $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha) I_M$, then
$\langle \mathbf{x}, \mathbf{K}\mathbf{x} \rangle = \cos\alpha\,\|\mathbf{x}\|^2$. -/
theorem inner_applyMat_self_of_add_transpose {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α : ℝ}
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (x : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (applyMat K x) = Real.cos α * ‖x‖ ^ 2 := by
  have h1 : inner ℝ x (applyMat (K + Kᵀ) x) = 2 * Real.cos α * ‖x‖ ^ 2 := by
    rw [hK_sym, applyMat_smul, applyMat_one, inner_smul_right, real_inner_self_eq_norm_sq]
  have hadd : applyMat (K + Kᵀ) x = applyMat K x + applyMat Kᵀ x := by
    ext i
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  have hadj : inner ℝ x (applyMat Kᵀ x) = inner ℝ x (applyMat K x) := by
    rw [real_inner_comm, inner_applyMat_left]
    simp
  rw [hadd, inner_add_right, hadj] at h1
  linarith

/-- If $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha) I_M$, then
$\langle \mathbf{x}, \mathbf{K}^\top \mathbf{y} \rangle = 2\cos\alpha\,\langle \mathbf{x},
\mathbf{y} \rangle - \langle \mathbf{x}, \mathbf{K}\mathbf{y} \rangle$. -/
theorem inner_applyMat_transpose_of_add_transpose {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α : ℝ}
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (applyMat Kᵀ y) =
      2 * Real.cos α * inner ℝ x y - inner ℝ x (applyMat K y) := by
  have h1 : inner ℝ x (applyMat (K + Kᵀ) y) = 2 * Real.cos α * inner ℝ x y := by
    rw [hK_sym, applyMat_smul, applyMat_one, inner_smul_right]
  have hadd : applyMat (K + Kᵀ) y = applyMat K y + applyMat Kᵀ y := by
    ext i
    simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hadd, inner_add_right] at h1
  linarith

/-- If $\mathbf{K}^\top \mathbf{K} = I_M$ and $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha) I_M$,
then $\langle \mathbf{x}, \mathbf{K}^2 \mathbf{y} \rangle = 2\cos\alpha\,\langle \mathbf{x},
\mathbf{K}\mathbf{y} \rangle - \langle \mathbf{x}, \mathbf{y} \rangle$. -/
theorem inner_applyMat_sq_of_orth {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α : ℝ}
    (hK_orth : Kᵀ * K = 1)
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (applyMat (K * K) y) =
      2 * Real.cos α * inner ℝ x (applyMat K y) - inner ℝ x y := by
  have hKKT : K * Kᵀ = 1 := mul_eq_one_comm.mp hK_orth
  have hsq : K * K + 1 = (2 * Real.cos α) • K := by
    calc
      K * K + 1 = K * K + K * Kᵀ := by rw [hKKT]
      _ = K * (K + Kᵀ) := by rw [← Matrix.mul_add]
      _ = K * ((2 * Real.cos α) • 1) := by rw [hK_sym]
      _ = (2 * Real.cos α) • K := by rw [Matrix.mul_smul, Matrix.mul_one]
  have h1 : inner ℝ x (applyMat (K * K + 1) y) = 2 * Real.cos α * inner ℝ x (applyMat K y) := by
    rw [hsq, applyMat_smul, inner_smul_right]
  have hadd : applyMat (K * K + 1) y = applyMat (K * K) y + y := by
    ext i
    simp only [applyMat_apply, Matrix.add_apply, PiLp.add_apply, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hadd, inner_add_right] at h1
  linarith

/-- If $\mathbf{K}^\top \mathbf{K} = I_M$ and $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha) I_M$,
then $\langle \mathbf{x}, \mathbf{K}^2 \mathbf{x} \rangle = \cos(2\alpha)\,\|\mathbf{x}\|^2$. -/
theorem inner_applyMat_self_sq_of_orth {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α : ℝ}
    (hK_orth : Kᵀ * K = 1)
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (x : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (applyMat (K * K) x) = Real.cos (2 * α) * ‖x‖ ^ 2 := by
  rw [inner_applyMat_sq_of_orth hK_orth hK_sym, inner_applyMat_self_of_add_transpose hK_sym,
    real_inner_self_eq_norm_sq, Real.cos_two_mul]
  ring

/-- Orthogonal coupling matrices preserve inner products:
$\langle \mathbf{K}\mathbf{x}, \mathbf{K}\mathbf{y} \rangle = \langle \mathbf{x}, \mathbf{y}
\rangle$. -/
theorem inner_applyMat_applyMat_of_orth {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK_orth : Kᵀ * K = 1)
    (x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (applyMat K x) (applyMat K y) = inner ℝ x y := by
  rw [inner_applyMat_left]
  change inner ℝ x (applyMat Kᵀ (applyMat K y)) = inner ℝ x y
  rw [← applyMat_mul, hK_orth, applyMat_one]

/-! ### Appendix C derivative identities (`eq:derv1`) -/

private lemma inner_self_microVectorField {M : ℕ} (g x : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (microVectorField g x) = (1 - ‖x‖ ^ 2) * inner ℝ x g := by
  rw [microVectorField_def, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm g x]
  ring

private lemma inner_microVectorField_left {M : ℕ} (g x y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ (microVectorField g x) y = inner ℝ g y - inner ℝ g x * inner ℝ x y := by
  rw [microVectorField_def, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  ring

private lemma inner_right_microVectorField {M : ℕ} (x g y : EuclideanSpace ℝ (Fin M)) :
    inner ℝ x (microVectorField g y) = inner ℝ x g - inner ℝ g y * inner ℝ x y := by
  rw [microVectorField_def, inner_add_right, inner_smul_right]
  ring

/-- Time derivative of $\|\boldsymbol{\psi}_1(t)\|^2$ along the two-population real
Watanabe-Strogatz dynamics (`eq:derv1`, first equation). -/
theorem hasDerivAt_norm_sq_pop1 {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} {α μ ν t : ℝ}
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) t) :
    HasDerivAt (fun s ↦ ‖ψ₁ s‖ ^ 2)
      (2 * (1 - ‖ψ₁ t‖ ^ 2) *
        (μ * realOrderScale (‖ψ₁ t‖ ^ 2) M * Real.cos α * ‖ψ₁ t‖ ^ 2 +
          ν * realOrderScale (‖ψ₂ t‖ ^ 2) M * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)))) t := by
  have hsq : (fun s ↦ ‖ψ₁ s‖ ^ 2) = fun s ↦ inner ℝ (ψ₁ s) (ψ₁ s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (ψ₁ s)).symm
  rw [hsq]
  have hd := hψ₁.inner ℝ hψ₁
  have hval :
      inner ℝ (ψ₁ t) (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) +
        inner ℝ (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) (ψ₁ t) =
      2 * (1 - ‖ψ₁ t‖ ^ 2) *
        (μ * realOrderScale (‖ψ₁ t‖ ^ 2) M * Real.cos α * ‖ψ₁ t‖ ^ 2 +
          ν * realOrderScale (‖ψ₂ t‖ ^ 2) M * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t))) := by
    nth_rw 2 [real_inner_comm]
    rw [twoPopRealRHS_def,
      inner_self_microVectorField, inner_add_right, inner_smul_right, inner_smul_right,
      inner_applyMat_self_of_add_transpose hK_sym]
    ring
  convert hd using 1
  exact hval.symm

/-- Time derivative of $\|\boldsymbol{\psi}_2(t)\|^2$ along the two-population real
Watanabe-Strogatz dynamics (`eq:derv1`, second equation). -/
theorem hasDerivAt_norm_sq_pop2 {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} {α μ ν t : ℝ}
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hψ₂ : HasDerivAt ψ₂ (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) t) :
    HasDerivAt (fun s ↦ ‖ψ₂ s‖ ^ 2)
      (2 * (1 - ‖ψ₂ t‖ ^ 2) *
        (μ * realOrderScale (‖ψ₂ t‖ ^ 2) M * Real.cos α * ‖ψ₂ t‖ ^ 2 +
          ν * realOrderScale (‖ψ₁ t‖ ^ 2) M * inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)))) t := by
  have hsq : (fun s ↦ ‖ψ₂ s‖ ^ 2) = fun s ↦ inner ℝ (ψ₂ s) (ψ₂ s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (ψ₂ s)).symm
  rw [hsq]
  have hd := hψ₂.inner ℝ hψ₂
  have hadj : inner ℝ (ψ₂ t) (applyMat K (ψ₁ t)) = inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) := by
    rw [real_inner_comm, inner_applyMat_left]
    rfl
  have hval :
      inner ℝ (ψ₂ t) (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) +
        inner ℝ (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) (ψ₂ t) =
      2 * (1 - ‖ψ₂ t‖ ^ 2) *
        (μ * realOrderScale (‖ψ₂ t‖ ^ 2) M * Real.cos α * ‖ψ₂ t‖ ^ 2 +
          ν * realOrderScale (‖ψ₁ t‖ ^ 2) M * inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t))) := by
    nth_rw 2 [real_inner_comm]
    rw [twoPopRealRHS_def,
      inner_self_microVectorField, inner_add_right, inner_smul_right, inner_smul_right,
      inner_applyMat_self_of_add_transpose hK_sym, hadj]
    ring
  convert hd using 1
  exact hval.symm

private lemma hasDerivAt_applyMat {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin M)} {ψ' : EuclideanSpace ℝ (Fin M)} {t : ℝ}
    (hψ : HasDerivAt ψ ψ' t) :
    HasDerivAt (fun s ↦ applyMat K (ψ s)) (applyMat K ψ') t := by
  have hcoord : ∀ i : Fin M, HasDerivAt (fun s ↦ ψ s i) (ψ' i) t := fun i ↦
    (PiLp.proj (2 : ENNReal) (fun _ : Fin M ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hψ
  have hpi :
      HasDerivAt (fun s ↦ fun i : Fin M ↦ ∑ j : Fin M, K i j * ψ s j)
        (fun i : Fin M ↦ ∑ j : Fin M, K i j * ψ' j) t :=
    hasDerivAt_pi.mpr fun i ↦ HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (K i j)
  let toEucl := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp := toEucl.hasFDerivAt.comp_hasDerivAt t hpi
  have hfn : (fun s ↦ applyMat K (ψ s)) = ⇑toEucl ∘ fun s i ↦ ∑ j : Fin M, K i j * ψ s j := by
    ext s
    rfl
  rw [hfn]
  exact hcomp

private lemma applyMat_microVectorField_of_orth {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : Aᵀ * A = 1) (w x : EuclideanSpace ℝ (Fin M)) :
    applyMat A (microVectorField w x) = microVectorField (applyMat A w) (applyMat A x) := by
  rw [microVectorField_def, microVectorField_def, applyMat_add, applyMat_smul_vec,
    inner_applyMat_applyMat_of_orth hA]

/-- Time derivative of the cross term $\langle \boldsymbol{\psi}_1(t), \mathbf{K}
\boldsymbol{\psi}_2(t) \rangle$ along the two-population real Watanabe-Strogatz dynamics
(`eq:derv1`, third equation, with the corrected $h_1$ factor in the first term). -/
theorem hasDerivAt_inner_applyMat_cross {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} {α μ ν t : ℝ}
    (hK_orth : Kᵀ * K = 1)
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) t) :
    HasDerivAt (fun s ↦ inner ℝ (ψ₁ s) (applyMat K (ψ₂ s)))
      (- μ * realOrderScale (‖ψ₁ t‖ ^ 2) M *
          (‖ψ₁ t‖ ^ 2 * Real.cos α * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) -
            inner ℝ (ψ₁ t) (ψ₂ t)) -
        ν * realOrderScale (‖ψ₂ t‖ ^ 2) M *
          (inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) ^ 2 - ‖ψ₂ t‖ ^ 2) -
        μ * realOrderScale (‖ψ₂ t‖ ^ 2) M *
          (‖ψ₂ t‖ ^ 2 * Real.cos α * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) -
            inner ℝ (ψ₁ t) (applyMat (K * K) (ψ₂ t))) -
        ν * realOrderScale (‖ψ₁ t‖ ^ 2) M *
          (inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) * inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) -
            ‖ψ₁ t‖ ^ 2 * Real.cos (2 * α))) t := by
  have hd := hψ₁.inner ℝ (hasDerivAt_applyMat K hψ₂)
  set h₁ := realOrderScale (‖ψ₁ t‖ ^ 2) M
  set h₂ := realOrderScale (‖ψ₂ t‖ ^ 2) M
  have hK11 : inner ℝ (applyMat K (ψ₁ t)) (ψ₁ t) = Real.cos α * ‖ψ₁ t‖ ^ 2 := by
    rw [real_inner_comm]
    exact inner_applyMat_self_of_add_transpose hK_sym (ψ₁ t)
  have hK22 : inner ℝ (applyMat K (ψ₂ t)) (ψ₂ t) = Real.cos α * ‖ψ₂ t‖ ^ 2 := by
    rw [real_inner_comm]
    exact inner_applyMat_self_of_add_transpose hK_sym (ψ₂ t)
  have hK2_norm : ‖applyMat K (ψ₂ t)‖ ^ 2 = ‖ψ₂ t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_applyMat_applyMat_of_orth hK_orth,
      real_inner_self_eq_norm_sq]
  have hK21 : inner ℝ (applyMat K (ψ₂ t)) (ψ₁ t) = inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) :=
    real_inner_comm _ _
  have hK12T : inner ℝ (applyMat K (ψ₁ t)) (ψ₂ t) = inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) := by
    rw [inner_applyMat_left]
    rfl
  have hleft :
      inner ℝ (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) (applyMat K (ψ₂ t)) =
        - μ * h₁ *
            (‖ψ₁ t‖ ^ 2 * Real.cos α * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) -
              inner ℝ (ψ₁ t) (ψ₂ t)) -
          ν * h₂ * (inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) ^ 2 - ‖ψ₂ t‖ ^ 2) := by
    rw [twoPopRealRHS_def, inner_microVectorField_left, inner_add_left, inner_smul_left,
      inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
      inner_applyMat_applyMat_of_orth hK_orth,
      real_inner_self_eq_norm_sq, hK2_norm, hK11, hK21]
    ring
  have hright :
      inner ℝ (ψ₁ t) (applyMat K (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t))) =
        - μ * h₂ *
            (‖ψ₂ t‖ ^ 2 * Real.cos α * inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) -
              inner ℝ (ψ₁ t) (applyMat (K * K) (ψ₂ t))) -
          ν * h₁ *
            (inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) * inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) -
              ‖ψ₁ t‖ ^ 2 * Real.cos (2 * α)) := by
    have hK_rhs :
        applyMat K (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) =
          microVectorField
            ((μ * h₂) • applyMat (K * K) (ψ₂ t) + (ν * h₁) • applyMat (K * K) (ψ₁ t))
            (applyMat K (ψ₂ t)) := by
      rw [twoPopRealRHS_def, applyMat_microVectorField_of_orth hK_orth, applyMat_add,
        applyMat_smul_vec, applyMat_smul_vec, ← applyMat_mul, ← applyMat_mul]
    have hKK22 :
        inner ℝ (applyMat (K * K) (ψ₂ t)) (applyMat K (ψ₂ t)) = Real.cos α * ‖ψ₂ t‖ ^ 2 := by
      rw [applyMat_mul, inner_applyMat_applyMat_of_orth hK_orth, hK22]
    have hKK12 :
        inner ℝ (applyMat (K * K) (ψ₁ t)) (applyMat K (ψ₂ t)) =
          inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) := by
      rw [applyMat_mul, inner_applyMat_applyMat_of_orth hK_orth, hK12T]
    rw [hK_rhs, inner_right_microVectorField, inner_add_right, inner_smul_right,
      inner_smul_right, inner_applyMat_self_sq_of_orth hK_orth hK_sym,
      inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial, hKK22, hKK12]
    ring
  rw [hleft, hright] at hd
  convert hd using 1
  ring

/-! ### Trigonometric closure (`eq:derv2`) and reduced 3-ODE system -/

/-- On the branch $\sin\theta \ge 0$, $\sqrt{\rho_1^2 \rho_2^2 - (\rho_1 \rho_2 \cos\theta)^2} =
\rho_1 \rho_2 \sin\theta$. -/
theorem sqrt_norm_sq_prod_sub_sq {ρ₁ ρ₂ θ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hsin : 0 ≤ Real.sin θ) :
    Real.sqrt (ρ₁ ^ 2 * ρ₂ ^ 2 - (ρ₁ * ρ₂ * Real.cos θ) ^ 2) = ρ₁ * ρ₂ * Real.sin θ := by
  have hsq :
      ρ₁ ^ 2 * ρ₂ ^ 2 - (ρ₁ * ρ₂ * Real.cos θ) ^ 2 = (ρ₁ * ρ₂ * Real.sin θ) ^ 2 := by
    calc
      ρ₁ ^ 2 * ρ₂ ^ 2 - (ρ₁ * ρ₂ * Real.cos θ) ^ 2
          = ρ₁ ^ 2 * ρ₂ ^ 2 * (1 - Real.cos θ ^ 2) := by ring
      _ = ρ₁ ^ 2 * ρ₂ ^ 2 * Real.sin θ ^ 2 := by
          linear_combination -(ρ₁ ^ 2 * ρ₂ ^ 2) * Real.sin_sq_add_cos_sq θ
      _ = (ρ₁ * ρ₂ * Real.sin θ) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (mul_nonneg (mul_nonneg hρ₁ hρ₂) hsin)]

/-- Trigonometric closure identity 1 (`eq:derv2`):
$\rho_1 \rho_2 \cos(\theta - \alpha) = \xi \cos\alpha + \sin\alpha \sqrt{\rho_1^2\rho_2^2 - \xi^2}$
when $\xi = \rho_1 \rho_2 \cos\theta$ and $\sin\theta \ge 0$. -/
theorem trig_closure_inner {ρ₁ ρ₂ θ α ξ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hξ : ξ = ρ₁ * ρ₂ * Real.cos θ) (hsin : 0 ≤ Real.sin θ) :
    ρ₁ * ρ₂ * Real.cos (θ - α) =
      ξ * Real.cos α + Real.sin α * Real.sqrt (ρ₁ ^ 2 * ρ₂ ^ 2 - ξ ^ 2) := by
  rw [hξ, sqrt_norm_sq_prod_sub_sq hρ₁ hρ₂ hsin, Real.cos_sub]
  ring

/-- Trigonometric closure identity 2 (`eq:derv2`):
$\rho_1 \rho_2 \cos(\theta - 2\alpha) = \xi \cos(2\alpha) +
\sin(2\alpha) \sqrt{\rho_1^2\rho_2^2 - \xi^2}$ when $\xi = \rho_1 \rho_2 \cos\theta$ and
$\sin\theta \ge 0$. -/
theorem trig_closure_inner_transpose {ρ₁ ρ₂ θ α ξ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hξ : ξ = ρ₁ * ρ₂ * Real.cos θ) (hsin : 0 ≤ Real.sin θ) :
    ρ₁ * ρ₂ * Real.cos (θ - 2 * α) =
      ξ * Real.cos (2 * α) + Real.sin (2 * α) * Real.sqrt (ρ₁ ^ 2 * ρ₂ ^ 2 - ξ ^ 2) := by
  rw [hξ, sqrt_norm_sq_prod_sub_sq hρ₁ hρ₂ hsin, Real.cos_sub]
  ring

/-- Trigonometric closure identity 3 (`eq:derv2`):
$\rho_1 \rho_2 \cos(\theta + \alpha) = \xi \cos\alpha - \sin\alpha \sqrt{\rho_1^2\rho_2^2 - \xi^2}$
when $\xi = \rho_1 \rho_2 \cos\theta$ and $\sin\theta \ge 0$. -/
theorem trig_closure_inner_sq {ρ₁ ρ₂ θ α ξ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hξ : ξ = ρ₁ * ρ₂ * Real.cos θ) (hsin : 0 ≤ Real.sin θ) :
    ρ₁ * ρ₂ * Real.cos (θ + α) =
      ξ * Real.cos α - Real.sin α * Real.sqrt (ρ₁ ^ 2 * ρ₂ ^ 2 - ξ ^ 2) := by
  rw [hξ, sqrt_norm_sq_prod_sub_sq hρ₁ hρ₂ hsin, Real.cos_add]
  ring

/-- Under $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha) I_M$, the angular parametrization
$\langle \mathbf{x}, \mathbf{K}\mathbf{y} \rangle = \rho_1\rho_2\cos\theta$ and
$\langle \mathbf{x}, \mathbf{y} \rangle = \rho_1\rho_2\cos(\theta - \alpha)$ forces
$\langle \mathbf{x}, \mathbf{K}^\top \mathbf{y} \rangle = \rho_1\rho_2\cos(\theta - 2\alpha)$. -/
theorem inner_applyMat_transpose_of_planar_angle {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α ρ₁ ρ₂ θ : ℝ}
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {x y : EuclideanSpace ℝ (Fin M)}
    (hxyK : inner ℝ x (applyMat K y) = ρ₁ * ρ₂ * Real.cos θ)
    (hxy : inner ℝ x y = ρ₁ * ρ₂ * Real.cos (θ - α)) :
    inner ℝ x (applyMat Kᵀ y) = ρ₁ * ρ₂ * Real.cos (θ - 2 * α) := by
  rw [inner_applyMat_transpose_of_add_transpose hK_sym, hxyK, hxy]
  have htrig : 2 * Real.cos α * Real.cos (θ - α) - Real.cos θ = Real.cos (θ - 2 * α) := by
    have h1 : θ - 2 * α = (θ - α) - α := by ring
    simp only [h1, Real.cos_sub, Real.sin_sub]
    linear_combination Real.cos θ * Real.cos_sq_add_sin_sq α
  linear_combination ρ₁ * ρ₂ * htrig

/-- Under $\mathbf{K}^\top \mathbf{K} = I_M$ and $\mathbf{K} + \mathbf{K}^\top = (2\cos\alpha)
I_M$, the angular parametrization $\langle \mathbf{x}, \mathbf{K}\mathbf{y} \rangle =
\rho_1\rho_2\cos\theta$ and $\langle \mathbf{x}, \mathbf{y} \rangle =
\rho_1\rho_2\cos(\theta - \alpha)$ forces $\langle \mathbf{x}, \mathbf{K}^2 \mathbf{y} \rangle =
\rho_1\rho_2\cos(\theta + \alpha)$. -/
theorem inner_applyMat_sq_of_planar_angle {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} {α ρ₁ ρ₂ θ : ℝ}
    (hK_orth : Kᵀ * K = 1)
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {x y : EuclideanSpace ℝ (Fin M)}
    (hxyK : inner ℝ x (applyMat K y) = ρ₁ * ρ₂ * Real.cos θ)
    (hxy : inner ℝ x y = ρ₁ * ρ₂ * Real.cos (θ - α)) :
    inner ℝ x (applyMat (K * K) y) = ρ₁ * ρ₂ * Real.cos (θ + α) := by
  rw [inner_applyMat_sq_of_orth hK_orth hK_sym, hxyK, hxy]
  have htrig : 2 * Real.cos α * Real.cos θ - Real.cos (θ - α) = Real.cos (θ + α) := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  linear_combination ρ₁ * ρ₂ * htrig

/-- Reduced 3-ODE system (`eq:magnitude_dynamics_real`) for $(\rho_1, \rho_2, \xi) =
(\|\boldsymbol{\psi}_1\|, \|\boldsymbol{\psi}_2\|, \langle \boldsymbol{\psi}_1, \mathbf{K}
\boldsymbol{\psi}_2 \rangle)$ derived from Eq. (`eq:derv1`) and Eq. (`eq:derv2`). -/
theorem hasDerivAt_reduced_magnitude_ode {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} {α μ ν t θ : ℝ}
    (hK_orth : Kᵀ * K = 1)
    (hK_sym : K + Kᵀ = (2 * Real.cos α) • (1 : Matrix (Fin M) (Fin M) ℝ))
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin M)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopRealRHS K μ ν (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopRealRHS K μ ν (ψ₂ t) (ψ₁ t)) t)
    (hρ₁_pos : 0 < ‖ψ₁ t‖) (hρ₂_pos : 0 < ‖ψ₂ t‖)
    (hξ_angle : inner ℝ (ψ₁ t) (applyMat K (ψ₂ t)) = ‖ψ₁ t‖ * ‖ψ₂ t‖ * Real.cos θ)
    (hip_angle : inner ℝ (ψ₁ t) (ψ₂ t) = ‖ψ₁ t‖ * ‖ψ₂ t‖ * Real.cos (θ - α))
    (hsin : 0 ≤ Real.sin θ) :
    let ρ₁ : ℝ → ℝ := fun s ↦ ‖ψ₁ s‖
    let ρ₂ : ℝ → ℝ := fun s ↦ ‖ψ₂ s‖
    let ξ : ℝ → ℝ := fun s ↦ inner ℝ (ψ₁ s) (applyMat K (ψ₂ s))
    let h₁ := realOrderScale (ρ₁ t ^ 2) M
    let h₂ := realOrderScale (ρ₂ t ^ 2) M
    let sq := Real.sqrt (ρ₁ t ^ 2 * ρ₂ t ^ 2 - ξ t ^ 2)
    HasDerivAt ρ₁
      (((1 - ρ₁ t ^ 2) / ρ₁ t) * (μ * h₁ * ρ₁ t ^ 2 * Real.cos α + ν * h₂ * ξ t)) t ∧
    HasDerivAt ρ₂
      (((1 - ρ₂ t ^ 2) / ρ₂ t) *
        (μ * h₂ * ρ₂ t ^ 2 * Real.cos α +
          ν * h₁ * (ξ t * Real.cos (2 * α) + Real.sin (2 * α) * sq))) t ∧
    HasDerivAt ξ
      (μ * h₁ * (ξ t * (1 - ρ₁ t ^ 2) * Real.cos α + Real.sin α * sq) +
        μ * h₂ * (ξ t * (1 - ρ₂ t ^ 2) * Real.cos α - Real.sin α * sq) +
        ν * h₁ * ((ρ₁ t ^ 2 - ξ t ^ 2) * Real.cos (2 * α) - ξ t * Real.sin (2 * α) * sq) +
        ν * h₂ * (ρ₂ t ^ 2 - ξ t ^ 2)) t := by
  dsimp only
  set r₁ := ‖ψ₁ t‖
  set r₂ := ‖ψ₂ t‖
  set x₀ := inner ℝ (ψ₁ t) (applyMat K (ψ₂ t))
  set h₁ := realOrderScale (r₁ ^ 2) M
  set h₂ := realOrderScale (r₂ ^ 2) M
  set sq := Real.sqrt (r₁ ^ 2 * r₂ ^ 2 - x₀ ^ 2)
  have h1_nonneg : 0 ≤ r₁ := hρ₁_pos.le
  have h2_nonneg : 0 ≤ r₂ := hρ₂_pos.le
  have hip_eq : inner ℝ (ψ₁ t) (ψ₂ t) = x₀ * Real.cos α + Real.sin α * sq := by
    rw [hip_angle]
    exact trig_closure_inner h1_nonneg h2_nonneg hξ_angle hsin
  have hKT_eq :
      inner ℝ (ψ₁ t) (applyMat Kᵀ (ψ₂ t)) = x₀ * Real.cos (2 * α) + Real.sin (2 * α) * sq := by
    rw [inner_applyMat_transpose_of_planar_angle hK_sym hξ_angle hip_angle]
    exact trig_closure_inner_transpose h1_nonneg h2_nonneg hξ_angle hsin
  have hK2_eq :
      inner ℝ (ψ₁ t) (applyMat (K * K) (ψ₂ t)) = x₀ * Real.cos α - Real.sin α * sq := by
    rw [inner_applyMat_sq_of_planar_angle hK_orth hK_sym hξ_angle hip_angle]
    exact trig_closure_inner_sq h1_nonneg h2_nonneg hξ_angle hsin
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun s ↦ ‖ψ₁ s‖) = fun s ↦ Real.sqrt (‖ψ₁ s‖ ^ 2) :=
      funext fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfn]
    have hd := (hasDerivAt_norm_sq_pop1 hK_sym hψ₁).sqrt (sq_pos_of_pos hρ₁_pos).ne'
    rw [Real.sqrt_sq h1_nonneg] at hd
    convert hd using 1
    dsimp only [r₁, r₂, x₀, h₁, h₂]
    field_simp [hρ₁_pos.ne']
  · have hfn : (fun s ↦ ‖ψ₂ s‖) = fun s ↦ Real.sqrt (‖ψ₂ s‖ ^ 2) :=
      funext fun s ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfn]
    have hd := (hasDerivAt_norm_sq_pop2 hK_sym hψ₂).sqrt (sq_pos_of_pos hρ₂_pos).ne'
    rw [Real.sqrt_sq h2_nonneg] at hd
    rw [hKT_eq] at hd
    convert hd using 1
    dsimp only [r₁, r₂, x₀, h₁, h₂]
    field_simp [hρ₂_pos.ne']
  · have hd := hasDerivAt_inner_applyMat_cross hK_orth hK_sym hψ₁ hψ₂
    rw [hip_eq, hKT_eq, hK2_eq] at hd
    convert hd using 1
    dsimp only [r₁, r₂, x₀, h₁, h₂]
    ring

/-! ### $\mathbb{R}^4$ block-rotation symmetry and conserved quantities
(`eq:con1_real`–`eq:con2_real`) -/

/-- Block-diagonal rotation matrix $Q(\theta_1, \theta_2) = \mathrm{diag}(R(-\theta_1),
R(-\theta_2)) \in \mathbb{R}^{4 \times 4}$ (`sec:real_system`). -/
@[expose] noncomputable def blockRot4 (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i.val / 2 = j.val / 2 then
      let θ := if i.val / 2 = 0 then θ₁ else θ₂
      if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos θ else -Real.sin θ)
      else (if j.val % 2 = 0 then Real.sin θ else Real.cos θ)
    else 0

/-- Definitional unfolding of `blockRot4`. -/
theorem blockRot4_def (θ₁ θ₂ : ℝ) :
    blockRot4 θ₁ θ₂ = Matrix.of fun i j ↦
      if i.val / 2 = j.val / 2 then
        let θ := if i.val / 2 = 0 then θ₁ else θ₂
        if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos θ else -Real.sin θ)
        else (if j.val % 2 = 0 then Real.sin θ else Real.cos θ)
      else 0 :=
  rfl

/-- Entry evaluation of `blockRot4`. -/
@[simp]
theorem blockRot4_apply (θ₁ θ₂ : ℝ) (i j : Fin 4) :
    blockRot4 θ₁ θ₂ i j =
      if i.val / 2 = j.val / 2 then
        let θ := if i.val / 2 = 0 then θ₁ else θ₂
        if i.val % 2 = 0 then (if j.val % 2 = 0 then Real.cos θ else -Real.sin θ)
        else (if j.val % 2 = 0 then Real.sin θ else Real.cos θ)
      else 0 :=
  rfl

/-- `blockRot4 θ₁ θ₂` is orthogonal in $\mathbb{R}^{4 \times 4}$. -/
theorem blockRot4_transpose_mul_self (θ₁ θ₂ : ℝ) :
    (blockRot4 θ₁ θ₂)ᵀ * blockRot4 θ₁ θ₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_four, blockRot4_apply] <;>
    norm_num
  · linear_combination Real.cos_sq_add_sin_sq θ₁
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ₁
  · linear_combination Real.cos_sq_add_sin_sq θ₂
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ₂

/-- `blockRot4 θ₁ θ₂` commutes with the $\mathbb{R}^4$ isoclinic coupling matrix
`evenCouplingMatrix 2 α`. -/
theorem blockRot4_comm_evenCouplingMatrix (θ₁ θ₂ α : ℝ) :
    blockRot4 θ₁ θ₂ * evenCouplingMatrix 2 α = evenCouplingMatrix 2 α * blockRot4 θ₁ θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, blockRot4_apply, evenCouplingMatrix_apply] <;>
    ring

/-- `blockRot4 θ₁ θ₂` preserves the Euclidean norm on $\mathbb{R}^4$. -/
@[simp]
theorem norm_applyMat_blockRot4 (θ₁ θ₂ : ℝ) (ψ : EuclideanSpace ℝ (Fin 4)) :
    ‖applyMat (blockRot4 θ₁ θ₂) ψ‖ = ‖ψ‖ := by
  have hsq : ‖applyMat (blockRot4 θ₁ θ₂) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_applyMat_applyMat_of_orth (blockRot4_transpose_mul_self θ₁ θ₂)]
  nlinarith [norm_nonneg (applyMat (blockRot4 θ₁ θ₂) ψ), norm_nonneg ψ]

/-- Equivariance of the two-population real Watanabe-Strogatz vector field on $\mathbb{R}^4$
under `blockRot4 θ₁ θ₂` (`sec:real_system`). -/
theorem twoPopRealRHS_applyMat_blockRot4 (θ₁ θ₂ α μ ν : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4)) :
    twoPopRealRHS (evenCouplingMatrix 2 α) μ ν
        (applyMat (blockRot4 θ₁ θ₂) ψ₁) (applyMat (blockRot4 θ₁ θ₂) ψ₂) =
      applyMat (blockRot4 θ₁ θ₂) (twoPopRealRHS (evenCouplingMatrix 2 α) μ ν ψ₁ ψ₂) := by
  have hcomm1 :
      applyMat (evenCouplingMatrix 2 α) (applyMat (blockRot4 θ₁ θ₂) ψ₁) =
        applyMat (blockRot4 θ₁ θ₂) (applyMat (evenCouplingMatrix 2 α) ψ₁) := by
    rw [← applyMat_mul, ← applyMat_mul, blockRot4_comm_evenCouplingMatrix]
  have hcomm2 :
      applyMat (evenCouplingMatrix 2 α) (applyMat (blockRot4 θ₁ θ₂) ψ₂) =
        applyMat (blockRot4 θ₁ θ₂) (applyMat (evenCouplingMatrix 2 α) ψ₂) := by
    rw [← applyMat_mul, ← applyMat_mul, blockRot4_comm_evenCouplingMatrix]
  have hn1 : ‖applyMat (blockRot4 θ₁ θ₂) ψ₁‖ = ‖ψ₁‖ := norm_applyMat_blockRot4 θ₁ θ₂ ψ₁
  have hn2 : ‖applyMat (blockRot4 θ₁ θ₂) ψ₂‖ = ‖ψ₂‖ := norm_applyMat_blockRot4 θ₁ θ₂ ψ₂
  have horth : (blockRot4 θ₁ θ₂)ᵀ * blockRot4 θ₁ θ₂ = 1 := blockRot4_transpose_mul_self θ₁ θ₂
  rw [twoPopRealRHS_def, twoPopRealRHS_def, hn1, hn2, hcomm1, hcomm2,
    applyMat_microVectorField_of_orth horth, applyMat_add, applyMat_smul_vec, applyMat_smul_vec]

/-- Cauchy-Schwarz sum-of-squares factorization of `realConservedC2`:
$C_2(\mathbf{x}, \mathbf{y}) = (\sqrt{x_1^2 + x_2^2}\sqrt{y_3^2 + y_4^2} -
\sqrt{x_3^2 + x_4^2}\sqrt{y_1^2 + y_2^2})^2$. -/
theorem realConservedC2_eq_sq (x y : EuclideanSpace ℝ (Fin 4)) :
    realConservedC2 x y =
      (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sqrt (y 2 ^ 2 + y 3 ^ 2) -
        Real.sqrt (x 2 ^ 2 + x 3 ^ 2) * Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) ^ 2 := by
  rw [realConservedC2_def, Fin.sum_univ_four, Fin.sum_univ_four]
  have hx1 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hx2 : Real.sqrt (x 2 ^ 2 + x 3 ^ 2) ^ 2 = x 2 ^ 2 + x 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hy1 : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hy2 : Real.sqrt (y 2 ^ 2 + y 3 ^ 2) ^ 2 = y 2 ^ 2 + y 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hlhs :
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) =
        (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + Real.sqrt (x 2 ^ 2 + x 3 ^ 2) ^ 2) *
          (Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ^ 2 + Real.sqrt (y 2 ^ 2 + y 3 ^ 2) ^ 2) := by
    rw [hx1, hx2, hy1, hy2]
    ring
  rw [hlhs]
  ring

/-- The $\mathbb{R}^4$ conserved quantity `realConservedC2` is everywhere nonnegative. -/
theorem realConservedC2_nonneg (x y : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ realConservedC2 x y := by
  rw [realConservedC2_eq_sq]
  exact sq_nonneg _

/-- When $\mathbf{x} = (r_1\cos\theta_1, r_1\sin\theta_1, r_2\cos\theta_2, r_2\sin\theta_2)$ and
$\mathbf{y} = (s_1\cos\varphi_1, s_1\sin\varphi_1, s_2\cos\varphi_2, s_2\sin\varphi_2)$ have equal
block phase differences $\varphi_1 - \theta_1 = \varphi_2 - \theta_2 = \Theta$ and satisfy
$C_2(\mathbf{x}, \mathbf{y}) = 0$, their inner product reduces to
$\langle \mathbf{x}, \mathbf{y} \rangle = \|\mathbf{x}\|\|\mathbf{y}\|\cos\Theta$
(`sec:real_system`, Eq. `eq:con2_real`). -/
theorem inner_eq_norm_mul_cos_of_realConservedC2_eq_zero
    {r₁ r₂ s₁ s₂ θ₁ θ₂ φ₁ φ₂ Θ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hΘ₁ : φ₁ - θ₁ = Θ) (hΘ₂ : φ₂ - θ₂ = Θ)
    (hC2 : realConservedC2
      (WithLp.toLp 2 ![r₁ * Real.cos θ₁, r₁ * Real.sin θ₁, r₂ * Real.cos θ₂, r₂ * Real.sin θ₂])
      (WithLp.toLp 2 ![s₁ * Real.cos φ₁, s₁ * Real.sin φ₁, s₂ * Real.cos φ₂, s₂ * Real.sin φ₂]) =
      0) :
    let x : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![r₁ * Real.cos θ₁, r₁ * Real.sin θ₁, r₂ * Real.cos θ₂, r₂ * Real.sin θ₂]
    let y : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![s₁ * Real.cos φ₁, s₁ * Real.sin φ₁, s₂ * Real.cos φ₂, s₂ * Real.sin φ₂]
    inner ℝ x y = ‖x‖ * ‖y‖ * Real.cos Θ := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![r₁ * Real.cos θ₁, r₁ * Real.sin θ₁, r₂ * Real.cos θ₂, r₂ * Real.sin θ₂]
  set y : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![s₁ * Real.cos φ₁, s₁ * Real.sin φ₁, s₂ * Real.cos φ₂, s₂ * Real.sin φ₂]
  have hx01 : x 0 ^ 2 + x 1 ^ 2 = r₁ ^ 2 := by
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁
  have hx23 : x 2 ^ 2 + x 3 ^ 2 = r₂ ^ 2 := by
    simp only [x, Matrix.cons_val]
    linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂
  have hy01 : y 0 ^ 2 + y 1 ^ 2 = s₁ ^ 2 := by
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination s₁ ^ 2 * Real.cos_sq_add_sin_sq φ₁
  have hy23 : y 2 ^ 2 + y 3 ^ 2 = s₂ ^ 2 := by
    simp only [y, Matrix.cons_val]
    linear_combination s₂ ^ 2 * Real.cos_sq_add_sin_sq φ₂
  rw [realConservedC2_eq_sq, hx01, hx23, hy01, hy23,
    Real.sqrt_sq hr₁, Real.sqrt_sq hr₂, Real.sqrt_sq hs₁, Real.sqrt_sq hs₂] at hC2
  have hdet : r₁ * s₂ - r₂ * s₁ = 0 := sq_eq_zero_iff.mp hC2
  have hx_norm_sq : ‖x‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination hx01 + hx23
  have hy_norm_sq : ‖y‖ ^ 2 = s₁ ^ 2 + s₂ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination hy01 + hy23
  have hnorm_prod : ‖x‖ * ‖y‖ = r₁ * s₁ + r₂ * s₂ := by
    have hsq_eq : (‖x‖ * ‖y‖) ^ 2 = (r₁ * s₁ + r₂ * s₂) ^ 2 := by
      calc
        (‖x‖ * ‖y‖) ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ = (r₁ ^ 2 + r₂ ^ 2) * (s₁ ^ 2 + s₂ ^ 2) := by rw [hx_norm_sq, hy_norm_sq]
        _ = (r₁ * s₁ + r₂ * s₂) ^ 2 + (r₁ * s₂ - r₂ * s₁) ^ 2 := by ring
        _ = (r₁ * s₁ + r₂ * s₂) ^ 2 := by rw [hdet]; ring
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y),
      add_nonneg (mul_nonneg hr₁ hs₁) (mul_nonneg hr₂ hs₂)]
  have hip : inner ℝ x y = (r₁ * s₁ + r₂ * s₂) * Real.cos Θ := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [x, y, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hc1 : Real.cos φ₁ * Real.cos θ₁ + Real.sin φ₁ * Real.sin θ₁ = Real.cos Θ := by
      rw [← hΘ₁, Real.cos_sub]
    have hc2 : Real.cos φ₂ * Real.cos θ₂ + Real.sin φ₂ * Real.sin θ₂ = Real.cos Θ := by
      rw [← hΘ₂, Real.cos_sub]
    linear_combination r₁ * s₁ * hc1 + r₂ * s₂ * hc2
  rw [hip, hnorm_prod]

end Papers.arxiv_2306_13616
