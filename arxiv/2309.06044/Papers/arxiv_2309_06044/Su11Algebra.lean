module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2309_06044.ComplexPotentialAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Canonical Matrix $\mathfrak{su}(1,1)$ and Six-Dimensional Linear Independence

Formalization of the canonical $2 \times 2$ indefinite unitary Lie algebra `su11` with
Perelomov–Vilenkin generators $(K_0, K_1, K_2)$, their compact/elliptic vs. hyperbolic square
identities ($K_0^2 = -\frac{1}{4} I_2$ vs. $K_1^2 = K_2^2 = \frac{1}{4} I_2$), their
$\mathbb{R}$-basis and dimension $\dim_{\mathbb{R}} \mathfrak{su}(1,1) = 3$, and the 6-dimensional
linear independence of the real ($K_0 = i A^0$) and complex ($K_2 = -i C^0$) $\mathfrak{su}(1,1)$
generators on `HierarchySpace` (Section 3 of Acar, Acevedo, and Kuru, `arXiv:2309.06044v2`).

## Main declarations

* **Canonical matrix $\mathfrak{su}(1,1)$**: `su11Metric`, `su11Metric_def`, `su11`, `su11_def`,
  `mem_su11_iff`, `instFiniteDimensionalSu11`, `su11K0`, `su11K0_def`, `coe_su11K0`, `su11K1`,
  `su11K1_def`, `coe_su11K1`, `su11K2`, `su11K2_def`, `coe_su11K2`, `su11K0_sq`, `su11K1_sq`,
  `su11K2_sq`, `lie_su11K0_su11K1`, `lie_su11K0_su11K2`, `lie_su11K1_su11K2`, `su11Basis`,
  `su11Basis_def`, `su11Basis_zero`, `su11Basis_one`, `su11Basis_two`, `su11Basis_repr_bracket`,
  `su11_eq_sum_su11Basis`, `su11Basis_repr_coords`, `finrank_su11`.
* **Hierarchy $\mathfrak{su}(1,1)$ generators & linear independence**: `realSu11K0`,
  `realSu11K0_def`, `realSu11K1`, `realSu11K1_def`, `realSu11K2`, `realSu11K2_def`,
  `lie_realSu11K0_realSu11K1`, `lie_realSu11K0_realSu11K2`, `lie_realSu11K1_realSu11K2`,
  `complexSu11K0`, `complexSu11K0_def`, `complexSu11K1`, `complexSu11K1_def`, `complexSu11K2`,
  `complexSu11K2_def`, `lie_complexSu11K0_complexSu11K1`, `lie_complexSu11K0_complexSu11K2`,
  `lie_complexSu11K1_complexSu11K2`, `linearIndependent_hierarchyGen`,
  `linearIndependent_totalSu11`, `linearIndependent_realSu11`, `linearIndependent_complexSu11`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, Sections 3.1–3.2 (lines 384–392,
  421–426): compact elliptic ($K_0 = i A^0$, $K_0^2 = -\frac{1}{4} I_2$) versus noncompact
  hyperbolic ($K_2 = -i C^0$, $K_2^2 = \frac{1}{4} I_2$) realizations of $\mathfrak{su}(1,1)$.

## Formalization Notes

None (see `ComplexPotentialAlgebra.lean` for Section 3.2 `\label{ces}` and `\label{su11b}`
errata).
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2309_06044

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Canonical Matrix $\mathfrak{su}(1,1)$, Squares & Basis -/

private lemma conjTranspose_real_smul_mat (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma trace_real_smul_mat (r : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
  have hr : r • A = (r : ℂ) • A := by ext i j; simp [Complex.real_smul]
  rw [hr, Matrix.trace_smul, smul_eq_mul]

/-- Indefinite Hermitian metric $\eta = \mathrm{diag}(1, -1)$ defining $\mathfrak{su}(1,1)$ on
$\mathbb{C}^2$. -/
def su11Metric : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Definitional formula for `su11Metric`. -/
theorem su11Metric_def : su11Metric = Matrix.diagonal ![1, -1] := by rfl

/-- Canonical matrix Lie algebra $\mathfrak{su}(1,1) = \{A \in M_2(\mathbb{C}) \mid
A^\dagger \eta + \eta A = 0,\; \mathrm{tr}\,A = 0\}$ over $\mathbb{R}$. -/
def su11 : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A : Matrix (Fin 2) (Fin 2) ℂ | Aᴴ * su11Metric + su11Metric * A = 0 ∧
    Matrix.trace A = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB :=
    ⟨by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      calc Aᴴ * su11Metric + Bᴴ * su11Metric + (su11Metric * A + su11Metric * B)
          = (Aᴴ * su11Metric + su11Metric * A) + (Bᴴ * su11Metric + su11Metric * B) := by abel
        _ = 0 := by rw [hA.1, hB.1, add_zero],
     by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA :=
    ⟨by rw [conjTranspose_real_smul_mat, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA.1,
      smul_zero],
     by rw [trace_real_smul_mat, hA.2, mul_zero]⟩
  lie_mem' {A B} hA hB :=
    ⟨by
      have hA' : Aᴴ * su11Metric = -(su11Metric * A) := eq_neg_of_add_eq_zero_left hA.1
      have hB' : Bᴴ * su11Metric = -(su11Metric * B) := eq_neg_of_add_eq_zero_left hB.1
      change (A * B - B * A)ᴴ * su11Metric + su11Metric * (A * B - B * A) = 0
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Bᴴ, Matrix.mul_assoc Aᴴ, hA', hB',
        Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Aᴴ, hB', hA',
        Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      abel,
     by
      change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm B A, sub_self]⟩

/-- Definitional carrier characterization of `su11`. -/
theorem su11_def :
    (su11 : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {A : Matrix (Fin 2) (Fin 2) ℂ |
        Aᴴ * su11Metric + su11Metric * A = 0 ∧ Matrix.trace A = 0} := by rfl

/-- Membership in `su11` holds iff $A^\dagger \eta + \eta A = 0$ and $\mathrm{tr}\,A = 0$. -/
@[simp, grind =] theorem mem_su11_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ su11 ↔ Aᴴ * su11Metric + su11Metric * A = 0 ∧ Matrix.trace A = 0 := by rfl

/-- `su11` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalSu11 : FiniteDimensional ℝ su11 :=
  Module.Finite.of_injective su11.incl.toLinearMap Subtype.val_injective

/-- Compact Perelomov–Vilenkin rotation generator $K_0 = \frac{1}{2}\mathrm{diag}(i, -i)$ of
`su11`. -/
noncomputable def su11K0 : su11 :=
  ⟨(2 : ℂ)⁻¹ • Matrix.diagonal ![Complex.I, -Complex.I], by
    refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [su11Metric_def]⟩

/-- Definitional underlying matrix of `su11K0`. -/
theorem su11K0_def :
    (su11K0 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ)⁻¹ • Matrix.diagonal ![Complex.I, -Complex.I] := by
  rfl

/-- Coercion of `su11K0` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem coe_su11K0 :
    (su11K0 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ)⁻¹ • Matrix.diagonal ![Complex.I, -Complex.I] := by
  rfl

/-- First noncompact Perelomov–Vilenkin boost generator
$K_1 = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of `su11`. -/
noncomputable def su11K1 : su11 :=
  ⟨(2 : ℂ)⁻¹ • Matrix.of ![![0, 1], ![1, 0]], by
    refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su11Metric_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.conj_ofNat]⟩

/-- Definitional underlying matrix of `su11K1`. -/
theorem su11K1_def :
    (su11K1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ)⁻¹ • Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Coercion of `su11K1` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem coe_su11K1 :
    (su11K1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ)⁻¹ • Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Second noncompact Perelomov–Vilenkin boost generator
$K_2 = \frac{1}{2}\begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$ of `su11`. -/
noncomputable def su11K2 : su11 :=
  ⟨(2 : ℂ)⁻¹ • Matrix.of ![![0, Complex.I], ![-Complex.I, 0]], by
    refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two]⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su11Metric_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Complex.conj_ofNat]⟩

/-- Definitional underlying matrix of `su11K2`. -/
theorem su11K2_def :
    (su11K2 : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ)⁻¹ • Matrix.of ![![0, Complex.I], ![-Complex.I, 0]] := by rfl

/-- Coercion of `su11K2` to `Matrix (Fin 2) (Fin 2) ℂ`. -/
@[simp, grind =] theorem coe_su11K2 :
    (su11K2 : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 : ℂ)⁻¹ • Matrix.of ![![0, Complex.I], ![-Complex.I, 0]] := by rfl

/-- Compact elliptic signature of `su11K0`: $K_0^2 = -\frac{1}{4} I_2$ in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem su11K0_sq :
    (su11K0 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = (-(4 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [sq, coe_su11K0]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (4 : ℂ)⁻¹ * Complex.I_sq
  · linear_combination (4 : ℂ)⁻¹ * Complex.I_sq

/-- Noncompact hyperbolic signature of `su11K1`: $K_1^2 = \frac{1}{4} I_2$ in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem su11K1_sq :
    (su11K1 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [sq, coe_su11K1]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Noncompact hyperbolic signature of `su11K2`: $K_2^2 = \frac{1}{4} I_2$ in
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem su11K2_sq :
    (su11K2 : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = (4 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [sq, coe_su11K2]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(4 : ℂ)⁻¹ * Complex.I_sq
  · linear_combination -(4 : ℂ)⁻¹ * Complex.I_sq

/-- Canonical bracket $[K_0, K_1] = K_2$ in `su11`. -/
@[simp, grind =] theorem lie_su11K0_su11K1 : ⁅su11K0, su11K1⁆ = su11K2 :=
  Subtype.ext <| by
    ext i j
    change (su11K0.1 * su11K1.1 - su11K1.1 * su11K0.1) i j = su11K2.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Canonical bracket $[K_0, K_2] = -K_1$ in `su11`. -/
@[simp, grind =] theorem lie_su11K0_su11K2 : ⁅su11K0, su11K2⁆ = -su11K1 :=
  Subtype.ext <| by
    ext i j
    change (su11K0.1 * su11K2.1 - su11K2.1 * su11K0.1) i j = (-su11K1.1) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ)⁻¹ * Complex.I_sq

/-- Canonical hyperbolic boost bracket $[K_1, K_2] = -K_0$ in `su11`. -/
@[simp, grind =] theorem lie_su11K1_su11K2 : ⁅su11K1, su11K2⁆ = -su11K0 :=
  Subtype.ext <| by
    ext i j
    change (su11K1.1 * su11K2.1 - su11K2.1 * su11K1.1) i j = (-su11K0.1) i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

private noncomputable def su11EquivFun : su11 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![2 * (A.1 0 0).im, 2 * (A.1 0 1).re, 2 * (A.1 0 1).im]
  map_add' A B := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r A := by ext k; fin_cases k <;> simp [Complex.real_smul] <;> ring
  invFun v := v 0 • su11K0 + v 1 • su11K1 + v 2 • su11K2
  left_inv A := by
    obtain ⟨h1, h2⟩ := A.2
    have h00_re : (A.1 0 0).re = 0 := by
      have h := congr_arg Complex.re (congr_fun (congr_fun h1 0) 0)
      simp [su11Metric_def, Matrix.mul_apply, Fin.sum_univ_two] at h
      linarith
    have h11 : A.1 1 1 = -A.1 0 0 := by
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at h2
      exact eq_neg_of_add_eq_zero_right h2
    have h10 : A.1 1 0 = star (A.1 0 1) := by
      have h : -A.1 1 0 + star (A.1 0 1) = 0 := by
        simpa [su11Metric_def, Matrix.mul_apply, Fin.sum_univ_two] using
          congr_arg star (congr_fun (congr_fun h1 0) 1)
      exact eq_of_neg_add_eq_zero h
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · apply Complex.ext; · simp [Complex.real_smul, h00_re]
      simp [Complex.real_smul]; ring
    · apply Complex.ext <;> (simp [Complex.real_smul]; ring)
    · change _ = A.1 1 0
      rw [h10]; apply Complex.ext <;> (simp [Complex.real_smul]; ring)
    · change _ = A.1 1 1
      rw [h11]; apply Complex.ext; · simp [Complex.real_smul, h00_re]
      simp [Complex.real_smul]; ring
  right_inv v := by
    ext k; fin_cases k <;> (simp [Complex.real_smul]; ring)

/-- Canonical Perelomov–Vilenkin $\mathbb{R}$-basis `(su11K0, su11K1, su11K2)` of `su11`. -/
noncomputable def su11Basis : Module.Basis (Fin 3) ℝ su11 :=
  Module.Basis.ofEquivFun su11EquivFun

private lemma su11Basis_repr_apply (A : su11) (k : Fin 3) :
    su11Basis.repr A k = su11EquivFun A k := by
  simp [su11Basis]

/-- Coordinate formula for `su11Basis.repr` on `su11`. -/
theorem su11Basis_def (A : su11) (k : Fin 3) :
    su11Basis.repr A k = ![2 * (A.1 0 0).im, 2 * (A.1 0 1).re, 2 * (A.1 0 1).im] k :=
  su11Basis_repr_apply A k

/-- First basis vector of `su11Basis` is `su11K0`. -/
@[simp, grind =] theorem su11Basis_zero : su11Basis 0 = su11K0 := by
  apply su11Basis.repr.injective
  ext k
  rw [su11Basis.repr_self, su11Basis_repr_apply]
  fin_cases k <;> simp [su11EquivFun]

/-- Second basis vector of `su11Basis` is `su11K1`. -/
@[simp, grind =] theorem su11Basis_one : su11Basis 1 = su11K1 := by
  apply su11Basis.repr.injective
  ext k
  rw [su11Basis.repr_self, su11Basis_repr_apply]
  fin_cases k <;> simp [su11EquivFun]

/-- Third basis vector of `su11Basis` is `su11K2`. -/
@[simp, grind =] theorem su11Basis_two : su11Basis 2 = su11K2 := by
  apply su11Basis.repr.injective
  ext k
  rw [su11Basis.repr_self, su11Basis_repr_apply]
  fin_cases k <;> simp [su11EquivFun]

/-- Basis coordinate reconstruction of any `A : su11` in terms of `su11K0`, `su11K1`, `su11K2`. -/
theorem su11_eq_sum_su11Basis (A : su11) :
    A = su11Basis.repr A 0 • su11K0 + su11Basis.repr A 1 • su11K1 +
      su11Basis.repr A 2 • su11K2 := by
  rw [su11Basis_repr_apply, su11Basis_repr_apply, su11Basis_repr_apply]
  exact (su11EquivFun.left_inv A).symm

/-- `su11Basis.repr` applied to a linear combination of `su11K0`, `su11K1`, `su11K2`. -/
theorem su11Basis_repr_coords (a₀ a₁ a₂ : ℝ) :
    su11Basis.repr (a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2) = ![a₀, a₁, a₂] := by
  ext k
  rw [su11Basis_repr_apply]
  exact congr_fun (su11EquivFun.right_inv ![a₀, a₁, a₂]) k

private lemma lie_su11_comb_aux {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ} :
    ⁅a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2, b₀ • su11K0 + b₁ • su11K1 + b₂ • su11K2⁆ =
      (a₂ * b₁ - a₁ * b₂) • su11K0 + (a₂ * b₀ - a₀ * b₂) • su11K1 +
        (a₀ * b₁ - a₁ * b₀) • su11K2 := by
  have h10 : ⁅su11K1, su11K0⁆ = -su11K2 := by rw [← lie_skew, lie_su11K0_su11K1]
  have h20 : ⁅su11K2, su11K0⁆ = su11K1 := by rw [← lie_skew, lie_su11K0_su11K2, neg_neg]
  have h21 : ⁅su11K2, su11K1⁆ = su11K0 := by rw [← lie_skew, lie_su11K1_su11K2, neg_neg]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_su11K0_su11K1,
    lie_su11K0_su11K2, lie_su11K1_su11K2, h10, h20, h21, smul_zero, add_zero, zero_add, smul_add,
    smul_neg, smul_smul, sub_smul]
  rw [mul_comm b₀ a₁, mul_comm b₀ a₂, mul_comm b₁ a₀, mul_comm b₁ a₂, mul_comm b₂ a₀,
    mul_comm b₂ a₁]
  abel

/-- Bracket coordinate formula in `su11Basis.repr` for any `A, B : su11`. -/
theorem su11Basis_repr_bracket (A B : su11) :
    su11Basis.repr ⁅A, B⁆ =
      ![su11Basis.repr A 2 * su11Basis.repr B 1 - su11Basis.repr A 1 * su11Basis.repr B 2,
        su11Basis.repr A 2 * su11Basis.repr B 0 - su11Basis.repr A 0 * su11Basis.repr B 2,
        su11Basis.repr A 0 * su11Basis.repr B 1 - su11Basis.repr A 1 * su11Basis.repr B 0] := by
  have hAB : ⁅A, B⁆ =
      (su11Basis.repr A 2 * su11Basis.repr B 1 - su11Basis.repr A 1 * su11Basis.repr B 2) •
          su11K0 +
        (su11Basis.repr A 2 * su11Basis.repr B 0 - su11Basis.repr A 0 * su11Basis.repr B 2) •
          su11K1 +
        (su11Basis.repr A 0 * su11Basis.repr B 1 - su11Basis.repr A 1 * su11Basis.repr B 0) •
          su11K2 := by
    conv_lhs => rw [su11_eq_sum_su11Basis A, su11_eq_sum_su11Basis B]
    exact lie_su11_comb_aux
  rw [hAB, su11Basis_repr_coords]

/-- Real dimension $\dim_{\mathbb{R}} \mathfrak{su}(1,1) = 3$. -/
@[simp, grind =] theorem finrank_su11 : Module.finrank ℝ su11 = 3 := by
  rw [Module.finrank_eq_card_basis su11Basis, Fintype.card_fin]

/-! ### 2. Real & Complex $\mathfrak{su}(1,1)$ Generators and Linear Independence -/

/-- Compact rotation generator $K_0^{\mathrm{real}} = i A^0$ of the real Scarf II potential
algebra. -/
noncomputable def realSu11K0 : Module.End ℂ HierarchySpace := Complex.I • realGenZero

/-- Definitional formula for `realSu11K0`. -/
theorem realSu11K0_def : realSu11K0 = Complex.I • realGenZero := by rfl

/-- First noncompact boost generator $K_1^{\mathrm{real}} = \frac{1}{2}(A^+ - A^-)$ of the real
Scarf II potential algebra. -/
noncomputable def realSu11K1 : Module.End ℂ HierarchySpace :=
  (2 : ℂ)⁻¹ • (realGenPlus - realGenMinus)

/-- Definitional formula for `realSu11K1`. -/
theorem realSu11K1_def : realSu11K1 = (2 : ℂ)⁻¹ • (realGenPlus - realGenMinus) := by rfl

/-- Second noncompact boost generator $K_2^{\mathrm{real}} = \frac{i}{2}(A^+ + A^-)$ of the real
Scarf II potential algebra. -/
noncomputable def realSu11K2 : Module.End ℂ HierarchySpace :=
  (Complex.I / 2) • (realGenPlus + realGenMinus)

/-- Definitional formula for `realSu11K2`. -/
theorem realSu11K2_def : realSu11K2 = (Complex.I / 2) • (realGenPlus + realGenMinus) := by rfl

private lemma end_smul_lie (c : ℂ) (x y : Module.End ℂ HierarchySpace) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  change (c • x) * y - y * (c • x) = c • (x * y - y * x)
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma end_lie_smul (c : ℂ) (x y : Module.End ℂ HierarchySpace) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  change x * (c • y) - (c • y) * x = c • (x * y - y * x)
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma end_neg_smul (c : ℂ) (x : Module.End ℂ HierarchySpace) :
    (-c) • x = -(c • x) := by
  rw [eq_neg_iff_add_eq_zero, ← add_smul, neg_add_cancel, zero_smul]

private lemma end_sub_smul (a b : ℂ) (x : Module.End ℂ HierarchySpace) :
    (a - b) • x = a • x - b • x := by
  rw [sub_eq_add_neg, add_smul, end_neg_smul, ← sub_eq_add_neg]

/-- Bracket $[K_0^{\mathrm{real}}, K_1^{\mathrm{real}}] = K_2^{\mathrm{real}}$ on
`HierarchySpace`. -/
@[simp, grind =] theorem lie_realSu11K0_realSu11K1 : ⁅realSu11K0, realSu11K1⁆ = realSu11K2 := by
  rw [realSu11K0_def, realSu11K1_def, realSu11K2_def, end_smul_lie Complex.I,
    end_lie_smul (2 : ℂ)⁻¹, lie_sub, lie_realGenZero_realGenPlus, lie_realGenZero_realGenMinus,
    sub_neg_eq_add, smul_smul, div_eq_mul_inv]

/-- Bracket $[K_0^{\mathrm{real}}, K_2^{\mathrm{real}}] = -K_1^{\mathrm{real}}$ on
`HierarchySpace`. -/
@[simp, grind =] theorem lie_realSu11K0_realSu11K2 : ⁅realSu11K0, realSu11K2⁆ = -realSu11K1 := by
  rw [realSu11K0_def, realSu11K2_def, realSu11K1_def, end_smul_lie Complex.I,
    end_lie_smul (Complex.I / 2), lie_add, lie_realGenZero_realGenPlus,
    lie_realGenZero_realGenMinus, ← sub_eq_add_neg, smul_smul, ← end_neg_smul]
  congr 1
  linear_combination (2 : ℂ)⁻¹ * Complex.I_sq

/-- Hyperbolic boost bracket $[K_1^{\mathrm{real}}, K_2^{\mathrm{real}}] = -K_0^{\mathrm{real}}$ on
`HierarchySpace`. -/
@[simp, grind =] theorem lie_realSu11K1_realSu11K2 : ⁅realSu11K1, realSu11K2⁆ = -realSu11K0 := by
  have hpm : ⁅realGenPlus, realGenMinus⁆ = -(2 : ℂ) • realGenZero := by
    rw [← lie_skew realGenPlus realGenMinus]
    change -⁅realGenMinus, realGenPlus⁆ = _
    rw [lie_realGenMinus_realGenPlus, ← end_neg_smul]
  rw [realSu11K1_def, realSu11K2_def, realSu11K0_def, end_smul_lie (2 : ℂ)⁻¹,
    end_lie_smul (Complex.I / 2), sub_lie, lie_add, lie_add, lie_self, lie_self, zero_add,
    add_zero, hpm, lie_realGenMinus_realGenPlus, sub_eq_add_neg, ← end_neg_smul, ← add_smul,
    smul_smul, smul_smul, ← end_neg_smul]
  congr 1
  ring

/-- Compact rotation generator $K_0^{\mathrm{complex}} = \frac{1}{2}(C^+ + C^-)$ of the complex
Scarf II potential algebra. -/
noncomputable def complexSu11K0 : Module.End ℂ HierarchySpace :=
  (2 : ℂ)⁻¹ • (complexGenPlus + complexGenMinus)

/-- Definitional formula for `complexSu11K0`. -/
theorem complexSu11K0_def : complexSu11K0 = (2 : ℂ)⁻¹ • (complexGenPlus + complexGenMinus) := by rfl

/-- First noncompact boost generator $K_1^{\mathrm{complex}} = \frac{1}{2}(C^+ - C^-)$ of the
complex Scarf II potential algebra. -/
noncomputable def complexSu11K1 : Module.End ℂ HierarchySpace :=
  (2 : ℂ)⁻¹ • (complexGenPlus - complexGenMinus)

/-- Definitional formula for `complexSu11K1`. -/
theorem complexSu11K1_def : complexSu11K1 = (2 : ℂ)⁻¹ • (complexGenPlus - complexGenMinus) := by rfl

/-- Diagonal noncompact hyperbolic boost generator $K_2^{\mathrm{complex}} = -i C^0$ of the complex
Scarf II potential algebra. -/
noncomputable def complexSu11K2 : Module.End ℂ HierarchySpace := (-Complex.I) • complexGenZero

/-- Definitional formula for `complexSu11K2`. -/
theorem complexSu11K2_def : complexSu11K2 = (-Complex.I) • complexGenZero := by rfl

/-- Bracket $[K_0^{\mathrm{complex}}, K_1^{\mathrm{complex}}] = K_2^{\mathrm{complex}}$ on
`HierarchySpace`. -/
@[simp, grind =] theorem lie_complexSu11K0_complexSu11K1 :
    ⁅complexSu11K0, complexSu11K1⁆ = complexSu11K2 := by
  have hpm : ⁅complexGenPlus, complexGenMinus⁆ = (2 * Complex.I) • complexGenZero := by
    rw [← lie_skew complexGenPlus complexGenMinus]
    change -⁅complexGenMinus, complexGenPlus⁆ = _
    rw [lie_complexGenMinus_complexGenPlus, ← end_neg_smul]
    congr 1; ring
  rw [complexSu11K0_def, complexSu11K1_def, complexSu11K2_def, end_smul_lie (2 : ℂ)⁻¹,
    end_lie_smul (2 : ℂ)⁻¹, add_lie, lie_sub, lie_sub, lie_self, lie_self, zero_sub, sub_zero,
    hpm, lie_complexGenMinus_complexGenPlus, ← end_neg_smul, ← add_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Bracket $[K_0^{\mathrm{complex}}, K_2^{\mathrm{complex}}] = -K_1^{\mathrm{complex}}$ on
`HierarchySpace`. -/
@[simp, grind =] theorem lie_complexSu11K0_complexSu11K2 :
    ⁅complexSu11K0, complexSu11K2⁆ = -complexSu11K1 := by
  have hp0 : ⁅complexGenPlus, complexGenZero⁆ = (-Complex.I) • complexGenPlus := by
    rw [← lie_skew complexGenPlus complexGenZero]
    change -⁅complexGenZero, complexGenPlus⁆ = _
    rw [lie_complexGenZero_complexGenPlus, ← end_neg_smul]
  have hm0 : ⁅complexGenMinus, complexGenZero⁆ = Complex.I • complexGenMinus := by
    rw [← lie_skew complexGenMinus complexGenZero]
    change -⁅complexGenZero, complexGenMinus⁆ = _
    rw [lie_complexGenZero_complexGenMinus, ← end_neg_smul, neg_neg]
  rw [complexSu11K0_def, complexSu11K2_def, complexSu11K1_def, end_smul_lie (2 : ℂ)⁻¹,
    end_lie_smul (-Complex.I), add_lie, hp0, hm0, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_sub, neg_sub]
  rw [show (2 : ℂ)⁻¹ * -Complex.I * -Complex.I = -(2 : ℂ)⁻¹ by
      linear_combination (2 : ℂ)⁻¹ * Complex.I_sq,
    show (2 : ℂ)⁻¹ * -Complex.I * Complex.I = (2 : ℂ)⁻¹ by
      linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq,
    end_neg_smul, sub_eq_add_neg, add_comm]

/-- Hyperbolic boost bracket $[K_1^{\mathrm{complex}}, K_2^{\mathrm{complex}}] =
-K_0^{\mathrm{complex}}$ on `HierarchySpace`. -/
@[simp, grind =] theorem lie_complexSu11K1_complexSu11K2 :
    ⁅complexSu11K1, complexSu11K2⁆ = -complexSu11K0 := by
  have hp0 : ⁅complexGenPlus, complexGenZero⁆ = (-Complex.I) • complexGenPlus := by
    rw [← lie_skew complexGenPlus complexGenZero]
    change -⁅complexGenZero, complexGenPlus⁆ = _
    rw [lie_complexGenZero_complexGenPlus, ← end_neg_smul]
  have hm0 : ⁅complexGenMinus, complexGenZero⁆ = Complex.I • complexGenMinus := by
    rw [← lie_skew complexGenMinus complexGenZero]
    change -⁅complexGenZero, complexGenMinus⁆ = _
    rw [lie_complexGenZero_complexGenMinus, ← end_neg_smul, neg_neg]
  rw [complexSu11K1_def, complexSu11K2_def, complexSu11K0_def, end_smul_lie (2 : ℂ)⁻¹,
    end_lie_smul (-Complex.I), sub_lie, hp0, hm0, smul_sub, smul_sub, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_add, neg_add]
  rw [show (2 : ℂ)⁻¹ * -Complex.I * -Complex.I = -(2 : ℂ)⁻¹ by
      linear_combination (2 : ℂ)⁻¹ * Complex.I_sq,
    show (2 : ℂ)⁻¹ * -Complex.I * Complex.I = (2 : ℂ)⁻¹ by
      linear_combination -(2 : ℂ)⁻¹ * Complex.I_sq,
    end_neg_smul, sub_eq_add_neg]

private def constOneSmooth : SmoothFun := mkSmoothFun (fun _ ↦ 1) contDiff_const

private lemma val_constOneSmooth (x : ℝ) : constOneSmooth.val x = 1 := by
  dsimp only [constOneSmooth]; rw [val_mkSmoothFun]

private lemma deriv_constOneSmooth (x : ℝ) : deriv constOneSmooth.val x = 0 := by
  dsimp only [constOneSmooth]; rw [val_mkSmoothFun, deriv_const]

private lemma hierarchyComponent_ne {α β α' β' : ℂ} (h : (α, β) ≠ (α', β')) (g : SmoothFun) :
    DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α', β') (hierarchySector α β g) = 0 := by
  rw [hierarchySector_def, DirectSum.component.of]
  exact dite_eq_right_of_eq_false (eq_false h)

private lemma hierarchyComponent_self (α β : ℂ) (g : SmoothFun) :
    DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α, β) (hierarchySector α β g) = g := by
  rw [hierarchySector_def, DirectSum.component.lof_self]

/-- The six Scarf II hierarchy generators $(A^0, A^+, A^-, C^0, C^+, C^-)$ are linearly independent
over $\mathbb{C}$ in `Module.End ℂ HierarchySpace`. -/
theorem linearIndependent_hierarchyGen :
    LinearIndependent ℂ
      ![realGenZero, realGenPlus, realGenMinus, complexGenZero, complexGenPlus, complexGenMinus] :=
  Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_six] at hc
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have hdiag : ∀ α β : ℂ, c 0 * (β / 2) + c 3 * (α / 2) = 0 := fun α β ↦ by
      have hv := congr_arg (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (α, β))
        (LinearMap.congr_fun hc (hierarchySector α β constOneSmooth))
      have hne1 : (α, β + 2) ≠ (α, β) := fun h ↦ by
        have h' : β + 2 = β := (Prod.mk.inj h).2
        have h2 : (2 : ℂ) = 0 := add_eq_left.mp h'
        exact two_ne_zero h2
      have hne2 : (α, β - 2) ≠ (α, β) := fun h ↦ by
        have h' : β - 2 = β := (Prod.mk.inj h).2
        have h2 : (2 : ℂ) = 0 := sub_eq_self.mp h'
        exact two_ne_zero h2
      have hne4 : (α + 2 * Complex.I, β) ≠ (α, β) := fun h ↦
        Complex.I_ne_zero (by linear_combination (2 : ℂ)⁻¹ * (Prod.mk.inj h).1)
      have hne5 : (α - 2 * Complex.I, β) ≠ (α, β) := fun h ↦
        Complex.I_ne_zero (by linear_combination -(2 : ℂ)⁻¹ * (Prod.mk.inj h).1)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        realGenZero_hierarchySector, realGenPlus_hierarchySector, realGenMinus_hierarchySector,
        complexGenZero_hierarchySector, complexGenPlus_hierarchySector,
        complexGenMinus_hierarchySector, map_add, map_smul, map_zero, hierarchyComponent_self,
        hierarchyComponent_ne hne1, hierarchyComponent_ne hne2, hierarchyComponent_ne hne4,
        hierarchyComponent_ne hne5, smul_zero, add_zero] at hv
      have hx := congr_fun (congr_arg Subtype.val hv) 0
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, val_constOneSmooth, mul_one] at hx
      exact hx
    have hc0 : c 0 = 0 := by linear_combination hdiag 0 2
    have hc3 : c 3 = 0 := by linear_combination hdiag 2 0
    rw [hc0, hc3, zero_smul, zero_smul, zero_add, add_zero] at hc
    have hc1 : c 1 = 0 := by
      have hv := congr_arg (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (2, 2))
        (LinearMap.congr_fun hc (hierarchySector 2 0 constOneSmooth))
      have hne2 : ((2 : ℂ), (0 : ℂ) - 2) ≠ (2, 2) := fun h ↦
        (by norm_num : (-2 : ℂ) ≠ 2) (by simpa using (Prod.mk.inj h).2)
      have hne4 : ((2 : ℂ) + 2 * Complex.I, (0 : ℂ)) ≠ (2, 2) := fun h ↦
        two_ne_zero (Prod.mk.inj h).2.symm
      have hne5 : ((2 : ℂ) - 2 * Complex.I, (0 : ℂ)) ≠ (2, 2) := fun h ↦
        two_ne_zero (Prod.mk.inj h).2.symm
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        realGenPlus_hierarchySector, realGenMinus_hierarchySector, complexGenPlus_hierarchySector,
        complexGenMinus_hierarchySector, zero_add, map_add, map_smul, map_zero,
        hierarchyComponent_self, hierarchyComponent_ne hne2, hierarchyComponent_ne hne4,
        hierarchyComponent_ne hne5, smul_zero, add_zero] at hv
      have hx := congr_fun (congr_arg Subtype.val hv) 0
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, val_realShiftPlus_apply, deriv_constOneSmooth, val_constOneSmooth,
        mul_zero, Real.cosh_zero, Real.tanh_zero, Complex.ofReal_one, Complex.ofReal_zero,
        ZeroMemClass.coe_zero, Pi.zero_apply] at hx
      linear_combination hx
    rw [hc1, zero_smul, zero_add] at hc
    have hc2 : c 2 = 0 := by
      have hv := congr_arg (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (2, -2))
        (LinearMap.congr_fun hc (hierarchySector 2 0 constOneSmooth))
      have hne4 : ((2 : ℂ) + 2 * Complex.I, (0 : ℂ)) ≠ (2, -2) := fun h ↦
        (by norm_num : (0 : ℂ) ≠ -2) (Prod.mk.inj h).2
      have hne5 : ((2 : ℂ) - 2 * Complex.I, (0 : ℂ)) ≠ (2, -2) := fun h ↦
        (by norm_num : (0 : ℂ) ≠ -2) (Prod.mk.inj h).2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        realGenMinus_hierarchySector, complexGenPlus_hierarchySector,
        complexGenMinus_hierarchySector, zero_sub, map_add, map_smul, map_zero,
        hierarchyComponent_self, hierarchyComponent_ne hne4, hierarchyComponent_ne hne5,
        smul_zero, add_zero] at hv
      have hx := congr_fun (congr_arg Subtype.val hv) 0
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, val_realShiftMinus_apply, deriv_constOneSmooth,
        val_constOneSmooth, mul_zero, Real.cosh_zero, Real.tanh_zero, Complex.ofReal_one,
        Complex.ofReal_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at hx
      linear_combination hx
    rw [hc2, zero_smul, zero_add] at hc
    have hc4 : c 4 = 0 := by
      have hv := congr_arg
        (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (2 * Complex.I, -2 * Complex.I))
        (LinearMap.congr_fun hc (hierarchySector 0 (-2 * Complex.I) constOneSmooth))
      have hne5 : ((0 : ℂ) - 2 * Complex.I, -2 * Complex.I) ≠ (2 * Complex.I, -2 * Complex.I) :=
        fun h ↦ Complex.I_ne_zero (by linear_combination -(4 : ℂ)⁻¹ * (Prod.mk.inj h).1)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        complexGenPlus_hierarchySector, complexGenMinus_hierarchySector, zero_add, map_add,
        map_smul, map_zero, hierarchyComponent_self, hierarchyComponent_ne hne5, smul_zero,
        add_zero] at hv
      have hx := congr_fun (congr_arg Subtype.val hv) 0
      rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, val_complexShiftPlus_apply, deriv_constOneSmooth,
        val_constOneSmooth, mul_zero, Real.cosh_zero, Real.tanh_zero, Complex.ofReal_one,
        Complex.ofReal_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at hx
      have h4 : c 4 * (-Complex.I ^ 2) = 0 := by linear_combination hx
      rw [Complex.I_sq, neg_neg, mul_one] at h4
      exact h4
    rw [hc4, zero_smul, zero_add] at hc
    have hc5 : c 5 = 0 := by
      have hv := congr_arg
        (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun) (-2 * Complex.I, -2 * Complex.I))
        (LinearMap.congr_fun hc (hierarchySector 0 (-2 * Complex.I) constOneSmooth))
      rw [LinearMap.smul_apply, LinearMap.zero_apply, complexGenMinus_hierarchySector,
        show (0 : ℂ) - 2 * Complex.I = -2 * Complex.I by ring, map_smul, map_smul, map_zero] at hv
      have hv1 : c 5 • (2 : ℂ)⁻¹ • (DirectSum.component ℂ (ℂ × ℂ) (fun _ ↦ SmoothFun)
          (-2 * Complex.I, -2 * Complex.I))
          (hierarchySector (-2 * Complex.I) (-2 * Complex.I)
            (complexShiftMinus 0 (-2 * Complex.I) constOneSmooth)) = 0 := hv
      rw [hierarchyComponent_self, smul_smul] at hv1
      have hx := congr_fun (congr_arg Subtype.val hv1) 0
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, val_complexShiftMinus_apply,
        deriv_constOneSmooth, val_constOneSmooth, mul_zero, Real.cosh_zero, Real.tanh_zero,
        Complex.ofReal_one, Complex.ofReal_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at hx
      have h5 : c 5 * (-Complex.I ^ 2) = 0 := by linear_combination hx
      rw [Complex.I_sq, neg_neg, mul_one] at h5
      exact h5
    intro i; fin_cases i <;> assumption

/-- All six real Scarf II $\mathfrak{su}(1,1)$ generators
$(K_0^{\mathrm{real}}, K_1^{\mathrm{real}}, K_2^{\mathrm{real}},
K_0^{\mathrm{complex}}, K_1^{\mathrm{complex}}, K_2^{\mathrm{complex}})$ are $\mathbb{R}$-linearly
independent in `Module.End ℂ HierarchySpace`. -/
theorem linearIndependent_totalSu11 :
    LinearIndependent ℝ
      ![realSu11K0, realSu11K1, realSu11K2, complexSu11K0, complexSu11K1, complexSu11K2] :=
  Fintype.linearIndependent_iff.mpr fun r hr ↦ by
    rw [Fin.sum_univ_six] at hr
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hr
    have hrC :
        ((r 0 : ℂ) * Complex.I) • realGenZero +
          ((r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2)) • realGenPlus +
          (-(r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2)) • realGenMinus +
          (-(r 5 : ℂ) * Complex.I) • complexGenZero +
          ((r 3 : ℂ) * (2 : ℂ)⁻¹ + (r 4 : ℂ) * (2 : ℂ)⁻¹) • complexGenPlus +
          ((r 3 : ℂ) * (2 : ℂ)⁻¹ - (r 4 : ℂ) * (2 : ℂ)⁻¹) • complexGenMinus = 0 := by
      have hconv : ∀ (s : ℝ) (T : Module.End ℂ HierarchySpace), s • T = (s : ℂ) • T := fun s T ↦
        algebraMap_smul ℂ s T
      rw [hconv, hconv, hconv, hconv, hconv, hconv, realSu11K0_def, realSu11K1_def,
        realSu11K2_def, complexSu11K0_def, complexSu11K1_def, complexSu11K2_def] at hr
      simp only [smul_add, smul_sub, smul_smul] at hr
      rw [← hr]
      simp only [add_smul, end_sub_smul, neg_mul, mul_neg, end_neg_smul]
      abel
    let d : Fin 6 → ℂ := ![
      (r 0 : ℂ) * Complex.I,
      (r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2),
      -(r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2),
      -(r 5 : ℂ) * Complex.I,
      (r 3 : ℂ) * (2 : ℂ)⁻¹ + (r 4 : ℂ) * (2 : ℂ)⁻¹,
      (r 3 : ℂ) * (2 : ℂ)⁻¹ - (r 4 : ℂ) * (2 : ℂ)⁻¹]
    have hd : ∀ k : Fin 6, d k = 0 :=
      Fintype.linearIndependent_iff.mp linearIndependent_hierarchyGen d
        (by simpa only [Fin.sum_univ_six, d, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] using hrC)
    have hd0 : (r 0 : ℂ) * Complex.I = 0 := hd 0
    have hd1 : (r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2) = 0 := hd 1
    have hd2 : -(r 1 : ℂ) * (2 : ℂ)⁻¹ + (r 2 : ℂ) * (Complex.I / 2) = 0 := hd 2
    have hd3 : -(r 5 : ℂ) * Complex.I = 0 := hd 3
    have hd4 : (r 3 : ℂ) * (2 : ℂ)⁻¹ + (r 4 : ℂ) * (2 : ℂ)⁻¹ = 0 := hd 4
    have hd5 : (r 3 : ℂ) * (2 : ℂ)⁻¹ - (r 4 : ℂ) * (2 : ℂ)⁻¹ = 0 := hd 5
    have h0 : r 0 = 0 := Complex.ofReal_eq_zero.mp
      (by have h := mul_eq_zero.mp hd0; exact h.resolve_right Complex.I_ne_zero)
    have h1 : r 1 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination hd1 - hd2)
    have h2 : r 2 = 0 := Complex.ofReal_eq_zero.mp
      (by
        have h : (r 2 : ℂ) * Complex.I = 0 := by linear_combination hd1 + hd2
        exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero)
    have h3 : r 3 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination hd4 + hd5)
    have h4 : r 4 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination hd4 - hd5)
    have h5 : r 5 = 0 := Complex.ofReal_eq_zero.mp
      (by
        have h : (r 5 : ℂ) * Complex.I = 0 := by linear_combination -hd3
        exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero)
    intro i; fin_cases i <;> assumption

/-- The three real-hierarchy generators $(K_0^{\mathrm{real}}, K_1^{\mathrm{real}},
K_2^{\mathrm{real}})$ are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_realSu11 :
    LinearIndependent ℝ ![realSu11K0, realSu11K1, realSu11K2] := by
  have h := linearIndependent_totalSu11.comp (Fin.castAdd 3) (Fin.castAdd_injective 3 3)
  convert h using 1
  ext i; fin_cases i <;> rfl

/-- The three complex-hierarchy generators $(K_0^{\mathrm{complex}}, K_1^{\mathrm{complex}},
K_2^{\mathrm{complex}})$ are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_complexSu11 :
    LinearIndependent ℝ ![complexSu11K0, complexSu11K1, complexSu11K2] := by
  have h := linearIndependent_totalSu11.comp (Fin.natAdd 3 : Fin 3 → Fin 6)
    (Fin.natAdd_injective 3 3)
  convert h using 1
  ext i; fin_cases i <;> rfl

end Papers.arxiv_2309_06044
