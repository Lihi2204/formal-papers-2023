module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_02185.InvariantPolySet

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.RCLike.Basic

/-!
# Bivariate Monomial Vectors and Gram-Matrix Radial Gradient Identity

This module formalizes the bivariate monomial vector construction and the Gram-matrix radial
gradient identity in the proof of Proposition 1 in Section 4 (*Contribution: Algebraic Lyapunov
functions*, eq. (7)) of Hassan Abdelraouf, Eric Feron, and Jeff Shamma, *"Algebraic Lyapunov
Functions for Homogeneous Dynamic Systems"*, `arXiv:2303.02185v1`.

Given $y = (y_1, y_2) \in \mathbb{R}^2$:

1. **Homogeneous degree-$d$ bivariate monomial vector $v_d(y)$**:
   `monomialVec2D d y` defines $v_d(y) = (y_1^d, y_1^{d-1} y_2, \dots, y_2^d)^{\mathsf{T}} \in
   \mathbb{R}^{d+1}$, establishing vanishing at the origin and non-vanishing away from the origin
   for $d \ge 1$, degree-$d$ scalar homogeneity `monomialVec2D_smul`, the radial derivative
   identity `hasDerivAt_monomialVec2D_smul`, and the coordinate Euler partial derivative identity
   `monomialVec2D_euler_partial`.
2. **Stacked monomial vector $z(y)$ up to degree $k = p/2$**:
   `stackedMonomialDim2D k` defines the dimension $(k+1)(k+2)/2 - 1$, and
   `stackedMonomialVec2D k y` concatenates the blocks $(v_k(y)^{\mathsf{T}},
   v_{k-1}(y)^{\mathsf{T}}, \dots, v_1(y)^{\mathsf{T}})^{\mathsf{T}}$, specializing at $k = 2$ to
   $(y_1^2, y_1 y_2, y_2^2, y_1, y_2)^{\mathsf{T}}$ (`stackedMonomialVec2D_two_eq`) and satisfying
   non-vanishing for $k \ge 1$ and $y \ne 0$ (`stackedMonomialVec2D_ne_zero`).
3. **Degree-weight diagonal matrix $T$**:
   `degreeWeightDiag2D k` assigns the block degree weight $d \in \{k, k-1, \dots, 1\}$ to each
   entry of $v_d(y)$, and `degreeWeightDiagMatrix2D k` forms the diagonal matrix
   $T = \mathrm{diag}(k I_{k+1}, (k-1) I_k, \dots, I_2)$, which is symmetric, positive definite
   (`degreeWeightDiagMatrix2D_posDef`), specializes to $\mathrm{diag}(2, 2, 2, 1, 1)$ at $k = 2$,
   and governs the radial derivative $\left.\frac{d}{dt}\right|_{t=1} z(t y) = T z(y)$
   (`hasDerivAt_stackedMonomialVec2D_smul`).
4. **Euler chain-rule Gram identity $\langle \nabla P(y), y \rangle =
   2 z(y)^{\mathsf{T}} T Q z(y)$**:
   `gramQuadForm2D k Q y` defines $z(y)^{\mathsf{T}} Q z(y)$. Whenever
   $P(y) - P(0) = z(y)^{\mathsf{T}} Q z(y)$ with symmetric $Q$, differentiating $t \mapsto P(t y)$
   at $t = 1$ yields `inner_euclideanGrad_eq_two_dotProduct_mulVec`:
   $$\langle \nabla P(y), y \rangle = 2 z(y)^{\mathsf{T}} T Q z(y)
   = z(y)^{\mathsf{T}} (T Q + Q T) z(y).$$
   Consequently, $\langle \nabla P(y), y \rangle > 0$ for every $y \ne 0$ whenever $k \ge 1$ and
   $T Q + Q T$ is positive definite (`inner_euclideanGrad_pos_of_symmPart_posDef`), and in the
   homogeneous degree-$2k$ case $P(y) - P(0) = v_k(y)^{\mathsf{T}} Q_k v_k(y)$ with $Q_k > 0$,
   $\langle \nabla P(y), y \rangle = 2 k (P(y) - P(0)) > 0$ for all $y \ne 0$
   (`inner_euclideanGrad_pos_of_homogeneous_gramQuadForm`).

## Main declarations

* `monomialVec2D`, `monomialVec2D_def`, `monomialVec2D_apply`, `monomialVec2D_zero_deg`,
  `monomialVec2D_one`, `monomialVec2D_two`, `monomialVec2D_zero`, `monomialVec2D_ne_zero`,
  `monomialVec2D_smul`, `hasDerivAt_monomialVec2D_smul_at`, `hasDerivAt_monomialVec2D_smul`,
  `monomialVec2D_euler_partial`.
* `stackedMonomialDim2D`, `stackedMonomialDim2D_def`, `stackedMonomialDim2D_zero`,
  `stackedMonomialDim2D_one`, `stackedMonomialDim2D_two`, `stackedMonomialDim2D_succ`,
  `stackedMonomialVec2D`, `stackedMonomialVec2D_def`, `stackedMonomialVec2D_zero_deg`,
  `stackedMonomialVec2D_succ_apply`, `stackedMonomialVec2D_succ_head`,
  `stackedMonomialVec2D_succ_tail`, `stackedMonomialVec2D_one`, `stackedMonomialVec2D_two_eq`,
  `stackedMonomialVec2D_zero`, `stackedMonomialVec2D_ne_zero`.
* `degreeWeightDiag2D`, `degreeWeightDiag2D_def`, `degreeWeightDiag2D_zero_deg`,
  `degreeWeightDiag2D_succ_apply`, `degreeWeightDiag2D_pos`, `degreeWeightDiag2D_two_eq`,
  `degreeWeightDiagMatrix2D`, `degreeWeightDiagMatrix2D_def`,
  `degreeWeightDiagMatrix2D_isSymm`, `degreeWeightDiagMatrix2D_posDef`,
  `degreeWeightDiagMatrix2D_mulVec`, `hasDerivAt_stackedMonomialVec2D_smul`.
* `gramQuadForm2D`, `gramQuadForm2D_def`, `gramQuadForm2D_apply`, `gramQuadForm2D_zero`,
  `hasDerivAt_gramQuadForm2D_smul`, `inner_euclideanGrad_eq_two_dotProduct_mulVec`,
  `inner_euclideanGrad_eq_dotProduct_symmPart`, `inner_euclideanGrad_pos_of_symmPart_posDef`,
  `inner_euclideanGrad_eq_two_mul_deg_of_homogeneous_gramQuadForm`,
  `inner_euclideanGrad_pos_of_homogeneous_gramQuadForm`,
  `inner_euclideanGrad_pos_unitDisk_2D`,
  `inner_euclideanGrad_pos_quartic_identityGram_2D`.

## Source correspondence

* Section 4 (*Bivariate degree-$d$ monomial vector $v_n$*) of `arXiv:2303.02185v1`:
  `monomialVec2D`, `monomialVec2D_def`, `monomialVec2D_apply`, `monomialVec2D_zero_deg`,
  `monomialVec2D_one`, `monomialVec2D_two`, `monomialVec2D_zero`, `monomialVec2D_ne_zero`,
  `monomialVec2D_smul`, `hasDerivAt_monomialVec2D_smul_at`, `hasDerivAt_monomialVec2D_smul`,
  `monomialVec2D_euler_partial`.
* Section 4 (*Stacked monomial vector $z(y)$ up to degree $n/2$*) of `arXiv:2303.02185v1`:
  `stackedMonomialDim2D`, `stackedMonomialDim2D_succ`, `stackedMonomialDim2D_two`,
  `stackedMonomialVec2D`, `stackedMonomialVec2D_two_eq`, `stackedMonomialVec2D_zero`,
  `stackedMonomialVec2D_ne_zero`.
* Section 4 (*Degree-weight diagonal matrix $T$*) of `arXiv:2303.02185v1`:
  `degreeWeightDiag2D`, `degreeWeightDiag2D_pos`, `degreeWeightDiag2D_two_eq`,
  `degreeWeightDiagMatrix2D`, `degreeWeightDiagMatrix2D_isSymm`,
  `degreeWeightDiagMatrix2D_posDef`, `hasDerivAt_stackedMonomialVec2D_smul`.
* Section 4 (*Euler chain-rule Gram identity eq. (7)*) of `arXiv:2303.02185v1`:
  `gramQuadForm2D`, `hasDerivAt_gramQuadForm2D_smul`,
  `inner_euclideanGrad_eq_two_dotProduct_mulVec`,
  `inner_euclideanGrad_eq_dotProduct_symmPart`, `inner_euclideanGrad_pos_of_symmPart_posDef`,
  `inner_euclideanGrad_eq_two_mul_deg_of_homogeneous_gramQuadForm`,
  `inner_euclideanGrad_pos_of_homogeneous_gramQuadForm`,
  `inner_euclideanGrad_pos_unitDisk_2D`,
  `inner_euclideanGrad_pos_quartic_identityGram_2D`.
-/

@[expose] public section

namespace Papers.arxiv_2303_02185

open Filter Matrix MvPolynomial Set
open scoped RealInnerProductSpace

/-! ### 1. Homogeneous degree-`d` bivariate monomial vector -/

section MonomialVec2D

/-- The vector $v_d(y) = (y_1^d, y_1^{d-1} y_2, \dots, y_2^d)^{\mathsf{T}} \in \mathbb{R}^{d+1}$
of bivariate monomials of homogeneous degree `d` at `y : EuclideanSpace ℝ (Fin 2)`. -/
def monomialVec2D (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : Fin (d + 1) → ℝ :=
  fun j ↦ y 0 ^ (d - j.1) * y 1 ^ j.1

/-- Definitional formula for `monomialVec2D`. -/
theorem monomialVec2D_def (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    monomialVec2D d y = fun j ↦ y 0 ^ (d - j.1) * y 1 ^ j.1 := rfl

@[simp, grind =]
theorem monomialVec2D_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) (j : Fin (d + 1)) :
    monomialVec2D d y j = y 0 ^ (d - j.1) * y 1 ^ j.1 := rfl

/-- Degree-`0` specialization: $v_0(y) = (1)^{\mathsf{T}}$. -/
theorem monomialVec2D_zero_deg (y : EuclideanSpace ℝ (Fin 2)) :
    monomialVec2D 0 y = ![1] := by
  ext j; fin_cases j; simp

/-- Degree-`1` specialization: $v_1(y) = (y_1, y_2)^{\mathsf{T}}$. -/
theorem monomialVec2D_one (y : EuclideanSpace ℝ (Fin 2)) :
    monomialVec2D 1 y = ![y 0, y 1] := by
  ext j; fin_cases j <;> simp

/-- Degree-`2` specialization: $v_2(y) = (y_1^2, y_1 y_2, y_2^2)^{\mathsf{T}}$. -/
theorem monomialVec2D_two (y : EuclideanSpace ℝ (Fin 2)) :
    monomialVec2D 2 y = ![y 0 ^ 2, y 0 * y 1, y 1 ^ 2] := by
  ext j; fin_cases j <;> simp

/-- For every positive degree `1 ≤ d`, the homogeneous monomial vector vanishes at `0`. -/
theorem monomialVec2D_zero {d : ℕ} (hd : 1 ≤ d) : monomialVec2D d 0 = 0 := by
  ext j
  simp only [monomialVec2D_apply, PiLp.zero_apply, Pi.zero_apply]
  by_cases hj : j.1 = 0
  · have hd0 : d ≠ 0 := by omega
    simp [hj, zero_pow hd0]
  · simp [zero_pow hj]

/-- For every positive degree `1 ≤ d` and nonzero `y : EuclideanSpace ℝ (Fin 2)`, the homogeneous
monomial vector `monomialVec2D d y` is nonzero. -/
theorem monomialVec2D_ne_zero {d : ℕ} (hd : 1 ≤ d) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    monomialVec2D d y ≠ 0 := by
  have hd_ne : d ≠ 0 := by omega
  intro hzero
  have hy0 : y 0 = 0 := by
    have h0 := congr_fun hzero 0
    simp only [monomialVec2D_apply, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
      Pi.zero_apply, pow_eq_zero_iff hd_ne] at h0
    exact h0
  have hy1 : y 1 = 0 := by
    have hlast := congr_fun hzero (Fin.last d)
    simp only [monomialVec2D_apply, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
      Pi.zero_apply, pow_eq_zero_iff hd_ne] at hlast
    exact hlast
  apply hy
  ext i
  fin_cases i
  · exact hy0
  · exact hy1

/-- Degree-`d` homogeneity of `monomialVec2D`: $v_d(c y) = c^d v_d(y)$. -/
theorem monomialVec2D_smul (d : ℕ) (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    monomialVec2D d (c • y) = (c ^ d) • monomialVec2D d y := by
  ext j
  simp only [monomialVec2D_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, mul_pow]
  calc
    (c ^ (d - j.1) * y 0 ^ (d - j.1)) * (c ^ j.1 * y 1 ^ j.1)
      = (c ^ (d - j.1) * c ^ j.1) * (y 0 ^ (d - j.1) * y 1 ^ j.1) := by ring
    _ = c ^ (d - j.1 + j.1) * (y 0 ^ (d - j.1) * y 1 ^ j.1) := by rw [← pow_add]
    _ = c ^ d * (y 0 ^ (d - j.1) * y 1 ^ j.1) := by
      rw [Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]

/-- Derivative of the radial scaling curve $t \mapsto v_d(t y)$ at an arbitrary `t : ℝ`. -/
theorem hasDerivAt_monomialVec2D_smul_at (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ monomialVec2D d (s • y))
      (((d : ℝ) * t ^ (d - 1)) • monomialVec2D d y) t := by
  have hfun : (fun s : ℝ ↦ monomialVec2D d (s • y)) = fun s : ℝ ↦ (s ^ d) • monomialVec2D d y :=
    funext fun s ↦ monomialVec2D_smul d s y
  rw [hfun]
  exact (hasDerivAt_pow d t).smul_const (monomialVec2D d y)

/-- Euler radial derivative of $t \mapsto v_d(t y)$ at $t = 1$:
$\left.\frac{d}{dt}\right|_{t=1} v_d(t y) = d \, v_d(y)$. -/
theorem hasDerivAt_monomialVec2D_smul (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ monomialVec2D d (t • y)) ((d : ℝ) • monomialVec2D d y) 1 := by
  simpa using hasDerivAt_monomialVec2D_smul_at d y 1

/-- Coordinate Euler partial-derivative identity for $v_d(y)$:
$y_1 \frac{\partial v_d}{\partial y_1}(y) + y_2 \frac{\partial v_d}{\partial y_2}(y)
= d \, v_d(y)$. -/
theorem monomialVec2D_euler_partial (d : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    y 0 • (fun j : Fin (d + 1) ↦ ((d - j.1 : ℕ) : ℝ) * y 0 ^ (d - j.1 - 1) * y 1 ^ j.1) +
      y 1 • (fun j : Fin (d + 1) ↦ (j.1 : ℝ) * y 0 ^ (d - j.1) * y 1 ^ (j.1 - 1)) =
      (d : ℝ) • monomialVec2D d y := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomialVec2D_apply]
  have h1 :
      y 0 * (((d - j.1 : ℕ) : ℝ) * y 0 ^ (d - j.1 - 1) * y 1 ^ j.1) =
        ((d - j.1 : ℕ) : ℝ) * (y 0 ^ (d - j.1) * y 1 ^ j.1) := by
    rcases Nat.eq_zero_or_pos (d - j.1) with ha | ha
    · simp [ha]
    · obtain ⟨a, ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
      rw [ha']
      simp only [Nat.succ_sub_one, pow_succ']
      ring
  have h2 :
      y 1 * ((j.1 : ℝ) * y 0 ^ (d - j.1) * y 1 ^ (j.1 - 1)) =
        (j.1 : ℝ) * (y 0 ^ (d - j.1) * y 1 ^ j.1) := by
    rcases Nat.eq_zero_or_pos j.1 with hb | hb
    · simp [hb]
    · obtain ⟨b, hb'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
      rw [hb']
      simp only [Nat.succ_sub_one, pow_succ']
      ring
  rw [h1, h2, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]

end MonomialVec2D

/-! ### 2. Stacked monomial vector up to degree `k = p/2` -/

section StackedMonomialVec2D

/-- Dimension $(k + 1)(k + 2)/2 - 1$ of the stacked bivariate monomial vector
$z(y) = (v_k(y)^{\mathsf{T}}, v_{k-1}(y)^{\mathsf{T}}, \dots, v_1(y)^{\mathsf{T}})^{\mathsf{T}}$
containing all nonconstant monomials in two variables of total degree at most `k`. -/
def stackedMonomialDim2D (k : ℕ) : ℕ :=
  (k + 1) * (k + 2) / 2 - 1

/-- Definitional formula for `stackedMonomialDim2D`. -/
theorem stackedMonomialDim2D_def (k : ℕ) :
    stackedMonomialDim2D k = (k + 1) * (k + 2) / 2 - 1 := rfl

@[simp, grind =]
theorem stackedMonomialDim2D_zero : stackedMonomialDim2D 0 = 0 := rfl

@[simp, grind =]
theorem stackedMonomialDim2D_one : stackedMonomialDim2D 1 = 2 := rfl

@[simp, grind =]
theorem stackedMonomialDim2D_two : stackedMonomialDim2D 2 = 5 := rfl

/-- Dimension recurrence for adding the degree-`(k + 1)` monomial block of length `k + 2`. -/
theorem stackedMonomialDim2D_succ (k : ℕ) :
    stackedMonomialDim2D (k + 1) = (k + 2) + stackedMonomialDim2D k := by
  have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
  have hge : 2 ≤ (k + 1) * (k + 2) := by nlinarith
  simp only [stackedMonomialDim2D_def]
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

/-- The stacked bivariate monomial vector
$z(y) = (v_k(y)^{\mathsf{T}}, v_{k-1}(y)^{\mathsf{T}}, \dots, v_1(y)^{\mathsf{T}})^{\mathsf{T}}
\in \mathbb{R}^{(k+1)(k+2)/2 - 1}$ of all nonconstant monomials of degree at most `k`. -/
def stackedMonomialVec2D :
    (k : ℕ) → EuclideanSpace ℝ (Fin 2) → Fin (stackedMonomialDim2D k) → ℝ
  | 0, _ => Fin.elim0
  | k + 1, y =>
      fun i ↦ Fin.append (monomialVec2D (k + 1) y) (stackedMonomialVec2D k y)
        (Fin.cast (stackedMonomialDim2D_succ k) i)

/-- Degree-`0` specialization: `stackedMonomialVec2D 0 y` is the empty vector `Fin.elim0`. -/
theorem stackedMonomialVec2D_zero_deg (y : EuclideanSpace ℝ (Fin 2)) :
    stackedMonomialVec2D 0 y = Fin.elim0 := rfl

/-- Recursive block-append equation for `stackedMonomialVec2D (k + 1) y`. -/
theorem stackedMonomialVec2D_succ_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin 2))
    (i : Fin (stackedMonomialDim2D (k + 1))) :
    stackedMonomialVec2D (k + 1) y i =
      Fin.append (monomialVec2D (k + 1) y) (stackedMonomialVec2D k y)
        (Fin.cast (stackedMonomialDim2D_succ k) i) := rfl

/-- Head block extraction: the leading `k + 2` entries of `stackedMonomialVec2D (k + 1) y` equal
`monomialVec2D (k + 1) y`. -/
theorem stackedMonomialVec2D_succ_head (k : ℕ) (y : EuclideanSpace ℝ (Fin 2))
    (j : Fin (k + 2)) :
    stackedMonomialVec2D (k + 1) y
        (Fin.cast (stackedMonomialDim2D_succ k).symm (Fin.castAdd (stackedMonomialDim2D k) j)) =
      monomialVec2D (k + 1) y j := by
  simp [stackedMonomialVec2D_succ_apply]

/-- Tail block extraction: the trailing `stackedMonomialDim2D k` entries of
`stackedMonomialVec2D (k + 1) y` equal `stackedMonomialVec2D k y`. -/
theorem stackedMonomialVec2D_succ_tail (k : ℕ) (y : EuclideanSpace ℝ (Fin 2))
    (j : Fin (stackedMonomialDim2D k)) :
    stackedMonomialVec2D (k + 1) y
        (Fin.cast (stackedMonomialDim2D_succ k).symm (Fin.natAdd (k + 2) j)) =
      stackedMonomialVec2D k y j := by
  simp [stackedMonomialVec2D_succ_apply]

/-- Degree-`1` specialization: $z(y) = (y_1, y_2)^{\mathsf{T}}$. -/
theorem stackedMonomialVec2D_one (y : EuclideanSpace ℝ (Fin 2)) :
    stackedMonomialVec2D 1 y = ![y 0, y 1] := by
  have h0 : stackedMonomialVec2D 1 y ⟨0, by decide⟩ = y 0 := by
    simpa using stackedMonomialVec2D_succ_head 0 y 0
  have h1 : stackedMonomialVec2D 1 y ⟨1, by decide⟩ = y 1 := by
    simpa using stackedMonomialVec2D_succ_head 0 y 1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Degree-`2` specialization (for degree-`4` polynomials):
$z(y) = (y_1^2, y_1 y_2, y_2^2, y_1, y_2)^{\mathsf{T}}$. -/
theorem stackedMonomialVec2D_two_eq (y : EuclideanSpace ℝ (Fin 2)) :
    stackedMonomialVec2D 2 y = ![y 0 ^ 2, y 0 * y 1, y 1 ^ 2, y 0, y 1] := by
  have h0 : stackedMonomialVec2D 2 y ⟨0, by decide⟩ = y 0 ^ 2 := by
    simpa using stackedMonomialVec2D_succ_head 1 y 0
  have h1 : stackedMonomialVec2D 2 y ⟨1, by decide⟩ = y 0 * y 1 := by
    simpa using stackedMonomialVec2D_succ_head 1 y 1
  have h2 : stackedMonomialVec2D 2 y ⟨2, by decide⟩ = y 1 ^ 2 := by
    simpa using stackedMonomialVec2D_succ_head 1 y 2
  have h3 : stackedMonomialVec2D 2 y ⟨3, by decide⟩ = y 0 := by
    simpa [stackedMonomialVec2D_one] using stackedMonomialVec2D_succ_tail 1 y ⟨0, by decide⟩
  have h4 : stackedMonomialVec2D 2 y ⟨4, by decide⟩ = y 1 := by
    simpa [stackedMonomialVec2D_one] using stackedMonomialVec2D_succ_tail 1 y ⟨1, by decide⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The stacked monomial vector vanishes at the origin `0 : EuclideanSpace ℝ (Fin 2)`. -/
theorem stackedMonomialVec2D_zero (k : ℕ) : stackedMonomialVec2D k 0 = 0 := by
  induction k with
  | zero =>
    ext i; exact Fin.elim0 i
  | succ k ih =>
    ext i
    simp only [stackedMonomialVec2D_succ_apply, Pi.zero_apply]
    refine Fin.addCases ?_ ?_ (Fin.cast (stackedMonomialDim2D_succ k) i)
    · intro j
      simp [monomialVec2D_zero (Nat.succ_pos k)]
    · intro j
      simp [ih]

/-- For every `1 ≤ k` and nonzero `y : EuclideanSpace ℝ (Fin 2)`, `stackedMonomialVec2D k y` is
nonzero because it contains the linear block $v_1(y) = (y_1, y_2)^{\mathsf{T}}$. -/
theorem stackedMonomialVec2D_ne_zero {k : ℕ} (hk : 1 ≤ k) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ 0) : stackedMonomialVec2D k y ≠ 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro hzero
    apply hy
    ext i
    fin_cases i
    · have h0 := congr_fun hzero ⟨0, by decide⟩
      simpa [stackedMonomialVec2D_one] using h0
    · have h1 := congr_fun hzero ⟨1, by decide⟩
      simpa [stackedMonomialVec2D_one] using h1
  | succ k _ ih =>
    intro hzero
    apply ih
    ext j
    have hj := congr_fun hzero
      (Fin.cast (stackedMonomialDim2D_succ k).symm (Fin.natAdd (k + 2) j))
    simpa [stackedMonomialVec2D_succ_tail] using hj

end StackedMonomialVec2D

/-! ### 3. Degree-weight diagonal matrix $T$ and radial derivative of $z(y)$ -/

section DegreeWeightMatrix2D

/-- Diagonal entries of $T = \mathrm{diag}(k I_{k+1}, (k-1) I_k, \dots, I_2)$, assigning degree
weight `d` to each coordinate of the degree-`d` block $v_d(y)$ ($d = k, k-1, \dots, 1$). -/
def degreeWeightDiag2D : (k : ℕ) → Fin (stackedMonomialDim2D k) → ℝ
  | 0 => Fin.elim0
  | k + 1 =>
      fun i ↦ Fin.append (fun _ : Fin (k + 2) ↦ ((k + 1 : ℕ) : ℝ)) (degreeWeightDiag2D k)
        (Fin.cast (stackedMonomialDim2D_succ k) i)

/-- Degree-`0` specialization: `degreeWeightDiag2D 0` is the empty vector `Fin.elim0`. -/
theorem degreeWeightDiag2D_zero_deg : degreeWeightDiag2D 0 = Fin.elim0 := rfl

/-- Recursive block-append equation for `degreeWeightDiag2D (k + 1)`. -/
theorem degreeWeightDiag2D_succ_apply (k : ℕ) (i : Fin (stackedMonomialDim2D (k + 1))) :
    degreeWeightDiag2D (k + 1) i =
      Fin.append (fun _ : Fin (k + 2) ↦ ((k + 1 : ℕ) : ℝ)) (degreeWeightDiag2D k)
        (Fin.cast (stackedMonomialDim2D_succ k) i) := rfl

private lemma degreeWeightDiag2D_succ_head (k : ℕ) (j : Fin (k + 2)) :
    degreeWeightDiag2D (k + 1)
        (Fin.cast (stackedMonomialDim2D_succ k).symm (Fin.castAdd (stackedMonomialDim2D k) j)) =
      ((k + 1 : ℕ) : ℝ) := by
  simp [degreeWeightDiag2D_succ_apply]

private lemma degreeWeightDiag2D_succ_tail (k : ℕ) (j : Fin (stackedMonomialDim2D k)) :
    degreeWeightDiag2D (k + 1)
        (Fin.cast (stackedMonomialDim2D_succ k).symm (Fin.natAdd (k + 2) j)) =
      degreeWeightDiag2D k j := by
  simp [degreeWeightDiag2D_succ_apply]

/-- Every entry of `degreeWeightDiag2D k` is strictly positive. -/
theorem degreeWeightDiag2D_pos (k : ℕ) (i : Fin (stackedMonomialDim2D k)) :
    0 < degreeWeightDiag2D k i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [degreeWeightDiag2D_succ_apply]
    refine Fin.addCases ?_ ?_ (Fin.cast (stackedMonomialDim2D_succ k) i)
    · intro j
      simp only [Fin.append_left, Nat.cast_pos]
      exact Nat.succ_pos k
    · intro j
      simp only [Fin.append_right]
      exact ih j

/-- Degree-`2` specialization: `degreeWeightDiag2D 2 = ![2, 2, 2, 1, 1]`. -/
theorem degreeWeightDiag2D_two_eq :
    degreeWeightDiag2D 2 = ![2, 2, 2, 1, 1] := by
  have h10 : degreeWeightDiag2D 1 ⟨0, by decide⟩ = 1 := by
    simpa using degreeWeightDiag2D_succ_head 0 0
  have h11 : degreeWeightDiag2D 1 ⟨1, by decide⟩ = 1 := by
    simpa using degreeWeightDiag2D_succ_head 0 1
  have h0 : degreeWeightDiag2D 2 ⟨0, by decide⟩ = 2 := by
    simpa using degreeWeightDiag2D_succ_head 1 0
  have h1 : degreeWeightDiag2D 2 ⟨1, by decide⟩ = 2 := by
    simpa using degreeWeightDiag2D_succ_head 1 1
  have h2 : degreeWeightDiag2D 2 ⟨2, by decide⟩ = 2 := by
    simpa using degreeWeightDiag2D_succ_head 1 2
  have h3 : degreeWeightDiag2D 2 ⟨3, by decide⟩ = 1 := by
    rw [← h10]
    simpa using degreeWeightDiag2D_succ_tail 1 ⟨0, by decide⟩
  have h4 : degreeWeightDiag2D 2 ⟨4, by decide⟩ = 1 := by
    rw [← h11]
    simpa using degreeWeightDiag2D_succ_tail 1 ⟨1, by decide⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- The diagonal degree-weight matrix $T = \mathrm{diag}(k I_{k+1}, (k-1) I_k, \dots, I_2)$. -/
def degreeWeightDiagMatrix2D (k : ℕ) :
    Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ :=
  Matrix.diagonal (degreeWeightDiag2D k)

/-- Definitional formula for `degreeWeightDiagMatrix2D`. -/
theorem degreeWeightDiagMatrix2D_def (k : ℕ) :
    degreeWeightDiagMatrix2D k = Matrix.diagonal (degreeWeightDiag2D k) := rfl

/-- The degree-weight matrix `degreeWeightDiagMatrix2D k` is symmetric. -/
theorem degreeWeightDiagMatrix2D_isSymm (k : ℕ) : (degreeWeightDiagMatrix2D k).IsSymm :=
  Matrix.isSymm_diagonal _

/-- The degree-weight matrix `degreeWeightDiagMatrix2D k` is positive definite. -/
theorem degreeWeightDiagMatrix2D_posDef (k : ℕ) : (degreeWeightDiagMatrix2D k).PosDef := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact Matrix.PosDef.diagonal (degreeWeightDiag2D_pos k)

/-- Multiplication of `degreeWeightDiagMatrix2D k` on a vector multiplies each entry by its
block degree weight. -/
theorem degreeWeightDiagMatrix2D_mulVec (k : ℕ) (v : Fin (stackedMonomialDim2D k) → ℝ) :
    degreeWeightDiagMatrix2D k *ᵥ v = fun i ↦ degreeWeightDiag2D k i * v i := by
  ext i
  simp [degreeWeightDiagMatrix2D_def, Matrix.mulVec_diagonal]

/-- Radial Euler derivative of the stacked monomial vector at $t = 1$:
$\left.\frac{d}{dt}\right|_{t=1} z(t y) = T z(y)$. -/
theorem hasDerivAt_stackedMonomialVec2D_smul (k : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ stackedMonomialVec2D k (t • y))
      (degreeWeightDiagMatrix2D k *ᵥ stackedMonomialVec2D k y) 1 := by
  induction k with
  | zero =>
    have hfun : (fun t : ℝ ↦ stackedMonomialVec2D 0 (t • y)) = fun _ ↦ 0 := by
      ext t i; exact Fin.elim0 i
    have hvec : degreeWeightDiagMatrix2D 0 *ᵥ stackedMonomialVec2D 0 y = 0 := by
      ext i; exact Fin.elim0 i
    rw [hfun, hvec]
    exact hasDerivAt_const (1 : ℝ) 0
  | succ k ih =>
    rw [hasDerivAt_pi]
    intro i
    let i' : Fin ((k + 2) + stackedMonomialDim2D k) := Fin.cast (stackedMonomialDim2D_succ k) i
    have hlhs : (fun t : ℝ ↦ stackedMonomialVec2D (k + 1) (t • y) i) =
        fun t : ℝ ↦ Fin.append (monomialVec2D (k + 1) (t • y))
          (stackedMonomialVec2D k (t • y)) i' := rfl
    have hrhs : (degreeWeightDiagMatrix2D (k + 1) *ᵥ stackedMonomialVec2D (k + 1) y) i =
        Fin.append (fun _ : Fin (k + 2) ↦ ((k + 1 : ℕ) : ℝ)) (degreeWeightDiag2D k) i' *
          Fin.append (monomialVec2D (k + 1) y) (stackedMonomialVec2D k y) i' := by
      rw [degreeWeightDiagMatrix2D_mulVec]
      rfl
    rw [hlhs, hrhs]
    refine Fin.addCases ?_ ?_ i'
    · intro j
      simpa [Fin.append_left] using
        hasDerivAt_pi.mp (hasDerivAt_monomialVec2D_smul (k + 1) y) j
    · intro j
      have ih_j := hasDerivAt_pi.mp ih j
      rw [degreeWeightDiagMatrix2D_mulVec] at ih_j
      simpa [Fin.append_right] using ih_j

end DegreeWeightMatrix2D

/-! ### 4. Euler chain-rule Gram identity `⟨∇P(y), y⟩ = 2 z(y)^T T Q z(y)` -/

section GramGradientIdentity

/-- The Gram quadratic form $z(y)^{\mathsf{T}} Q z(y)$ associated with a matrix `Q` on the
stacked monomial vector `stackedMonomialVec2D k y`. -/
def gramQuadForm2D (k : ℕ)
    (Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dotProduct (stackedMonomialVec2D k y) (Q *ᵥ stackedMonomialVec2D k y)

/-- Definitional formula for `gramQuadForm2D`. -/
theorem gramQuadForm2D_def (k : ℕ)
    (Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    gramQuadForm2D k Q y =
      dotProduct (stackedMonomialVec2D k y) (Q *ᵥ stackedMonomialVec2D k y) := rfl

@[simp, grind =]
theorem gramQuadForm2D_apply (k : ℕ)
    (Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    gramQuadForm2D k Q y =
      dotProduct (stackedMonomialVec2D k y) (Q *ᵥ stackedMonomialVec2D k y) := rfl

/-- The Gram quadratic form vanishes at `0 : EuclideanSpace ℝ (Fin 2)`. -/
theorem gramQuadForm2D_zero (k : ℕ)
    (Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ) :
    gramQuadForm2D k Q 0 = 0 := by
  simp [stackedMonomialVec2D_zero]

private lemma hasDerivAt_dotProduct_mulVec_of_isSymm {m : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    {z : ℝ → Fin m → ℝ} {dz : Fin m → ℝ} {t : ℝ} (hz : HasDerivAt z dz t) :
    HasDerivAt (fun s : ℝ ↦ dotProduct (z s) (Q *ᵥ z s))
      (2 * dotProduct (z t) (Q *ᵥ dz)) t := by
  have hcoord : ∀ i : Fin m, HasDerivAt (fun s : ℝ ↦ z s i) (dz i) t := hasDerivAt_pi.mp hz
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ i : Fin m, z s i * ∑ j : Fin m, Q i j * z s j)
      (∑ i : Fin m, (dz i * ∑ j : Fin m, Q i j * z t j +
        z t i * ∑ j : Fin m, Q i j * dz j)) t := by
    have hsum' := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
      (hcoord i).mul (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hcoord j).const_mul (Q i j))
    have hfun_eq :
        (∑ i : Fin m, (fun s : ℝ ↦ z s i) * ∑ j : Fin m, fun s : ℝ ↦ Q i j * z s j) =
          fun s : ℝ ↦ ∑ i : Fin m, z s i * ∑ j : Fin m, Q i j * z s j := by
      ext s; simp
    rw [hfun_eq] at hsum'
    simp only [Finset.sum_apply] at hsum'
    exact hsum'
  have hcross :
      (∑ i : Fin m, dz i * ∑ j : Fin m, Q i j * z t j) =
        ∑ i : Fin m, z t i * ∑ j : Fin m, Q i j * dz j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hQ.apply j i]
    ring
  have hval :
      (∑ i : Fin m, (dz i * ∑ j : Fin m, Q i j * z t j +
        z t i * ∑ j : Fin m, Q i j * dz j)) =
        2 * dotProduct (z t) (Q *ᵥ dz) := by
    rw [Finset.sum_add_distrib, hcross, ← two_mul]
    simp [dotProduct, Matrix.mulVec]
  rw [hval] at hsum
  simpa [dotProduct, Matrix.mulVec] using hsum

/-- Derivative of the Gram quadratic form along the radial line $t \mapsto t y$ at $t = 1$ for a
symmetric matrix `Q`:
$\left.\frac{d}{dt}\right|_{t=1} z(t y)^{\mathsf{T}} Q z(t y) = 2 z(y)^{\mathsf{T}} T Q z(y)$. -/
theorem hasDerivAt_gramQuadForm2D_smul (k : ℕ)
    {Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ}
    (hQ : Q.IsSymm) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ gramQuadForm2D k Q (t • y))
      (2 * dotProduct (stackedMonomialVec2D k y)
        ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y)) 1 := by
  have hd := hasDerivAt_dotProduct_mulVec_of_isSymm hQ
    (hasDerivAt_stackedMonomialVec2D_smul k y)
  simp only [one_smul] at hd
  have hquad :
      dotProduct (stackedMonomialVec2D k y)
        (Q *ᵥ (degreeWeightDiagMatrix2D k *ᵥ stackedMonomialVec2D k y)) =
        dotProduct (stackedMonomialVec2D k y)
          ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y) := by
    rw [Matrix.mulVec_mulVec]
    have hT : (degreeWeightDiagMatrix2D k).IsSymm := degreeWeightDiagMatrix2D_isSymm k
    calc
      dotProduct (stackedMonomialVec2D k y)
          ((Q * degreeWeightDiagMatrix2D k) *ᵥ stackedMonomialVec2D k y)
        = dotProduct (stackedMonomialVec2D k y ᵥ* (Q * degreeWeightDiagMatrix2D k))
            (stackedMonomialVec2D k y) := by
          rw [dotProduct_mulVec]
      _ = dotProduct ((Q * degreeWeightDiagMatrix2D k)ᵀ *ᵥ stackedMonomialVec2D k y)
            (stackedMonomialVec2D k y) := by
          rw [mulVec_transpose]
      _ = dotProduct ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y)
            (stackedMonomialVec2D k y) := by
          rw [Matrix.transpose_mul, hT.eq, hQ.eq]
      _ = dotProduct (stackedMonomialVec2D k y)
            ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y) := by
          rw [dotProduct_comm]
  rw [hquad] at hd
  exact hd

private lemma hasDerivAt_eval_smul (P : MvPolynomial (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ eval (t • y) P) ⟪P.euclideanGrad y, y⟫ 1 := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  simpa using hasDerivAt_eval_euclidean_comp P hray

/-- **Euler Chain-Rule Gram Identity** (eq. (7)): if $P(y) - P(0) = z(y)^{\mathsf{T}} Q z(y)$
with symmetric $Q$, then for every $y \in \mathbb{R}^2$,
$$\langle \nabla P(y), y \rangle = 2 z(y)^{\mathsf{T}} T Q z(y).$$ -/
theorem inner_euclideanGrad_eq_two_dotProduct_mulVec {k : ℕ}
    {P : MvPolynomial (Fin 2) ℝ}
    {Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ}
    (hQ : Q.IsSymm)
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2), eval y P - P.coeff 0 = gramQuadForm2D k Q y)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪P.euclideanGrad y, y⟫ =
      2 * dotProduct (stackedMonomialVec2D k y)
        ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y) := by
  have h1 := hasDerivAt_eval_smul P y
  have h2 : HasDerivAt (fun t : ℝ ↦ P.coeff 0 + gramQuadForm2D k Q (t • y))
      (2 * dotProduct (stackedMonomialVec2D k y)
        ((degreeWeightDiagMatrix2D k * Q) *ᵥ stackedMonomialVec2D k y)) 1 := by
    simpa using (hasDerivAt_gramQuadForm2D_smul k hQ y).const_add (P.coeff 0)
  have hfun : (fun t : ℝ ↦ eval (t • y) P) =
      fun t : ℝ ↦ P.coeff 0 + gramQuadForm2D k Q (t • y) := by
    ext t
    have ht := hP (t • y)
    linarith
  rw [hfun] at h1
  exact h1.unique h2

/-- Symmetric-part form of the Euler Gram identity: under the hypotheses of
`inner_euclideanGrad_eq_two_dotProduct_mulVec`,
$$\langle \nabla P(y), y \rangle = z(y)^{\mathsf{T}} (T Q + Q T) z(y).$$ -/
theorem inner_euclideanGrad_eq_dotProduct_symmPart {k : ℕ}
    {P : MvPolynomial (Fin 2) ℝ}
    {Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ}
    (hQ : Q.IsSymm)
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2), eval y P - P.coeff 0 = gramQuadForm2D k Q y)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪P.euclideanGrad y, y⟫ =
      dotProduct (stackedMonomialVec2D k y)
        ((degreeWeightDiagMatrix2D k * Q + Q * degreeWeightDiagMatrix2D k) *ᵥ
          stackedMonomialVec2D k y) := by
  rw [inner_euclideanGrad_eq_two_dotProduct_mulVec hQ hP y]
  set T := degreeWeightDiagMatrix2D k
  set z := stackedMonomialVec2D k y
  have hT : T.IsSymm := degreeWeightDiagMatrix2D_isSymm k
  have hswap : dotProduct z ((Q * T) *ᵥ z) = dotProduct z ((T * Q) *ᵥ z) := by
    calc
      dotProduct z ((Q * T) *ᵥ z)
        = dotProduct (z ᵥ* (Q * T)) z := by rw [dotProduct_mulVec]
      _ = dotProduct ((Q * T)ᵀ *ᵥ z) z := by rw [mulVec_transpose]
      _ = dotProduct ((T * Q) *ᵥ z) z := by rw [Matrix.transpose_mul, hT.eq, hQ.eq]
      _ = dotProduct z ((T * Q) *ᵥ z) := by rw [dotProduct_comm]
  rw [Matrix.add_mulVec, dotProduct_add, hswap, two_mul]

/-- Sharp positivity corollary: when $1 \le k$, $Q$ is symmetric, and $T Q + Q T$ is positive
definite, every nonzero $y \in \mathbb{R}^2$ satisfies $\langle \nabla P(y), y \rangle > 0$. -/
theorem inner_euclideanGrad_pos_of_symmPart_posDef {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ}
    {Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ}
    (hQ : Q.IsSymm)
    (hTQ : (degreeWeightDiagMatrix2D k * Q + Q * degreeWeightDiagMatrix2D k).PosDef)
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2), eval y P - P.coeff 0 = gramQuadForm2D k Q y)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ := by
  rw [inner_euclideanGrad_eq_dotProduct_symmPart hQ hP y]
  exact Matrix.PosDef.dotProduct_mulVec_pos hTQ (stackedMonomialVec2D_ne_zero hk hy)

/-- Homogeneous degree-`2k` radial gradient identity: if
$P(y) - P(0) = v_k(y)^{\mathsf{T}} Q_k v_k(y)$, then
$\langle \nabla P(y), y \rangle = 2 k (P(y) - P(0))$ for every $y \in \mathbb{R}^2$. -/
theorem inner_euclideanGrad_eq_two_mul_deg_of_homogeneous_gramQuadForm {k : ℕ}
    {P : MvPolynomial (Fin 2) ℝ}
    {Q_k : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2),
      eval y P - P.coeff 0 = dotProduct (monomialVec2D k y) (Q_k *ᵥ monomialVec2D k y))
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪P.euclideanGrad y, y⟫ = 2 * (k : ℝ) * (eval y P - P.coeff 0) := by
  have h1 := hasDerivAt_eval_smul P y
  have hscale : ∀ t : ℝ, eval (t • y) P = P.coeff 0 + t ^ (2 * k) * (eval y P - P.coeff 0) := by
    intro t
    have ht := hP (t • y)
    have hy0 := hP y
    rw [monomialVec2D_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, ← two_mul, ← hy0] at ht
    linarith
  have h2 : HasDerivAt (fun t : ℝ ↦ P.coeff 0 + t ^ (2 * k) * (eval y P - P.coeff 0))
      (2 * (k : ℝ) * (eval y P - P.coeff 0)) 1 := by
    have hp := ((hasDerivAt_pow (2 * k) (1 : ℝ)).mul_const (eval y P - P.coeff 0)).const_add
      (P.coeff 0)
    simpa [mul_assoc] using hp
  rw [funext hscale] at h1
  exact h1.unique h2

/-- Homogeneous degree-`2k` positivity corollary: if $1 \le k$ and
$P(y) - P(0) = v_k(y)^{\mathsf{T}} Q_k v_k(y)$ with $Q_k$ positive definite, then
$\langle \nabla P(y), y \rangle > 0$ for every nonzero $y \in \mathbb{R}^2$. -/
theorem inner_euclideanGrad_pos_of_homogeneous_gramQuadForm {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ}
    {Q_k : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hQ : Q_k.PosDef)
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2),
      eval y P - P.coeff 0 = dotProduct (monomialVec2D k y) (Q_k *ᵥ monomialVec2D k y))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ := by
  rw [inner_euclideanGrad_eq_two_mul_deg_of_homogeneous_gramQuadForm hP y, hP y]
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hquad_pos : 0 < dotProduct (monomialVec2D k y) (Q_k *ᵥ monomialVec2D k y) :=
    Matrix.PosDef.dotProduct_mulVec_pos hQ (monomialVec2D_ne_zero hk hy)
  exact mul_pos hk_pos hquad_pos

/-- Non-vacuity benchmark for `k = 1`: on the unit disk polynomial $P(y_1, y_2) = y_1^2 + y_2^2 - 1$
with $Q = I_2$, $\langle \nabla P(y), y \rangle > 0$ for every nonzero $y \in \mathbb{R}^2$. -/
theorem inner_euclideanGrad_pos_unitDisk_2D {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < ⟪((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 - C 1).euclideanGrad y, y⟫ := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  refine inner_euclideanGrad_pos_of_symmPart_posDef (k := 1) le_rfl
    (Q := 1) Matrix.isSymm_one ?_ ?_ hy
  · have h10 : degreeWeightDiag2D 1 ⟨0, by decide⟩ = 1 := by
      simpa using degreeWeightDiag2D_succ_head 0 0
    have h11 : degreeWeightDiag2D 1 ⟨1, by decide⟩ = 1 := by
      simpa using degreeWeightDiag2D_succ_head 0 1
    have hdiag : degreeWeightDiag2D 1 = 1 := by
      ext i
      fin_cases i
      · exact h10
      · exact h11
    rw [degreeWeightDiagMatrix2D_def, hdiag]
    have hone : (Matrix.diagonal (1 : Fin (stackedMonomialDim2D 1) → ℝ)).PosDef :=
      Matrix.PosDef.diagonal fun _ ↦ zero_lt_one
    rw [mul_one, one_mul]
    exact Matrix.PosDef.add hone hone
  · intro z
    have hcoeff : ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 - C 1).coeff 0 = -1 := by
      simp [coeff_X_pow]
    have hdot : dotProduct ![z 0, z 1] ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![z 0, z 1]) =
        z 0 ^ 2 + z 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [hcoeff]
    simp only [map_sub, map_add, map_pow, eval_X, eval_C, sub_neg_eq_add, sub_add_cancel,
      gramQuadForm2D_apply, stackedMonomialVec2D_one]
    exact hdot.symm

/-- Non-vacuity benchmark for `k = 2`: for any quartic polynomial `P` represented by the identity
Gram matrix $Q = I_5$ on $z(y) = (y_1^2, y_1 y_2, y_2^2, y_1, y_2)^{\mathsf{T}}$,
$T Q + Q T = 2 T$ is positive definite and $\langle \nabla P(y), y \rangle > 0$ for all
$y \ne 0$. -/
theorem inner_euclideanGrad_pos_quartic_identityGram_2D
    {P : MvPolynomial (Fin 2) ℝ}
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2),
      eval y P - P.coeff 0 =
        gramQuadForm2D 2
          (1 : Matrix (Fin (stackedMonomialDim2D 2)) (Fin (stackedMonomialDim2D 2)) ℝ) y)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ := by
  refine inner_euclideanGrad_pos_of_symmPart_posDef (k := 2) (by decide)
    Matrix.isSymm_one ?_ hP hy
  rw [mul_one, one_mul]
  exact Matrix.PosDef.add (degreeWeightDiagMatrix2D_posDef 2) (degreeWeightDiagMatrix2D_posDef 2)

end GramGradientIdentity

end Papers.arxiv_2303_02185
