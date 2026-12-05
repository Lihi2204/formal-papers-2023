module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Aryampilly, Muthukumar Balasundaram,
   Aamir Rashid, "Quantization of Length in Spaces with Position-Dependent Noncommutativity",
   arXiv:2309.12663 (v1), https://arxiv.org/abs/2309.12663, DOI:
   https://doi.org/10.1142/S021988782450244X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_12663.SpectralLadder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Degeneracy Operator, Shifted Sphere, and Lie Coordinates

Formalizes Section 5 and Figure 1 (`sphere`) of Aryampilly, Balasundaram, and Rashid (2023),
*Quantization of Length in Spaces with Position-Dependent Noncommutativity* (`arXiv:2309.12663v1`).

## Main declarations

* `Papers.arxiv_2309_12663.bLengthSqLinear`: the commutator-canceling combination
  $B \hat{L}^2 + 2\theta \hat{b}$.
* `Papers.arxiv_2309_12663.degeneracyOp`, `Papers.arxiv_2309_12663.bPrimeOp`,
  `Papers.arxiv_2309_12663.degeneracyOpEigval`:
  the degeneracy Casimir operator $\hat{K}$, shifted normal operator $\hat{b}'$, and eigenvalues.
* `Papers.arxiv_2309_12663.comm_degeneracyOp_aMinusOp`,
  `Papers.arxiv_2309_12663.comm_degeneracyOp_aPlusOp`,
  `Papers.arxiv_2309_12663.comm_degeneracyOp_bOp`:
  commutation of $\hat{K}$ with $\hat{a}_\pm$ and $\hat{b}$.
* `Papers.arxiv_2309_12663.degeneracyOp_state_eq`,
  `Papers.arxiv_2309_12663.degeneracyOp_eq_shifted_ladder`,
  `Papers.arxiv_2309_12663.common_degeneracy_8_2_5_and_9_3_6`,
  `Papers.arxiv_2309_12663.common_degeneracy_iff`,
  `Papers.arxiv_2309_12663.shifted_sphere_intersection_iff`:
  eigenvalue formula, shifted-ladder expansion, degeneracy classes (`|8,2,n⟩`, `|8,2,5⟩`/`|9,3,6⟩`),
  and Euclidean shifted-sphere geometry (Figure 1).
* `Papers.arxiv_2309_12663.shiftVec`, `Papers.arxiv_2309_12663.shiftedCoord`,
  `Papers.arxiv_2309_12663.has3DPositionDepCommutator_shiftedCoord`,
  `Papers.arxiv_2309_12663.yPlusOp`, `Papers.arxiv_2309_12663.yMinusOp`,
  `Papers.arxiv_2309_12663.yPlusOp_not_comm_and_not_ladder`,
  `Papers.arxiv_2309_12663.yMinusOp_not_comm_and_not_ladder`:
  unique shift vector $d$, Lie coordinates $\hat{y}^i = \hat{x}^i + d^i$, and proof that
  $\hat{y}_\pm = \hat{y}^1 \pm i\hat{y}^2$ neither commute with nor act as ladder operators for
  $\hat{L}^2$ when $\theta \ne 0$.

## Source correspondence

* Equations `(k-1)` through `(K-as-shfted-len-sq)`, Section 5 examples, shifted Lie coordinates
  (line 470), and Figure 1 of
  `Quantization_of_length.tex`.

## Formalization Notes

None in Section 5.
-/

public section

namespace Papers.arxiv_2309_12663

open scoped ComplexConjugate InnerProductSpace

section DegeneracyOperatorAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private lemma bracket_add_left' (a b c : A) : ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma bracket_smul_left'' (c : ℂ) (a b : A) : ⁅c • a, b⁆ = c • ⁅a, b⁆ := by
  simp only [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

omit [Algebra ℂ A] in
private lemma bracket_one_left' (a : A) : ⁅(1 : A), a⁆ = 0 := by
  simp only [Ring.lie_def, one_mul, mul_one, sub_self]

/-- The linear combination $B \hat{L}^2 + 2\theta \hat{b}$ introduced in Section 5 (line 430). -/
def bLengthSqLinear (θ B : ℝ) (x : Fin 3 → A) : A :=
  (B : ℂ) • lengthSq3 x + ((2 * θ : ℝ) : ℂ) • bOp x

lemma bLengthSqLinear_def (θ B : ℝ) (x : Fin 3 → A) :
    bLengthSqLinear θ B x = (B : ℂ) • lengthSq3 x + ((2 * θ : ℝ) : ℂ) • bOp x := by
  unfold bLengthSqLinear; rfl

/-- $[B \hat{L}^2 + 2\theta \hat{b}, \hat{a}_-] = 0$ (line 430). -/
theorem comm_bLengthSqLinear_aMinusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅bLengthSqLinear θ B x, aMinusOp δ₁ x⁆ = 0 := by
  rw [bLengthSqLinear_def, bracket_add_left', bracket_smul_left'', bracket_smul_left'',
    comm_lengthSq3_aMinusOp hcomm δ₁, comm_bOp_aMinusOp hcomm δ₁, smul_smul, smul_smul, ← add_smul]
  rw [show (B : ℂ) * ((-2 * √3 * θ : ℝ) : ℂ) + ((2 * θ : ℝ) : ℂ) * ((√3 * B : ℝ) : ℂ) = 0 by
    push_cast; ring]
  exact zero_smul ℂ _

/-- $[B \hat{L}^2 + 2\theta \hat{b}, \hat{a}_+] = 0$ (line 430). -/
theorem comm_bLengthSqLinear_aPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅bLengthSqLinear θ B x, aPlusOp δ₁ x⁆ = 0 := by
  rw [bLengthSqLinear_def, bracket_add_left', bracket_smul_left'', bracket_smul_left'',
    comm_lengthSq3_aPlusOp hcomm δ₁, comm_bOp_aPlusOp hcomm δ₁, smul_smul, smul_smul, ← add_smul]
  rw [show (B : ℂ) * ((2 * √3 * θ : ℝ) : ℂ) + ((2 * θ : ℝ) : ℂ) * -((√3 * B : ℝ) : ℂ) = 0 by
    push_cast; ring]
  exact zero_smul ℂ _

/-- The degeneracy operator
$\hat{K} = \hat{L}^2 + \frac{2\theta}{B}\hat{b} + \sqrt{3}\theta + \frac{3\theta^2}{B^2}$
(Eq. `(k-1)`). -/
noncomputable def degeneracyOp (θ B : ℝ) (x : Fin 3 → A) : A :=
  lengthSq3 x + ((2 * θ / B : ℝ) : ℂ) • bOp x +
    ((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A)

lemma degeneracyOp_def (θ B : ℝ) (x : Fin 3 → A) :
    degeneracyOp θ B x = lengthSq3 x + ((2 * θ / B : ℝ) : ℂ) • bOp x +
      ((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A) := by
  unfold degeneracyOp; rfl

/-- The shifted normal-direction operator $\hat{b}' = \hat{b} + \frac{3\theta}{B} \cdot 1$
(line 468). -/
noncomputable def bPrimeOp (θ B : ℝ) (x : Fin 3 → A) : A :=
  bOp x + ((3 * θ / B : ℝ) : ℂ) • (1 : A)

lemma bPrimeOp_def (θ B : ℝ) (x : Fin 3 → A) :
    bPrimeOp θ B x = bOp x + ((3 * θ / B : ℝ) : ℂ) • (1 : A) := by
  unfold bPrimeOp; rfl

lemma degeneracyOp_eq_scaled_bLengthSqLinear {θ B : ℝ} (hB : B ≠ 0) (x : Fin 3 → A) :
    degeneracyOp θ B x = (1 / B : ℂ) • bLengthSqLinear θ B x +
      ((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A) := by
  rw [degeneracyOp_def, bLengthSqLinear_def, smul_add, smul_smul, smul_smul]
  have h1 : (1 / B : ℂ) * (B : ℂ) = 1 := by
    rw [one_div, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hB)]
  have h2 : (1 / B : ℂ) * ((2 * θ : ℝ) : ℂ) = ((2 * θ / B : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, one_smul]

/-- Equation `(442)` ($-$): $[\hat{K}, \hat{a}_-] = 0$. -/
theorem comm_degeneracyOp_aMinusOp {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅degeneracyOp θ B x, aMinusOp δ₁ x⁆ = 0 := by
  rw [degeneracyOp_eq_scaled_bLengthSqLinear hB, bracket_add_left', bracket_smul_left'',
    bracket_smul_left'', comm_bLengthSqLinear_aMinusOp hcomm δ₁, bracket_one_left',
    smul_zero, smul_zero, add_zero]

/-- Equation `(442)` ($+$): $[\hat{K}, \hat{a}_+] = 0$. -/
theorem comm_degeneracyOp_aPlusOp {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    ⁅degeneracyOp θ B x, aPlusOp δ₁ x⁆ = 0 := by
  rw [degeneracyOp_eq_scaled_bLengthSqLinear hB, bracket_add_left', bracket_smul_left'',
    bracket_smul_left'', comm_bLengthSqLinear_aPlusOp hcomm δ₁, bracket_one_left',
    smul_zero, smul_zero, add_zero]

/-- Equation `(443)`: $[\hat{K}, \hat{b}] = 0$. -/
theorem comm_degeneracyOp_bOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    ⁅degeneracyOp θ B x, bOp x⁆ = 0 := by
  rw [degeneracyOp_def, bracket_add_left', bracket_add_left', bracket_smul_left'',
    bracket_smul_left'', comm_lengthSq3_bOp hcomm, bracket_one_left', smul_zero, add_zero]
  simp only [Ring.lie_def, sub_self, smul_zero, zero_add]

/-- Commutativity $[\hat{K}, \hat{L}^2] = 0$. -/
theorem comm_degeneracyOp_lengthSq3 {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    ⁅degeneracyOp θ B x, lengthSq3 x⁆ = 0 := by
  have hb : ⁅bOp x, lengthSq3 x⁆ = 0 := by
    have h := comm_lengthSq3_bOp hcomm
    rw [Ring.lie_def] at h ⊢
    exact neg_eq_zero.mp (by rw [neg_sub]; exact h)
  rw [degeneracyOp_def, bracket_add_left', bracket_add_left', bracket_smul_left'',
    bracket_smul_left'', hb, bracket_one_left', smul_zero, smul_zero, add_zero]
  simp only [Ring.lie_def, sub_self, zero_add]

/-- Equation `(K-as-shfted-len-sq)`:
$\hat{K} = \frac{1}{3}[2\hat{a}_+\hat{a}_- + 3\sqrt{3}\theta + \sqrt{3}B \hat{b}' + \hat{b}'^2]$. -/
theorem degeneracyOp_eq_shifted_ladder {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) :
    degeneracyOp θ B x = (1 / 3 : ℂ) • ((2 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) +
      ((3 * √3 * θ : ℝ) : ℂ) • (1 : A) + ((√3 * B : ℝ) : ℂ) • bPrimeOp θ B x +
      bPrimeOp θ B x * bPrimeOp θ B x) := by
  rw [degeneracyOp_def, lengthSq3_eq_ladder hcomm δ₁, bPrimeOp_def]
  have hbb : (bOp x + ((3 * θ / B : ℝ) : ℂ) • (1 : A)) *
      (bOp x + ((3 * θ / B : ℝ) : ℂ) • (1 : A)) =
      bOp x * bOp x + ((6 * θ / B : ℝ) : ℂ) • bOp x + ((9 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A) := by
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
    push_cast
    module
  rw [hbb]
  have hB' : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have hc1 : ((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) +
        (1 / 3 : ℂ) * ((√3 : ℂ) * ((3 * θ : ℝ) : ℂ)) =
      (1 / 3 : ℂ) * ((3 * √3 * θ : ℝ) : ℂ) +
        (1 / 3 : ℂ) * (((√3 * B : ℝ) : ℂ) * ((3 * θ / B : ℝ) : ℂ)) +
        (1 / 3 : ℂ) * ((9 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  have hcb : ((2 * θ / B : ℝ) : ℂ) + (1 / 3 : ℂ) * ((√3 : ℂ) * (B : ℂ)) =
      (1 / 3 : ℂ) * ((√3 * B : ℝ) : ℂ) + (1 / 3 : ℂ) * ((6 * θ / B : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  calc
    (1 / 3 : ℂ) • ((2 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) +
          (√3 : ℂ) • (((3 * θ : ℝ) : ℂ) • (1 : A) + (B : ℂ) • bOp x) + bOp x * bOp x) +
        ((2 * θ / B : ℝ) : ℂ) • bOp x + ((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A)
        = (2 / 3 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) + (1 / 3 : ℂ) • (bOp x * bOp x) +
            (((2 * θ / B : ℝ) : ℂ) + (1 / 3 : ℂ) * ((√3 : ℂ) * (B : ℂ))) • bOp x +
            (((√3 * θ + 3 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) +
              (1 / 3 : ℂ) * ((√3 : ℂ) * ((3 * θ : ℝ) : ℂ))) • (1 : A) := by
          module
    _ = (2 / 3 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) + (1 / 3 : ℂ) • (bOp x * bOp x) +
          ((1 / 3 : ℂ) * ((√3 * B : ℝ) : ℂ) + (1 / 3 : ℂ) * ((6 * θ / B : ℝ) : ℂ)) • bOp x +
          ((1 / 3 : ℂ) * ((3 * √3 * θ : ℝ) : ℂ) +
            (1 / 3 : ℂ) * (((√3 * B : ℝ) : ℂ) * ((3 * θ / B : ℝ) : ℂ)) +
            (1 / 3 : ℂ) * ((9 * θ ^ 2 / B ^ 2 : ℝ) : ℂ)) • (1 : A) := by
          rw [hc1, hcb]
    _ = (1 / 3 : ℂ) • ((2 : ℂ) • (aPlusOp δ₁ x * aMinusOp δ₁ x) +
          ((3 * √3 * θ : ℝ) : ℂ) • (1 : A) +
          ((√3 * B : ℝ) : ℂ) • (bOp x + ((3 * θ / B : ℝ) : ℂ) • (1 : A)) +
          (bOp x * bOp x + ((6 * θ / B : ℝ) : ℂ) • bOp x +
            ((9 * θ ^ 2 / B ^ 2 : ℝ) : ℂ) • (1 : A))) := by
          module

end DegeneracyOperatorAlgebra

section DegeneracyStar

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Self-adjointness of `degeneracyOp θ B x` for self-adjoint coordinate operators. -/
theorem isSelfAdjoint_degeneracyOp (θ B : ℝ) {x : Fin 3 → A} (hx : ∀ i, IsSelfAdjoint (x i)) :
    IsSelfAdjoint (degeneracyOp θ B x) := by
  rw [IsSelfAdjoint, degeneracyOp_def, star_add, star_add, star_smul, star_smul,
    (isSelfAdjoint_lengthSq3 hx).star_eq, (isSelfAdjoint_bOp hx).star_eq, star_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

end DegeneracyStar

section DegeneracyEigenvalues

/-- Closed-form eigenvalue of $\hat{K}$ on $|\tilde{n}, \bar{n}, n\rangle$:
$\frac{B^2}{4}(\tilde{n} - \bar{n})(\tilde{n} - \bar{n} + 2) + \sqrt{3}\theta$ (Eq. `(k-final)`). -/
noncomputable def degeneracyOpEigval (θ B : ℝ) (nTilde nBar : ℤ) : ℝ :=
  (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) * ((nTilde - nBar + 2 : ℤ) : ℝ) + √3 * θ

lemma degeneracyOpEigval_def (θ B : ℝ) (nTilde nBar : ℤ) :
    degeneracyOpEigval θ B nTilde nBar =
      (B ^ 2 / 4) * ((nTilde - nBar : ℤ) : ℝ) * ((nTilde - nBar + 2 : ℤ) : ℝ) + √3 * θ := by
  unfold degeneracyOpEigval; rfl

/-- Algebraic derivation of Eq. `(k-final)` from `lengthSqEigval` and `gLadder`. -/
theorem degeneracyOpEigval_eq {θ B : ℝ} (hB : B ≠ 0) (nTilde nBar n : ℤ) :
    lengthSqEigval θ B nTilde nBar n +
        (2 * θ / B) * gLadder (gGroundFormula θ B nTilde nBar) B (n - nBar) +
        √3 * θ + 3 * θ ^ 2 / B ^ 2 =
      degeneracyOpEigval θ B nTilde nBar := by
  rw [lengthSqEigval_def, gLadder_def, gGroundFormula_def, degeneracyOpEigval_def]
  push_cast
  field_simp
  ring

/-- Eigenvalues of $\hat{K}$ depend only on the difference $\tilde{n} - \bar{n}$ (line 454). -/
theorem degeneracyOpEigval_eq_of_sub_eq (θ B : ℝ) {nTilde₁ nBar₁ nTilde₂ nBar₂ : ℤ}
    (hsub : nTilde₁ - nBar₁ = nTilde₂ - nBar₂) :
    degeneracyOpEigval θ B nTilde₁ nBar₁ = degeneracyOpEigval θ B nTilde₂ nBar₂ := by
  rw [degeneracyOpEigval_def, degeneracyOpEigval_def, hsub]

/-- Operator eigenvalue theorem Eq. `(k-final)`: on any valid normalized ladder chain
$|\tilde{n}, \bar{n}, n\rangle$, $\hat{K}|\tilde{n}, \bar{n}, n\rangle =
(\frac{B^2}{4}(\tilde{n}-\bar{n})(\tilde{n}-\bar{n}+2) +
\sqrt{3}\theta)|\tilde{n}, \bar{n}, n\rangle$. -/
theorem degeneracyOp_state_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → Module.End ℂ H} (hx : ∀ i, (x i).IsSymmetric)
    (hcomm : Has3DPositionDepCommutator θ B x) (δ₁ : ℝ) {state : ℤ → H}
    (hnorm : ∀ n, ‖state n‖ = 1) {h1 h2 : ℤ → ℂ} {g : ℤ → ℝ} {nBar nTilde : ℤ}
    (hle : nBar ≤ nTilde)
    (hs1 : ∀ n, nBar ≤ n → n ≤ nTilde → aMinusOp δ₁ x (state n) = h1 n • state (n - 1))
    (hs2 : ∀ n, nBar ≤ n → n ≤ nTilde → aPlusOp δ₁ x (state n) = h2 n • state (n + 1))
    (hsb : ∀ n, nBar ≤ n → n ≤ nTilde → bOp x (state n) = (g n : ℂ) • state n)
    (hh2 : ∀ n, nBar ≤ n → n < nTilde → h2 n ≠ 0) (hbot : h1 nBar = 0) (htop : h2 nTilde = 0) :
    ∀ n, nBar ≤ n → n ≤ nTilde →
      degeneracyOp θ B x (state n) = (degeneracyOpEigval θ B nTilde nBar : ℂ) • state n := by
  have ⟨hg0, hL⟩ := lengthSq3_state_eq hB hx hcomm δ₁ hnorm hle hs1 hs2 hsb hh2 hbot htop
  have hg := g_eq_gLadder hcomm δ₁ hnorm hs2 hsb hh2
  intro n hn1 hn2
  rw [degeneracyOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hL n hn1 hn2,
    hsb n hn1 hn2]
  rw [hg n hn1 hn2, hg0, ← degeneracyOpEigval_eq hB nTilde nBar n]
  push_cast
  module

/-- Section 5 example (line 468): all states $|8, 2, n\rangle$ share the same $\hat{K}$-eigenvalue
$12 B^2 + \sqrt{3}\theta$. -/
theorem degeneracyOpEigval_8_2 (θ B : ℝ) :
    degeneracyOpEigval θ B 8 2 = 12 * B ^ 2 + √3 * θ := by
  rw [degeneracyOpEigval_def]
  norm_num
  ring

/-- Section 5 example (line 468): for $\theta \ne 0$, distinct states $|8, 2, n_1\rangle$ and
$|8, 2, n_2\rangle$ have distinct $\hat{L}^2$-eigenvalues. -/
theorem lengthSqEigval_8_2_inj {θ : ℝ} (hθ : θ ≠ 0) (B : ℝ) (n₁ n₂ : ℤ) :
    lengthSqEigval θ B 8 2 n₁ = lengthSqEigval θ B 8 2 n₂ ↔ n₁ = n₂ := by
  constructor
  · intro heq
    rw [lengthSqEigval_def, lengthSqEigval_def] at heq
    have hdiff : ((2 * (n₁ - n₂) : ℤ) : ℝ) * (√3 * θ) = 0 := by
      calc
        ((2 * (n₁ - n₂) : ℤ) : ℝ) * (√3 * θ)
            = ((2 * n₁ - 8 - 2 : ℤ) : ℝ) * √3 * θ +
                (B ^ 2 / 4) * ((8 - 2 : ℤ) : ℝ) * ((8 - 2 + 2 : ℤ) : ℝ) + 3 * θ ^ 2 / B ^ 2 -
              (((2 * n₂ - 8 - 2 : ℤ) : ℝ) * √3 * θ +
                (B ^ 2 / 4) * ((8 - 2 : ℤ) : ℝ) * ((8 - 2 + 2 : ℤ) : ℝ) + 3 * θ ^ 2 / B ^ 2) := by
              push_cast; ring
        _ = 0 := sub_eq_zero.mpr heq
    have hnz : √3 * θ ≠ 0 := mul_ne_zero (by positivity) hθ
    have hzero : ((2 * (n₁ - n₂) : ℤ) : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hnz
    have hz : (2 * (n₁ - n₂) : ℤ) = 0 := by exact_mod_cast hzero
    omega
  · rintro rfl; rfl

/-- Section 5 example (line 468): $|8, 2, 5\rangle$ and $|9, 3, 6\rangle$ share both the same
$\hat{K}$-eigenvalue and the same $\hat{L}^2$-eigenvalue. -/
theorem common_degeneracy_8_2_5_and_9_3_6 (θ B : ℝ) :
    degeneracyOpEigval θ B 8 2 = degeneracyOpEigval θ B 9 3 ∧
      lengthSqEigval θ B 8 2 5 = lengthSqEigval θ B 9 3 6 := by
  constructor
  · rw [degeneracyOpEigval_def, degeneracyOpEigval_def]
    norm_num
  · rw [lengthSqEigval_def, lengthSqEigval_def]
    norm_num

/-- General classification of simultaneous $(\hat{K}, \hat{L}^2)$-degeneracy for $\theta \ne 0$,
$B \ne 0$, and valid multiplets $\bar{n}_i \le \tilde{n}_i$. -/
theorem common_degeneracy_iff {θ B : ℝ} (hθ : θ ≠ 0) (hB : B ≠ 0)
    {nTilde₁ nBar₁ nTilde₂ nBar₂ : ℤ} (h1 : nBar₁ ≤ nTilde₁) (h2 : nBar₂ ≤ nTilde₂)
    (n₁ n₂ : ℤ) :
    (degeneracyOpEigval θ B nTilde₁ nBar₁ = degeneracyOpEigval θ B nTilde₂ nBar₂ ∧
      lengthSqEigval θ B nTilde₁ nBar₁ n₁ = lengthSqEigval θ B nTilde₂ nBar₂ n₂) ↔
      (nTilde₁ - nBar₁ = nTilde₂ - nBar₂ ∧ n₁ - nBar₁ = n₂ - nBar₂) := by
  constructor
  · rintro ⟨hK, hL⟩
    rw [degeneracyOpEigval_def, degeneracyOpEigval_def] at hK
    have hquad :
        (B ^ 2 / 4) * (((nTilde₁ - nBar₁ : ℤ) : ℝ) - ((nTilde₂ - nBar₂ : ℤ) : ℝ)) *
          (((nTilde₁ - nBar₁ : ℤ) : ℝ) + ((nTilde₂ - nBar₂ : ℤ) : ℝ) + 2) = 0 := by
      calc
        (B ^ 2 / 4) * (((nTilde₁ - nBar₁ : ℤ) : ℝ) - ((nTilde₂ - nBar₂ : ℤ) : ℝ)) *
            (((nTilde₁ - nBar₁ : ℤ) : ℝ) + ((nTilde₂ - nBar₂ : ℤ) : ℝ) + 2)
            = ((B ^ 2 / 4) * ((nTilde₁ - nBar₁ : ℤ) : ℝ) * ((nTilde₁ - nBar₁ + 2 : ℤ) : ℝ) +
                √3 * θ) -
              ((B ^ 2 / 4) * ((nTilde₂ - nBar₂ : ℤ) : ℝ) * ((nTilde₂ - nBar₂ + 2 : ℤ) : ℝ) +
                √3 * θ) := by push_cast; ring
        _ = 0 := sub_eq_zero.mpr hK
    have hBpos : B ^ 2 / 4 ≠ 0 := by positivity
    have hpos : (0 : ℝ) < ((nTilde₁ - nBar₁ : ℤ) : ℝ) + ((nTilde₂ - nBar₂ : ℤ) : ℝ) + 2 := by
      exact_mod_cast (by omega : (0 : ℤ) < (nTilde₁ - nBar₁) + (nTilde₂ - nBar₂) + 2)
    have hm : ((nTilde₁ - nBar₁ : ℤ) : ℝ) - ((nTilde₂ - nBar₂ : ℤ) : ℝ) = 0 := by
      rcases mul_eq_zero.mp hquad with h0 | hsum
      · exact (mul_eq_zero.mp h0).resolve_left hBpos
      · linarith
    have hmZ : nTilde₁ - nBar₁ = nTilde₂ - nBar₂ := by
      have : ((nTilde₁ - nBar₁ : ℤ) : ℝ) = ((nTilde₂ - nBar₂ : ℤ) : ℝ) := sub_eq_zero.mp hm
      exact_mod_cast this
    refine ⟨hmZ, ?_⟩
    rw [lengthSqEigval_def, lengthSqEigval_def, hmZ] at hL
    have hlin : ((2 * (n₁ - nBar₁) - 2 * (n₂ - nBar₂) : ℤ) : ℝ) * (√3 * θ) = 0 := by
      calc
        ((2 * (n₁ - nBar₁) - 2 * (n₂ - nBar₂) : ℤ) : ℝ) * (√3 * θ)
            = (((2 * n₁ - nTilde₁ - nBar₁ : ℤ) : ℝ) * √3 * θ +
                (B ^ 2 / 4) * ((nTilde₂ - nBar₂ : ℤ) : ℝ) * ((nTilde₂ - nBar₂ + 2 : ℤ) : ℝ) +
                3 * θ ^ 2 / B ^ 2) -
              (((2 * n₂ - nTilde₂ - nBar₂ : ℤ) : ℝ) * √3 * θ +
                (B ^ 2 / 4) * ((nTilde₂ - nBar₂ : ℤ) : ℝ) * ((nTilde₂ - nBar₂ + 2 : ℤ) : ℝ) +
                3 * θ ^ 2 / B ^ 2) := by
              have hdiff : ((nTilde₁ - nBar₁ : ℤ) : ℝ) = ((nTilde₂ - nBar₂ : ℤ) : ℝ) :=
                by exact_mod_cast hmZ
              push_cast at hdiff ⊢
              linear_combination (√3 * θ) * hdiff
        _ = 0 := sub_eq_zero.mpr hL
    have hnz : √3 * θ ≠ 0 := mul_ne_zero (by positivity) hθ
    have hzero : ((2 * (n₁ - nBar₁) - 2 * (n₂ - nBar₂) : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hlin).resolve_right hnz
    have hz : (2 * (n₁ - nBar₁) - 2 * (n₂ - nBar₂) : ℤ) = 0 := by exact_mod_cast hzero
    omega
  · rintro ⟨hm, hn⟩
    refine ⟨degeneracyOpEigval_eq_of_sub_eq θ B hm, ?_⟩
    rw [lengthSqEigval_def, lengthSqEigval_def, hm]
    have h12 : 2 * n₁ - nTilde₁ - nBar₁ = 2 * (n₁ - nBar₁) - (nTilde₁ - nBar₁) := by ring
    have h22 : 2 * n₂ - nTilde₂ - nBar₂ = 2 * (n₂ - nBar₂) - (nTilde₂ - nBar₂) := by ring
    rw [h12, h22, hm, hn]

/-- Figure 1 (`sphere`) Euclidean sphere-intersection geometry: the shifted center `-d` lies at
$b(-d) = -3\theta/B$ along the $\hat{b}$-axis, and two points $p, q \in \mathbb{R}^3$ on the
shifted sphere $\|p + d\|^2 = \|q + d\|^2$ lie at equal distance from the origin ($\|p\| = \|q\|$)
iff they lie on the same plane perpendicular to the $\hat{b}$-axis $\beta = (1, -1, 1)$. -/
theorem shifted_sphere_intersection_iff {θ B : ℝ} (hθ : θ ≠ 0) (hB : B ≠ 0)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    let betaEuc : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 betaVecReal
    let d : EuclideanSpace ℝ (Fin 3) := (θ / B) • betaEuc
    ⟪betaEuc, -d⟫_ℝ = -3 * θ / B ∧
      ((‖p + d‖ ^ 2 = ‖q + d‖ ^ 2 ∧ ‖p‖ ^ 2 = ‖q‖ ^ 2) ↔
        (‖p‖ ^ 2 = ‖q‖ ^ 2 ∧ ⟪betaEuc, p⟫_ℝ = ⟪betaEuc, q⟫_ℝ)) := by
  intro betaEuc d
  have hbb : ⟪betaEuc, betaEuc⟫_ℝ = 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [betaEuc, betaVecReal_0, betaVecReal_1, betaVecReal_2]
    norm_num
  have hcenter : ⟪betaEuc, -d⟫_ℝ = -3 * θ / B := by
    rw [inner_neg_right, show d = (θ / B) • betaEuc by rfl, inner_smul_right, hbb]
    ring
  refine ⟨hcenter, ?_⟩
  have hexp : ∀ r : EuclideanSpace ℝ (Fin 3),
      ‖r + d‖ ^ 2 = ‖r‖ ^ 2 + 2 * (θ / B) * ⟪betaEuc, r⟫_ℝ + ‖d‖ ^ 2 := by
    intro r
    rw [norm_add_sq_real, show d = (θ / B) • betaEuc by rfl, real_inner_comm r, inner_smul_right]
    ring
  constructor
  · rintro ⟨hKd, hL⟩
    refine ⟨hL, ?_⟩
    rw [hexp p, hexp q, hL] at hKd
    have hdiff : 2 * (θ / B) * (⟪betaEuc, p⟫_ℝ - ⟪betaEuc, q⟫_ℝ) = 0 := by linarith
    have hnz : 2 * (θ / B) ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
  · rintro ⟨hL, hbp⟩
    refine ⟨?_, hL⟩
    rw [hexp p, hexp q, hL, hbp]

end DegeneracyEigenvalues

section ShiftedLieCoordinates

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The unique coordinate shift vector $d = (\theta / B)(1, -1, 1)$ solving
$B \varepsilon^{ijk} d^k = \theta^{ij}$ (line 470). -/
noncomputable def shiftVec (θ B : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (θ / B) * betaVecReal i

lemma shiftVec_def (θ B : ℝ) (i : Fin 3) : shiftVec θ B i = (θ / B) * betaVecReal i := by
  unfold shiftVec; rfl

private lemma fin3_cases' {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Characterization of `shiftVec`: for $B \ne 0$, $\sum_k B \varepsilon^{ijk} d^k = \theta^{ij}$
for all $i, j$ iff $d = \mathrm{shiftVec}\,\theta\,B$ (line 470). -/
theorem sum_leviCivita_eq_thetaMatrix3_iff {θ B : ℝ} (hB : B ≠ 0) (d : Fin 3 → ℝ) :
    (∀ i j : Fin 3, ∑ k : Fin 3, B * Matrix.leviCivita3 i j k * d k = thetaMatrix3 θ i j) ↔
      d = shiftVec θ B := by
  constructor
  · intro h
    have h01 := h 0 1
    have h02 := h 0 2
    have h12 := h 1 2
    rw [Fin.sum_univ_three] at h01 h02 h12
    simp only [Matrix.leviCivita3_def, thetaMatrix3_apply_01, thetaMatrix3_apply_02,
      thetaMatrix3_apply_12] at h01 h02 h12
    norm_num at h01 h02 h12
    ext i
    revert i
    refine fin3_cases' ?_ ?_ ?_
    · rw [shiftVec_def, betaVecReal_0, mul_one]
      exact eq_div_of_mul_eq hB (by linarith)
    · rw [shiftVec_def, betaVecReal_1, mul_neg_one, ← neg_div]
      exact eq_div_of_mul_eq hB (by linarith)
    · rw [shiftVec_def, betaVecReal_2, mul_one]
      exact eq_div_of_mul_eq hB (by linarith)
  · rintro rfl i j
    rw [Fin.sum_univ_three, shiftVec_def, shiftVec_def, shiftVec_def,
      betaVecReal_0, betaVecReal_1, betaVecReal_2, thetaMatrix3_def]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.leviCivita3_def] <;>
      field_simp

/-- Shifted coordinate operators $\hat{y}^i = \hat{x}^i + d^i \cdot 1$ (line 470). -/
noncomputable def shiftedCoord (θ B : ℝ) (x : Fin 3 → A) (i : Fin 3) : A :=
  x i + ((shiftVec θ B i : ℝ) : ℂ) • (1 : A)

lemma shiftedCoord_def (θ B : ℝ) (x : Fin 3 → A) (i : Fin 3) :
    shiftedCoord θ B x i = x i + ((shiftVec θ B i : ℝ) : ℂ) • (1 : A) := by
  unfold shiftedCoord; rfl

/-- In shifted coordinates, $\hat{b}(\hat{y}) = \hat{b}' = \hat{b} + \frac{3\theta}{B} \cdot 1$. -/
theorem bOp_shiftedCoord (θ B : ℝ) (x : Fin 3 → A) :
    bOp (shiftedCoord θ B x) = bPrimeOp θ B x := by
  rw [bOp_def, bPrimeOp_def, bOp_def, shiftedCoord_def, shiftedCoord_def, shiftedCoord_def,
    shiftVec_def, shiftVec_def, shiftVec_def, betaVecReal_0, betaVecReal_1, betaVecReal_2]
  push_cast
  module

/-- Shifted coordinates satisfy the pure Lie-algebraic commutation relation
$[\hat{y}^i, \hat{y}^j] = i B \varepsilon^{ijk} \hat{y}^k$ (line 470). -/
theorem has3DPositionDepCommutator_shiftedCoord {θ B : ℝ} (hB : B ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    Has3DPositionDepCommutator 0 B (shiftedCoord θ B x) := by
  rw [has3DPositionDepCommutator_def] at hcomm ⊢
  intro i j
  have hshift := (sum_leviCivita_eq_thetaMatrix3_iff hB (shiftVec θ B)).mpr rfl i j
  have hbrack : ⁅shiftedCoord θ B x i, shiftedCoord θ B x j⁆ = ⁅x i, x j⁆ := by
    rw [shiftedCoord_def, shiftedCoord_def]
    simp only [Ring.lie_def, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      mul_one, one_mul]
    module
  rw [hbrack, hcomm i j]
  simp only [shiftedCoord_def, smul_add, Finset.sum_add_distrib, smul_smul, Complex.ofReal_mul]
  have hsum : Complex.I • ∑ k : Fin 3, ((B : ℂ) * (Matrix.leviCivita3 i j k : ℂ) *
      (shiftVec θ B k : ℂ)) • (1 : A) = (Complex.I * (thetaMatrix3 θ i j : ℂ)) • (1 : A) := by
    rw [← Finset.sum_smul, smul_smul]
    congr 2
    exact_mod_cast hshift
  have hzeroTheta : thetaMatrix3 (0 : ℝ) i j = 0 := by
    rw [thetaMatrix3_def]
    fin_cases i <;> fin_cases j <;> simp
  rw [hzeroTheta, Complex.ofReal_zero, mul_zero, zero_smul, zero_add, hsum]
  module

/-- Relation between $\hat{K}$ and the shifted length-square operator
$\sum_{i=1}^3 (\hat{y}^i)^2$: $\hat{K} = \sum_i (\hat{y}^i)^2 + \sqrt{3}\theta \cdot 1$. -/
theorem degeneracyOp_eq_lengthSq3_shiftedCoord (θ B : ℝ) (x : Fin 3 → A) :
    degeneracyOp θ B x = lengthSq3 (shiftedCoord θ B x) + ((√3 * θ : ℝ) : ℂ) • (1 : A) := by
  rw [degeneracyOp_def, lengthSq3_def, lengthSq3_def, bOp_def, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [shiftedCoord_def, shiftVec_def, betaVecReal_0, betaVecReal_1, betaVecReal_2,
    add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  push_cast
  module

/-- The shifted coordinate operators $\hat{y}_+ = \hat{y}^1 + i \hat{y}^2$ (line 470). -/
noncomputable def yPlusOp (θ B : ℝ) (x : Fin 3 → A) : A :=
  shiftedCoord θ B x 0 + Complex.I • shiftedCoord θ B x 1

lemma yPlusOp_def (θ B : ℝ) (x : Fin 3 → A) :
    yPlusOp θ B x = shiftedCoord θ B x 0 + Complex.I • shiftedCoord θ B x 1 := by
  unfold yPlusOp; rfl

/-- The shifted coordinate operators $\hat{y}_- = \hat{y}^1 - i \hat{y}^2$ (line 470). -/
noncomputable def yMinusOp (θ B : ℝ) (x : Fin 3 → A) : A :=
  shiftedCoord θ B x 0 - Complex.I • shiftedCoord θ B x 1

lemma yMinusOp_def (θ B : ℝ) (x : Fin 3 → A) :
    yMinusOp θ B x = shiftedCoord θ B x 0 - Complex.I • shiftedCoord θ B x 1 := by
  unfold yMinusOp; rfl

private lemma lengthSq3_eq_lengthSqOp (x : Fin 3 → A) :
    lengthSq3 x = lengthSqOp (1 : Matrix (Fin 3) (Fin 3) ℝ) x := by
  rw [lengthSq3_def, lengthSqOp_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.one_apply]

private lemma hasPositionDepCommutator_of_3D {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    HasPositionDepCommutator (1 : Matrix (Fin 3) (Fin 3) ℝ) (thetaMatrix3 θ)
      (fun i j k ↦ B * Matrix.leviCivita3 i j k) x := by
  rw [hasPositionDepCommutator_def]
  simpa only [lowerThird_one] using (has3DPositionDepCommutator_def θ B x).mp hcomm

/-- Explicit commutator $[\hat{L}^2, \hat{y}_+]$ in the $\hat{x}$-basis. -/
theorem comm_lengthSq3_yPlusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    ⁅lengthSq3 x, yPlusOp θ B x⁆ =
      ((-2 * θ : ℝ) : ℂ) • x 0 + (-2 * Complex.I * (θ : ℂ)) • x 1 +
        (((2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ)) • x 2 := by
  have hy : yPlusOp θ B x = linearOpTransform (Matrix.of fun _ j ↦ ![1, Complex.I, 0] j) x 0 +
      ((shiftVec θ B 0 : ℝ) : ℂ) • (1 : A) +
      (Complex.I * ((shiftVec θ B 1 : ℝ) : ℂ)) • (1 : A) := by
    rw [yPlusOp_def, shiftedCoord_def, shiftedCoord_def, linearOpTransform_def, Fin.sum_univ_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hone : ∀ c : ℂ, ⁅lengthSq3 x, c • (1 : A)⁆ = 0 := fun c ↦ by
    simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
      sub_self]
  have hadd : ∀ a b : A, ⁅lengthSq3 x, a + b⁆ = ⁅lengthSq3 x, a⁆ + ⁅lengthSq3 x, b⁆ :=
    fun a b ↦ by simp only [Ring.lie_def]; noncomm_ring
  rw [hy, hadd, hadd, hone, hone, add_zero, add_zero, lengthSq3_eq_lengthSqOp]
  rw [comm_lengthSqOp_linearOpTransform Matrix.isSymm_one (scale_leviCivita3_isCompletelyAntisym B)
    (hasPositionDepCommutator_of_3D hcomm), Fin.sum_univ_three]
  simp only [lowerFirstTheta_one, Matrix.of_apply, Fin.sum_univ_three, thetaMatrix3_apply_diag,
    thetaMatrix3_apply_01, thetaMatrix3_apply_02, thetaMatrix3_apply_10, thetaMatrix3_apply_12,
    thetaMatrix3_apply_20, thetaMatrix3_apply_21, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, mul_zero, mul_one,
    zero_add, add_zero]
  have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have h0 : 2 * Complex.I * ((θ : ℂ) * Complex.I) = ((-2 * θ : ℝ) : ℂ) := by
    calc 2 * Complex.I * ((θ : ℂ) * Complex.I) = 2 * (Complex.I * Complex.I) * (θ : ℂ) := by ring
      _ = ((-2 * θ : ℝ) : ℂ) := by rw [hI]; push_cast; ring
  have h1 : 2 * Complex.I * -((θ : ℂ)) = -2 * Complex.I * (θ : ℂ) := by ring
  have h2 : 2 * Complex.I * (-(θ : ℂ) + -(θ : ℂ) * Complex.I) =
      ((2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) := by
    calc 2 * Complex.I * (-(θ : ℂ) + -(θ : ℂ) * Complex.I)
          = -2 * (Complex.I * Complex.I) * (θ : ℂ) - 2 * Complex.I * (θ : ℂ) := by ring
      _ = ((2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) := by rw [hI]; push_cast; ring
  rw [h0, h1, h2]

/-- Explicit commutator $[\hat{L}^2, \hat{y}_-]$ in the $\hat{x}$-basis. -/
theorem comm_lengthSq3_yMinusOp {θ B : ℝ} {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x) :
    ⁅lengthSq3 x, yMinusOp θ B x⁆ =
      ((2 * θ : ℝ) : ℂ) • x 0 + (-2 * Complex.I * (θ : ℂ)) • x 1 +
        (((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ)) • x 2 := by
  have hy : yMinusOp θ B x = linearOpTransform (Matrix.of fun _ j ↦ ![1, -Complex.I, 0] j) x 0 +
      ((shiftVec θ B 0 : ℝ) : ℂ) • (1 : A) -
      (Complex.I * ((shiftVec θ B 1 : ℝ) : ℂ)) • (1 : A) := by
    rw [yMinusOp_def, shiftedCoord_def, shiftedCoord_def, linearOpTransform_def, Fin.sum_univ_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hone : ∀ c : ℂ, ⁅lengthSq3 x, c • (1 : A)⁆ = 0 := fun c ↦ by
    simp only [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, one_mul,
      sub_self]
  have hadd : ∀ a b : A, ⁅lengthSq3 x, a + b⁆ = ⁅lengthSq3 x, a⁆ + ⁅lengthSq3 x, b⁆ :=
    fun a b ↦ by simp only [Ring.lie_def]; noncomm_ring
  have hsub : ∀ a b : A, ⁅lengthSq3 x, a - b⁆ = ⁅lengthSq3 x, a⁆ - ⁅lengthSq3 x, b⁆ :=
    fun a b ↦ by simp only [Ring.lie_def]; noncomm_ring
  rw [hy, hsub, hadd, hone, hone, add_zero, sub_zero, lengthSq3_eq_lengthSqOp]
  rw [comm_lengthSqOp_linearOpTransform Matrix.isSymm_one (scale_leviCivita3_isCompletelyAntisym B)
    (hasPositionDepCommutator_of_3D hcomm), Fin.sum_univ_three]
  simp only [lowerFirstTheta_one, Matrix.of_apply, Fin.sum_univ_three, thetaMatrix3_apply_diag,
    thetaMatrix3_apply_01, thetaMatrix3_apply_02, thetaMatrix3_apply_10, thetaMatrix3_apply_12,
    thetaMatrix3_apply_20, thetaMatrix3_apply_21, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_zero, Complex.ofReal_neg, zero_mul, mul_zero, mul_one,
    zero_add, add_zero]
  have hI : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have h0 : 2 * Complex.I * ((θ : ℂ) * -Complex.I) = ((2 * θ : ℝ) : ℂ) := by
    calc 2 * Complex.I * ((θ : ℂ) * -Complex.I) = -2 * (Complex.I * Complex.I) * (θ : ℂ) := by ring
      _ = ((2 * θ : ℝ) : ℂ) := by rw [hI]; push_cast; ring
  have h1 : 2 * Complex.I * -((θ : ℂ)) = -2 * Complex.I * (θ : ℂ) := by ring
  have h2 : 2 * Complex.I * (-(θ : ℂ) + -(θ : ℂ) * -Complex.I) =
      ((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) := by
    calc 2 * Complex.I * (-(θ : ℂ) + -(θ : ℂ) * -Complex.I)
          = 2 * (Complex.I * Complex.I) * (θ : ℂ) - 2 * Complex.I * (θ : ℂ) := by ring
      _ = ((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) := by rw [hI]; push_cast; ring
  rw [h0, h1, h2]

private lemma linearIndependent_basis4_coeffs {basis4 : Fin 4 → A}
    (hlin : LinearIndependent ℂ basis4) (a₀ a₁ a₂ a₃ : ℂ)
    (heq : a₀ • basis4 0 + a₁ • basis4 1 + a₂ • basis4 2 + a₃ • basis4 3 = 0) :
    a₃ = 0 := by
  have hsum : ∑ i : Fin 4, ![a₀, a₁, a₂, a₃] i • basis4 i = 0 := by
    rw [Fin.sum_univ_four]
    exact heq
  have hc := (linearIndependent_iff'.mp hlin) Finset.univ _ hsum 3 (Finset.mem_univ 3)
  simpa using hc

/-- Failure of $\hat{y}_+ = \hat{y}^1 + i \hat{y}^2$: when $\{1, \hat{x}^1, \hat{x}^2, \hat{x}^3\}$
are $\mathbb{C}$-linearly independent and $\theta \ne 0$, $\hat{y}_+$ neither commutes with
$\hat{L}^2$ nor satisfies a ladder relation $[\hat{L}^2, \hat{y}_+] = \lambda \hat{y}_+$
(line 470). -/
theorem yPlusOp_not_comm_and_not_ladder {θ B : ℝ} (hθ : θ ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x)
    (hlin : LinearIndependent ℂ ![(1 : A), x 0, x 1, x 2]) :
    ⁅lengthSq3 x, yPlusOp θ B x⁆ ≠ 0 ∧
      ¬ ∃ lam : ℂ, ⁅lengthSq3 x, yPlusOp θ B x⁆ = lam • yPlusOp θ B x := by
  have h2nz : ((2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, zero_mul, sub_zero,
      Complex.ofReal_im, Complex.zero_re] at hre
    exact hθ (by linarith)
  have hnotlad : ¬ ∃ lam : ℂ, ⁅lengthSq3 x, yPlusOp θ B x⁆ = lam • yPlusOp θ B x := by
    rintro ⟨lam, hlam⟩
    rw [comm_lengthSq3_yPlusOp hcomm, yPlusOp_def, shiftedCoord_def, shiftedCoord_def] at hlam
    have hzero :
        (-(lam * ((shiftVec θ B 0 : ℝ) : ℂ) + lam * (Complex.I * ((shiftVec θ B 1 : ℝ) : ℂ)))) •
            (1 : A) +
          (((-2 * θ : ℝ) : ℂ) - lam) • x 0 +
          ((-2 * Complex.I * (θ : ℂ)) - lam * Complex.I) • x 1 +
          (((2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ)) • x 2 = 0 := by
      have hsub := sub_eq_zero.mpr hlam
      rw [← hsub]
      module
    exact h2nz (linearIndependent_basis4_coeffs hlin _ _ _ _ hzero)
  refine ⟨?_, hnotlad⟩
  intro h0
  exact hnotlad ⟨0, by rw [h0, zero_smul]⟩

/-- Failure of $\hat{y}_- = \hat{y}^1 - i \hat{y}^2$: when $\{1, \hat{x}^1, \hat{x}^2, \hat{x}^3\}$
are $\mathbb{C}$-linearly independent and $\theta \ne 0$, $\hat{y}_-$ neither commutes with
$\hat{L}^2$ nor satisfies a ladder relation $[\hat{L}^2, \hat{y}_-] = \lambda \hat{y}_-$
(line 470). -/
theorem yMinusOp_not_comm_and_not_ladder {θ B : ℝ} (hθ : θ ≠ 0) {x : Fin 3 → A}
    (hcomm : Has3DPositionDepCommutator θ B x)
    (hlin : LinearIndependent ℂ ![(1 : A), x 0, x 1, x 2]) :
    ⁅lengthSq3 x, yMinusOp θ B x⁆ ≠ 0 ∧
      ¬ ∃ lam : ℂ, ⁅lengthSq3 x, yMinusOp θ B x⁆ = lam • yMinusOp θ B x := by
  have h2nz : ((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, zero_mul, sub_zero,
      Complex.ofReal_im, Complex.zero_re] at hre
    exact hθ (by linarith)
  have hnotlad : ¬ ∃ lam : ℂ, ⁅lengthSq3 x, yMinusOp θ B x⁆ = lam • yMinusOp θ B x := by
    rintro ⟨lam, hlam⟩
    rw [comm_lengthSq3_yMinusOp hcomm, yMinusOp_def, shiftedCoord_def, shiftedCoord_def] at hlam
    have hzero :
        (-(lam * ((shiftVec θ B 0 : ℝ) : ℂ) - lam * (Complex.I * ((shiftVec θ B 1 : ℝ) : ℂ)))) •
            (1 : A) +
          ((2 * θ : ℝ) : ℂ) • x 0 + (-lam) • x 0 +
          ((-2 * Complex.I * (θ : ℂ)) + lam * Complex.I) • x 1 +
          (((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ)) • x 2 = 0 := by
      have hsub := sub_eq_zero.mpr hlam
      rw [← hsub]
      module
    have hzero' :
        (-(lam * ((shiftVec θ B 0 : ℝ) : ℂ) - lam * (Complex.I * ((shiftVec θ B 1 : ℝ) : ℂ)))) •
            (1 : A) +
          (((2 * θ : ℝ) : ℂ) - lam) • x 0 +
          ((-2 * Complex.I * (θ : ℂ)) + lam * Complex.I) • x 1 +
          (((-2 * θ : ℝ) : ℂ) - 2 * Complex.I * (θ : ℂ)) • x 2 = 0 := by
      rw [← hzero]
      module
    exact h2nz (linearIndependent_basis4_coeffs hlin _ _ _ _ hzero')
  refine ⟨?_, hnotlad⟩
  intro h0
  exact hnotlad ⟨0, by rw [h0, zero_smul]⟩

end ShiftedLieCoordinates

end Papers.arxiv_2309_12663
