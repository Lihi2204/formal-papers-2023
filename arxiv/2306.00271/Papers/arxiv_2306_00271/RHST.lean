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

public import Papers.arxiv_2306_00271.MatrixODE
public import Papers.arxiv_2306_00271.RecursiveReflection
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Right-Hand Side Transformation (RHST), Gershgorin Bounds, and Recursive Reflection Equivalence

Formalizes Sections 3.2 and 3.3 of Kudo, Yamamoto, and Hoshi (`arXiv:2306.00271`):
1. The right-hand side transformation (RHST) process $\hat{Z}_{i+1}^{(i+1)} =
   (\bar{Z}_i \hat{Z}_i^{(i)}) T_{i+1}$, its product factorization $\hat{Z}_L^{(L)} =
   \hat{Z}_L (T_1 \cdots T_L)$, and the invariance of the recovered surface reflection vector
   $\hat{\boldsymbol{\rho}}(0)$ whenever $T_1 \cdots T_L$ is invertible.
2. Guaranteed overestimation of the eigenvalue condition number via Gershgorin's circle theorem.
3. Exact equivalence between RHST with $T_i = (\hat{X}_i + \hat{Y}_i \hat{R}_i)^{-1}$ on
   transformed slice transfer matrices and Ichimiya's recursive reflection recurrence.

## Main declarations

- `cumulRightTransform`, `isUnit_cumulRightTransform`, `untransformedIterate`, `rhstIterate`,
  `rhstIterate_eq_untransformedIterate_mul`, `rhst_ratio_invariant`,
  `rhst_reflection_invariant`, `rhst_inv_upper_step`, `algorithm1_reflection_matrix_eq`: RHST
  iteration, right-product factorization, and exact invariance of the reflection formula.
- `gershgorinRowRadius`, `gershgorinUpperBound`, `gershgorinLowerBound`, `gershgorinCondEst`,
  `eigenvalue_norm_le_gershgorinUpperBound`, `gershgorinLowerBound_le_eigenvalue_norm`,
  `eigenvalue_ratio_le_gershgorinCondEst`: Gershgorin circle theorem spectral bounds and
  condition-number overestimation guarantee.
- `stackBlocks`, `fromBlocks_mul_stackBlocks`, `stackBlocks_mul`,
  `rhst_step_reproduces_recursiveReflection`, `rhst_reproduces_recursiveReflection`: equivalence
  between RHST and Ichimiya's recursive reflection technique.

## Source correspondence

- `trhepd3.tex` (`arXiv:2306.00271`):
  - Section 3.2 (Algorithm 1, steps 1–4 of the RHST procedure, lines 532–536):
    `cumulRightTransform`, `untransformedIterate`, `rhstIterate`,
    `rhstIterate_eq_untransformedIterate_mul`, `rhst_ratio_invariant`,
    `rhst_reflection_invariant`, `rhst_inv_upper_step`, `algorithm1_reflection_matrix_eq`.
  - Section 3.2 (Gershgorin condition number estimator): `gershgorinRowRadius`,
    `gershgorinUpperBound`, `gershgorinLowerBound`, `gershgorinCondEst`,
    `eigenvalue_norm_le_gershgorinUpperBound`, `gershgorinLowerBound_le_eigenvalue_norm`,
    `eigenvalue_ratio_le_gershgorinCondEst`.
  - Section 3.3 (generalization of recursive reflection): `stackBlocks`,
    `fromBlocks_mul_stackBlocks`, `stackBlocks_mul`,
    `rhst_step_reproduces_recursiveReflection`, `rhst_reproduces_recursiveReflection`.

## Formalization Notes

None in Sections 3.2–3.3; see `README.md#formalization-notes` and
`Papers.arxiv_2306_00271.ODESolvers` for the variable-index swap in the explicit Runge–Kutta
stage equations of Section 3.4.
-/

public section

namespace Papers.arxiv_2306_00271

open Complex Matrix

/-! ### 1. Right-Hand Side Transformation (RHST) Invariance Theorem -/

section RHSTInvariance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cumulative right-hand transformation product $T^{(k)} = T_1 T_2 \cdots T_k$
(`1` when `k = 0`). -/
@[expose] def cumulRightTransform (T : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | k + 1 => cumulRightTransform T k * T (k + 1)

/-- Base case `cumulRightTransform T 0 = 1`. -/
@[simp, grind =]
lemma cumulRightTransform_zero (T : ℕ → Matrix n n ℂ) :
    cumulRightTransform T 0 = 1 := rfl

/-- Inductive step `cumulRightTransform T (k + 1) = cumulRightTransform T k * T (k + 1)`. -/
@[simp, grind =]
lemma cumulRightTransform_succ (T : ℕ → Matrix n n ℂ) (k : ℕ) :
    cumulRightTransform T (k + 1) = cumulRightTransform T k * T (k + 1) := rfl

/-- If every step multiplier `T k` is invertible, then $T^{(k)}$ is invertible. -/
theorem isUnit_cumulRightTransform {T : ℕ → Matrix n n ℂ} (hT : ∀ k, IsUnit (T k)) :
    ∀ k, IsUnit (cumulRightTransform T k)
  | 0 => isUnit_one
  | k + 1 => (isUnit_cumulRightTransform hT k).mul (hT (k + 1))

/-- Untransformed single-step linear solver trajectory $\hat{Z}_k = \bar{Z}_{k-1}\cdots\bar{Z}_0
\hat{Z}_0$. -/
@[expose] def untransformedIterate (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) : ℕ → Matrix (n ⊕ n) n ℂ
  | 0 => Z₀
  | i + 1 => Zbar i * untransformedIterate Zbar Z₀ i

omit [DecidableEq n] in
/-- Base case `untransformedIterate Zbar Z₀ 0 = Z₀`. -/
@[simp, grind =]
lemma untransformedIterate_zero (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) :
    untransformedIterate Zbar Z₀ 0 = Z₀ := rfl

omit [DecidableEq n] in
/-- Inductive step `untransformedIterate Zbar Z₀ (i + 1) =
Zbar i * untransformedIterate Zbar Z₀ i`. -/
@[simp, grind =]
lemma untransformedIterate_succ (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) (i : ℕ) :
    untransformedIterate Zbar Z₀ (i + 1) = Zbar i * untransformedIterate Zbar Z₀ i := rfl

/-- RHST trajectory $\hat{Z}_i^{(i)}$ defined by $\hat{Z}_0^{(0)} = \hat{Z}_0$ and
$\hat{Z}_{i+1}^{(i+1)} = (\bar{Z}_i \hat{Z}_i^{(i)}) T_{i+1}$ (Algorithm 1). -/
@[expose] def rhstIterate (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (T : ℕ → Matrix n n ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) : ℕ → Matrix (n ⊕ n) n ℂ
  | 0 => Z₀
  | i + 1 => (Zbar i * rhstIterate Zbar T Z₀ i) * T (i + 1)

omit [DecidableEq n] in
/-- Base case `rhstIterate Zbar T Z₀ 0 = Z₀`. -/
@[simp, grind =]
lemma rhstIterate_zero (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (T : ℕ → Matrix n n ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) :
    rhstIterate Zbar T Z₀ 0 = Z₀ := rfl

omit [DecidableEq n] in
/-- Inductive step `rhstIterate Zbar T Z₀ (i + 1) =
(Zbar i * rhstIterate Zbar T Z₀ i) * T (i + 1)`. -/
@[simp, grind =]
lemma rhstIterate_succ (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (T : ℕ → Matrix n n ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) (i : ℕ) :
    rhstIterate Zbar T Z₀ (i + 1) = (Zbar i * rhstIterate Zbar T Z₀ i) * T (i + 1) := rfl

/-- Fundamental RHST product factorization: $\hat{Z}_i^{(i)} = \hat{Z}_i T^{(i)}$ for all `i`. -/
theorem rhstIterate_eq_untransformedIterate_mul (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ)
    (T : ℕ → Matrix n n ℂ) (Z₀ : Matrix (n ⊕ n) n ℂ) :
    ∀ i, rhstIterate Zbar T Z₀ i =
      untransformedIterate Zbar Z₀ i * cumulRightTransform T i
  | 0 => by simp
  | i + 1 => by
    rw [rhstIterate_succ, rhstIterate_eq_untransformedIterate_mul Zbar T Z₀ i,
      untransformedIterate_succ, cumulRightTransform_succ, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]

omit [DecidableEq n] in
/-- Right multiplication on a $2n \times n$ matrix scales its upper $n \times n$ block on the
right. -/
@[simp, grind =]
lemma economicalUpperBlock_mul (ZHat : Matrix (n ⊕ n) n ℂ) (M : Matrix n n ℂ) :
    economicalUpperBlock (ZHat * M) = economicalUpperBlock ZHat * M := by
  ext i j
  simp [economicalUpperBlock_def, Matrix.mul_apply]

omit [DecidableEq n] in
/-- Right multiplication on a $2n \times n$ matrix scales its lower $n \times n$ block on the
right. -/
@[simp, grind =]
lemma economicalLowerBlock_mul (ZHat : Matrix (n ⊕ n) n ℂ) (M : Matrix n n ℂ) :
    economicalLowerBlock (ZHat * M) = economicalLowerBlock ZHat * M := by
  ext i j
  simp [economicalLowerBlock_def, Matrix.mul_apply]

/-- Invariance of the block ratio $(P M)(Q M)^{-1} = P Q^{-1}$ under invertible right
multiplication `M`. -/
theorem rhst_ratio_invariant {P Q M : Matrix n n ℂ} (hM : IsUnit M) :
    (P * M) * (Q * M)⁻¹ = P * Q⁻¹ := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc P M, ← Matrix.mul_assoc M M⁻¹,
    Matrix.mul_nonsing_inv _ hdetM, Matrix.one_mul]

/-- Exact invariance of the recovered reflection operator in `eq:vrhocomp` under RHST:
for any $L$ steps with invertible cumulative multiplier $T^{(L)}$, replacing $\hat{Z}_L$ by
$\hat{Z}_L^{(L)}$ leaves $(\Gamma + \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})
(\Gamma - \mathrm{i}\hat{P}_L\hat{Q}_L^{-1})^{-1}\boldsymbol{\tau}(0)$ unchanged. -/
theorem rhst_reflection_invariant (Γ : Matrix n n ℂ)
    (Zbar : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (T : ℕ → Matrix n n ℂ)
    (Z₀ : Matrix (n ⊕ n) n ℂ) (L : ℕ) (τ₀ : n → ℂ)
    (hT : IsUnit (cumulRightTransform T L)) :
    let ZL := untransformedIterate Zbar Z₀ L
    let ZLR := rhstIterate Zbar T Z₀ L
    let QL := economicalUpperBlock ZL
    let PL := economicalLowerBlock ZL
    let QLR := economicalUpperBlock ZLR
    let PLR := economicalLowerBlock ZLR
    ((Γ + I • (PLR * QLR⁻¹)) * (Γ - I • (PLR * QLR⁻¹))⁻¹) *ᵥ τ₀ =
      ((Γ + I • (PL * QL⁻¹)) * (Γ - I • (PL * QL⁻¹))⁻¹) *ᵥ τ₀ := by
  dsimp only
  rw [rhstIterate_eq_untransformedIterate_mul Zbar T Z₀ L, economicalUpperBlock_mul,
    economicalLowerBlock_mul, rhst_ratio_invariant hT]

/-- Choosing $T_{i+1} = (\hat{Q}_{i+1}^{(i)})^{-1}$ normalizes the upper block of
$\hat{Z}_{i+1}^{(i+1)}$ back to the identity matrix $I_n$ (Algorithm 1). -/
theorem rhst_inv_upper_step (ZNext : Matrix (n ⊕ n) n ℂ)
    (hQ : IsUnit (economicalUpperBlock ZNext)) :
    economicalUpperBlock (ZNext * (economicalUpperBlock ZNext)⁻¹) = 1 := by
  have hdetQ : IsUnit (economicalUpperBlock ZNext).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ
  rw [economicalUpperBlock_mul, Matrix.mul_nonsing_inv _ hdetQ]

/-- Algorithm 1's final assembly step: multiplying $\hat{Z}$ on the left
by $S = \begin{pmatrix} \Gamma & -\mathrm{i}I_n \\ \Gamma & \mathrm{i}I_n \end{pmatrix}$ and
taking the lower-over-upper block ratio reproduces the Cayley-type reflection operator
$(\Gamma + \mathrm{i}\hat{P}\hat{Q}^{-1})(\Gamma - \mathrm{i}\hat{P}\hat{Q}^{-1})^{-1}$ from
`eq:vrhocomp`. -/
theorem algorithm1_reflection_matrix_eq (Γ : Matrix n n ℂ) (ZHat : Matrix (n ⊕ n) n ℂ)
    (hQ : IsUnit (economicalUpperBlock ZHat)) :
    let SZ := waveToCompanionTransform Γ * ZHat
    let Q := economicalUpperBlock ZHat
    let P := economicalLowerBlock ZHat
    economicalLowerBlock SZ * (economicalUpperBlock SZ)⁻¹ =
      (Γ + I • (P * Q⁻¹)) * (Γ - I • (P * Q⁻¹))⁻¹ := by
  dsimp only
  have hdetQ : IsUnit (economicalUpperBlock ZHat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hupper : economicalUpperBlock (waveToCompanionTransform Γ * ZHat) =
      (Γ - I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹)) *
        economicalUpperBlock ZHat := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetQ,
      Matrix.mul_one]
    ext i j
    simp only [economicalUpperBlock_apply, economicalLowerBlock_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, waveToCompanionTransform_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sub_eq_add_neg, neg_mul]
  have hlower : economicalLowerBlock (waveToCompanionTransform Γ * ZHat) =
      (Γ + I • (economicalLowerBlock ZHat * (economicalUpperBlock ZHat)⁻¹)) *
        economicalUpperBlock ZHat := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetQ,
      Matrix.mul_one]
    ext i j
    simp only [economicalUpperBlock_apply, economicalLowerBlock_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, waveToCompanionTransform_def, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hlower, hupper, rhst_ratio_invariant hQ]

end RHSTInvariance

/-! ### 2. Gershgorin Circle Theorem Condition-Number Overestimation -/

section GershgorinBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Deleted row-sum Gershgorin disk radius $r_k(Q) = \sum_{j \ne k} \|Q_{k,j}\|$. -/
@[expose] noncomputable def gershgorinRowRadius (Q : Matrix n n ℂ) (k : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase k, ‖Q k j‖

/-- Definitional expansion of `gershgorinRowRadius`. -/
lemma gershgorinRowRadius_def (Q : Matrix n n ℂ) (k : n) :
    gershgorinRowRadius Q k = ∑ j ∈ Finset.univ.erase k, ‖Q k j‖ := rfl

/-- Gershgorin upper spectral bound $\max_k (\|Q_{k,k}\| + r_k(Q))$. -/
@[expose] noncomputable def gershgorinUpperBound (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) : ℝ :=
  Finset.univ.sup' hne fun k ↦ ‖Q k k‖ + gershgorinRowRadius Q k

/-- Definitional expansion of `gershgorinUpperBound`. -/
lemma gershgorinUpperBound_def (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) :
    gershgorinUpperBound Q hne =
      Finset.univ.sup' hne fun k ↦ ‖Q k k‖ + gershgorinRowRadius Q k := rfl

/-- Gershgorin lower spectral bound $\min_k (\|Q_{k,k}\| - r_k(Q))$. -/
@[expose] noncomputable def gershgorinLowerBound (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) : ℝ :=
  Finset.univ.inf' hne fun k ↦ ‖Q k k‖ - gershgorinRowRadius Q k

/-- Definitional expansion of `gershgorinLowerBound`. -/
lemma gershgorinLowerBound_def (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) :
    gershgorinLowerBound Q hne =
      Finset.univ.inf' hne fun k ↦ ‖Q k k‖ - gershgorinRowRadius Q k := rfl

/-- Gershgorin condition-number estimator
$\xi(Q) = \frac{\max_k (\|Q_{k,k}\| + r_k(Q))}{\min_k (\|Q_{k,k}\| - r_k(Q))}$
(Section 3.2). -/
@[expose] noncomputable def gershgorinCondEst (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) : ℝ :=
  gershgorinUpperBound Q hne / gershgorinLowerBound Q hne

/-- Definitional expansion of `gershgorinCondEst`. -/
lemma gershgorinCondEst_def (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) :
    gershgorinCondEst Q hne = gershgorinUpperBound Q hne / gershgorinLowerBound Q hne := rfl

/-- By Gershgorin's circle theorem, every eigenvalue $\mu$ of `Q` satisfies
$\|\mu\| \le \max_k (\|Q_{k,k}\| + r_k(Q))$. -/
theorem eigenvalue_norm_le_gershgorinUpperBound (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Q) μ) :
    ‖μ‖ ≤ gershgorinUpperBound Q hne := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  have h1 : ‖μ‖ ≤ ‖Q k k‖ + gershgorinRowRadius Q k := by
    calc ‖μ‖ = ‖(μ - Q k k) + Q k k‖ := by ring_nf
      _ ≤ ‖μ - Q k k‖ + ‖Q k k‖ := norm_add_le _ _
      _ ≤ gershgorinRowRadius Q k + ‖Q k k‖ := add_le_add_left hk _
      _ = ‖Q k k‖ + gershgorinRowRadius Q k := add_comm _ _
  exact le_trans h1 (Finset.le_sup' (fun i ↦ ‖Q i i‖ + gershgorinRowRadius Q i) (Finset.mem_univ k))

/-- By Gershgorin's circle theorem, every eigenvalue $\mu$ of `Q` satisfies
$\min_k (\|Q_{k,k}\| - r_k(Q)) \le \|\mu\|$. -/
theorem gershgorinLowerBound_le_eigenvalue_norm (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' Q) μ) :
    gershgorinLowerBound Q hne ≤ ‖μ‖ := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hk
  change ‖μ - Q k k‖ ≤ gershgorinRowRadius Q k at hk
  have h1 : ‖Q k k‖ - gershgorinRowRadius Q k ≤ ‖μ‖ := by
    have htri : ‖Q k k‖ ≤ ‖μ‖ + ‖μ - Q k k‖ := by
      calc ‖Q k k‖ = ‖μ - (μ - Q k k)‖ := by ring_nf
        _ ≤ ‖μ‖ + ‖μ - Q k k‖ := norm_sub_le _ _
    linarith
  exact le_trans (Finset.inf'_le (fun i ↦ ‖Q i i‖ - gershgorinRowRadius Q i) (Finset.mem_univ k)) h1

/-- Guaranteed overestimation property (Section 3.2): if `Q` is strictly row diagonally
dominant (`∀ k, r_k(Q) < ‖Q_{k,k}‖`), then `Q` is invertible (`IsUnit Q`), its Gershgorin
lower bound is strictly positive, and for any two eigenvalues $\mu_1, \mu_2$ of `Q`,
$\|\mu_1\| / \|\mu_2\| \le \xi(Q)$. -/
theorem eigenvalue_ratio_le_gershgorinCondEst (Q : Matrix n n ℂ)
    (hne : (Finset.univ : Finset n).Nonempty)
    (hdom : ∀ k, gershgorinRowRadius Q k < ‖Q k k‖) :
    IsUnit Q ∧ 0 < gershgorinLowerBound Q hne ∧
      ∀ {μ₁ μ₂ : ℂ}, Module.End.HasEigenvalue (Matrix.toLin' Q) μ₁ →
        Module.End.HasEigenvalue (Matrix.toLin' Q) μ₂ →
        ‖μ₁‖ / ‖μ₂‖ ≤ gershgorinCondEst Q hne := by
  have hdet : Q.det ≠ 0 := det_ne_zero_of_sum_row_lt_diag hdom
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (Ne.isUnit hdet)
  have hlow_pos : 0 < gershgorinLowerBound Q hne := by
    rw [gershgorinLowerBound, Finset.lt_inf'_iff]
    intro k _
    exact sub_pos.mpr (hdom k)
  refine ⟨hunit, hlow_pos, fun {μ₁ μ₂} hμ₁ hμ₂ ↦ ?_⟩
  have h1 := eigenvalue_norm_le_gershgorinUpperBound Q hne hμ₁
  have h2 := gershgorinLowerBound_le_eigenvalue_norm Q hne hμ₂
  have hμ₂_pos : 0 < ‖μ₂‖ := lt_of_lt_of_le hlow_pos h2
  rw [gershgorinCondEst]
  calc ‖μ₁‖ / ‖μ₂‖ ≤ gershgorinUpperBound Q hne / ‖μ₂‖ :=
        div_le_div_of_nonneg_right h1 (le_of_lt hμ₂_pos)
    _ ≤ gershgorinUpperBound Q hne / gershgorinLowerBound Q hne :=
        div_le_div_of_nonneg_left (le_trans (le_of_lt (lt_of_lt_of_le hlow_pos
          (gershgorinLowerBound_le_eigenvalue_norm Q hne hμ₁))) h1) hlow_pos h2

end GershgorinBound

/-! ### 3. Equivalence with Ichimiya's Recursive Reflection Technique -/

section RecursiveReflectionEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stack two $n \times n$ blocks $U, V$ vertically into a $2n \times n$ matrix
$\begin{pmatrix} U \\ V \end{pmatrix}$. -/
@[expose] def stackBlocks (U V : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ :=
  Matrix.of fun i j ↦ match i with
    | Sum.inl r => U r j
    | Sum.inr r => V r j

omit [Fintype n] [DecidableEq n] in
/-- Definitional expansion of `stackBlocks`. -/
lemma stackBlocks_def (U V : Matrix n n ℂ) :
    stackBlocks U V = Matrix.of fun i j ↦ match i with
      | Sum.inl r => U r j
      | Sum.inr r => V r j := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma stackBlocks_inl (U V : Matrix n n ℂ) (r j : n) :
    stackBlocks U V (Sum.inl r) j = U r j := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma stackBlocks_inr (U V : Matrix n n ℂ) (r j : n) :
    stackBlocks U V (Sum.inr r) j = V r j := rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma economicalUpperBlock_stackBlocks (U V : Matrix n n ℂ) :
    economicalUpperBlock (stackBlocks U V) = U := by
  ext i j; rfl

omit [Fintype n] [DecidableEq n] in
@[simp, grind =]
lemma economicalLowerBlock_stackBlocks (U V : Matrix n n ℂ) :
    economicalLowerBlock (stackBlocks U V) = V := by
  ext i j; rfl

omit [DecidableEq n] in
/-- Left multiplication of `stackBlocks U V` by a $2 \times 2$ block matrix
$\begin{pmatrix} X & Y \\ Z & W \end{pmatrix}$ yields
$\begin{pmatrix} X U + Y V \\ Z U + W V \end{pmatrix}$. -/
theorem fromBlocks_mul_stackBlocks (X Y Z W U V : Matrix n n ℂ) :
    Matrix.fromBlocks X Y Z W * stackBlocks U V =
      stackBlocks (X * U + Y * V) (Z * U + W * V) := by
  ext (r | r) j
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq n] in
/-- Right multiplication of `stackBlocks U V` by $M$ yields `stackBlocks (U * M) (V * M)`. -/
theorem stackBlocks_mul (U V M : Matrix n n ℂ) :
    stackBlocks U V * M = stackBlocks (U * M) (V * M) := by
  ext (r | r) j <;> simp [Matrix.mul_apply]

/-- Single-step equivalence between RHST and Ichimiya's recursive reflection (Section 3.3):
if $S \hat{Z}_i^{(i)} = \begin{pmatrix} I_n \\ \hat{R}_i \end{pmatrix}$ and the slice step
applies $\bar{Z}_i = S^{-1}\hat{A}_i S$ followed by right-multiplication
$T_i = (\hat{X}_i + \hat{Y}_i \hat{R}_i)^{-1}$, then
$S \hat{Z}_{i+1}^{(i+1)} = \begin{pmatrix} I_n \\
(\hat{Z}_i + \hat{W}_i \hat{R}_i)(\hat{X}_i + \hat{Y}_i \hat{R}_i)^{-1} \end{pmatrix}$. -/
theorem rhst_step_reproduces_recursiveReflection {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ)
    (Ahat : Matrix (n ⊕ n) (n ⊕ n) ℂ) (Zcur : Matrix (n ⊕ n) n ℂ) (R : Matrix n n ℂ)
    (hcur : waveToCompanionTransform Γ * Zcur = stackBlocks 1 R)
    (hstep : IsUnit (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)) :
    let Zbar := waveToCompanionTransformInv Γ * Ahat * waveToCompanionTransform Γ
    let T := (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹
    let Rnext := (Ahat.toBlocks₂₁ + Ahat.toBlocks₂₂ * R) *
      (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹
    waveToCompanionTransform Γ * ((Zbar * Zcur) * T) = stackBlocks 1 Rnext := by
  dsimp only
  have hdetStep : IsUnit (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hstep
  have hS : waveToCompanionTransform Γ *
      (waveToCompanionTransformInv Γ * Ahat * waveToCompanionTransform Γ * Zcur) =
      Ahat * (waveToCompanionTransform Γ * Zcur) := by
    calc waveToCompanionTransform Γ *
          (waveToCompanionTransformInv Γ * Ahat * waveToCompanionTransform Γ * Zcur)
        = (waveToCompanionTransform Γ * waveToCompanionTransformInv Γ) *
            (Ahat * (waveToCompanionTransform Γ * Zcur)) := by
          simp only [Matrix.mul_assoc]
      _ = Ahat * (waveToCompanionTransform Γ * Zcur) := by
          rw [waveToCompanionTransform_mul_inv hΓ, Matrix.one_mul]
  calc waveToCompanionTransform Γ *
        ((waveToCompanionTransformInv Γ * Ahat * waveToCompanionTransform Γ * Zcur) *
          (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹)
      = (waveToCompanionTransform Γ *
          (waveToCompanionTransformInv Γ * Ahat * waveToCompanionTransform Γ * Zcur)) *
          (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹ := by
        rw [← Matrix.mul_assoc]
    _ = (Ahat * (waveToCompanionTransform Γ * Zcur)) *
          (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹ := by
        rw [hS]
    _ = (Matrix.fromBlocks Ahat.toBlocks₁₁ Ahat.toBlocks₁₂ Ahat.toBlocks₂₁ Ahat.toBlocks₂₂ *
          stackBlocks 1 R) *
          (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹ := by
        rw [hcur, Matrix.fromBlocks_toBlocks]
    _ = stackBlocks 1
          ((Ahat.toBlocks₂₁ + Ahat.toBlocks₂₂ * R) *
            (Ahat.toBlocks₁₁ + Ahat.toBlocks₁₂ * R)⁻¹) := by
        rw [fromBlocks_mul_stackBlocks, Matrix.mul_one, Matrix.mul_one, stackBlocks_mul,
          Matrix.mul_nonsing_inv _ hdetStep]

/-- Multi-step induction showing that starting from $S \hat{Z}_0^{(0)} = \begin{pmatrix} I_n \\
\hat{R}_0 \end{pmatrix}$, the RHST recurrence with
$T_{i+1} = (\hat{X}_{i+1} + \hat{Y}_{i+1}\hat{R}_i)^{-1}$ satisfies
$S \hat{Z}_i^{(i)} = \begin{pmatrix} I_n \\ \hat{R}_i \end{pmatrix}$ for every `i`. -/
theorem rhst_reproduces_recursiveReflection {Γ : Matrix n n ℂ} (hΓ : IsUnit Γ)
    (Ahat : ℕ → Matrix (n ⊕ n) (n ⊕ n) ℂ) (Z₀ : Matrix (n ⊕ n) n ℂ)
    (h0 : waveToCompanionTransform Γ * Z₀ = stackBlocks 1 (recursiveReflectionMatrix Ahat 0))
    (hinv : ∀ k, IsUnit ((Ahat (k + 1)).toBlocks₁₁ +
      (Ahat (k + 1)).toBlocks₁₂ * recursiveReflectionMatrix Ahat k)) :
    let Zbar := fun k ↦ waveToCompanionTransformInv Γ * Ahat (k + 1) * waveToCompanionTransform Γ
    let T := fun k ↦ ((Ahat k).toBlocks₁₁ +
      (Ahat k).toBlocks₁₂ * recursiveReflectionMatrix Ahat (k - 1))⁻¹
    ∀ i, waveToCompanionTransform Γ * rhstIterate Zbar T Z₀ i =
      stackBlocks 1 (recursiveReflectionMatrix Ahat i)
  | 0 => h0
  | i + 1 => by
    have ih := rhst_reproduces_recursiveReflection hΓ Ahat Z₀ h0 hinv i
    rw [rhstIterate_succ]
    simpa only [Nat.add_sub_cancel, recursiveReflectionMatrix_succ] using
      rhst_step_reproduces_recursiveReflection hΓ (Ahat (i + 1))
        (rhstIterate (fun k ↦ waveToCompanionTransformInv Γ * Ahat (k + 1) *
          waveToCompanionTransform Γ)
          (fun k ↦ ((Ahat k).toBlocks₁₁ +
            (Ahat k).toBlocks₁₂ * recursiveReflectionMatrix Ahat (k - 1))⁻¹) Z₀ i)
        (recursiveReflectionMatrix Ahat i) ih (hinv i)

end RecursiveReflectionEquivalence

end Papers.arxiv_2306_00271
