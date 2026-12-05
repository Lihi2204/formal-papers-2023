module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. K. Das, "New
   Relaxation Modulus Based Iterative Method for Large and Sparse Implicit Complementarity
   Problem", arXiv:2306.03563, https://arxiv.org/abs/2306.03563. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03563.Specializations

/-!
# Contraction Bounds and `P`-Matrix Convergence Analysis

This module formalizes the iteration contraction matrices, one-step error bounds, and
`P`-matrix convergence criteria of Section 4 of `arXiv:2306.03563`:

1. **Contraction matrices and one-step error bounds**: `nrmErrorMatrix`, `nrmErrorMatrixBar`,
   entrywise nonnegativity `nrmErrorMatrix_isEntrywiseNonneg`, majorant comparison
   `nrmErrorMatrix_entrywise_le_nrmErrorMatrixBar`, one-step contraction bound
   `abs_nrmStep_sub_le`, and Perron-root convergence and uniqueness bridge
   `tendsto_nrmIterSeq_of_perronRoot_nrmErrorMatrix_lt_one`.
2. **`P`-matrix convergence criteria**: Theorem 4.1 (`tendsto_nrmIterSeq_of_isPMatrix`),
   Corollary 4.1 (`tendsto_nrmIterSeq_of_isPMatrix_of_perronRoot_bar_lt_one`), and Euclidean `ℓ_2`
   operator-norm Corollary 4.2 (`nrmL2ContractionBound`, `nrmL2ContractionBoundBar`,
   `tendsto_nrmIterSeq_of_isPMatrix_of_l2Bound_lt_one`).

## Main declarations

- `nrmErrorMatrix`, `nrmErrorMatrixBar`, `nrmErrorMatrix_isEntrywiseNonneg`,
  `nrmErrorMatrix_entrywise_le_nrmErrorMatrixBar`.
- `abs_nrmStep_sub_le`, `tendsto_nrmIterSeq_of_perronRoot_nrmErrorMatrix_lt_one`.
- `tendsto_nrmIterSeq_of_isPMatrix`, `tendsto_nrmIterSeq_of_isPMatrix_of_perronRoot_bar_lt_one`.
- `nrmL2ContractionBound`, `nrmL2ContractionBoundBar`,
  `tendsto_nrmIterSeq_of_isPMatrix_of_l2Bound_lt_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`), Section 4:
- Theorem 4.1, `\label{thm1}` (`main.tex:300–349`): `nrmErrorMatrix`, `abs_nrmStep_sub_le`,
  `tendsto_nrmIterSeq_of_isPMatrix`.
- Corollary 4.1 (`main.tex:361–366`): `nrmErrorMatrixBar`,
  `tendsto_nrmIterSeq_of_isPMatrix_of_perronRoot_bar_lt_one`.
- Corollary 4.2 (`main.tex:369–380`): `nrmL2ContractionBound`, `nrmL2ContractionBoundBar`,
  `tendsto_nrmIterSeq_of_isPMatrix_of_l2Bound_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Filter Matrix
open scoped Topology

/-! ### Contraction matrices and one-step error bounds -/

section ContractionMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise iteration contraction matrix
`L = |(\Omega_2 + M \Omega_1 + \phi \Omega_1)^{-1}|`
`(|N \Omega_1 + \phi \Omega_1| + |\Omega_2 - A \Omega_1| + 2 |A| \Psi |A^{-1}| \Omega_2)`
of Theorem 4.1 (`\label{thm1}`). -/
noncomputable def nrmErrorMatrix (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ)
    (Ψ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs *
    ((N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs +
      2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂))

/-- Definitional expansion of `nrmErrorMatrix`. -/
theorem nrmErrorMatrix_def (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (Ψ : Matrix ι ι ℝ) :
    nrmErrorMatrix A M N φ ω₁ ω₂ Ψ =
      (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs *
        ((N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
          (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs +
          2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) := rfl

/-- Majorant iteration contraction matrix
`\bar{L} = |(\Omega_2 + M \Omega_1 + \phi \Omega_1)^{-1}|`
`(2 |N \Omega_1 + \phi \Omega_1| + |M \Omega_1 + \phi \Omega_1 - \Omega_2|`
`+ 2 |A| \Psi |A^{-1}| \Omega_2)` of Corollary 4.1. -/
noncomputable def nrmErrorMatrixBar (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ)
    (Ψ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs *
    (2 • (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
      (M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂).entrywiseAbs +
      2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂))

/-- Definitional expansion of `nrmErrorMatrixBar`. -/
theorem nrmErrorMatrixBar_def (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (Ψ : Matrix ι ι ℝ) :
    nrmErrorMatrixBar A M N φ ω₁ ω₂ Ψ =
      (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs *
        (2 • (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs +
          (M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂).entrywiseAbs +
          2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) := rfl

omit [Fintype ι] in
private lemma diagonal_isEntrywiseNonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

omit [DecidableEq ι] in
private lemma mul_isEntrywiseNonneg {X Y : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg)
    (hY : Y.IsEntrywiseNonneg) : (X * Y).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro i j
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX i k) (hY k j)

omit [Fintype ι] [DecidableEq ι] in
private lemma add_isEntrywiseNonneg {X Y : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg)
    (hY : Y.IsEntrywiseNonneg) : (X + Y).IsEntrywiseNonneg :=
  fun i j ↦ add_nonneg (hX i j) (hY i j)

omit [Fintype ι] [DecidableEq ι] in
private lemma nsmul_isEntrywiseNonneg (k : ℕ) {X : Matrix ι ι ℝ} (hX : X.IsEntrywiseNonneg) :
    (k • X).IsEntrywiseNonneg :=
  fun i j ↦ nsmul_nonneg (hX i j) k

private lemma gainMatrix_isEntrywiseNonneg (A : Matrix ι ι ℝ) {ω₂ : ι → ℝ}
    (hω₂ : ∀ i, 0 ≤ ω₂ i) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg) :
    (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂).IsEntrywiseNonneg :=
  mul_isEntrywiseNonneg
    (mul_isEntrywiseNonneg
      (mul_isEntrywiseNonneg A.entrywiseAbs_isEntrywiseNonneg hΨ)
      A⁻¹.entrywiseAbs_isEntrywiseNonneg)
    (diagonal_isEntrywiseNonneg hω₂)

/-- Entrywise nonnegativity of `nrmErrorMatrix` when `0 ≤ ω₂` and `0 ≤ Ψ`. -/
theorem nrmErrorMatrix_isEntrywiseNonneg (A M N : Matrix ι ι ℝ) (φ ω₁ : ι → ℝ) {ω₂ : ι → ℝ}
    (hω₂ : ∀ i, 0 ≤ ω₂ i) {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg) :
    (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ).IsEntrywiseNonneg :=
  mul_isEntrywiseNonneg
    (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs_isEntrywiseNonneg
    (add_isEntrywiseNonneg
      (add_isEntrywiseNonneg
        (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg
        (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs_isEntrywiseNonneg)
      (nsmul_isEntrywiseNonneg 2 (gainMatrix_isEntrywiseNonneg A hω₂ hΨ)))

/-- Entrywise comparison `nrmErrorMatrix A M N φ ω₁ ω₂ Ψ ≤ nrmErrorMatrixBar A M N φ ω₁ ω₂ Ψ`
when `A = M - N`. -/
theorem nrmErrorMatrix_entrywise_le_nrmErrorMatrixBar {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    (φ ω₁ ω₂ : ι → ℝ) (Ψ : Matrix ι ι ℝ) (i j : ι) :
    nrmErrorMatrix A M N φ ω₁ ω₂ Ψ i j ≤ nrmErrorMatrixBar A M N φ ω₁ ω₂ Ψ i j := by
  have hdiff : diagonal ω₂ - A * diagonal ω₁ =
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁) -
        (M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂) := by
    rw [hsplit, sub_mul]; abel
  have habs_le : ∀ r c, (diagonal ω₂ - A * diagonal ω₁).entrywiseAbs r c ≤
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁).entrywiseAbs r c +
        (M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂).entrywiseAbs r c := fun r c ↦ by
    rw [hdiff, entrywiseAbs_apply, entrywiseAbs_apply, entrywiseAbs_apply, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub _ _
  simp only [nrmErrorMatrix_def, nrmErrorMatrixBar_def, two_smul, Matrix.mul_apply,
    Matrix.add_apply]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
    ((diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹.entrywiseAbs_isEntrywiseNonneg
      i k)
  linarith [habs_le k j]

/-- One-step entrywise modulus contraction bound:
`|(nrmStep A M N φ ω₁ ω₂ γ q ζ x - nrmStep A M N φ ω₁ ω₂ γ q ζ y) i| ≤
  (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ *ᵥ vecAbs (x - y)) i`. -/
theorem abs_nrmStep_sub_le {A M N : Matrix ι ι ℝ} (φ ω₁ : ι → ℝ) {ω₂ : ι → ℝ}
    (hω₂ : ∀ i, 0 ≤ ω₂ i) {γ : ℝ} (hγ : 0 < γ) (q : ι → ℝ) {ζ : (ι → ℝ) → (ι → ℝ)}
    {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i) (x y : ι → ℝ) (i : ι) :
    |(nrmStep A M N φ ω₁ ω₂ γ q ζ x - nrmStep A M N φ ω₁ ω₂ γ q ζ y) i| ≤
      (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ *ᵥ vecAbs (x - y)) i := by
  set Winv : Matrix ι ι ℝ := (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹
  set Nφ : Matrix ι ι ℝ := N * diagonal ω₁ + diagonal φ * diagonal ω₁
  set DωA : Matrix ι ι ℝ := diagonal ω₂ - A * diagonal ω₁
  set rhs : (ι → ℝ) → (ι → ℝ) := fun u ↦
    Nφ *ᵥ u + DωA *ᵥ vecAbs u - γ • (A *ᵥ ζ (zStep A ω₂ γ q u)) - γ • q
  have hdiff : nrmStep A M N φ ω₁ ω₂ γ q ζ x - nrmStep A M N φ ω₁ ω₂ γ q ζ y =
      Winv *ᵥ (rhs x - rhs y) := by
    simp only [nrmStep_def, rhs, Winv, Nφ, DωA, ← mulVec_sub]
  have hrhs_diff : rhs x - rhs y =
      Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
        γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))) := by
    simp only [rhs, mulVec_sub, smul_sub]
    ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hrhs_bound : ∀ k, |(rhs x - rhs y) k| ≤
      ((Nφ.entrywiseAbs + DωA.entrywiseAbs +
        2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ
          vecAbs (x - y)) k := fun k ↦ by
    rw [hrhs_diff]
    have h1 : |(Nφ *ᵥ (x - y)) k| ≤ (Nφ.entrywiseAbs *ᵥ vecAbs (x - y)) k := by
      simpa [Real.norm_eq_abs, vecAbs_def] using Nφ.entrywiseAbs_mulVec_le (x - y) k
    have h2 : |(DωA *ᵥ (vecAbs x - vecAbs y)) k| ≤ (DωA.entrywiseAbs *ᵥ vecAbs (x - y)) k := by
      have h2a := DωA.entrywiseAbs_mulVec_le (vecAbs x - vecAbs y) k
      simp only [Real.norm_eq_abs] at h2a
      refine h2a.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (abs_vecAbs_sub_vecAbs_le x y j)
        (DωA.entrywiseAbs_isEntrywiseNonneg k j)
    have h3 : |(γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) k| ≤
        ((2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ vecAbs (x - y)) k := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hγ]
      have h3a := A.entrywiseAbs_mulVec_le (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) k
      simp only [Real.norm_eq_abs] at h3a
      have h3b : (A.entrywiseAbs *ᵥ
          fun j ↦ |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) j|) k ≤
          (2 / γ) * ((A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ
            vecAbs (x - y)) k := by
        have h1_step : ∀ j, |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) j| ≤
            (2 / γ) * ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) j := fun j ↦ by
          have hlj := hlip (zStep A ω₂ γ q x) (zStep A ω₂ γ q y) j
          refine hlj.trans ?_
          rw [Matrix.mul_assoc Ψ A⁻¹.entrywiseAbs (diagonal ω₂), ← Matrix.mulVec_mulVec,
            mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hzl := abs_zStep_sub_le A hω₂ hγ q x y l
          calc
            Ψ j l * vecAbs (zStep A ω₂ γ q x - zStep A ω₂ γ q y) l
                ≤ Ψ j l * ((2 / γ) * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) l) :=
              mul_le_mul_of_nonneg_left hzl (hΨ j l)
            _ = (2 / γ) * (Ψ j l * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) l) := by
              ring
        have h2_step : (A.entrywiseAbs *ᵥ
            fun j ↦ |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) j|) k ≤
            (2 / γ) * ((A.entrywiseAbs * (Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ
              vecAbs (x - y)) k := by
          rw [← Matrix.mulVec_mulVec, mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc
            A.entrywiseAbs k j * |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) j|
                ≤ A.entrywiseAbs k j *
                  ((2 / γ) * ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) j) :=
              mul_le_mul_of_nonneg_left (h1_step j) (A.entrywiseAbs_isEntrywiseNonneg k j)
            _ = (2 / γ) * (A.entrywiseAbs k j *
                  ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) j) := by ring
        simpa [Matrix.mul_assoc] using h2_step
      have hcancel : γ * ((2 / γ) *
          ((A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) k) =
          ((2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ vecAbs (x - y)) k := by
        simp only [two_smul, add_mulVec, Pi.add_apply]
        field_simp [hγ.ne']
        ring
      calc
        γ * |(A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))) k|
            ≤ γ * ((2 / γ) * ((A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ
              vecAbs (x - y)) k) := mul_le_mul_of_nonneg_left (h3a.trans h3b) hγ.le
        _ = ((2 • (A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ vecAbs (x - y)) k :=
          hcancel
    have htri : |(Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
        γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) k| ≤
        |(Nφ *ᵥ (x - y)) k| + |(DωA *ᵥ (vecAbs x - vecAbs y)) k| +
          |(γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) k| := by
      simp only [Pi.sub_apply, Pi.add_apply]
      have h12 : |(Nφ *ᵥ (x - y)) k + (DωA *ᵥ (vecAbs x - vecAbs y)) k| ≤
          |(Nφ *ᵥ (x - y)) k| + |(DωA *ᵥ (vecAbs x - vecAbs y)) k| := abs_add_le _ _
      have h123 := abs_sub ((Nφ *ᵥ (x - y)) k + (DωA *ᵥ (vecAbs x - vecAbs y)) k)
        ((γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) k)
      linarith
    simp only [add_mulVec, Pi.add_apply]
    linarith [htri, h1, h2, h3]
  rw [hdiff, nrmErrorMatrix_def, ← Matrix.mulVec_mulVec]
  have hW := Winv.entrywiseAbs_mulVec_le (rhs x - rhs y) i
  simp only [Real.norm_eq_abs] at hW
  refine hW.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hrhs_bound k) (Winv.entrywiseAbs_isEntrywiseNonneg i k)

/-- **Perron-root contraction convergence and uniqueness**: if `perronRoot L < 1` for
`L := nrmErrorMatrix A M N φ ω₁ ω₂ Ψ` and `zStar` solves `ICP(q, A, ζ)`, then `zStar` is the
unique solution of `ICP(q, A, ζ)` and `nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀ k → zStar` as
`k → ∞` for every initial modulus vector `x₀`. -/
theorem tendsto_nrmIterSeq_of_perronRoot_nrmErrorMatrix_lt_one {A M N : Matrix ι ι ℝ}
    (hA : IsUnit A) (hsplit : A = M - N) {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hρ : perronRoot (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ) < 1)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ,
        Tendsto (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop
          (nhds (icpToModulus A ω₁ ω₂ γ q ζ zStar)) ∧
        Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  set L : Matrix ι ι ℝ := nrmErrorMatrix A M N φ ω₁ ω₂ Ψ
  have hL_nn : L.IsEntrywiseNonneg :=
    nrmErrorMatrix_isEntrywiseNonneg A M N φ ω₁ (fun i ↦ (hω₂ i).le) hΨ
  set xStar : ι → ℝ := icpToModulus A ω₁ ω₂ γ q ζ zStar
  obtain ⟨hzStar_step, hxStar_fix⟩ :=
    nrmStep_icpToModulus_eq (A := A) (M := M) (N := N) hA hsplit hu hω₁ hω₂ hγ hzStar
  change zStep A ω₂ γ q xStar = zStar at hzStar_step
  change nrmStep A M N φ ω₁ ω₂ γ q ζ xStar = xStar at hxStar_fix
  have hpow_zero : Tendsto (fun k : ℕ ↦ L ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_perronRoot_lt_one hL_nn hρ
  have hpow_bound : ∀ (x y : ι → ℝ) (k : ℕ) (i : ι),
      vecAbs ((nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x -
        (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] y) i ≤
        ((L ^ k) *ᵥ vecAbs (x - y)) i := fun x y k ↦ by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
        ← Matrix.mulVec_mulVec]
      have hstep := abs_nrmStep_sub_le (A := A) (M := M) (N := N) φ ω₁ (fun j ↦ (hω₂ j).le) hγ q hΨ
        hlip ((nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x) ((nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] y) i
      refine hstep.trans (Finset.sum_le_sum fun j _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (ih j) (hL_nn i j)
  refine ⟨fun z' hz' ↦ ?_, fun x₀ ↦ ?_⟩
  · obtain ⟨hz'_step, hx'_fix⟩ :=
      nrmStep_icpToModulus_eq (A := A) (M := M) (N := N) hA hsplit hu hω₁ hω₂ hγ hz'
    set x' : ι → ℝ := icpToModulus A ω₁ ω₂ γ q ζ z'
    change zStep A ω₂ γ q x' = z' at hz'_step
    change nrmStep A M N φ ω₁ ω₂ γ q ζ x' = x' at hx'_fix
    have hfix_iter : ∀ k : ℕ, (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x' = x' := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hx'_fix]
    have hfix_star : ∀ k : ℕ, (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] xStar = xStar := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hxStar_fix]
    have hx_eq : x' = xStar := by
      ext i
      have hlim : Tendsto (fun k : ℕ ↦ ((L ^ k) *ᵥ vecAbs (x' - xStar)) i) atTop (nhds 0) := by
        have hmv : Continuous (fun M : Matrix ι ι ℝ ↦ (M *ᵥ vecAbs (x' - xStar)) i) := by
          simp only [mulVec, dotProduct]; fun_prop
        simpa [Function.comp_def] using (hmv.tendsto 0).comp hpow_zero
      have hle0 : |x' i - xStar i| ≤ 0 :=
        ge_of_tendsto' hlim fun k ↦ by
          have hk := hpow_bound x' xStar k i
          rw [hfix_iter k, hfix_star k, vecAbs_apply, Pi.sub_apply] at hk
          exact hk
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    rw [← hz'_step, hx_eq, hzStar_step]
  · have hfix_star : ∀ k : ℕ, (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] xStar = xStar := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hxStar_fix]
    have hmod_tendsto : Tendsto (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds xStar) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun k : ℕ ↦ ((L ^ k) *ᵥ vecAbs (x₀ - xStar)) i) atTop (nhds 0) := by
        have hmv : Continuous (fun M : Matrix ι ι ℝ ↦ (M *ᵥ vecAbs (x₀ - xStar)) i) := by
          simp only [mulVec, dotProduct]; fun_prop
        simpa [Function.comp_def] using (hmv.tendsto 0).comp hpow_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hk := hpow_bound x₀ xStar k i
      rw [hfix_star k, ← nrmModulusSeq_def, vecAbs_apply, Pi.sub_apply, ← Real.norm_eq_abs] at hk
      exact hk
    refine ⟨hmod_tendsto, ?_⟩
    have hz_tendsto := (continuous_zStep A ω₂ γ q).tendsto xStar |>.comp hmod_tendsto
    rw [hzStar_step] at hz_tendsto
    exact hz_tendsto

end ContractionMatrices

/-! ### `P`-matrix convergence criteria (Theorem 4.1, Corollary 4.1, Corollary 4.2) -/

section PMatrixConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 4.1 (`\label{thm1}`, `main.tex:300–349`)**: if `A` is a `P`-matrix, `A = M - N`,
`Ω₂ + M Ω₁ + φ Ω₁` is nonsingular, `ω₁, ω₂ > 0`, `γ > 0`, `|ζ(x) - ζ(y)| ≤ Ψ |x - y|` with
`Ψ ≥ 0`, and `perronRoot (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ) < 1`, then for any initial vector `x₀`,
the sequence `nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀` converges to the unique solution `zStar` of
`ICP(q, A, ζ)`. -/
theorem tendsto_nrmIterSeq_of_isPMatrix {A M N : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    (hsplit : A = M - N) {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hρ : perronRoot (nrmErrorMatrix A M N φ ω₁ ω₂ Ψ) < 1)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  obtain ⟨huniq, hconv⟩ := tendsto_nrmIterSeq_of_perronRoot_nrmErrorMatrix_lt_one
    hA.isUnit hsplit hu hω₁ hω₂ hγ hΨ hlip hρ hzStar
  exact ⟨huniq, fun x₀ ↦ (hconv x₀).2⟩

/-- **Corollary 4.1 (`main.tex:361–366`)**: under the hypotheses of Theorem 4.1, if the majorant
matrix `nrmErrorMatrixBar A M N φ ω₁ ω₂ Ψ` has Perron root `< 1`, then `nrmIterSeq` converges to
the unique solution `zStar` of `ICP(q, A, ζ)`. -/
theorem tendsto_nrmIterSeq_of_isPMatrix_of_perronRoot_bar_lt_one {A M N : Matrix ι ι ℝ}
    (hA : A.IsPMatrix) (hsplit : A = M - N) {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hρ : perronRoot (nrmErrorMatrixBar A M N φ ω₁ ω₂ Ψ) < 1)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  have hL_nn := nrmErrorMatrix_isEntrywiseNonneg A M N φ ω₁ (fun i ↦ (hω₂ i).le) hΨ
  have hρ_le := perronRoot_le_of_entrywise_le hL_nn
    (nrmErrorMatrix_entrywise_le_nrmErrorMatrixBar hsplit φ ω₁ ω₂ Ψ)
  exact tendsto_nrmIterSeq_of_isPMatrix hA hsplit hu hω₁ hω₂ hγ hΨ hlip (hρ_le.trans_lt hρ) hzStar

section L2Norm

open scoped Matrix.Norms.L2Operator

/-- Euclidean `ℓ₂` operator-norm contraction factor `S` of Corollary 4.2 (`main.tex:371–373`). -/
noncomputable def nrmL2ContractionBound (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ)
    (Ψ : Matrix ι ι ℝ) : ℝ :=
  ‖(diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹‖ *
    (‖N * diagonal ω₁ + diagonal φ * diagonal ω₁‖ +
      ‖A * diagonal ω₁ - diagonal ω₂‖ +
      2 * ‖A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂‖)

/-- Majorant Euclidean `ℓ₂` operator-norm contraction factor `\bar{S}` of Corollary 4.2
(`main.tex:375–377`). -/
noncomputable def nrmL2ContractionBoundBar (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ)
    (Ψ : Matrix ι ι ℝ) : ℝ :=
  ‖(diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹‖ *
    (2 * ‖N * diagonal ω₁ + diagonal φ * diagonal ω₁‖ +
      ‖M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂‖ +
      2 * ‖A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂‖)

/-- **Corollary 4.2 (`main.tex:369–380`)**: under the splitting and Lipschitz assumptions of
Theorem 4.1, if `nrmL2ContractionBound A M N φ ω₁ ω₂ Ψ < 1` or
`nrmL2ContractionBoundBar A M N φ ω₁ ω₂ Ψ < 1`, then `nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀`
converges to the unique solution `zStar` of `ICP(q, A, ζ)` for any initial vector `x₀`. -/
theorem tendsto_nrmIterSeq_of_isPMatrix_of_l2Bound_lt_one {A M N : Matrix ι ι ℝ}
    (hA : A.IsPMatrix) (hsplit : A = M - N) {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {Ψ : Matrix ι ι ℝ} (hΨ : Ψ.IsEntrywiseNonneg)
    (hlip : ∀ x y i, |(ζ x - ζ y) i| ≤ (Ψ *ᵥ vecAbs (x - y)) i)
    (hS : nrmL2ContractionBound A M N φ ω₁ ω₂ Ψ < 1 ∨
      nrmL2ContractionBoundBar A M N φ ω₁ ω₂ Ψ < 1)
    {zStar : ι → ℝ} (hzStar : IsICPSolution A q ζ zStar) :
    (∀ z' : ι → ℝ, IsICPSolution A q ζ z' → z' = zStar) ∧
      ∀ x₀ : ι → ℝ, Tendsto (nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds zStar) := by
  have hS_le_Sbar : nrmL2ContractionBound A M N φ ω₁ ω₂ Ψ ≤
      nrmL2ContractionBoundBar A M N φ ω₁ ω₂ Ψ := by
    have hdiff : A * diagonal ω₁ - diagonal ω₂ =
        (M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂) -
          (N * diagonal ω₁ + diagonal φ * diagonal ω₁) := by
      rw [hsplit, sub_mul]; abel
    have hnorm_le : ‖A * diagonal ω₁ - diagonal ω₂‖ ≤
        ‖M * diagonal ω₁ + diagonal φ * diagonal ω₁ - diagonal ω₂‖ +
          ‖N * diagonal ω₁ + diagonal φ * diagonal ω₁‖ := by
      rw [hdiff]; exact norm_sub_le _ _
    simp only [nrmL2ContractionBound, nrmL2ContractionBoundBar]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    linarith
  set S : ℝ := nrmL2ContractionBound A M N φ ω₁ ω₂ Ψ
  have hS_lt : S < 1 := hS.elim id (fun h ↦ hS_le_Sbar.trans_lt h)
  have hS_nn : 0 ≤ S := mul_nonneg (norm_nonneg _)
    (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg zero_le_two (norm_nonneg _)))
  set Winv : Matrix ι ι ℝ := (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹
  set Nφ : Matrix ι ι ℝ := N * diagonal ω₁ + diagonal φ * diagonal ω₁
  set DωA : Matrix ι ι ℝ := diagonal ω₂ - A * diagonal ω₁
  set G : Matrix ι ι ℝ := A.entrywiseAbs * Ψ * A⁻¹.entrywiseAbs * diagonal ω₂
  have hnorm_vecAbs : ∀ v : ι → ℝ, ‖WithLp.toLp 2 (vecAbs v)‖ = ‖WithLp.toLp 2 v‖ := fun v ↦ by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [vecAbs_apply, sq_abs]
  have hnorm_le_of_abs_le : ∀ u v : ι → ℝ, (∀ i, |u i| ≤ |v i|) →
      ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 v‖ := fun u v huv ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (huv i) 2
  have hstep_l2 : ∀ x y : ι → ℝ,
      ‖WithLp.toLp 2 (nrmStep A M N φ ω₁ ω₂ γ q ζ x - nrmStep A M N φ ω₁ ω₂ γ q ζ y)‖ ≤
        S * ‖WithLp.toLp 2 (x - y)‖ := fun x y ↦ by
    have hdiff : nrmStep A M N φ ω₁ ω₂ γ q ζ x - nrmStep A M N φ ω₁ ω₂ γ q ζ y =
        Winv *ᵥ (Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
          γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) := by
      simp only [nrmStep_def, Winv, Nφ, DωA, ← mulVec_sub]
      congr 1; ext i; simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    rw [hdiff]
    have h1 := Winv.l2_opNorm_mulVec
      (WithLp.toLp 2 (Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
        γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))))
    have hNφ := Nφ.l2_opNorm_mulVec (WithLp.toLp 2 (x - y))
    have hDωA_norm : ‖DωA‖ = ‖A * diagonal ω₁ - diagonal ω₂‖ := by
      rw [show DωA = -(A * diagonal ω₁ - diagonal ω₂) by simp [DωA], norm_neg]
    have hDωA := (DωA.l2_opNorm_mulVec (WithLp.toLp 2 (vecAbs x - vecAbs y))).trans
      (mul_le_mul_of_nonneg_left
        (hnorm_le_of_abs_le (vecAbs x - vecAbs y) (x - y) (abs_vecAbs_sub_vecAbs_le x y))
        (norm_nonneg _))
    have hζ_abs : ∀ j, |(γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))) j| ≤
        |((2 : ℝ) • (G *ᵥ vecAbs (x - y))) j| := fun j ↦ by
      have hG_nn : 0 ≤ 2 * (G *ᵥ vecAbs (x - y)) j :=
        mul_nonneg zero_le_two
          (Finset.sum_nonneg fun r _ ↦
            mul_nonneg (gainMatrix_isEntrywiseNonneg A (fun i ↦ (hω₂ i).le) hΨ j r)
              (vecAbs_nonneg _ r))
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hγ, Pi.smul_apply, smul_eq_mul,
        abs_of_nonneg hG_nn]
      have h3a := A.entrywiseAbs_mulVec_le (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) j
      simp only [Real.norm_eq_abs] at h3a
      have h3b : (A.entrywiseAbs *ᵥ
          fun l ↦ |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) l|) j ≤
          (2 / γ) * (G *ᵥ vecAbs (x - y)) j := by
        have h1_step : ∀ l, |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) l| ≤
            (2 / γ) * ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) l := fun l ↦ by
          have hll := hlip (zStep A ω₂ γ q x) (zStep A ω₂ γ q y) l
          refine hll.trans ?_
          rw [Matrix.mul_assoc Ψ A⁻¹.entrywiseAbs (diagonal ω₂), ← Matrix.mulVec_mulVec,
            mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hzr := abs_zStep_sub_le A (fun i ↦ (hω₂ i).le) hγ q x y r
          calc
            Ψ l r * vecAbs (zStep A ω₂ γ q x - zStep A ω₂ γ q y) r
                ≤ Ψ l r * ((2 / γ) * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) r) :=
              mul_le_mul_of_nonneg_left hzr (hΨ l r)
            _ = (2 / γ) * (Ψ l r * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) r) := by
              ring
        have h2_step : (A.entrywiseAbs *ᵥ
            fun l ↦ |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) l|) j ≤
            (2 / γ) * ((A.entrywiseAbs * (Ψ * A⁻¹.entrywiseAbs * diagonal ω₂)) *ᵥ
              vecAbs (x - y)) j := by
          rw [← Matrix.mulVec_mulVec, mulVec, dotProduct, mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun l _ ↦ ?_
          calc
            A.entrywiseAbs j l * |(ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)) l|
                ≤ A.entrywiseAbs j l *
                  ((2 / γ) * ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) l) :=
              mul_le_mul_of_nonneg_left (h1_step l) (A.entrywiseAbs_isEntrywiseNonneg j l)
            _ = (2 / γ) * (A.entrywiseAbs j l *
                  ((Ψ * A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) l) := by ring
        simpa [G, Matrix.mul_assoc] using h2_step
      calc
        γ * |(A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))) j|
            ≤ γ * ((2 / γ) * (G *ᵥ vecAbs (x - y)) j) :=
          mul_le_mul_of_nonneg_left (h3a.trans h3b) hγ.le
        _ = 2 * (G *ᵥ vecAbs (x - y)) j := by field_simp [hγ.ne']
    have hζ_norm : ‖WithLp.toLp 2 (γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))))‖ ≤
        2 * ‖G‖ * ‖WithLp.toLp 2 (x - y)‖ := by
      refine (hnorm_le_of_abs_le _ _ hζ_abs).trans ?_
      have hsmul2 : WithLp.toLp 2 ((2 : ℝ) • (G *ᵥ vecAbs (x - y))) =
          (2 : ℝ) • WithLp.toLp 2 (G *ᵥ vecAbs (x - y)) := rfl
      rw [hsmul2, norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      simpa [hnorm_vecAbs] using G.l2_opNorm_mulVec (WithLp.toLp 2 (vecAbs (x - y)))
    have hsum_norm :
        ‖WithLp.toLp 2 (Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
          γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))))‖ ≤
          (‖Nφ‖ + ‖A * diagonal ω₁ - diagonal ω₂‖ + 2 * ‖G‖) * ‖WithLp.toLp 2 (x - y)‖ := by
      set v1 := WithLp.toLp 2 (Nφ *ᵥ (x - y))
      set v2 := WithLp.toLp 2 (DωA *ᵥ (vecAbs x - vecAbs y))
      set v3 := WithLp.toLp 2 (γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))))
      change ‖v1 + v2 - v3‖ ≤ _
      change ‖v1‖ ≤ _ at hNφ
      change ‖v2‖ ≤ _ at hDωA
      have htri1 : ‖v1 + v2 - v3‖ ≤ ‖v1 + v2‖ + ‖v3‖ := norm_sub_le (v1 + v2) v3
      have htri2 : ‖v1 + v2‖ ≤ ‖v1‖ + ‖v2‖ := norm_add_le v1 v2
      rw [hDωA_norm] at hDωA
      nlinarith [hNφ, hDωA, hζ_norm]
    calc
      ‖WithLp.toLp 2 (Winv *ᵥ (Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
          γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y)))))‖
          ≤ ‖Winv‖ * ‖WithLp.toLp 2 (Nφ *ᵥ (x - y) + DωA *ᵥ (vecAbs x - vecAbs y) -
              γ • (A *ᵥ (ζ (zStep A ω₂ γ q x) - ζ (zStep A ω₂ γ q y))))‖ := h1
      _ ≤ ‖Winv‖ * ((‖Nφ‖ + ‖A * diagonal ω₁ - diagonal ω₂‖ + 2 * ‖G‖) *
            ‖WithLp.toLp 2 (x - y)‖) := mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
      _ = S * ‖WithLp.toLp 2 (x - y)‖ := by
          simp [S, nrmL2ContractionBound, Winv, Nφ, G, mul_assoc]
  set xStar : ι → ℝ := icpToModulus A ω₁ ω₂ γ q ζ zStar
  obtain ⟨hzStar_step, hxStar_fix⟩ :=
    nrmStep_icpToModulus_eq (A := A) (M := M) (N := N) hA.isUnit hsplit hu hω₁ hω₂ hγ hzStar
  change zStep A ω₂ γ q xStar = zStar at hzStar_step
  change nrmStep A M N φ ω₁ ω₂ γ q ζ xStar = xStar at hxStar_fix
  refine ⟨fun z' hz' ↦ ?_, fun x₀ ↦ ?_⟩
  · obtain ⟨hz'_step, hx'_fix⟩ :=
      nrmStep_icpToModulus_eq (A := A) (M := M) (N := N) hA.isUnit hsplit hu hω₁ hω₂ hγ hz'
    set x' : ι → ℝ := icpToModulus A ω₁ ω₂ γ q ζ z'
    change zStep A ω₂ γ q x' = z' at hz'_step
    change nrmStep A M N φ ω₁ ω₂ γ q ζ x' = x' at hx'_fix
    have hle := hstep_l2 x' xStar
    rw [hx'_fix, hxStar_fix] at hle
    have hnorm0 : ‖WithLp.toLp 2 (x' - xStar)‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (x' - xStar))]
    have hx_eq : x' = xStar := by
      have h0 : WithLp.toLp 2 (x' - xStar) = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp (congrArg WithLp.ofLp h0)
    rw [← hz'_step, hx_eq, hzStar_step]
  · have hpow_l2 : ∀ k : ℕ,
        ‖WithLp.toLp 2 (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k - xStar)‖ ≤
          S ^ k * ‖WithLp.toLp 2 (x₀ - xStar)‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        conv_lhs => rw [nrmModulusSeq_succ, ← hxStar_fix]
        rw [pow_succ', mul_assoc]
        exact (hstep_l2 _ _).trans (mul_le_mul_of_nonneg_left ih hS_nn)
    have hmod_tendsto : Tendsto (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀) atTop (nhds xStar) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun k : ℕ ↦ S ^ k * ‖WithLp.toLp 2 (x₀ - xStar)‖) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hS_nn hS_lt).mul_const
          ‖WithLp.toLp 2 (x₀ - xStar)‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hi : ‖nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k i - xStar i‖ ≤
          ‖WithLp.toLp 2 (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k - xStar)‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k - xStar)) i
      exact hi.trans (hpow_l2 k)
    have hz_tendsto := (continuous_zStep A ω₂ γ q).tendsto xStar |>.comp hmod_tendsto
    rw [hzStar_step] at hz_tendsto
    exact hz_tendsto

end L2Norm

end PMatrixConvergence

end Papers.arxiv_2306_03563
