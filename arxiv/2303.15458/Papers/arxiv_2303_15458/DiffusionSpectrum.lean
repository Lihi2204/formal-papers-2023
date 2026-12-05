module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas L. Guidotti, Juan Acebrón, José
   Monteiro, "A Stochastic Method for Solving Time-Fractional Differential Equations",
   arXiv:2303.15458, https://arxiv.org/abs/2303.15458, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15458.Defs

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay

/-!
# 2D Fractional Diffusion Spectrum, Orthonormal Solution, and Stiffness Ratio

Formalizes the spectral analysis of the 2D time-fractional diffusion problem in Section 4.2 of
Guidotti, Acebrón, and Monteiro, *A Stochastic Method for Solving Time-Fractional Differential
Equations* (`arXiv:2303.15458`, `sections/results.tex:18-71`):

1. **Block-tridiagonal 2D discrete Laplacian** $\hat{\mat{L}}$ and scaled generator
   $\mat{A} = \frac{m^2}{4\mu^2}\hat{\mat{L}}$: symmetry, negative diagonal (`HasNegDiag`),
   non-zero off-diagonal rows (`HasNonzeroOffDiag`), and unit-domain diagonal entry $-m^2$.
2. **Sine eigenpairs and orthonormal spectral solution**: exact eigenpair verification,
   orthogonality of the 1D discrete sine basis, orthonormality $\mat{V}^\intercal \mat{V} = \mat{I}$
   of `unitEigenvecMatrix m`, spectral Mittag-Leffler formula
   $\hat{u}(t) = \mat{V} E_lpha(\mat{D} t^lpha) \mat{V}^\intercal \hat{u}_0$, and exact
   scaling discrepancy for the unnormalized eigenvectors (`sections/results.tex:59, 65`) at
   $t > 0, \mu
e 0$.
3. **Stiffness ratio**: strict negativity and extrema of $\lambda(x, y)$, exact formula
   $r(m) = \cot^2(\pi / (2(m + 1)))$, and asymptotic $r(m) \sim 4 m^2 / \pi^2$.

## Main declarations

- `tridiagC`, `discreteLaplacian2D`, `diffusionMatrix`, `hasNegDiag_diffusionMatrix`,
  `hasNonzeroOffDiag_diffusionMatrix`, `diffusionMatrix_diag_unit`.
- `diffusionEigenval`, `rawDiffusionEigenvec`, `unitEigenvecMatrix`, `rawEigenvecMatrix`,
  `sum_sin_mul_sin_orthogonal`, `diffusionMatrix_mulVec_rawEigenvec`,
  `unitEigenvecMatrix_transpose_mul_self`, `fractionalRateSolution_diffusionMatrix_eq_spectral`.
- `rawEigenvecMatrix_spectral_eq_smul`, `rawEigenvecMatrix_spectral_ne_two`.
- `diffusionEigenval_neg`, `stiffnessRatio`, `stiffnessRatio_eq_cot_sq`,
  `tendsto_stiffnessRatio_div_asymptotic`.

## Formalization Notes

- `sections/results.tex:59, 65`: eigenvectors omit the normalization factor $2/(m + 1)$
  (`rawEigenvecMatrix_spectral_eq_smul`, `rawEigenvecMatrix_spectral_ne_two`).
-/

public section

open Filter LaplaceTransform Matrix MeasureTheory Set
open scoped ContDiff ENNReal Matrix Nat Real Topology

namespace Papers.arxiv_2303_15458

/-! ### Section 4.2: 2D Discrete Laplacian, Eigenpairs, Spectral Formula & Stiffness Ratio -/

section DiscreteLaplacian2D

/-- Tridiagonal block $\mat{C}$ of size $m \times m$ with $-4$ on the diagonal and $1$ on the
super- and sub-diagonals (`sections/results.tex:40-47`). -/
def tridiagC (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if i = j then -4 else if |(i : ℤ) - (j : ℤ)| = 1 then 1 else 0

lemma tridiagC_def (m : ℕ) :
    tridiagC m = Matrix.of fun (i j : Fin m) ↦
      if i = j then -4 else if |(i : ℤ) - (j : ℤ)| = 1 then 1 else 0 := by rfl

@[simp]
lemma tridiagC_apply (m : ℕ) (i j : Fin m) :
    tridiagC m i j = if i = j then -4 else if |(i : ℤ) - (j : ℤ)| = 1 then 1 else 0 := by rfl

/-- Symmetry of the $m \times m$ tridiagonal block $\mat{C}$ (`sections/results.tex:40-47`). -/
theorem tridiagC_isSymm (m : ℕ) : (tridiagC m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagC_apply, eq_comm (a := j),
    abs_sub_comm (a := (j : ℤ))]

/-- 2D 5-point stencil discrete Laplacian $\hat{\mat{L}}$ on an $m \times m$ grid
(`sections/results.tex:31-38`). -/
def discreteLaplacian2D (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun (p q : Fin m × Fin m) ↦
    if p.1 = q.1 then tridiagC m p.2 q.2
    else if |(p.1 : ℤ) - (q.1 : ℤ)| = 1 ∧ p.2 = q.2 then 1 else 0

lemma discreteLaplacian2D_def (m : ℕ) :
    discreteLaplacian2D m = Matrix.of fun (p q : Fin m × Fin m) ↦
      if p.1 = q.1 then tridiagC m p.2 q.2
      else if |(p.1 : ℤ) - (q.1 : ℤ)| = 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

@[simp]
lemma discreteLaplacian2D_apply (m : ℕ) (p q : Fin m × Fin m) :
    discreteLaplacian2D m p q =
      if p.1 = q.1 then tridiagC m p.2 q.2
      else if |(p.1 : ℤ) - (q.1 : ℤ)| = 1 ∧ p.2 = q.2 then 1 else 0 := by rfl

/-- Symmetry of the 2D discrete Laplacian $\hat{\mat{L}}$ (`sections/results.tex:31-38, 159`). -/
theorem discreteLaplacian2D_isSymm (m : ℕ) : (discreteLaplacian2D m).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, discreteLaplacian2D_apply]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte, tridiagC_apply, eq_comm (a := q.2), abs_sub_comm (a := (q.2 : ℤ))]
  · simp only [h1, Ne.symm h1, ↓reduceIte, abs_sub_comm (a := (q.1 : ℤ)), eq_comm (a := q.2)]

/-- Scaled 2D diffusion generator $\mat{A} = \frac{m^2}{4\mu^2}\hat{\mat{L}}$ on $[-\mu, \mu]^2$
(`\label{eq:heat_solution}`, `sections/results.tex:26`). -/
noncomputable def diffusionMatrix (m : ℕ) (μ : ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  ((m : ℝ) ^ 2 / (4 * μ ^ 2)) • discreteLaplacian2D m

lemma diffusionMatrix_def (m : ℕ) (μ : ℝ) :
    diffusionMatrix m μ = ((m : ℝ) ^ 2 / (4 * μ ^ 2)) • discreteLaplacian2D m := by rfl

@[simp]
lemma diffusionMatrix_apply (m : ℕ) (μ : ℝ) (p q : Fin m × Fin m) :
    diffusionMatrix m μ p q = ((m : ℝ) ^ 2 / (4 * μ ^ 2)) * discreteLaplacian2D m p q := by rfl

/-- Symmetry of the scaled 2D diffusion matrix $\mat{A}$ (`sections/results.tex:159`). -/
theorem diffusionMatrix_isSymm (m : ℕ) (μ : ℝ) : (diffusionMatrix m μ).IsSymm :=
  (discreteLaplacian2D_isSymm m).smul _

/-- For $m \ge 1$ and $\mu \ne 0$, every diagonal entry of $\mat{A}$ is strictly negative
(`sections/results.tex:26-47`). -/
theorem hasNegDiag_diffusionMatrix {m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) :
    HasNegDiag (diffusionMatrix m μ) := by
  rw [hasNegDiag_iff]; intro p
  simp only [diffusionMatrix_apply, discreteLaplacian2D_apply, tridiagC_apply, ↓reduceIte]
  have hscale : 0 < (m : ℝ) ^ 2 / (4 * μ ^ 2) :=
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hm)) (by positivity)
  linarith

/-- For $m \ge 2$ and $\mu \ne 0$, every row of $\mat{A}$ has a strictly positive off-diagonal
sum (`sections/results.tex:26-47`). -/
theorem hasNonzeroOffDiag_diffusionMatrix {m : ℕ} {μ : ℝ} (hm : 2 ≤ m) (hμ : μ ≠ 0) :
    HasNonzeroOffDiag (diffusionMatrix m μ) := by
  rw [hasNonzeroOffDiag_iff]; intro p
  have hscale : 0 < (m : ℝ) ^ 2 / (4 * μ ^ 2) :=
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (by positivity)
  have hex : ∃ q : Fin m × Fin m, p ≠ q ∧ discreteLaplacian2D m p q = 1 := by
    by_cases hi : (p.1 : ℕ) + 1 < m
    · refine ⟨(⟨(p.1 : ℕ) + 1, hi⟩, p.2),
        fun h ↦ by have h1 := congrArg (fun x : Fin m × Fin m ↦ (x.1 : ℕ)) h; dsimp at h1; omega,
        ?_⟩
      have hne : p.1 ≠ ⟨(p.1 : ℕ) + 1, hi⟩ :=
        fun h ↦ by have h1 := congrArg Fin.val h; dsimp at h1; omega
      simp only [discreteLaplacian2D_apply, hne, ↓reduceIte, and_true]
      rw [show ((p.1 : ℤ) - ((p.1 : ℕ) + 1 : ℕ)) = -1 by omega, abs_neg, abs_one]; simp
    · refine ⟨(⟨(p.1 : ℕ) - 1, by omega⟩, p.2),
        fun h ↦ by have h1 := congrArg (fun x : Fin m × Fin m ↦ (x.1 : ℕ)) h; dsimp at h1; omega,
        ?_⟩
      have hne : p.1 ≠ ⟨(p.1 : ℕ) - 1, by omega⟩ :=
        fun h ↦ by have h1 := congrArg Fin.val h; dsimp at h1; omega
      simp only [discreteLaplacian2D_apply, hne, ↓reduceIte, and_true]
      rw [show ((p.1 : ℤ) - ((p.1 : ℕ) - 1 : ℕ)) = 1 by omega, abs_one]; simp
  rcases hex with ⟨q, hpq, hLq⟩
  have hterm : 0 < |offDiagPart (diffusionMatrix m μ) p q| := by
    rw [offDiagPart_apply_ne _ hpq, diffusionMatrix_apply, hLq, mul_one, abs_of_pos hscale]
    exact hscale
  rw [offDiagRowSum_def]
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun r ↦ |offDiagPart (diffusionMatrix m μ) p r|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ q))

/-- On the unit square $[-1, 1]^2$ ($\mu = 1$), every diagonal entry of $\mat{A}$ equals $-m^2$
(`sections/results.tex:71, 109`). -/
theorem diffusionMatrix_diag_unit {m : ℕ} (p : Fin m × Fin m) :
    diffusionMatrix m 1 p p = -((m : ℝ) ^ 2) := by
  simp only [diffusionMatrix_apply, discreteLaplacian2D_apply, tridiagC_apply, ↓reduceIte]; ring

/-- Analytic eigenvalues $\lambda(p) = \frac{m^2}{4\mu^2}(2\cos\frac{(p_1+1)\pi}{m+1} +
2\cos\frac{(p_2+1)\pi}{m+1} - 4)$ of $\mat{A}$ (`sections/results.tex:58`). -/
noncomputable def diffusionEigenval (m : ℕ) (μ : ℝ) (p : Fin m × Fin m) : ℝ :=
  ((m : ℝ) ^ 2 / (4 * μ ^ 2)) *
    (2 * Real.cos (((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) +
      2 * Real.cos (((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) - 4)

lemma diffusionEigenval_def (m : ℕ) (μ : ℝ) (p : Fin m × Fin m) :
    diffusionEigenval m μ p =
      ((m : ℝ) ^ 2 / (4 * μ ^ 2)) *
        (2 * Real.cos (((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) +
          2 * Real.cos (((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) - 4) := by rfl

/-- Unnormalized 2D sine eigenvector $v_p(q) = \sin\frac{(q_1+1)(p_1+1)\pi}{m+1}
\sin\frac{(q_2+1)(p_2+1)\pi}{m+1}$ (`sections/results.tex:59`). -/
noncomputable def rawDiffusionEigenvec (m : ℕ) (p q : Fin m × Fin m) : ℝ :=
  Real.sin (((q.1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
    Real.sin (((q.2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))

lemma rawDiffusionEigenvec_def (m : ℕ) (p q : Fin m × Fin m) :
    rawDiffusionEigenvec m p q =
      Real.sin (((q.1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
        Real.sin (((q.2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) := by rfl

/-- Orthonormal eigenvector matrix $\mat{V}$ with entries $V_{q, p} = \frac{2}{m + 1} v_p(q)$
(`sections/results.tex:59, 65`). -/
noncomputable def unitEigenvecMatrix (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun q p ↦ (2 / ((m : ℝ) + 1)) * rawDiffusionEigenvec m p q

lemma unitEigenvecMatrix_def (m : ℕ) :
    unitEigenvecMatrix m =
      Matrix.of fun q p ↦ (2 / ((m : ℝ) + 1)) * rawDiffusionEigenvec m p q := by rfl

@[simp]
lemma unitEigenvecMatrix_apply (m : ℕ) (q p : Fin m × Fin m) :
    unitEigenvecMatrix m q p = (2 / ((m : ℝ) + 1)) * rawDiffusionEigenvec m p q := by rfl

/-- Unnormalized eigenvector matrix built directly from `sections/results.tex:59`. -/
noncomputable def rawEigenvecMatrix (m : ℕ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun q p ↦ rawDiffusionEigenvec m p q

lemma rawEigenvecMatrix_def (m : ℕ) :
    rawEigenvecMatrix m = Matrix.of fun q p ↦ rawDiffusionEigenvec m p q := by rfl

@[simp]
lemma rawEigenvecMatrix_apply (m : ℕ) (q p : Fin m × Fin m) :
    rawEigenvecMatrix m q p = rawDiffusionEigenvec m p q := by rfl

private lemma rawDiffusionEigenvec_symm (m : ℕ) (p q : Fin m × Fin m) :
    rawDiffusionEigenvec m p q = rawDiffusionEigenvec m q p := by
  simp only [rawDiffusionEigenvec_def]; congr 1 <;> congr 1 <;> ring

private lemma sum_cos_mul_angle_helper (m : ℕ) (k : ℤ)
    (hsin : Real.sin ((k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) ≠ 0) :
    ∑ i ∈ Finset.range m,
      Real.cos (((i : ℕ) + 1 : ℝ) * ((k : ℝ) * Real.pi / ((m : ℝ) + 1))) =
        if Even k then -1 else 0 := by
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  set ang : ℝ := (k : ℝ) * Real.pi / ((m : ℝ) + 1)
  have h2sin : 2 * Real.sin (ang / 2) ≠ 0 := mul_ne_zero two_ne_zero (by
    rwa [show ang / 2 = (k : ℝ) * Real.pi / (2 * ((m : ℝ) + 1)) by
      dsimp only [ang]; field_simp [hm_ne]])
  have htele : 2 * Real.sin (ang / 2) *
      (∑ i ∈ Finset.range m, Real.cos (((i : ℕ) + 1 : ℝ) * ang)) =
      Real.sin (((m : ℝ) + 1 / 2) * ang) - Real.sin (ang / 2) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ i : ℕ, 2 * Real.sin (ang / 2) * Real.cos (((i : ℕ) + 1 : ℝ) * ang) =
        Real.sin ((((i + 1 : ℕ) : ℝ) + 1 / 2) * ang) - Real.sin (((i : ℝ) + 1 / 2) * ang) from
      fun i ↦ by
        rw [show (((i + 1 : ℕ) : ℝ) + 1 / 2) * ang = ((i : ℝ) + 1) * ang + ang / 2 by
              push_cast; ring,
          show ((i : ℝ) + 1 / 2) * ang = ((i : ℝ) + 1) * ang - ang / 2 by ring,
          Real.sin_add, Real.sin_sub]; ring]
    simpa only [Nat.cast_zero, zero_add, one_div, inv_mul_eq_div] using
      Finset.sum_range_sub (fun i : ℕ ↦ Real.sin (((i : ℝ) + 1 / 2) * ang)) m
  have hcos : Real.cos ((k : ℝ) * Real.pi) = if Even k then 1 else -1 := by
    rw [Real.cos_int_mul_pi]; split_ifs with he
    · exact he.neg_one_zpow
    · exact (Int.not_even_iff_odd.mp he).neg_one_zpow
  rw [show ((m : ℝ) + 1 / 2) * ang = (k : ℝ) * Real.pi - ang / 2 by
      dsimp only [ang]; field_simp [hm_ne]; ring,
    Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub, hcos] at htele
  apply mul_left_cancel₀ h2sin; rw [htele]; split_ifs <;> ring

/-- 1D discrete sine-basis orthogonality on $\{1, \dots, m\}$ (`sections/results.tex:59, 65`). -/
theorem sum_sin_mul_sin_orthogonal (m : ℕ) (x y : Fin m) :
    ∑ i : Fin m,
      Real.sin (((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
        Real.sin (((i : ℕ) + 1 : ℝ) * ((y : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      if x = y then ((m : ℝ) + 1) / 2 else 0 := by
  set k₁ : ℤ := (x : ℤ) - (y : ℤ)
  set k₂ : ℤ := (x : ℤ) + (y : ℤ) + 2
  have hsum2 : 2 * ∑ i : Fin m,
      Real.sin (((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
        Real.sin (((i : ℕ) + 1 : ℝ) * ((y : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      (∑ i ∈ Finset.range m, Real.cos (((i : ℕ) + 1 : ℝ) * ((k₁ : ℝ) * Real.pi / ((m : ℝ) + 1)))) -
      (∑ i ∈ Finset.range m,
        Real.cos (((i : ℕ) + 1 : ℝ) * ((k₂ : ℝ) * Real.pi / ((m : ℝ) + 1)))) := by
    rw [Finset.mul_sum]
    simp_rw [show ∀ i : Fin m,
        2 * (Real.sin (((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
          Real.sin (((i : ℕ) + 1 : ℝ) * ((y : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) =
        Real.cos (((i : ℕ) + 1 : ℝ) * ((k₁ : ℝ) * Real.pi / ((m : ℝ) + 1))) -
        Real.cos (((i : ℕ) + 1 : ℝ) * ((k₂ : ℝ) * Real.pi / ((m : ℝ) + 1))) from fun i ↦ by
      rw [show ((i : ℕ) + 1 : ℝ) * ((k₁ : ℝ) * Real.pi / ((m : ℝ) + 1)) =
          ((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) -
          ((i : ℕ) + 1 : ℝ) * ((y : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) by
            dsimp only [k₁]; push_cast; ring,
        show ((i : ℕ) + 1 : ℝ) * ((k₂ : ℝ) * Real.pi / ((m : ℝ) + 1)) =
          ((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) +
          ((i : ℕ) + 1 : ℝ) * ((y : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) by
            dsimp only [k₂]; push_cast; ring, Real.cos_sub, Real.cos_add]; ring]
    rw [Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Real.cos (((i : ℕ) + 1 : ℝ) * ((k₁ : ℝ) * Real.pi / ((m : ℝ) + 1)))),
      Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Real.cos (((i : ℕ) + 1 : ℝ) * ((k₂ : ℝ) * Real.pi / ((m : ℝ) + 1))))]
  have hS₂ := sum_cos_mul_angle_helper m k₂ (Real.sin_pos_of_pos_of_lt_pi
    (div_pos (mul_pos (by dsimp only [k₂]; push_cast; positivity) Real.pi_pos) (by positivity))
    ((div_lt_iff₀ (by positivity)).mpr (by
      nlinarith [Real.pi_pos,
        (by exact_mod_cast (by dsimp only [k₂]; omega : k₂ < 2 * ((m : ℤ) + 1)) :
          (k₂ : ℝ) < 2 * ((m : ℝ) + 1))]))).ne'
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hk₁0 : k₁ = 0 := sub_self _
    have hk₂_even : Even k₂ := ⟨(x : ℤ) + 1, by dsimp only [k₂]; ring⟩
    simp only [hk₁0, Int.cast_zero, zero_mul, zero_div, mul_zero, Real.cos_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hS₂, hk₂_even,
      ↓reduceIte] at hsum2
    linarith
  · simp only [hxy, ↓reduceIte]
    have hk₁_ne : k₁ ≠ 0 := fun h ↦ hxy (Fin.ext (by dsimp only [k₁] at h; omega))
    have hsin₁ : Real.sin ((k₁ : ℝ) * Real.pi / (2 * ((m : ℝ) + 1))) ≠ 0 := by
      have habs_pos : (0 : ℝ) < |(k₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk₁_ne)
      have hpos := Real.sin_pos_of_pos_of_lt_pi
        (x := |(k₁ : ℝ)| * Real.pi / (2 * ((m : ℝ) + 1))) (by positivity)
        ((div_lt_iff₀ (by positivity)).mpr (by
          nlinarith [Real.pi_pos,
            (by exact_mod_cast
              (by dsimp only [k₁]; rw [abs_lt]; omega : |k₁| < 2 * ((m : ℤ) + 1)) :
              |(k₁ : ℝ)| < 2 * ((m : ℝ) + 1))]))
      rcases lt_or_gt_of_ne hk₁_ne with hneg | hgt
      · rw [abs_of_neg (Int.cast_lt_zero.mpr hneg), neg_mul, neg_div, Real.sin_neg] at hpos
        linarith
      · rw [abs_of_pos (Int.cast_pos.mpr hgt)] at hpos; exact hpos.ne'
    have hS₁ := sum_cos_mul_angle_helper m k₁ hsin₁
    have heven_iff : Even k₁ ↔ Even k₂ := by
      rw [show k₂ = k₁ + 2 * ((y : ℤ) + 1) by dsimp only [k₁, k₂]; ring]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨r + ((y : ℤ) + 1), by linarith⟩,
        fun ⟨r, hr⟩ ↦ ⟨r - ((y : ℤ) + 1), by linarith⟩⟩
    simp only [hS₁, hS₂, heven_iff] at hsum2; linarith

private lemma sum_offDiag1D_sin (m : ℕ) (x i : Fin m) :
    ∑ j : Fin m, (if |(i : ℤ) - (j : ℤ)| = 1 then (1 : ℝ) else 0) *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      2 * Real.cos (((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
        Real.sin (((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
  set θ : ℝ := ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)
  have hleft :
      ∑ j : Fin m, (if (j : ℕ) + 1 = (i : ℕ) then Real.sin (((j : ℕ) + 1 : ℝ) * θ) else 0) =
        Real.sin ((i : ℝ) * θ) := by
    by_cases hi0 : (i : ℕ) = 0
    · rw [hi0, Nat.cast_zero, zero_mul, Real.sin_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · let j₀ : Fin m := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · have hj₀ : (j₀ : ℕ) + 1 = (i : ℕ) := by dsimp only [j₀]; omega
        simp only [hj₀, ↓reduceIte, (by exact_mod_cast hj₀ : ((j₀ : ℕ) + 1 : ℝ) = (i : ℝ))]
      · intro j _ hjne; simp [show (j : ℕ) + 1 ≠ (i : ℕ) from
          fun h ↦ hjne (Fin.ext (by dsimp only [j₀]; omega))]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  have hright :
      ∑ j : Fin m, (if (j : ℕ) = (i : ℕ) + 1 then Real.sin (((j : ℕ) + 1 : ℝ) * θ) else 0) =
        Real.sin (((i : ℝ) + 2) * θ) := by
    by_cases him : (i : ℕ) + 1 < m
    · let j₁ : Fin m := ⟨(i : ℕ) + 1, him⟩
      rw [Finset.sum_eq_single j₁]
      · simp only [j₁, ↓reduceIte]; congr 1; push_cast; ring
      · intro j _ hjne; simp [show (j : ℕ) ≠ (i : ℕ) + 1 from fun h ↦ hjne (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ j₁) h
    · have hm1 : (i : ℝ) + 2 = (m : ℝ) + 1 := by exact_mod_cast (by omega : (i : ℕ) + 2 = m + 1)
      rw [show ((i : ℝ) + 2) * θ = (((x : ℕ) + 1 : ℕ) : ℝ) * Real.pi by
            dsimp only [θ]; rw [hm1]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
            push_cast; ring,
        Real.sin_nat_mul_pi]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) ≠ (i : ℕ) + 1 by omega]
  have hsum_split :
      ∑ j : Fin m, (if |(i : ℤ) - (j : ℤ)| = 1 then (1 : ℝ) else 0) *
        Real.sin (((j : ℕ) + 1 : ℝ) * θ) =
      Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℝ) + 2) * θ) := by
    rw [← hleft, ← hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have habs_iff : |(i : ℤ) - (j : ℤ)| = 1 ↔ (j : ℕ) + 1 = (i : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 := by
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
    by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
      simp only [habs_iff, h1, h2, true_or, ↓reduceIte, one_mul, add_zero]
    · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
      · have ha : |(i : ℤ) - (j : ℤ)| = 1 := habs_iff.mpr (Or.inr h2)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), one_mul,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), zero_add]
      · simp only [habs_iff, h1, h2, or_self, ↓reduceIte, zero_mul, add_zero]
  have htrig : Real.sin ((i : ℝ) * θ) + Real.sin (((i : ℝ) + 2) * θ) =
      2 * Real.cos θ * Real.sin (((i : ℝ) + 1) * θ) := by
    rw [show (i : ℝ) * θ = ((i : ℝ) + 1) * θ - θ by ring,
      show ((i : ℝ) + 2) * θ = ((i : ℝ) + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]; ring
  simp_rw [show ∀ j : Fin m,
      ((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) = ((j : ℕ) + 1 : ℝ) * θ
    from fun j ↦ by dsimp only [θ]; ring]
  rw [hsum_split, htrig]

private lemma tridiagC_mulVec_sin (m : ℕ) (x i : Fin m) :
    ∑ j : Fin m, tridiagC m i j *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      (2 * Real.cos (((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) - 4) *
        Real.sin (((i : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
  have hsum : ∑ j : Fin m, tridiagC m i j *
      Real.sin (((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) =
      (∑ j : Fin m, (if i = j then (-4 : ℝ) else 0) *
        Real.sin (((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) +
      (∑ j : Fin m, (if |(i : ℤ) - (j : ℤ)| = 1 then (1 : ℝ) else 0) *
        Real.sin (((j : ℕ) + 1 : ℝ) * ((x : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [tridiagC_apply]; by_cases h : i = j <;> simp [h]
  rw [hsum, sum_offDiag1D_sin, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [Ne.symm hji]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Eigenpair identity $\mat{A} \vec{v}(p) = \lambda(p) \vec{v}(p)$ for the 2D diffusion matrix
(`sections/results.tex:58-59`). -/
theorem diffusionMatrix_mulVec_rawEigenvec (m : ℕ) (μ : ℝ) (p : Fin m × Fin m) :
    (diffusionMatrix m μ).mulVec (rawDiffusionEigenvec m p) =
      diffusionEigenval m μ p • rawDiffusionEigenvec m p := by
  ext q
  simp only [Matrix.mulVec, dotProduct, diffusionMatrix_apply, Pi.smul_apply, smul_eq_mul,
    diffusionEigenval_def]
  simp_rw [mul_assoc]; rw [← Finset.mul_sum]
  have hL : ∑ r : Fin m × Fin m, discreteLaplacian2D m q r * rawDiffusionEigenvec m p r =
      (2 * Real.cos (((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) +
        2 * Real.cos (((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) - 4) *
        rawDiffusionEigenvec m p q := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ r1 r2 : Fin m,
        discreteLaplacian2D m q (r1, r2) * rawDiffusionEigenvec m p (r1, r2) =
        (if q.1 = r1 then tridiagC m q.2 r2 * rawDiffusionEigenvec m p (r1, r2) else 0) +
        (if |(q.1 : ℤ) - (r1 : ℤ)| = 1 ∧ q.2 = r2 then rawDiffusionEigenvec m p (r1, r2) else 0)
      from fun r1 r2 ↦ by rw [discreteLaplacian2D_apply]; by_cases h1 : q.1 = r1 <;> simp [h1],
      Finset.sum_add_distrib]
    have hpart1 : ∑ r1 : Fin m, ∑ r2 : Fin m,
        (if q.1 = r1 then tridiagC m q.2 r2 * rawDiffusionEigenvec m p (r1, r2) else 0) =
        (2 * Real.cos (((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) - 4) *
          rawDiffusionEigenvec m p q := by
      rw [Finset.sum_eq_single q.1]
      · simp only [↓reduceIte, rawDiffusionEigenvec_def]
        rw [show ∑ r2 : Fin m, tridiagC m q.2 r2 *
            (Real.sin (((q.1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
              Real.sin (((r2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) =
            Real.sin (((q.1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
              ∑ r2 : Fin m, tridiagC m q.2 r2 *
                Real.sin (((r2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          tridiagC_mulVec_sin]; ring
      · intro r1 _ hr1; simp [Ne.symm hr1]
      · exact fun h ↦ absurd (Finset.mem_univ q.1) h
    have hpart2 : ∑ r1 : Fin m, ∑ r2 : Fin m,
        (if |(q.1 : ℤ) - (r1 : ℤ)| = 1 ∧ q.2 = r2 then rawDiffusionEigenvec m p (r1, r2) else 0) =
        2 * Real.cos (((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
          rawDiffusionEigenvec m p q := by
      simp_rw [show ∀ r1 : Fin m, ∑ r2 : Fin m,
          (if |(q.1 : ℤ) - (r1 : ℤ)| = 1 ∧ q.2 = r2 then rawDiffusionEigenvec m p (r1, r2) else 0) =
          ((if |(q.1 : ℤ) - (r1 : ℤ)| = 1 then (1 : ℝ) else 0) *
            Real.sin (((r1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) *
            Real.sin (((q.2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) from
        fun r1 ↦ by
          rw [Finset.sum_eq_single q.2]
          · simp only [and_true, rawDiffusionEigenvec_def]; split_ifs <;> ring
          · intro r2 _ hr2; simp [Ne.symm hr2]
          · exact fun h ↦ absurd (Finset.mem_univ q.2) h, ← Finset.sum_mul]
      rw [sum_offDiag1D_sin, rawDiffusionEigenvec_def]; ring
    rw [hpart1, hpart2]; ring
  rw [hL]

/-- Column orthonormality $\mat{V}^\intercal \mat{V} = \mat{I}$ of the normalized eigenvector
matrix (`sections/results.tex:59, 65`). -/
theorem unitEigenvecMatrix_transpose_mul_self (m : ℕ) :
    (unitEigenvecMatrix m)ᵀ * unitEigenvecMatrix m = 1 := by
  ext p r
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ q1 q2 : Fin m,
      (unitEigenvecMatrix m)ᵀ p (q1, q2) * unitEigenvecMatrix m (q1, q2) r =
      (4 / ((m : ℝ) + 1) ^ 2) *
        ((Real.sin (((q1 : ℕ) + 1 : ℝ) * ((p.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
          Real.sin (((q1 : ℕ) + 1 : ℝ) * ((r.1 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1))) *
        (Real.sin (((q2 : ℕ) + 1 : ℝ) * ((p.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) *
          Real.sin (((q2 : ℕ) + 1 : ℝ) * ((r.2 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)))) := by
    intro q1 q2
    simp only [Matrix.transpose_apply, unitEigenvecMatrix_apply, rawDiffusionEigenvec_def]
    field_simp [hm_ne]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_sin_mul_sin_orthogonal]
  by_cases h1 : p.1 = r.1 <;> by_cases h2 : p.2 = r.2
  · simp only [Prod.ext h1 h2, ↓reduceIte]; field_simp [hm_ne]; norm_num
  · simp [h1, h2, show p ≠ r from fun h ↦ h2 (congrArg Prod.snd h)]
  · simp [h1, h2, show p ≠ r from fun h ↦ h1 (congrArg Prod.fst h)]
  · simp [h1, h2, show p ≠ r from fun h ↦ h1 (congrArg Prod.fst h)]

/-- Symmetry $\mat{V}^\intercal = \mat{V}$ of the normalized eigenvector matrix. -/
theorem unitEigenvecMatrix_isSymm (m : ℕ) : (unitEigenvecMatrix m).IsSymm := by
  ext q p
  simp only [Matrix.transpose_apply, unitEigenvecMatrix_apply, rawDiffusionEigenvec_symm]

/-- Row orthonormality $\mat{V} \mat{V}^\intercal = \mat{I}$ of the normalized eigenvector matrix
(`sections/results.tex:59, 65`). -/
theorem unitEigenvecMatrix_mul_transpose_self (m : ℕ) :
    unitEigenvecMatrix m * (unitEigenvecMatrix m)ᵀ = 1 := by
  simpa only [(unitEigenvecMatrix_isSymm m).eq] using unitEigenvecMatrix_transpose_mul_self m

/-- Spectral diagonalization $\mat{V}^\intercal \mat{A} \mat{V} = \mathrm{diag}(\lambda)$ of the
2D diffusion matrix (`sections/results.tex:58-65, 159`). -/
theorem unitEigenvecMatrix_transpose_mul_diffusionMatrix_mul (m : ℕ) (μ : ℝ) :
    (unitEigenvecMatrix m)ᵀ * diffusionMatrix m μ * unitEigenvecMatrix m =
      Matrix.diagonal (diffusionEigenval m μ) := by
  have hAV : diffusionMatrix m μ * unitEigenvecMatrix m =
      unitEigenvecMatrix m * Matrix.diagonal (diffusionEigenval m μ) := by
    ext q p
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hmul : ∑ r : Fin m × Fin m, diffusionMatrix m μ q r * unitEigenvecMatrix m r p =
        (2 / ((m : ℝ) + 1)) * ((diffusionMatrix m μ).mulVec (rawDiffusionEigenvec m p) q) := by
      simp only [Matrix.mulVec, dotProduct, unitEigenvecMatrix_apply]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, diffusionMatrix_mulVec_rawEigenvec, Pi.smul_apply, smul_eq_mul,
      unitEigenvecMatrix_apply]; ring
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, unitEigenvecMatrix_transpose_mul_self,
    Matrix.one_mul]

private lemma mittagLefflerOne_diffusionMatrix_eq_spectral {α : ℝ} (hα : 0 < α) (m : ℕ) (μ t : ℝ) :
    NormedSpace.mittagLefflerOne α (t ^ α • diffusionMatrix m μ) =
      unitEigenvecMatrix m *
        Matrix.diagonal (fun p ↦ Real.mittagLefflerOne α (diffusionEigenval m μ p * t ^ α)) *
        (unitEigenvecMatrix m)ᵀ :=
  Matrix.mittagLefflerOne_smul_eq_conj_diagonal
    (P := ⟨unitEigenvecMatrix m, (unitEigenvecMatrix m)ᵀ,
      unitEigenvecMatrix_mul_transpose_self m, unitEigenvecMatrix_transpose_mul_self m⟩)
    (unitEigenvecMatrix_transpose_mul_diffusionMatrix_mul m μ) hα (t ^ α)

/-- Exact spectral Mittag-Leffler solution
$\hat{u}(t) = \mat{V} E_\alpha(\mat{D} t^\alpha) \mat{V}^\intercal \hat{u}_0$ for the 2D
time-fractional diffusion problem (`\label{eq:poisson_analytic_solution}`,
`sections/results.tex:65`). -/
theorem fractionalRateSolution_diffusionMatrix_eq_spectral {α : ℝ} (hα : 0 < α) (m : ℕ) (μ : ℝ)
    (u₀ : Fin m × Fin m → ℝ) (t : ℝ) :
    fractionalRateSolution α (diffusionMatrix m μ) u₀ t =
      (unitEigenvecMatrix m *
        Matrix.diagonal (fun p ↦ Real.mittagLefflerOne α (diffusionEigenval m μ p * t ^ α)) *
        (unitEigenvecMatrix m)ᵀ).mulVec u₀ := by
  rw [fractionalRateSolution_def, mittagLefflerOne_diffusionMatrix_eq_spectral hα]

/-- Scaling discrepancy for the unnormalized eigenvector matrix from `sections/results.tex:59`:
$\mat{V}_{\mathrm{raw}} E_\alpha(\mat{D} t^\alpha) \mat{V}_{\mathrm{raw}}^\intercal =
\frac{(m + 1)^2}{4} E_\alpha(\mat{A} t^\alpha)$. -/
theorem rawEigenvecMatrix_spectral_eq_smul {α : ℝ} (hα : 0 < α) (m : ℕ) (μ : ℝ) (t : ℝ) :
    rawEigenvecMatrix m *
      Matrix.diagonal (fun p ↦ Real.mittagLefflerOne α (diffusionEigenval m μ p * t ^ α)) *
      (rawEigenvecMatrix m)ᵀ =
      (((m : ℝ) + 1) ^ 2 / 4) • NormedSpace.mittagLefflerOne α (t ^ α • diffusionMatrix m μ) := by
  have hraw : rawEigenvecMatrix m = (((m : ℝ) + 1) / 2) • unitEigenvecMatrix m := by
    ext q p
    simp only [rawEigenvecMatrix_apply, Matrix.smul_apply, unitEigenvecMatrix_apply, smul_eq_mul]
    field_simp [(by positivity : ((m : ℝ) + 1) ≠ 0)]
  rw [mittagLefflerOne_diffusionMatrix_eq_spectral hα, hraw, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

private lemma cos_grid_angle_antitone {m a b : ℕ} (hab : a ≤ b) (hb : b ≤ m + 1) :
    Real.cos ((b : ℝ) * Real.pi / ((m : ℝ) + 1)) ≤
      Real.cos ((a : ℝ) * Real.pi / ((m : ℝ) + 1)) := by
  have hle : (a : ℝ) * Real.pi / ((m : ℝ) + 1) ≤ (b : ℝ) * Real.pi / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) Real.pi_pos.le)
      (by positivity)
  have hpi : (b : ℝ) * Real.pi / ((m : ℝ) + 1) ≤ Real.pi :=
    (div_le_iff₀ (by positivity)).mpr
      (by nlinarith [Real.pi_pos, (by exact_mod_cast hb : (b : ℝ) ≤ (m : ℝ) + 1)])
  exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hle.trans hpi⟩ ⟨by positivity, hpi⟩ hle

/-- Every eigenvalue of $\mat{A}$ is strictly negative when $m \ge 1$ and $\mu \ne 0$
(`sections/results.tex:58, 69`). -/
theorem diffusionEigenval_neg {m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) (p : Fin m × Fin m) :
    diffusionEigenval m μ p < 0 := by
  rw [diffusionEigenval_def]
  have hscale : 0 < (m : ℝ) ^ 2 / (4 * μ ^ 2) :=
    div_pos (sq_pos_of_pos (Nat.cast_pos.mpr hm)) (by positivity)
  have hcos_lt : ∀ i : Fin m,
      Real.cos (((i : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1)) < 1 := fun i ↦ by
    have hpos : 0 < ((i : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) := by positivity
    have hlt : ((i : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) < Real.pi :=
      (div_lt_iff₀ (by positivity)).mpr
        (by nlinarith [Real.pi_pos,
          (by exact_mod_cast Nat.add_lt_add_right i.isLt 1 : ((i : ℕ) + 1 : ℝ) < (m : ℝ) + 1)])
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hlt.le⟩ hpos
  exact mul_neg_of_pos_of_neg hscale (by linarith [hcos_lt p.1, hcos_lt p.2])

/-- Discrepancy witness for the unnormalized eigenvectors from `sections/results.tex:59, 65` at
$m = 2$ and every $0 < \alpha \le 1$, $\mu \ne 0$, and $t > 0$: the unnormalized formula yields
$\frac{9}{4} E_\alpha(\mat{A} t^\alpha) \ne E_\alpha(\mat{A} t^\alpha)$ since every eigenvalue
$E_\alpha(\lambda(p) t^\alpha)$ is strictly positive. -/
theorem rawEigenvecMatrix_spectral_ne_two {α μ t : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) (hμ : μ ≠ 0)
    (ht : 0 < t) :
    rawEigenvecMatrix 2 *
      Matrix.diagonal (fun p ↦ Real.mittagLefflerOne α (diffusionEigenval 2 μ p * t ^ α)) *
      (rawEigenvecMatrix 2)ᵀ ≠
      NormedSpace.mittagLefflerOne α (t ^ α • diffusionMatrix 2 μ) := by
  rw [rawEigenvecMatrix_spectral_eq_smul hα.1 2 μ t]
  intro h
  have hconj := congrArg
    (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ↦
      (unitEigenvecMatrix 2)ᵀ * M * unitEigenvecMatrix 2) h
  have hdiag : (unitEigenvecMatrix 2)ᵀ *
      NormedSpace.mittagLefflerOne α (t ^ α • diffusionMatrix 2 μ) *
      unitEigenvecMatrix 2 =
      Matrix.diagonal (fun p ↦ Real.mittagLefflerOne α (diffusionEigenval 2 μ p * t ^ α)) := by
    rw [mittagLefflerOne_diffusionMatrix_eq_spectral hα.1 2 μ t, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, unitEigenvecMatrix_transpose_mul_self, Matrix.one_mul,
      Matrix.mul_assoc, unitEigenvecMatrix_transpose_mul_self, Matrix.mul_one]
  rw [Matrix.mul_smul, Matrix.smul_mul, hdiag] at hconj
  have h00 := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ ↦ M (0, 0) (0, 0)) hconj
  simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul] at h00
  have hlam : diffusionEigenval 2 μ (0, 0) * t ^ α ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (diffusionEigenval_neg (by decide : 0 < 2) hμ (0, 0)).le
      (Real.rpow_pos_of_pos ht α).le
  have hpos : 0 < Real.mittagLefflerOne α (diffusionEigenval 2 μ (0, 0) * t ^ α) := by
    rw [Real.mittagLefflerOne_def, ← neg_neg (diffusionEigenval 2 μ (0, 0) * t ^ α)]
    exact Real.mittagLeffler_neg_pos hα.1 hα.2 hα.2 (neg_nonneg.mpr hlam)
  norm_num at h00
  linarith

/-- The most negative eigenvalue of $\mat{A}$ is attained at $p = (m - 1, m - 1)$
(`sections/results.tex:58, 69`). -/
theorem diffusionEigenval_min_le {m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) (p : Fin m × Fin m) :
    diffusionEigenval m μ (⟨m - 1, Nat.sub_lt hm one_pos⟩, ⟨m - 1, Nat.sub_lt hm one_pos⟩) ≤
      diffusionEigenval m μ p := by
  rw [diffusionEigenval_def, diffusionEigenval_def]
  have h1 := cos_grid_angle_antitone (m := m) (a := (p.1 : ℕ) + 1) (b := m - 1 + 1) (by omega)
    (by omega)
  have h2 := cos_grid_angle_antitone (m := m) (a := (p.2 : ℕ) + 1) (b := m - 1 + 1) (by omega)
    (by omega)
  push_cast at h1 h2; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The least negative eigenvalue of $\mat{A}$ is attained at $p = (0, 0)$
(`sections/results.tex:58, 69`). -/
theorem diffusionEigenval_le_max {m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) (p : Fin m × Fin m) :
    diffusionEigenval m μ p ≤ diffusionEigenval m μ (⟨0, hm⟩, ⟨0, hm⟩) := by
  rw [diffusionEigenval_def, diffusionEigenval_def]
  have h1 := cos_grid_angle_antitone (m := m) (a := 0 + 1) (b := (p.1 : ℕ) + 1) (by omega)
    (by omega)
  have h2 := cos_grid_angle_antitone (m := m) (a := 0 + 1) (b := (p.2 : ℕ) + 1) (by omega)
    (by omega)
  push_cast at h1 h2; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Stiffness ratio $r = \lambda_{\mathrm{most\ neg}} / \lambda_{\mathrm{least\ neg}}$ of the 2D
diffusion matrix (`sections/results.tex:69`). -/
noncomputable def stiffnessRatio (m : ℕ) (μ : ℝ) : ℝ :=
  if h : 0 < m then
    diffusionEigenval m μ (⟨m - 1, Nat.sub_lt h one_pos⟩, ⟨m - 1, Nat.sub_lt h one_pos⟩) /
      diffusionEigenval m μ (⟨0, h⟩, ⟨0, h⟩)
  else 0

lemma stiffnessRatio_def (m : ℕ) (μ : ℝ) :
    stiffnessRatio m μ =
      if h : 0 < m then
        diffusionEigenval m μ (⟨m - 1, Nat.sub_lt h one_pos⟩, ⟨m - 1, Nat.sub_lt h one_pos⟩) /
          diffusionEigenval m μ (⟨0, h⟩, ⟨0, h⟩)
      else 0 := by rfl

/-- Exact trigonometric formula $r = \cot^2\!\left(\frac{\pi}{2(m + 1)}\right)$ for the stiffness
ratio (`sections/results.tex:69`). -/
theorem stiffnessRatio_eq_cot_sq {m : ℕ} {μ : ℝ} (hm : 0 < m) (hμ : μ ≠ 0) :
    stiffnessRatio m μ =
      (Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) ^ 2 := by
  rw [stiffnessRatio_def]; simp only [hm, ↓reduceDIte, diffusionEigenval_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [mul_div_mul_left _ _ (by positivity : ((m : ℝ) ^ 2 / (4 * μ ^ 2)) ≠ 0)]
  set θ : ℝ := Real.pi / ((m : ℝ) + 1)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have htop_arg : (((m - 1 : ℕ) : ℝ) + 1) * Real.pi / ((m : ℝ) + 1) = Real.pi - θ := by
    rw [(by exact_mod_cast Nat.sub_add_cancel hm : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ))]
    dsimp only [θ]; field_simp [hm1_ne]; ring
  have hhalf : θ = 2 * (Real.pi / (2 * ((m : ℝ) + 1))) := by dsimp only [θ]; field_simp [hm1_ne]
  rw [htop_arg, show ((0 : ℕ) + 1 : ℝ) * Real.pi / ((m : ℝ) + 1) = θ by dsimp only [θ]; simp,
    Real.cos_pi_sub,
    show 2 * -Real.cos θ + 2 * -Real.cos θ - 4 =
      -8 * Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 by rw [hhalf, Real.cos_two_mul]; ring,
    show 2 * Real.cos θ + 2 * Real.cos θ - 4 =
      -8 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 by
      rw [hhalf, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * ((m : ℝ) + 1)))],
    mul_div_mul_left _ _ (by norm_num : (-8 : ℝ) ≠ 0), div_pow]

/-- Asymptotic stiffness ratio $r \sim 4 m^2 / \pi^2$ as $m \to \infty$
(`sections/results.tex:69`). -/
theorem tendsto_stiffnessRatio_div_asymptotic {μ : ℝ} (hμ : μ ≠ 0) :
    Tendsto (fun m : ℕ ↦ stiffnessRatio m μ / (4 * (m : ℝ) ^ 2 / Real.pi ^ 2)) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun m ↦ Real.pi / (2 * ((m : ℝ) + 1))
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m ↦ by dsimp only [a]; positivity
  have hcos : Tendsto (fun m : ℕ ↦ Real.cos (a m)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using
      (Real.continuous_cos.tendsto 0).comp ha_tendsto
  have hdiv_sin : Tendsto (fun m : ℕ ↦ a m / Real.sin (a m)) atTop (𝓝 1) := by
    have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      simpa only [Real.cos_zero, Real.sin_zero, zero_add, sub_zero, smul_eq_mul,
        inv_mul_eq_div] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hsin_div : Tendsto (fun m : ℕ ↦ Real.sin (a m) / a m) atTop (𝓝 1) := by
      simpa only [Function.comp_def] using hslope.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
          (Eventually.of_forall fun m ↦ (ha_pos m).ne'))
    simpa only [inv_div, inv_one] using hsin_div.inv₀ one_ne_zero
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
  have hprod : Tendsto (fun m : ℕ ↦
      (Real.cos (a m)) ^ 2 * (a m / Real.sin (a m)) ^ 2 * (((m : ℝ) + 1) / (m : ℝ)) ^ 2)
      atTop (𝓝 1) := by
    simpa only [one_pow, mul_one] using ((hcos.pow 2).mul (hdiv_sin.pow 2)).mul (hratio.pow 2)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [stiffnessRatio_eq_cot_sq (by omega : 0 < m) hμ]
  have ha_lt_pi : a m < Real.pi := by
    dsimp only [a]; rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ (m : ℝ))]
  have hsin_ne : Real.sin (a m) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (ha_pos m) ha_lt_pi).ne'
  dsimp only [a]
  field_simp [(Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0),
    (by positivity : (m : ℝ) + 1 ≠ 0), Real.pi_ne_zero, hsin_ne]
  ring

end DiscreteLaplacian2D

end Papers.arxiv_2303_15458
