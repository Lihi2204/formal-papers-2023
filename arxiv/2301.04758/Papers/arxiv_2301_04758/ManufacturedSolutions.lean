module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2301_04758.SphericalMoments

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Manufactured Solutions and Dirichlet Laplacian Eigenmodes

This module formalizes the Method of Manufactured Solutions (MMS) angular moments and linearly
anisotropic diffusion collapse, the repaired MMS positivity bound and off-diagonal second moment,
and the exact Dirichlet Laplacian eigenfunctions on $[0, 1]^2$ from Samuel Olivier and Terry S.
Haut, *High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* **MMS closures & discrepancy witnesses**: `Papers.arxiv_2301_04758.mmsPsi`,
  `Papers.arxiv_2301_04758.mmsSecondMoment`, `Papers.arxiv_2301_04758.sphereIntegral_mmsPsi`,
  `Papers.arxiv_2301_04758.sphereIntegral_coord_mul_mmsPsi`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_zero`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_one_one`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_one_zero`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one_of_isSymm`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one_ne_one_fifteenth`,
  `Papers.arxiv_2301_04758.mmsEddington_linearAnisotropic_eq_one_third`,
  `Papers.arxiv_2301_04758.mmsBoundaryFactor_linearAnisotropic_eq_half`,
  `Papers.arxiv_2301_04758.mmsWave`, `Papers.arxiv_2301_04758.mmsAlphaDelta`,
  `Papers.arxiv_2301_04758.mmsAlpha`, `Papers.arxiv_2301_04758.mmsBeta`,
  `Papers.arxiv_2301_04758.mmsTheta`, `Papers.arxiv_2301_04758.isSymm_mmsTheta`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_mmsTheta_ne_one_fifteenth_at_witness`,
  `Papers.arxiv_2301_04758.mmsPsi_paper_neg_at_witness`,
  `Papers.arxiv_2301_04758.mmsPsi_pos_of_delta_gt`
* **Dirichlet Laplacian eigenfunctions on $[0, 1]^2$**:
  `Papers.arxiv_2301_04758.dirichletEigenfun`,
  `Papers.arxiv_2301_04758.dirichletEigenfun_zero_left`,
  `Papers.arxiv_2301_04758.dirichletEigenfun_one_left`,
  `Papers.arxiv_2301_04758.dirichletEigenfun_zero_right`,
  `Papers.arxiv_2301_04758.dirichletEigenfun_one_right`,
  `Papers.arxiv_2301_04758.neg_laplacian_dirichletEigenfun`,
  `Papers.arxiv_2301_04758.neg_laplacian_dirichletEigenfun_two_two`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 7.1 (–, lines 1120–1159, 1209):
    `mmsPsi`, `mmsSecondMoment`, `mmsEddington_linearAnisotropic_eq_one_third`,
    `mmsBoundaryFactor_linearAnisotropic_eq_half`, `mmsAlpha`, `mmsBeta`, `mmsTheta`.
  * Section 7.5 (, lines 1448–1464):
    `dirichletEigenfun`, boundary vanishing on $\partial([0, 1]^2)$, and eigenvalue
    $\pi^2(k_x^2 + k_y^2)$ including $(k_x, k_y) = (2, 2)$ with eigenvalue $8\pi^2$.

## Formalization Notes

* **Off-diagonal MMS second moment (Section 7.1, `doc.tex` line 1155, `arXiv:2301.04758`)**: The
  quadratic cross term evaluates to $(\Omega_1 \Omega_2)(\Theta_{12} + \Theta_{21})$, whose
  spherical integral against $\Omega_1 \Omega_2$ is $\frac{1}{15}(\Theta_{12} + \Theta_{21})$
  rather than $\frac{1}{15}\Theta_{12}$ (giving $\frac{2}{15}\Theta_{12}$ for symmetric
  $\mathbf{\Theta}$). Formalized in `mmsSecondMoment_zero_one`,
  `mmsSecondMoment_zero_one_of_isSymm`, `mmsSecondMoment_zero_one_ne_one_fifteenth`, and
  `mmsSecondMoment_mmsTheta_ne_one_fifteenth_at_witness`.
* **Positivity threshold for $\delta$ in the MMS angular flux (Section 7.1, `doc.tex` line 1144,
  `arXiv:2301.04758`)**: With $\delta = 5/4$, $\zeta = 1/10$, and $\omega = 1/20$, at
  $\mathbf{x} = (9/40, 31/40) \in [0, 1]^2$ and
  $\hat{\Omega} = (\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2}, 0) \in \mathbb{S}^2$,
  $\psi(\mathbf{x}, \hat{\Omega}) < 0$ (`mmsPsi_paper_neg_at_witness`). Taking
  $\delta > \sqrt{2} + \frac{3}{2}$ guarantees $\psi(\mathbf{x}, \hat{\Omega}) > 0$ globally on
  $[0, 1]^2 \times \mathbb{S}^2$ (`mmsPsi_pos_of_delta_gt`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_04758

/-! ### 1. Manufactured Angular Flux, Moments, Diffusion Limit, and Positivity -/

section ManufacturedSolutions

/-- Quadratic manufactured angular flux:
$\psi(\hat{\Omega}) = \frac{1}{4\pi}[\alpha + (\Omega_0 \beta_0 + \Omega_1 \beta_1) +
(\Omega_0^2 \Theta_{00} + \Omega_0 \Omega_1 \Theta_{01} + \Omega_1 \Omega_0 \Theta_{10} +
\Omega_1^2 \Theta_{11})]$. -/
noncomputable def mmsPsi (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Fin 3 → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ *
    (α + (Ω 0 * β 0 + Ω 1 * β 1) +
      (Ω 0 * Ω 0 * Θ 0 0 + Ω 0 * Ω 1 * Θ 0 1 + Ω 1 * Ω 0 * Θ 1 0 + Ω 1 * Ω 1 * Θ 1 1))

/-- Definitional unfolding of `mmsPsi`. -/
theorem mmsPsi_def (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) (Ω : Fin 3 → ℝ) :
    mmsPsi α β Θ Ω = (4 * Real.pi)⁻¹ * (α + (Ω 0 * β 0 + Ω 1 * β 1) +
      (Ω 0 * Ω 0 * Θ 0 0 + Ω 0 * Ω 1 * Θ 0 1 + Ω 1 * Ω 0 * Θ 1 0 + Ω 1 * Ω 1 * Θ 1 1)) := rfl

/-- Second angular moment tensor $\mathbf{P} \in \mathbb{R}^{2 \times 2}$ of the MMS angular flux:
$P_{ij} = \int_{\mathbb{S}^2} \Omega_i \Omega_j \psi(\hat{\Omega})\,\mathrm{d}\Omega$. -/
noncomputable def mmsSecondMoment (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ sphereIntegral (fun Ω ↦ Ω i.castSucc * Ω j.castSucc * mmsPsi α β Θ Ω)

/-- Definitional unfolding of `mmsSecondMoment`. -/
theorem mmsSecondMoment_def (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    mmsSecondMoment α β Θ =
      Matrix.of fun i j ↦ sphereIntegral (fun Ω ↦ Ω i.castSucc * Ω j.castSucc * mmsPsi α β Θ Ω) :=
  rfl

/-- Entrywise evaluation of `mmsSecondMoment`. -/
@[simp] theorem mmsSecondMoment_apply (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    mmsSecondMoment α β Θ i j =
      sphereIntegral (fun Ω ↦ Ω i.castSucc * Ω j.castSucc * mmsPsi α β Θ Ω) := rfl

private lemma sphereIntegral_mmsPsi_weighted (α : ℝ) (β : Fin 2 → ℝ)
    (Θ : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℕ) :
    sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ q * mmsPsi α β Θ Ω) =
      (4 * Real.pi)⁻¹ *
        (α * sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ q) +
         β 0 * sphereIntegral (fun Ω ↦ (Ω 0) ^ (p + 1) * (Ω 1) ^ q) +
         β 1 * sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ (q + 1)) +
         Θ 0 0 * sphereIntegral (fun Ω ↦ (Ω 0) ^ (p + 2) * (Ω 1) ^ q) +
         (Θ 0 1 + Θ 1 0) * sphereIntegral (fun Ω ↦ (Ω 0) ^ (p + 1) * (Ω 1) ^ (q + 1)) +
         Θ 1 1 * sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ (q + 2))) := by
  let c : Fin 6 → ℝ := ![α, β 0, β 1, Θ 0 0, Θ 0 1 + Θ 1 0, Θ 1 1]
  let a : Fin 6 → ℕ := ![p, p + 1, p, p + 2, p + 1, p]
  let b : Fin 6 → ℕ := ![q, q, q + 1, q, q + 1, q + 2]
  have hcm : ∀ (r : ℝ) (f : (Fin 3 → ℝ) → ℝ),
      sphereIntegral (fun Ω ↦ r * f Ω) = r * sphereIntegral f := fun r f ↦ by
    rw [sphereIntegral_def, sphereIntegral_def]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hexp : (fun Ω : Fin 3 → ℝ ↦ (Ω 0) ^ p * (Ω 1) ^ q * mmsPsi α β Θ Ω) =
      fun Ω ↦ (4 * Real.pi)⁻¹ * ∑ k : Fin 6, c k * ((Ω 0) ^ a k * (Ω 1) ^ b k) := by
    ext Ω; simp only [mmsPsi_def, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, c, a, b, pow_add, pow_one, sq]; ring
  rw [hexp, hcm, sphereIntegral_sum_mono]
  simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c, a, b,
    add_assoc]

private lemma sphereIntegral_mono_val (p q : ℕ) :
    (p = 0 ∧ q = 0 → sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ q) = 4 * Real.pi) ∧
    ((p = 2 ∧ q = 0 ∨ p = 0 ∧ q = 2) →
      sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ q) = (4 * Real.pi) / 3) ∧
    ((p = 4 ∧ q = 0 ∨ p = 0 ∧ q = 4) →
      sphereIntegral (fun Ω ↦ (Ω 0) ^ p * (Ω 1) ^ q) = (4 * Real.pi) / 5) := by
  refine ⟨fun ⟨hp, hq⟩ ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst hp hq; simpa using sphereIntegral_const_one
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [simpa [sq] using sphereIntegral_mul_coord 0 0; simpa [sq] using sphereIntegral_mul_coord 1 1]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [simpa using sphereIntegral_coord_zero_pow_four;
       simpa using sphereIntegral_coord_one_pow_four]

/-- Exact zeroth angular moment (scalar flux) of the MMS angular flux:
$\int_{\mathbb{S}^2} \psi(\hat{\Omega})\,\mathrm{d}\Omega = \alpha + \frac{1}{3}\mathrm{tr}
\mathbf{\Theta}$. -/
theorem sphereIntegral_mmsPsi (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    sphereIntegral (mmsPsi α β Θ) = α + (1 / 3 : ℝ) * Θ.trace := by
  rw [show mmsPsi α β Θ = fun Ω ↦ (Ω 0) ^ 0 * (Ω 1) ^ 0 * mmsPsi α β Θ Ω by ext Ω; ring,
    sphereIntegral_mmsPsi_weighted, (sphereIntegral_mono_val 0 0).1 ⟨rfl, rfl⟩,
    sphereIntegral_mono_odd_left 0 0, sphereIntegral_mono_odd_right 0 0,
    (sphereIntegral_mono_val 2 0).2.1 (Or.inl ⟨rfl, rfl⟩),
    sphereIntegral_mono_odd_right 1 0, (sphereIntegral_mono_val 0 2).2.1 (Or.inr ⟨rfl, rfl⟩)]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

/-- Exact first angular moment (current) of the MMS angular flux:
$\int_{\mathbb{S}^2} \Omega_i \psi(\hat{\Omega})\,\mathrm{d}\Omega = \frac{1}{3}\beta_i$. -/
theorem sphereIntegral_coord_mul_mmsPsi (α : ℝ) (β : Fin 2 → ℝ)
    (Θ : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    sphereIntegral (fun Ω ↦ Ω i.castSucc * mmsPsi α β Θ Ω) = (1 / 3 : ℝ) * β i := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  fin_cases i
  · change sphereIntegral (fun Ω ↦ Ω 0 * mmsPsi α β Θ Ω) = (1 / 3 : ℝ) * β 0
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * mmsPsi α β Θ Ω) =
      fun Ω ↦ (Ω 0) ^ 1 * (Ω 1) ^ 0 * mmsPsi α β Θ Ω by ext Ω; ring,
      sphereIntegral_mmsPsi_weighted,
      sphereIntegral_mono_odd_left 0 0,
      (sphereIntegral_mono_val 2 0).2.1 (Or.inl ⟨rfl, rfl⟩),
      sphereIntegral_mono_odd_right 1 0,
      sphereIntegral_mono_odd_left 1 0,
      sphereIntegral_mono_odd_right 2 0,
      sphereIntegral_mono_odd_left 0 2]
    field_simp [hpi]; ring
  · change sphereIntegral (fun Ω ↦ Ω 1 * mmsPsi α β Θ Ω) = (1 / 3 : ℝ) * β 1
    rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 1 * mmsPsi α β Θ Ω) =
      fun Ω ↦ (Ω 0) ^ 0 * (Ω 1) ^ 1 * mmsPsi α β Θ Ω by ext Ω; ring,
      sphereIntegral_mmsPsi_weighted,
      sphereIntegral_mono_odd_right 0 0,
      sphereIntegral_mono_odd_right 1 0,
      (sphereIntegral_mono_val 0 2).2.1 (Or.inr ⟨rfl, rfl⟩),
      sphereIntegral_mono_odd_right 2 0,
      sphereIntegral_mono_odd_left 0 2,
      sphereIntegral_mono_odd_right 0 1]
    field_simp [hpi]; ring

/-- Exact $(0, 0)$ entry of the MMS second angular moment tensor:
$P_{00} = \frac{\alpha}{3} + \frac{1}{15}(3\Theta_{00} + \Theta_{11})$. -/
theorem mmsSecondMoment_zero_zero (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    mmsSecondMoment α β Θ 0 0 = α / 3 + (1 / 15 : ℝ) * (3 * Θ 0 0 + Θ 1 1) := by
  rw [mmsSecondMoment_apply]; change sphereIntegral (fun Ω ↦ Ω 0 * Ω 0 * mmsPsi α β Θ Ω) = _
  rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * Ω 0 * mmsPsi α β Θ Ω) =
    fun Ω ↦ (Ω 0) ^ 2 * (Ω 1) ^ 0 * mmsPsi α β Θ Ω by ext Ω; ring,
    sphereIntegral_mmsPsi_weighted, (sphereIntegral_mono_val 2 0).2.1 (Or.inl ⟨rfl, rfl⟩),
    sphereIntegral_mono_odd_left 1 0,
    sphereIntegral_mono_odd_right 2 0,
    (sphereIntegral_mono_val 4 0).2.2 (Or.inl ⟨rfl, rfl⟩),
    sphereIntegral_mono_odd_right 3 0,
    sphereIntegral_coord_zero_sq_mul_coord_one_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

/-- Exact $(1, 1)$ entry of the MMS second angular moment tensor:
$P_{11} = \frac{\alpha}{3} + \frac{1}{15}(\Theta_{00} + 3\Theta_{11})$. -/
theorem mmsSecondMoment_one_one (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    mmsSecondMoment α β Θ 1 1 = α / 3 + (1 / 15 : ℝ) * (Θ 0 0 + 3 * Θ 1 1) := by
  rw [mmsSecondMoment_apply]; change sphereIntegral (fun Ω ↦ Ω 1 * Ω 1 * mmsPsi α β Θ Ω) = _
  rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 1 * Ω 1 * mmsPsi α β Θ Ω) =
    fun Ω ↦ (Ω 0) ^ 0 * (Ω 1) ^ 2 * mmsPsi α β Θ Ω by ext Ω; ring,
    sphereIntegral_mmsPsi_weighted, (sphereIntegral_mono_val 0 2).2.1 (Or.inr ⟨rfl, rfl⟩),
    sphereIntegral_mono_odd_left 0 2,
    sphereIntegral_mono_odd_right 0 1,
    sphereIntegral_coord_zero_sq_mul_coord_one_sq,
    sphereIntegral_mono_odd_right 1 1,
    (sphereIntegral_mono_val 0 4).2.2 (Or.inr ⟨rfl, rfl⟩)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

/-- Exact off-diagonal $(0, 1)$ entry of the MMS second angular moment tensor:
$P_{01} = \frac{1}{15}(\Theta_{01} + \Theta_{10})$. -/
theorem mmsSecondMoment_zero_one (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    mmsSecondMoment α β Θ 0 1 = (1 / 15 : ℝ) * (Θ 0 1 + Θ 1 0) := by
  rw [mmsSecondMoment_apply]; change sphereIntegral (fun Ω ↦ Ω 0 * Ω 1 * mmsPsi α β Θ Ω) = _
  rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 0 * Ω 1 * mmsPsi α β Θ Ω) =
    fun Ω ↦ (Ω 0) ^ 1 * (Ω 1) ^ 1 * mmsPsi α β Θ Ω by ext Ω; ring,
    sphereIntegral_mmsPsi_weighted,
    sphereIntegral_mono_odd_right 1 0,
    sphereIntegral_mono_odd_right 2 0,
    sphereIntegral_mono_odd_left 0 2,
    sphereIntegral_mono_odd_right 3 0,
    sphereIntegral_coord_zero_sq_mul_coord_one_sq,
    sphereIntegral_mono_odd_right 1 1]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

/-- Exact off-diagonal $(1, 0)$ entry of the MMS second angular moment tensor:
$P_{10} = \frac{1}{15}(\Theta_{01} + \Theta_{10})$. -/
theorem mmsSecondMoment_one_zero (α : ℝ) (β : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    mmsSecondMoment α β Θ 1 0 = (1 / 15 : ℝ) * (Θ 0 1 + Θ 1 0) := by
  rw [mmsSecondMoment_apply]; change sphereIntegral (fun Ω ↦ Ω 1 * Ω 0 * mmsPsi α β Θ Ω) = _
  rw [show (fun Ω : Fin 3 → ℝ ↦ Ω 1 * Ω 0 * mmsPsi α β Θ Ω) =
    fun Ω ↦ Ω 0 * Ω 1 * mmsPsi α β Θ Ω by ext Ω; ring]
  exact mmsSecondMoment_zero_one α β Θ

/-- For symmetric $\mathbf{\Theta}$, $P_{01} = \frac{2}{15}\Theta_{01}$. -/
theorem mmsSecondMoment_zero_one_of_isSymm (α : ℝ) (β : Fin 2 → ℝ)
    {Θ : Matrix (Fin 2) (Fin 2) ℝ} (hΘ : Θ.IsSymm) :
    mmsSecondMoment α β Θ 0 1 = (2 / 15 : ℝ) * Θ 0 1 := by
  have h10 : Θ 1 0 = Θ 0 1 := by simpa [Matrix.transpose_apply] using congr_fun₂ hΘ 0 1
  rw [mmsSecondMoment_zero_one, h10]; ring

/-- Discrepancy witness: for any symmetric $\mathbf{\Theta}$ with $\Theta_{01} \ne 0$,
the exact second moment $P_{01}$ differs from $\frac{1}{15}\Theta_{01}$. -/
theorem mmsSecondMoment_zero_one_ne_one_fifteenth (α : ℝ) (β : Fin 2 → ℝ)
    {Θ : Matrix (Fin 2) (Fin 2) ℝ} (hΘ : Θ.IsSymm) (hne : Θ 0 1 ≠ 0) :
    mmsSecondMoment α β Θ 0 1 ≠ (1 / 15 : ℝ) * Θ 0 1 := by
  rw [mmsSecondMoment_zero_one_of_isSymm α β hΘ]; intro heq; apply hne; linarith

/-- Linearly anisotropic radiation diffusion limit of the MMS Eddington tensor: when
$\mathbf{\Theta} = 0$ and $\alpha \neq 0$, the exact Eddington tensor
$\mathbf{P} / \phi$ equals $\frac{1}{3}\mathbf{I}$. -/
theorem mmsEddington_linearAnisotropic_eq_one_third {α : ℝ} (hα : α ≠ 0) (β : Fin 2 → ℝ) :
    (sphereIntegral (mmsPsi α β 0))⁻¹ • mmsSecondMoment α β 0 = (1 / 3 : ℝ) • 1 := by
  have hphi : sphereIntegral (mmsPsi α β 0) = α := by
    rw [sphereIntegral_mmsPsi, Matrix.trace_zero, mul_zero, add_zero]
  rw [hphi]; ext i j; fin_cases i <;> fin_cases j
  · change α⁻¹ * mmsSecondMoment α β 0 0 0 = (1 / 3 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    rw [mmsSecondMoment_zero_zero]; simp; field_simp [hα]
  · change α⁻¹ * mmsSecondMoment α β 0 0 1 = (1 / 3 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    rw [mmsSecondMoment_zero_one]; simp
  · change α⁻¹ * mmsSecondMoment α β 0 1 0 = (1 / 3 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    rw [mmsSecondMoment_one_zero]; simp
  · change α⁻¹ * mmsSecondMoment α β 0 1 1 = (1 / 3 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    rw [mmsSecondMoment_one_one]; simp; field_simp [hα]

/-- Linearly anisotropic radiation diffusion limit of the MMS boundary factor: when
$\mathbf{\Theta} = 0$ and $\alpha \neq 0$, the continuous boundary Eddington factor along any
planar unit normal $\mathbf{n} \in S^1$ equals $\frac{1}{2}$ for every linear anisotropy vector
$\vec{\beta}$. -/
theorem mmsBoundaryFactor_linearAnisotropic_eq_half {α : ℝ} (hα : α ≠ 0) (β : Fin 2 → ℝ)
    {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    sphereIntegral (fun Ω ↦ |Ω 0 * n 0 + Ω 1 * n 1| * mmsPsi α β 0 Ω) /
      sphereIntegral (mmsPsi α β 0) = 1 / 2 := by
  have hlo : -1 ≤ n 0 := by nlinarith [sq_nonneg (n 1)]
  have hhi : n 0 ≤ 1 := by nlinarith [sq_nonneg (n 1)]
  have h1 : 1 - n 0 ^ 2 = n 1 ^ 2 := by linarith
  obtain ⟨γ, hcos, hsin_γ⟩ : ∃ γ : ℝ, Real.cos γ = n 0 ∧ Real.sin γ = n 1 := by
    by_cases h : 0 ≤ n 1
    · exact ⟨Real.arccos (n 0), Real.cos_arccos hlo hhi, by
        rw [Real.sin_arccos, h1, Real.sqrt_sq h]⟩
    · exact ⟨-Real.arccos (n 0), by rw [Real.cos_neg, Real.cos_arccos hlo hhi], by
        rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs,
          abs_of_neg (lt_of_not_ge h), neg_neg]⟩
  have hphi : sphereIntegral (mmsPsi α β 0) = α := by
    rw [sphereIntegral_mmsPsi, Matrix.trace_zero, mul_zero, add_zero]
  have hnum : sphereIntegral (fun Ω ↦ |Ω 0 * n 0 + Ω 1 * n 1| * mmsPsi α β 0 Ω) =
      (1 / 2 : ℝ) * α := by
    rw [sphereIntegral_def]
    have hrewrite : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          |sphereDir θ φ 0 * n 0 + sphereDir θ φ 1 * n 1| *
            mmsPsi α β 0 (sphereDir θ φ) * Real.sin θ) =
        ((4 * Real.pi)⁻¹ * α * Real.sin θ ^ 2) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos (φ - γ)|) := by
      intro θ hθ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
      have hpt : ∀ φ, |sphereDir θ φ 0 * n 0 + sphereDir θ φ 1 * n 1| *
            mmsPsi α β 0 (sphereDir θ φ) * Real.sin θ =
          ((4 * Real.pi)⁻¹ * α * Real.sin θ ^ 2) * |Real.cos (φ - γ)| +
          ((4 * Real.pi)⁻¹ * β 0 * Real.sin θ ^ 3) * (|Real.cos (φ - γ)| * Real.cos φ) +
          ((4 * Real.pi)⁻¹ * β 1 * Real.sin θ ^ 3) * (|Real.cos (φ - γ)| * Real.sin φ) := by
        intro φ
        have hdot : sphereDir θ φ 0 * n 0 + sphereDir θ φ 1 * n 1 =
            Real.sin θ * Real.cos (φ - γ) := by
          rw [sphereDir_zero, sphereDir_one, ← hcos, ← hsin_γ, Real.cos_sub]; ring
        rw [hdot, abs_mul, abs_of_nonneg hsin]
        simp only [mmsPsi_def, sphereDir_zero, sphereDir_one, Matrix.zero_apply]; ring
      simp_rw [hpt]
      have hc0 : Continuous (fun φ ↦
          ((4 * Real.pi)⁻¹ * α * Real.sin θ ^ 2) * |Real.cos (φ - γ)|) := by fun_prop
      have hc1 : Continuous (fun φ ↦
          ((4 * Real.pi)⁻¹ * β 0 * Real.sin θ ^ 3) * (|Real.cos (φ - γ)| * Real.cos φ)) := by
        fun_prop
      have hc01 : Continuous (fun φ ↦
          ((4 * Real.pi)⁻¹ * α * Real.sin θ ^ 2) * |Real.cos (φ - γ)| +
          ((4 * Real.pi)⁻¹ * β 0 * Real.sin θ ^ 3) * (|Real.cos (φ - γ)| * Real.cos φ)) := by
        fun_prop
      have hc2 : Continuous (fun φ ↦
          ((4 * Real.pi)⁻¹ * β 1 * Real.sin θ ^ 3) * (|Real.cos (φ - γ)| * Real.sin φ)) := by
        fun_prop
      rw [intervalIntegral.integral_add (hc01.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_add (hc0.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, phi_integral_abs_cos_sub_mul_cos γ,
        phi_integral_abs_cos_sub_mul_sin γ, mul_zero, mul_zero, add_zero, add_zero]
    rw [intervalIntegral.integral_congr hrewrite, intervalIntegral.integral_mul_const,
      phi_integral_abs_cos_sub γ]
    have hsin_sq : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2 = Real.pi / 2 := by
      have h := sphereIntegral_abs_dotProduct (n := ![1, 0]) (by norm_num)
      rw [sphereIntegral_def] at h
      have hrew : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          |sphereDir θ φ 0 * (![1, 0] : Fin 2 → ℝ) 0 +
            sphereDir θ φ 1 * (![1, 0] : Fin 2 → ℝ) 1| * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ ^ 2 * |Real.cos (φ - 0)| := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
        congr 1; ext φ; simp only [sphereDir_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, add_zero, sub_zero, abs_mul, abs_of_nonneg hsin]; ring
      rw [hrew, sphereIntegral_separable, phi_integral_abs_cos_sub 0] at h; linarith
    have hmul : (∫ θ in (0 : ℝ)..Real.pi, (4 * Real.pi)⁻¹ * α * Real.sin θ ^ 2) =
        ((4 * Real.pi)⁻¹ * α) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    rw [hmul, hsin_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]
  rw [hphi, hnum]; field_simp [hα]

/-- Sinusoidal product mode
$\sin(\frac{k\pi(x_0 + s)}{1 + 2s}) \sin(\frac{k\pi(x_1 + s)}{1 + 2s})$ used to build the spatial
MMS data. -/
noncomputable def mmsWave (x : Fin 2 → ℝ) (k shift : ℝ) : ℝ :=
  Real.sin (k * Real.pi * (x 0 + shift) / (1 + 2 * shift)) *
    Real.sin (k * Real.pi * (x 1 + shift) / (1 + 2 * shift))

/-- Definitional unfolding of `mmsWave`. -/
theorem mmsWave_def (x : Fin 2 → ℝ) (k shift : ℝ) :
    mmsWave x k shift =
      Real.sin (k * Real.pi * (x 0 + shift) / (1 + 2 * shift)) *
        Real.sin (k * Real.pi * (x 1 + shift) / (1 + 2 * shift)) := rfl

/-- Spatial MMS scalar coefficient $\alpha_\delta(\mathbf{x}) = \sin(\pi x)\sin(\pi y) + \delta$
parameterized by the offset $\delta$. -/
noncomputable def mmsAlphaDelta (δ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) + δ

/-- Definitional unfolding of `mmsAlphaDelta`. -/
theorem mmsAlphaDelta_def (δ : ℝ) (x : Fin 2 → ℝ) :
    mmsAlphaDelta δ x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) + δ := rfl

/-- Spatial MMS coefficient $\alpha(\mathbf{x}) = \sin(\pi x)\sin(\pi y) + \frac{5}{4}$ with
offset $\delta = 5/4$. -/
noncomputable def mmsAlpha (x : Fin 2 → ℝ) : ℝ := mmsAlphaDelta (5 / 4) x

/-- Definitional unfolding of `mmsAlpha`. -/
theorem mmsAlpha_def (x : Fin 2 → ℝ) :
    mmsAlpha x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) + 5 / 4 := rfl

/-- Spatial MMS vector coefficient $\vec{\beta}(\mathbf{x})$ with shift $\omega = 1/20$. -/
noncomputable def mmsBeta (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![mmsWave x 2 (1 / 20), mmsWave x 2 (1 / 20)]

/-- Definitional unfolding of `mmsBeta`. -/
theorem mmsBeta_def (x : Fin 2 → ℝ) :
    mmsBeta x =
      ![Real.sin (2 * Real.pi * (x 0 + 1 / 20) / (1 + 2 * (1 / 20))) *
          Real.sin (2 * Real.pi * (x 1 + 1 / 20) / (1 + 2 * (1 / 20))),
        Real.sin (2 * Real.pi * (x 0 + 1 / 20) / (1 + 2 * (1 / 20))) *
          Real.sin (2 * Real.pi * (x 1 + 1 / 20) / (1 + 2 * (1 / 20)))] := rfl

/-- Spatial MMS matrix coefficient $\mathbf{\Theta}(\mathbf{x})$ with shifts $\zeta = 1/10$ and
$\omega = 1/20$. -/
noncomputable def mmsTheta (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 2 : ℝ) * mmsWave x 3 (1 / 10)
    | 0, 1 => mmsWave x 2 (1 / 20)
    | 1, 0 => mmsWave x 2 (1 / 20)
    | 1, 1 => (1 / 4 : ℝ) * mmsWave x 3 (1 / 10)

/-- Definitional unfolding of `mmsTheta`. -/
theorem mmsTheta_def (x : Fin 2 → ℝ) :
    mmsTheta x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (1 / 2 : ℝ) * (Real.sin (3 * Real.pi * (x 0 + 1 / 10) / (1 + 2 * (1 / 10))) *
          Real.sin (3 * Real.pi * (x 1 + 1 / 10) / (1 + 2 * (1 / 10))))
      | 0, 1 => Real.sin (2 * Real.pi * (x 0 + 1 / 20) / (1 + 2 * (1 / 20))) *
          Real.sin (2 * Real.pi * (x 1 + 1 / 20) / (1 + 2 * (1 / 20)))
      | 1, 0 => Real.sin (2 * Real.pi * (x 0 + 1 / 20) / (1 + 2 * (1 / 20))) *
          Real.sin (2 * Real.pi * (x 1 + 1 / 20) / (1 + 2 * (1 / 20)))
      | 1, 1 => (1 / 4 : ℝ) * (Real.sin (3 * Real.pi * (x 0 + 1 / 10) / (1 + 2 * (1 / 10))) *
          Real.sin (3 * Real.pi * (x 1 + 1 / 10) / (1 + 2 * (1 / 10)))) := rfl

/-- The spatial MMS matrix $\mathbf{\Theta}(\mathbf{x})$ is symmetric everywhere. -/
theorem isSymm_mmsTheta (x : Fin 2 → ℝ) : (mmsTheta x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma abs_mmsWave_le_one (x : Fin 2 → ℝ) (k shift : ℝ) : |mmsWave x k shift| ≤ 1 := by
  rw [mmsWave_def, abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
    (by simpa using Real.abs_sin_le_one _)

private lemma mmsWave_beta_at_witness : mmsWave ![9 / 40, 31 / 40] 2 (1 / 20) = -1 := by
  change Real.sin (2 * Real.pi * ((9 : ℝ) / 40 + 1 / 20) / (1 + 2 * (1 / 20))) *
      Real.sin (2 * Real.pi * ((31 : ℝ) / 40 + 1 / 20) / (1 + 2 * (1 / 20))) = -1
  rw [show 2 * Real.pi * ((9 : ℝ) / 40 + 1 / 20) / (1 + 2 * (1 / 20)) = Real.pi / 2 by ring,
    show 2 * Real.pi * ((31 : ℝ) / 40 + 1 / 20) / (1 + 2 * (1 / 20)) =
      Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num

/-- At $\mathbf{x} = (9/40, 31/40) \in [0, 1]^2$, the symmetric MMS matrix $\mathbf{\Theta}$ has
$\Theta_{01}(\mathbf{x}) = -1 \ne 0$, showing that $P_{01} \ne \frac{1}{15}\Theta_{01}$ on the
manufactured solution data. -/
theorem mmsSecondMoment_mmsTheta_ne_one_fifteenth_at_witness :
    let x : Fin 2 → ℝ := ![9 / 40, 31 / 40]
    (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      mmsSecondMoment (mmsAlpha x) (mmsBeta x) (mmsTheta x) 0 1 ≠
        (1 / 15 : ℝ) * mmsTheta x 0 1 := by
  intro x
  refine ⟨fun i ↦ ?_, mmsSecondMoment_zero_one_ne_one_fifteenth _ _ (isSymm_mmsTheta x) ?_⟩
  · fin_cases i <;> simp [x] <;> norm_num
  · change mmsWave ![9 / 40, 31 / 40] 2 (1 / 20) ≠ 0; rw [mmsWave_beta_at_witness]; norm_num

/-- Counterexample to global positivity of the MMS angular flux for $\delta = 5/4$: at
$\mathbf{x} = (9/40, 31/40) \in [0, 1]^2$ and unit direction
$\hat{\Omega} = \hat{\Omega}(\pi/2, \pi/4) \in \mathbb{S}^2$,
$\psi(\mathbf{x}, \hat{\Omega}) < 0$. -/
theorem mmsPsi_paper_neg_at_witness :
    let x : Fin 2 → ℝ := ![9 / 40, 31 / 40]
    let Ω : Fin 3 → ℝ := sphereDir (Real.pi / 2) (Real.pi / 4)
    (∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1) ∧ (Ω 0) ^ 2 + (Ω 1) ^ 2 + (Ω 2) ^ 2 = 1 ∧
      mmsPsi (mmsAlpha x) (mmsBeta x) (mmsTheta x) Ω < 0 := by
  intro x Ω
  refine ⟨fun i ↦ ?_, sphereDir_norm_sq _ _, ?_⟩
  · fin_cases i <;> simp [x] <;> norm_num
  · have hΩ0 : Ω 0 = Real.sqrt 2 / 2 := by
      simp [Ω, sphereDir_zero, Real.sin_pi_div_two, Real.cos_pi_div_four]
    have hΩ1 : Ω 1 = Real.sqrt 2 / 2 := by
      simp [Ω, sphereDir_one, Real.sin_pi_div_two, Real.sin_pi_div_four]
    have hΩ_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
        _ = 1 / 2 := by rw [h2]; norm_num
    have halpha : mmsAlpha x < 7 / 4 := by
      change Real.sin (Real.pi * (9 / 40)) * Real.sin (Real.pi * (31 / 40)) + 5 / 4 < 7 / 4
      rw [show Real.pi * ((31 : ℝ) / 40) = Real.pi - Real.pi * (9 / 40) by ring, Real.sin_pi_sub]
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * (9 / 40)) :=
        Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hsin_lt : Real.sin (Real.pi * (9 / 40)) < Real.sqrt 2 / 2 := by
        rw [← Real.sin_pi_div_four]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      linarith [mul_lt_mul'' hsin_lt hsin_lt hsin_nonneg hsin_nonneg]
    have hb :
        mmsBeta x 0 = -1 ∧ mmsBeta x 1 = -1 ∧ mmsTheta x 0 1 = -1 ∧ mmsTheta x 1 0 = -1 :=
      ⟨mmsWave_beta_at_witness, mmsWave_beta_at_witness, mmsWave_beta_at_witness,
        mmsWave_beta_at_witness⟩
    have hS_le : mmsWave x 3 (1 / 10) ≤ 1 := le_of_abs_le (abs_mmsWave_le_one x 3 (1 / 10))
    have hsqrt2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hth00 : mmsTheta x 0 0 = (1 / 2 : ℝ) * mmsWave x 3 (1 / 10) := rfl
    have hth11 : mmsTheta x 1 1 = (1 / 4 : ℝ) * mmsWave x 3 (1 / 10) := rfl
    have hbracket_neg :
        mmsAlpha x + (Ω 0 * mmsBeta x 0 + Ω 1 * mmsBeta x 1) +
          (Ω 0 * Ω 0 * mmsTheta x 0 0 + Ω 0 * Ω 1 * mmsTheta x 0 1 +
            Ω 1 * Ω 0 * mmsTheta x 1 0 + Ω 1 * Ω 1 * mmsTheta x 1 1) < 0 := by
      rw [hΩ0, hΩ1, hb.1, hb.2.1, hth00, hb.2.2.1, hb.2.2.2, hth11, hΩ_sq]; linarith
    rw [mmsPsi_def]; exact mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity)) hbracket_neg

/-- Repaired global positivity guarantee for the MMS angular flux: whenever
$\delta > \sqrt{2} + \frac{3}{2}$, the manufactured angular flux satisfies
$\psi(\mathbf{x}, \hat{\Omega}) > 0$ for every $\mathbf{x} \in [0, 1]^2$ and every unit
direction $\hat{\Omega} \in \mathbb{S}^2$. -/
theorem mmsPsi_pos_of_delta_gt {δ : ℝ} (hδ : Real.sqrt 2 + 3 / 2 < δ)
    {x : Fin 2 → ℝ} (hx : ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 1)
    {Ω : Fin 3 → ℝ} (hΩ : (Ω 0) ^ 2 + (Ω 1) ^ 2 + (Ω 2) ^ 2 = 1) :
    0 < mmsPsi (mmsAlphaDelta δ x) (mmsBeta x) (mmsTheta x) Ω := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsin_nn : ∀ i : Fin 2, 0 ≤ Real.sin (Real.pi * x i) := fun i ↦
    Real.sin_nonneg_of_mem_Icc
      ⟨mul_nonneg hpi_pos.le (hx i).1, mul_le_of_le_one_right hpi_pos.le (hx i).2⟩
  have halpha_ge : δ ≤ mmsAlphaDelta δ x := by
    rw [mmsAlphaDelta_def]; linarith [mul_nonneg (hsin_nn 0) (hsin_nn 1)]
  have hdisk : (Ω 0) ^ 2 + (Ω 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Ω 2)]
  have hsum_abs : |Ω 0 + Ω 1| ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg (Ω 0 - Ω 1)]
  have hlin_bound : |Ω 0 * mmsBeta x 0 + Ω 1 * mmsBeta x 1| ≤ Real.sqrt 2 := by
    have hfac : Ω 0 * mmsBeta x 0 + Ω 1 * mmsBeta x 1 =
        (Ω 0 + Ω 1) * mmsWave x 2 (1 / 20) := by
      change Ω 0 * mmsWave x 2 (1 / 20) + Ω 1 * mmsWave x 2 (1 / 20) = _; ring
    rw [hfac, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_mmsWave_le_one x 2 (1 / 20))).trans hsum_abs
  have hquad_bound :
      |Ω 0 * Ω 0 * mmsTheta x 0 0 + Ω 0 * Ω 1 * mmsTheta x 0 1 +
          Ω 1 * Ω 0 * mmsTheta x 1 0 + Ω 1 * Ω 1 * mmsTheta x 1 1| ≤ 3 / 2 := by
    set w3 := mmsWave x 3 (1 / 10)
    set w2 := mmsWave x 2 (1 / 20)
    have hw3 : |w3| ≤ 1 := abs_mmsWave_le_one x 3 (1 / 10)
    have hw2 : |w2| ≤ 1 := abs_mmsWave_le_one x 2 (1 / 20)
    have hrew : Ω 0 * Ω 0 * mmsTheta x 0 0 + Ω 0 * Ω 1 * mmsTheta x 0 1 +
          Ω 1 * Ω 0 * mmsTheta x 1 0 + Ω 1 * Ω 1 * mmsTheta x 1 1 =
        ((1 / 2 : ℝ) * (Ω 0) ^ 2 + (1 / 4 : ℝ) * (Ω 1) ^ 2) * w3 +
          (2 * (Ω 0 * Ω 1)) * w2 := by
      change Ω 0 * Ω 0 * ((1 / 2 : ℝ) * w3) + Ω 0 * Ω 1 * w2 +
        Ω 1 * Ω 0 * w2 + Ω 1 * Ω 1 * ((1 / 4 : ℝ) * w3) = _; ring
    rw [hrew]
    have hdiag_nn : 0 ≤ (1 / 2 : ℝ) * (Ω 0) ^ 2 + (1 / 4 : ℝ) * (Ω 1) ^ 2 := by positivity
    have h1 : |((1 / 2 : ℝ) * (Ω 0) ^ 2 + (1 / 4 : ℝ) * (Ω 1) ^ 2) * w3| ≤
        (1 / 2 : ℝ) * ((Ω 0) ^ 2 + (Ω 1) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hdiag_nn]
      exact (mul_le_of_le_one_right hdiag_nn hw3).trans (by nlinarith [sq_nonneg (Ω 1)])
    have h2 : |(2 * (Ω 0 * Ω 1)) * w2| ≤ (Ω 0) ^ 2 + (Ω 1) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h2xy : 2 * |Ω 0 * Ω 1| ≤ (Ω 0) ^ 2 + (Ω 1) ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|Ω 0| - |Ω 1|), sq_abs (Ω 0), sq_abs (Ω 1)]
      exact (mul_le_of_le_one_right (by positivity) hw2).trans h2xy
    linarith [abs_add_le (((1 / 2 : ℝ) * (Ω 0) ^ 2 + (1 / 4 : ℝ) * (Ω 1) ^ 2) * w3)
      ((2 * (Ω 0 * Ω 1)) * w2)]
  rw [mmsPsi_def]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  linarith [neg_abs_le (Ω 0 * mmsBeta x 0 + Ω 1 * mmsBeta x 1),
    neg_abs_le (Ω 0 * Ω 0 * mmsTheta x 0 0 + Ω 0 * Ω 1 * mmsTheta x 0 1 +
      Ω 1 * Ω 0 * mmsTheta x 1 0 + Ω 1 * Ω 1 * mmsTheta x 1 1)]

end ManufacturedSolutions

/-! ### 2. Dirichlet Laplacian Eigenfunctions on $[0, 1]^2$ -/

section DirichletEigenfunctions

/-- Exact Dirichlet Laplacian eigenfunction on $[0, 1]^2$:
$u_{k_x, k_y}(x, y) = \sin(k_x \pi x)\sin(k_y \pi y)$. -/
noncomputable def dirichletEigenfun (kx ky : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  Real.sin (kx * Real.pi * x 0) * Real.sin (ky * Real.pi * x 1)

/-- Definitional unfolding of `dirichletEigenfun`. -/
theorem dirichletEigenfun_def (kx ky : ℕ) (x : Fin 2 → ℝ) :
    dirichletEigenfun kx ky x =
      Real.sin (kx * Real.pi * x 0) * Real.sin (ky * Real.pi * x 1) := by rfl

/-- `dirichletEigenfun` vanishes on the left edge $x = 0$ of $\partial([0, 1]^2)$. -/
@[simp] theorem dirichletEigenfun_zero_left (kx ky : ℕ) (y : ℝ) :
    dirichletEigenfun kx ky ![0, y] = 0 := by simp [dirichletEigenfun_def]

/-- `dirichletEigenfun` vanishes on the right edge $x = 1$ of $\partial([0, 1]^2)$. -/
@[simp] theorem dirichletEigenfun_one_left (kx ky : ℕ) (y : ℝ) :
    dirichletEigenfun kx ky ![1, y] = 0 := by simp [dirichletEigenfun_def, Real.sin_nat_mul_pi]

/-- `dirichletEigenfun` vanishes on the bottom edge $y = 0$ of $\partial([0, 1]^2)$. -/
@[simp] theorem dirichletEigenfun_zero_right (kx ky : ℕ) (x : ℝ) :
    dirichletEigenfun kx ky ![x, 0] = 0 := by simp [dirichletEigenfun_def]

/-- `dirichletEigenfun` vanishes on the top edge $y = 1$ of $\partial([0, 1]^2)$. -/
@[simp] theorem dirichletEigenfun_one_right (kx ky : ℕ) (x : ℝ) :
    dirichletEigenfun kx ky ![x, 1] = 0 := by simp [dirichletEigenfun_def, Real.sin_nat_mul_pi]

private lemma second_deriv_sin_const_mul (c z : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ Real.sin (c * s)) t) z = -(c ^ 2 * Real.sin (c * z)) := by
  have hlin : ∀ t, DifferentiableAt ℝ (fun s ↦ c * s) t := fun t ↦ by fun_prop
  have hd1 : ∀ t, deriv (fun s ↦ Real.sin (c * s)) t = c * Real.cos (c * t) := fun t ↦ by
    rw [deriv_sin (hlin t), deriv_const_mul_field, deriv_id'', mul_one, mul_comm]
  simp_rw [hd1]
  rw [deriv_const_mul_field, deriv_cos (hlin z), deriv_const_mul_field, deriv_id'']; ring

/-- Exact second-order PDE eigenvalue identity:
$-\nabla^2 u_{k_x, k_y}(\mathbf{x}) = \pi^2 (k_x^2 + k_y^2) u_{k_x, k_y}(\mathbf{x})$. -/
theorem neg_laplacian_dirichletEigenfun (kx ky : ℕ) (x : Fin 2 → ℝ) :
    -(deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun kx ky ![s, x 1]) t) (x 0) +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun kx ky ![x 0, s]) t) (x 1)) =
      Real.pi ^ 2 * ((kx : ℝ) ^ 2 + (ky : ℝ) ^ 2) * dirichletEigenfun kx ky x := by
  have hx0 :
      deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun kx ky ![s, x 1]) t) (x 0) =
        -((kx * Real.pi) ^ 2 * Real.sin (kx * Real.pi * x 0)) *
          Real.sin (ky * Real.pi * x 1) := by
    have hf : (fun s ↦ dirichletEigenfun kx ky ![s, x 1]) =
        fun s ↦ Real.sin ((kx * Real.pi) * s) * Real.sin (ky * Real.pi * x 1) := by
      ext s; simp [dirichletEigenfun_def]
    simp_rw [hf, deriv_mul_const_field, second_deriv_sin_const_mul]
  have hx1 :
      deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun kx ky ![x 0, s]) t) (x 1) =
        Real.sin (kx * Real.pi * x 0) *
          (-((ky * Real.pi) ^ 2 * Real.sin (ky * Real.pi * x 1))) := by
    have hf : (fun s ↦ dirichletEigenfun kx ky ![x 0, s]) =
        fun s ↦ Real.sin (kx * Real.pi * x 0) * Real.sin ((ky * Real.pi) * s) := by
      ext s; simp [dirichletEigenfun_def]
    simp_rw [hf, deriv_const_mul_field, second_deriv_sin_const_mul]
  rw [hx0, hx1, dirichletEigenfun_def]; ring

/-- Specialization to the $(k_x, k_y) = (2, 2)$ mode, whose exact Dirichlet Laplacian eigenvalue
is $8\pi^2$. -/
theorem neg_laplacian_dirichletEigenfun_two_two (x : Fin 2 → ℝ) :
    -(deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun 2 2 ![s, x 1]) t) (x 0) +
        deriv (fun t ↦ deriv (fun s ↦ dirichletEigenfun 2 2 ![x 0, s]) t) (x 1)) =
      8 * Real.pi ^ 2 * dirichletEigenfun 2 2 x := by
  rw [neg_laplacian_dirichletEigenfun]; push_cast; ring

end DirichletEigenfunctions

end Papers.arxiv_2301_04758
