module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Kumar Sar, Kevin O'Keeffe, Dibakar
   Ghosh, "Swarmalators on a ring with uncorrelated pinning", arXiv:2312.07014 (v1),
   https://arxiv.org/abs/2312.07014v1, DOI: https://doi.org/10.1063/5.0177024. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Finite-Ensemble 1D Pinned Swarmalator Model and Order Parameters

Formalization under standard Lean axioms of Section 2 (Model Description) and the finite-$N$
collective-state order-parameter characterizations from Section 3 of
`revision-clean.tex` (`arXiv:2312.07014v1`).

## Main declarations

- **Equations of motion**: `swarmalatorXVel`, `swarmalatorThetaVel`, `IsSwarmalatorSolution`,
  $2\pi\mathbb{Z}$-shift periodicity (`swarmalatorXVel_shift`, `swarmalatorThetaVel_shift`),
  uniform velocity bounds (`abs_swarmalatorXVel_le`, `abs_swarmalatorThetaVel_le`), and global
  Lipschitz continuity (`lipschitzWith_swarmalatorXVel`, `lipschitzWith_swarmalatorThetaVel`,
  `lipschitzWith_swarmalatorField`).
- **Order parameters and bounds**: `orderMeanPlus`, `orderMeanMinus`, `orderParamPlus`,
  `orderParamMinus`, `pinMeanX`, `pinOrderX`, `pinMeanTheta`, `pinOrderTheta`, together with
  $[0, 1]$ bounds via `Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam`.
- **Erratum witness and finite-$N$ states**: `not_forall_pinOrderX_strict_bounds`,
  `not_forall_pinOrderTheta_strict_bounds`, `pinOrder_eq_one_of_pinned`,
  `orderParamPlus_eq_one_of_antiPhaseWave`, `orderParamMinus_eq_one_of_inPhaseWave`,
  `finite_pinned_async_witness`, and `orderParam_eq_one_of_sync`.
- **Exact order-parameter reformulation ($b = 1$)**: `swarmalatorXVel_eq_complex`,
  `swarmalatorThetaVel_eq_complex`, `orderMeanPlus_eq_polar_arg`, `orderMeanMinus_eq_polar_arg`,
  `swarmalatorXVel_eq_polar`, and `swarmalatorThetaVel_eq_polar`.

## Source correspondence

Corresponds to `revision-clean.tex` (`arXiv:2312.07014v1`):
- Eqs. (1)-(2) (`\eqref{eom-x}`, `\eqref{eom-theta}`, lines 140-143): `swarmalatorXVel`,
  `swarmalatorThetaVel`, `IsSwarmalatorSolution`, $2\pi$-periodicity, bounds, and Lipschitz
  continuity.
- Eqs. (3)-(5) (`\eqref{order-par1}`, `\eqref{order-par2}`, `\eqref{order-par3}`, lines 148-156):
  `orderMeanPlus`, `orderMeanMinus`, `orderParamPlus`, `orderParamMinus`, `pinMeanX`, `pinOrderX`,
  `pinMeanTheta`, `pinOrderTheta`, and `[0, 1]` bounds.
- Eqs. (6)-(7) (lines 157-162): `swarmalatorXVel_eq_complex`, `swarmalatorThetaVel_eq_complex`,
  `swarmalatorXVel_eq_polar`, `swarmalatorThetaVel_eq_polar`.
- Section 3 (lines 180-186): `pinOrder_eq_one_of_pinned`,
  `orderParamPlus_eq_one_of_antiPhaseWave`, `orderParamMinus_eq_one_of_inPhaseWave`,
  `finite_pinned_async_witness`, `orderParam_eq_one_of_sync`.

## Formalization Notes

- At `revision-clean.tex:156` (`arXiv:2312.07014v1`), the text asserts "By definition,
  $0 < R_x, R_\theta < 1$", which contradicts both $0 \le R_x, R_\theta \le 1$ and the paper's
  own pinned state $(R_x, R_\theta) = (1, 1)$ at `revision-clean.tex:180`. Formalized and refuted
  in `not_forall_pinOrderX_strict_bounds` and `not_forall_pinOrderTheta_strict_bounds` with
  explicit `N = 2` witnesses achieving `0` and `1`.
-/

public section

namespace Papers.arxiv_2312_07014

/-! ### 1. Equations of Motion, Periodicity, Bounds, and Lipschitz Continuity -/

/-- Spatial velocity $\dot{x}_i$ of the $i$-th pinned swarmalator on the 1D ring. -/
noncomputable def swarmalatorXVel (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  E + b * Real.sin (α i - x i) +
    (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i)

/-- Definitional unfolding of `swarmalatorXVel`. -/
theorem swarmalatorXVel_def (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) :
    swarmalatorXVel N b E J α x θ = fun i ↦
      E + b * Real.sin (α i - x i) +
        (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
  unfold swarmalatorXVel
  rfl

/-- Coordinate evaluation of `swarmalatorXVel`. -/
@[simp]
theorem swarmalatorXVel_apply (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorXVel N b E J α x θ i =
      E + b * Real.sin (α i - x i) +
        (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
  unfold swarmalatorXVel
  rfl

/-- Phase velocity $\dot{\theta}_i$ of the $i$-th pinned swarmalator on the 1D ring. -/
noncomputable def swarmalatorThetaVel (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  E + b * Real.sin (β i - θ i) +
    (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i)

/-- Definitional unfolding of `swarmalatorThetaVel`. -/
theorem swarmalatorThetaVel_def (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ) :
    swarmalatorThetaVel N b E K β x θ = fun i ↦
      E + b * Real.sin (β i - θ i) +
        (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
  unfold swarmalatorThetaVel
  rfl

/-- Coordinate evaluation of `swarmalatorThetaVel`. -/
@[simp]
theorem swarmalatorThetaVel_apply (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorThetaVel N b E K β x θ i =
      E + b * Real.sin (β i - θ i) +
        (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (x j - x i) := by
  unfold swarmalatorThetaVel
  rfl

/-- Predicate stating that $(x, \theta) : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R})^2$ is
a classical differentiable solution of the finite-$N$ pinned swarmalator ODEs. -/
def IsSwarmalatorSolution (N : ℕ) (b E J K : ℝ) (α β : Fin N → ℝ)
    (x θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ x s i) (swarmalatorXVel N b E J α (x t) (θ t) i) t ∧
      HasDerivAt (fun s ↦ θ s i) (swarmalatorThetaVel N b E K β (x t) (θ t) i) t

/-- Definitional unfolding of `IsSwarmalatorSolution`. -/
theorem isSwarmalatorSolution_def (N : ℕ) (b E J K : ℝ) (α β : Fin N → ℝ) :
    IsSwarmalatorSolution N b E J K α β = fun x θ ↦
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (swarmalatorXVel N b E J α (x t) (θ t) i) t ∧
          HasDerivAt (fun s ↦ θ s i) (swarmalatorThetaVel N b E K β (x t) (θ t) i) t := by
  unfold IsSwarmalatorSolution
  rfl

/-- Applied characterization of `IsSwarmalatorSolution`. -/
@[simp]
theorem isSwarmalatorSolution_apply (N : ℕ) (b E J K : ℝ) (α β : Fin N → ℝ)
    (x θ : ℝ → Fin N → ℝ) :
    IsSwarmalatorSolution N b E J K α β x θ ↔
      ∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ x s i) (swarmalatorXVel N b E J α (x t) (θ t) i) t ∧
          HasDerivAt (fun s ↦ θ s i) (swarmalatorThetaVel N b E K β (x t) (θ t) i) t := by
  unfold IsSwarmalatorSolution
  exact Iff.rfl

/-- Simultaneous $2\pi\mathbb{Z}$-shift periodicity of `swarmalatorXVel` in pinning sites,
positions, and phases, showing well-definedness on $(\mathbb{S}^1, \mathbb{S}^1)$. -/
theorem swarmalatorXVel_shift (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ)
    (mα mx mθ : Fin N → ℤ) (i : Fin N) :
    swarmalatorXVel N b E J
      (fun j ↦ α j + (mα j : ℝ) * (2 * Real.pi))
      (fun j ↦ x j + (mx j : ℝ) * (2 * Real.pi))
      (fun j ↦ θ j + (mθ j : ℝ) * (2 * Real.pi)) i =
      swarmalatorXVel N b E J α x θ i := by
  rw [swarmalatorXVel_apply, swarmalatorXVel_apply]
  have hpin :
      (α i + (mα i : ℝ) * (2 * Real.pi)) - (x i + (mx i : ℝ) * (2 * Real.pi)) =
        (α i - x i) + ((mα i - mx i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hpin, Real.sin_add_int_mul_two_pi]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hx :
      (x j + (mx j : ℝ) * (2 * Real.pi)) - (x i + (mx i : ℝ) * (2 * Real.pi)) =
        (x j - x i) + ((mx j - mx i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hθ :
      (θ j + (mθ j : ℝ) * (2 * Real.pi)) - (θ i + (mθ i : ℝ) * (2 * Real.pi)) =
        (θ j - θ i) + ((mθ j - mθ i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hx, hθ, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorXVel` under shifts of positions `x`. -/
theorem swarmalatorXVel_shift_x (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorXVel N b E J α (fun j ↦ x j + (m j : ℝ) * (2 * Real.pi)) θ i =
      swarmalatorXVel N b E J α x θ i := by
  simpa using swarmalatorXVel_shift N b E J α x θ 0 m 0 i

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorXVel` under shifts of phases `θ`. -/
theorem swarmalatorXVel_shift_theta (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorXVel N b E J α x (fun j ↦ θ j + (m j : ℝ) * (2 * Real.pi)) i =
      swarmalatorXVel N b E J α x θ i := by
  simpa using swarmalatorXVel_shift N b E J α x θ 0 0 m i

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorXVel` under shifts of pinning sites `α`. -/
theorem swarmalatorXVel_shift_alpha (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorXVel N b E J (fun j ↦ α j + (m j : ℝ) * (2 * Real.pi)) x θ i =
      swarmalatorXVel N b E J α x θ i := by
  simpa using swarmalatorXVel_shift N b E J α x θ m 0 0 i

/-- Simultaneous $2\pi\mathbb{Z}$-shift periodicity of `swarmalatorThetaVel` in pinning sites,
positions, and phases, showing well-definedness on $(\mathbb{S}^1, \mathbb{S}^1)$. -/
theorem swarmalatorThetaVel_shift (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ)
    (mβ mx mθ : Fin N → ℤ) (i : Fin N) :
    swarmalatorThetaVel N b E K
      (fun j ↦ β j + (mβ j : ℝ) * (2 * Real.pi))
      (fun j ↦ x j + (mx j : ℝ) * (2 * Real.pi))
      (fun j ↦ θ j + (mθ j : ℝ) * (2 * Real.pi)) i =
      swarmalatorThetaVel N b E K β x θ i := by
  rw [swarmalatorThetaVel_apply, swarmalatorThetaVel_apply]
  have hpin :
      (β i + (mβ i : ℝ) * (2 * Real.pi)) - (θ i + (mθ i : ℝ) * (2 * Real.pi)) =
        (β i - θ i) + ((mβ i - mθ i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hpin, Real.sin_add_int_mul_two_pi]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hθ :
      (θ j + (mθ j : ℝ) * (2 * Real.pi)) - (θ i + (mθ i : ℝ) * (2 * Real.pi)) =
        (θ j - θ i) + ((mθ j - mθ i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hx :
      (x j + (mx j : ℝ) * (2 * Real.pi)) - (x i + (mx i : ℝ) * (2 * Real.pi)) =
        (x j - x i) + ((mx j - mx i : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hθ, hx, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorThetaVel` under shifts of positions `x`. -/
theorem swarmalatorThetaVel_shift_x (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorThetaVel N b E K β (fun j ↦ x j + (m j : ℝ) * (2 * Real.pi)) θ i =
      swarmalatorThetaVel N b E K β x θ i := by
  simpa using swarmalatorThetaVel_shift N b E K β x θ 0 m 0 i

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorThetaVel` under shifts of phases `θ`. -/
theorem swarmalatorThetaVel_shift_theta (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorThetaVel N b E K β x (fun j ↦ θ j + (m j : ℝ) * (2 * Real.pi)) i =
      swarmalatorThetaVel N b E K β x θ i := by
  simpa using swarmalatorThetaVel_shift N b E K β x θ 0 0 m i

/-- $2\pi\mathbb{Z}$-periodicity of `swarmalatorThetaVel` under shifts of pinning sites `β`. -/
theorem swarmalatorThetaVel_shift_beta (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ)
    (m : Fin N → ℤ) (i : Fin N) :
    swarmalatorThetaVel N b E K (fun j ↦ β j + (m j : ℝ) * (2 * Real.pi)) x θ i =
      swarmalatorThetaVel N b E K β x θ i := by
  simpa using swarmalatorThetaVel_shift N b E K β x θ m 0 0 i

private lemma abs_vel_le_aux (N : ℕ) (b E c : ℝ) (p u v : Fin N → ℝ) (i : Fin N) :
    |E + b * Real.sin (p i - u i) +
        (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i)| ≤
      |E| + |b| + |c| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hsum :
      ∑ j : Fin N, |Real.sin (u j - u i) * Real.cos (v j - v i)| ≤ ∑ _j : Fin N, (1 : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul]
    calc
      |Real.sin (u j - u i)| * |Real.cos (v j - v i)| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    |E + b * Real.sin (p i - u i) +
        (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i)|
        ≤ |E + b * Real.sin (p i - u i)| +
          |(c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i)| :=
            abs_add_le _ _
    _ ≤ (|E| + |b| * |Real.sin (p i - u i)|) +
          |c / (N : ℝ)| * |∑ j : Fin N, Real.sin (u j - u i) * Real.cos (v j - v i)| := by
            rw [abs_mul]
            exact add_le_add ((abs_add_le _ _).trans (by rw [abs_mul])) le_rfl
    _ ≤ (|E| + |b| * 1) + (|c| / (N : ℝ)) *
          ∑ j : Fin N, |Real.sin (u j - u i) * Real.cos (v j - v i)| := by
            rw [abs_div, abs_of_pos hN]
            exact add_le_add
              (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
    _ ≤ (|E| + |b|) + (|c| / (N : ℝ)) * ∑ _j : Fin N, (1 : ℝ) := by
            rw [mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = |E| + |b| + |c| := by
            simp [Finset.sum_const, nsmul_eq_mul, div_mul_cancel₀ _ hN.ne', add_assoc]

/-- Uniform bound on the spatial velocity `swarmalatorXVel`. -/
theorem abs_swarmalatorXVel_le (N : ℕ) (b E J : ℝ) (α x θ : Fin N → ℝ) (i : Fin N) :
    |swarmalatorXVel N b E J α x θ i| ≤ |E| + |b| + |J| := by
  rw [swarmalatorXVel_apply]
  exact abs_vel_le_aux N b E J α x θ i

/-- Uniform bound on the phase velocity `swarmalatorThetaVel`. -/
theorem abs_swarmalatorThetaVel_le (N : ℕ) (b E K : ℝ) (β x θ : Fin N → ℝ) (i : Fin N) :
    |swarmalatorThetaVel N b E K β x θ i| ≤ |E| + |b| + |K| := by
  rw [swarmalatorThetaVel_apply]
  exact abs_vel_le_aux N b E K β θ x i

private lemma abs_sin_mul_cos_sub_le {u₁ u₂ v₁ v₂ : ℝ} :
    |Real.sin u₁ * Real.cos v₁ - Real.sin u₂ * Real.cos v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := by
  have hsplit :
      Real.sin u₁ * Real.cos v₁ - Real.sin u₂ * Real.cos v₂ =
        (Real.sin u₁ - Real.sin u₂) * Real.cos v₁ +
          Real.sin u₂ * (Real.cos v₁ - Real.cos v₂) := by
    ring
  have hsin : |Real.sin u₁ - Real.sin u₂| ≤ |u₁ - u₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u₁ u₂
  have hcos : |Real.cos v₁ - Real.cos v₂| ≤ |v₁ - v₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul v₁ v₂
  rw [hsplit]
  calc
    |(Real.sin u₁ - Real.sin u₂) * Real.cos v₁ + Real.sin u₂ * (Real.cos v₁ - Real.cos v₂)|
        ≤ |(Real.sin u₁ - Real.sin u₂) * Real.cos v₁| +
          |Real.sin u₂ * (Real.cos v₁ - Real.cos v₂)| := abs_add_le _ _
    _ = |Real.sin u₁ - Real.sin u₂| * |Real.cos v₁| +
          |Real.sin u₂| * |Real.cos v₁ - Real.cos v₂| := by rw [abs_mul, abs_mul]
    _ ≤ |u₁ - u₂| * 1 + 1 * |v₁ - v₂| :=
          add_le_add (mul_le_mul hsin (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul (Real.abs_sin_le_one _) hcos (abs_nonneg _) zero_le_one)
    _ = |u₁ - u₂| + |v₁ - v₂| := by ring

private lemma dist_vel_aux (N : ℕ) (b E c : ℝ) (p : Fin N → ℝ)
    (u₁ v₁ u₂ v₂ : Fin N → ℝ) (D : ℝ)
    (hu : ∀ k : Fin N, |u₁ k - u₂ k| ≤ D) (hv : ∀ k : Fin N, |v₁ k - v₂ k| ≤ D) :
    ∀ i : Fin N,
      dist (E + b * Real.sin (p i - u₁ i) +
          (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i))
        (E + b * Real.sin (p i - u₂ i) +
          (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)) ≤
        (|b| + 4 * |c|) * D := by
  intro i
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hsum_sub :
      (∑ j : Fin N, Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i)) -
          (∑ j : Fin N, Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)) =
        ∑ j : Fin N,
          (Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
            Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)) :=
    (Finset.sum_sub_distrib _ _).symm
  have hdiff :
      (E + b * Real.sin (p i - u₁ i) +
          (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i)) -
        (E + b * Real.sin (p i - u₂ i) +
          (c / (N : ℝ)) * ∑ j : Fin N, Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)) =
        b * (Real.sin (p i - u₁ i) - Real.sin (p i - u₂ i)) +
          (c / (N : ℝ)) * ∑ j : Fin N,
            (Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
              Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)) := by
    rw [← hsum_sub]
    ring
  have hpin : |Real.sin (p i - u₁ i) - Real.sin (p i - u₂ i)| ≤ D := by
    have h := Real.lipschitzWith_sin.dist_le_mul (p i - u₁ i) (p i - u₂ i)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (p i - u₁ i) - (p i - u₂ i) = -(u₁ i - u₂ i) by ring, abs_neg] at h
    exact h.trans (hu i)
  have hterm :
      ∑ j : Fin N,
          |Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
            Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)| ≤
        ∑ _j : Fin N, (4 * D) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : (u₁ j - u₁ i) - (u₂ j - u₂ i) = (u₁ j - u₂ j) - (u₁ i - u₂ i) := by ring
    have h2 : (v₁ j - v₁ i) - (v₂ j - v₂ i) = (v₁ j - v₂ j) - (v₁ i - v₂ i) := by ring
    calc
      |Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
          Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)|
          ≤ |(u₁ j - u₁ i) - (u₂ j - u₂ i)| + |(v₁ j - v₁ i) - (v₂ j - v₂ i)| :=
            abs_sin_mul_cos_sub_le
      _ ≤ (|u₁ j - u₂ j| + |u₁ i - u₂ i|) + (|v₁ j - v₂ j| + |v₁ i - v₂ i|) := by
            rw [h1, h2]
            exact add_le_add (abs_sub _ _) (abs_sub _ _)
      _ ≤ (D + D) + (D + D) :=
            add_le_add (add_le_add (hu j) (hu i)) (add_le_add (hv j) (hv i))
      _ = 4 * D := by ring
  rw [Real.dist_eq, hdiff]
  calc
    |b * (Real.sin (p i - u₁ i) - Real.sin (p i - u₂ i)) +
        (c / (N : ℝ)) * ∑ j : Fin N,
          (Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
            Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i))|
        ≤ |b * (Real.sin (p i - u₁ i) - Real.sin (p i - u₂ i))| +
          |(c / (N : ℝ)) * ∑ j : Fin N,
            (Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
              Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i))| := abs_add_le _ _
    _ ≤ |b| * |Real.sin (p i - u₁ i) - Real.sin (p i - u₂ i)| +
          (|c| / (N : ℝ)) * ∑ j : Fin N,
            |Real.sin (u₁ j - u₁ i) * Real.cos (v₁ j - v₁ i) -
              Real.sin (u₂ j - u₂ i) * Real.cos (v₂ j - v₂ i)| := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hN]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (by positivity))
    _ ≤ |b| * D + (|c| / (N : ℝ)) * ∑ _j : Fin N, (4 * D) :=
          add_le_add (mul_le_mul_of_nonneg_left hpin (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hterm (by positivity))
    _ = (|b| + 4 * |c|) * D := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN.ne']

/-- Distance bound for `swarmalatorXVel` with respect to `(x, θ)`. -/
theorem dist_swarmalatorXVel_le (N : ℕ) (b E J : ℝ) (α : Fin N → ℝ)
    (p₁ p₂ : (Fin N → ℝ) × (Fin N → ℝ)) :
    dist (swarmalatorXVel N b E J α p₁.1 p₁.2) (swarmalatorXVel N b E J α p₂.1 p₂.2) ≤
      (|b| + 4 * |J|) * dist p₁ p₂ := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simp only [swarmalatorXVel_apply]
  refine dist_vel_aux N b E J α p₁.1 p₁.2 p₂.1 p₂.2 (dist p₁ p₂) ?_ ?_ i
  · intro k
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist p₁.1 p₂.1 k).trans
      ((le_max_left (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)).trans_eq Prod.dist_eq.symm)
  · intro k
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist p₁.2 p₂.2 k).trans
      ((le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)).trans_eq Prod.dist_eq.symm)

/-- Distance bound for `swarmalatorThetaVel` with respect to `(x, θ)`. -/
theorem dist_swarmalatorThetaVel_le (N : ℕ) (b E K : ℝ) (β : Fin N → ℝ)
    (p₁ p₂ : (Fin N → ℝ) × (Fin N → ℝ)) :
    dist (swarmalatorThetaVel N b E K β p₁.1 p₁.2)
        (swarmalatorThetaVel N b E K β p₂.1 p₂.2) ≤
      (|b| + 4 * |K|) * dist p₁ p₂ := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simp only [swarmalatorThetaVel_apply]
  refine dist_vel_aux N b E K β p₁.2 p₁.1 p₂.2 p₂.1 (dist p₁ p₂) ?_ ?_ i
  · intro k
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist p₁.2 p₂.2 k).trans
      ((le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)).trans_eq Prod.dist_eq.symm)
  · intro k
    exact (Real.dist_eq _ _ ▸ dist_le_pi_dist p₁.1 p₂.1 k).trans
      ((le_max_left (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)).trans_eq Prod.dist_eq.symm)

/-- Global Lipschitz continuity of `swarmalatorXVel` with respect to `(x, θ)`. -/
theorem lipschitzWith_swarmalatorXVel (N : ℕ) (b E J : ℝ) (α : Fin N → ℝ) :
    LipschitzWith (Real.toNNReal (|b| + 4 * |J|))
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ swarmalatorXVel N b E J α p.1 p.2) :=
  LipschitzWith.of_dist_le' (dist_swarmalatorXVel_le N b E J α)

/-- Global Lipschitz continuity of `swarmalatorThetaVel` with respect to `(x, θ)`. -/
theorem lipschitzWith_swarmalatorThetaVel (N : ℕ) (b E K : ℝ) (β : Fin N → ℝ) :
    LipschitzWith (Real.toNNReal (|b| + 4 * |K|))
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ swarmalatorThetaVel N b E K β p.1 p.2) :=
  LipschitzWith.of_dist_le' (dist_swarmalatorThetaVel_le N b E K β)

/-- Global Lipschitz continuity of the coupled swarmalator vector field wrt `(x, θ)`. -/
theorem lipschitzWith_swarmalatorField (N : ℕ) (b E J K : ℝ) (α β : Fin N → ℝ) :
    LipschitzWith (Real.toNNReal (|b| + 4 * max |J| |K|))
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (swarmalatorXVel N b E J α p.1 p.2, swarmalatorThetaVel N b E K β p.1 p.2)) := by
  refine LipschitzWith.of_dist_le' fun p₁ p₂ ↦ ?_
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨(dist_swarmalatorXVel_le N b E J α p₁ p₂).trans ?_,
    (dist_swarmalatorThetaVel_le N b E K β p₁ p₂).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))) dist_nonneg
  · exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))) dist_nonneg

/-! ### 2. Order Parameters, Bounds, Erratum Witness, and Collective States -/

/-- Complex sum/anti-phase-wave order parameter $W_+ = N^{-1} \sum_j e^{i(x_j + \theta_j)}$. -/
noncomputable def orderMeanPlus (N : ℕ) (x θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (x + θ)

/-- Definitional unfolding of `orderMeanPlus`. -/
theorem orderMeanPlus_def (N : ℕ) :
    orderMeanPlus N = fun x θ ↦ Dynamics.kuramotoMeanField N (x + θ) := by
  unfold orderMeanPlus
  rfl

/-- Evaluation of `orderMeanPlus`. -/
@[simp]
theorem orderMeanPlus_apply (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanPlus N x θ = Dynamics.kuramotoMeanField N (x + θ) := by
  unfold orderMeanPlus
  rfl

/-- Complex difference/in-phase-wave order parameter
$W_- = N^{-1} \sum_j e^{i(x_j - \theta_j)}$. -/
noncomputable def orderMeanMinus (N : ℕ) (x θ : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (x - θ)

/-- Definitional unfolding of `orderMeanMinus`. -/
theorem orderMeanMinus_def (N : ℕ) :
    orderMeanMinus N = fun x θ ↦ Dynamics.kuramotoMeanField N (x - θ) := by
  unfold orderMeanMinus
  rfl

/-- Evaluation of `orderMeanMinus`. -/
@[simp]
theorem orderMeanMinus_apply (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanMinus N x θ = Dynamics.kuramotoMeanField N (x - θ) := by
  unfold orderMeanMinus
  rfl

/-- Real order parameter $S_+ = |W_+|$. -/
noncomputable def orderParamPlus (N : ℕ) (x θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (x + θ)

/-- Definitional unfolding of `orderParamPlus`. -/
theorem orderParamPlus_def (N : ℕ) :
    orderParamPlus N = fun x θ ↦ Dynamics.kuramotoOrderParam N (x + θ) := by
  unfold orderParamPlus
  rfl

/-- Evaluation of `orderParamPlus`. -/
@[simp]
theorem orderParamPlus_apply (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamPlus N x θ = Dynamics.kuramotoOrderParam N (x + θ) := by
  unfold orderParamPlus
  rfl

/-- Real order parameter $S_- = |W_-|$. -/
noncomputable def orderParamMinus (N : ℕ) (x θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (x - θ)

/-- Definitional unfolding of `orderParamMinus`. -/
theorem orderParamMinus_def (N : ℕ) :
    orderParamMinus N = fun x θ ↦ Dynamics.kuramotoOrderParam N (x - θ) := by
  unfold orderParamMinus
  rfl

/-- Evaluation of `orderParamMinus`. -/
@[simp]
theorem orderParamMinus_apply (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamMinus N x θ = Dynamics.kuramotoOrderParam N (x - θ) := by
  unfold orderParamMinus
  rfl

/-- Complex spatial pinning mean field $Z_x = N^{-1} \sum_j e^{i(x_j - \alpha_j)}$. -/
noncomputable def pinMeanX (N : ℕ) (x α : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (x - α)

/-- Definitional unfolding of `pinMeanX`. -/
theorem pinMeanX_def (N : ℕ) :
    pinMeanX N = fun x α ↦ Dynamics.kuramotoMeanField N (x - α) := by
  unfold pinMeanX
  rfl

/-- Evaluation of `pinMeanX`. -/
@[simp]
theorem pinMeanX_apply (N : ℕ) (x α : Fin N → ℝ) :
    pinMeanX N x α = Dynamics.kuramotoMeanField N (x - α) := by
  unfold pinMeanX
  rfl

/-- Real spatial pinning order parameter $R_x = |Z_x|$. -/
noncomputable def pinOrderX (N : ℕ) (x α : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (x - α)

/-- Definitional unfolding of `pinOrderX`. -/
theorem pinOrderX_def (N : ℕ) :
    pinOrderX N = fun x α ↦ Dynamics.kuramotoOrderParam N (x - α) := by
  unfold pinOrderX
  rfl

/-- Evaluation of `pinOrderX`. -/
@[simp]
theorem pinOrderX_apply (N : ℕ) (x α : Fin N → ℝ) :
    pinOrderX N x α = Dynamics.kuramotoOrderParam N (x - α) := by
  unfold pinOrderX
  rfl

/-- Complex phase pinning mean field $Z_\theta = N^{-1} \sum_j e^{i(\theta_j - \beta_j)}$. -/
noncomputable def pinMeanTheta (N : ℕ) (θ β : Fin N → ℝ) : ℂ :=
  Dynamics.kuramotoMeanField N (θ - β)

/-- Definitional unfolding of `pinMeanTheta`. -/
theorem pinMeanTheta_def (N : ℕ) :
    pinMeanTheta N = fun θ β ↦ Dynamics.kuramotoMeanField N (θ - β) := by
  unfold pinMeanTheta
  rfl

/-- Evaluation of `pinMeanTheta`. -/
@[simp]
theorem pinMeanTheta_apply (N : ℕ) (θ β : Fin N → ℝ) :
    pinMeanTheta N θ β = Dynamics.kuramotoMeanField N (θ - β) := by
  unfold pinMeanTheta
  rfl

/-- Real phase pinning order parameter $R_\theta = |Z_\theta|$. -/
noncomputable def pinOrderTheta (N : ℕ) (θ β : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (θ - β)

/-- Definitional unfolding of `pinOrderTheta`. -/
theorem pinOrderTheta_def (N : ℕ) :
    pinOrderTheta N = fun θ β ↦ Dynamics.kuramotoOrderParam N (θ - β) := by
  unfold pinOrderTheta
  rfl

/-- Evaluation of `pinOrderTheta`. -/
@[simp]
theorem pinOrderTheta_apply (N : ℕ) (θ β : Fin N → ℝ) :
    pinOrderTheta N θ β = Dynamics.kuramotoOrderParam N (θ - β) := by
  unfold pinOrderTheta
  rfl

/-- `orderParamPlus` equals the norm of `orderMeanPlus`. -/
theorem orderParamPlus_eq_norm (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamPlus N x θ = ‖orderMeanPlus N x θ‖ := by
  rw [orderParamPlus_apply, orderMeanPlus_apply, Dynamics.kuramotoOrderParam_def]

/-- `orderParamMinus` equals the norm of `orderMeanMinus`. -/
theorem orderParamMinus_eq_norm (N : ℕ) (x θ : Fin N → ℝ) :
    orderParamMinus N x θ = ‖orderMeanMinus N x θ‖ := by
  rw [orderParamMinus_apply, orderMeanMinus_apply, Dynamics.kuramotoOrderParam_def]

/-- `pinOrderX` equals the norm of `pinMeanX`. -/
theorem pinOrderX_eq_norm (N : ℕ) (x α : Fin N → ℝ) :
    pinOrderX N x α = ‖pinMeanX N x α‖ := by
  rw [pinOrderX_apply, pinMeanX_apply, Dynamics.kuramotoOrderParam_def]

/-- `pinOrderTheta` equals the norm of `pinMeanTheta`. -/
theorem pinOrderTheta_eq_norm (N : ℕ) (θ β : Fin N → ℝ) :
    pinOrderTheta N θ β = ‖pinMeanTheta N θ β‖ := by
  rw [pinOrderTheta_apply, pinMeanTheta_apply, Dynamics.kuramotoOrderParam_def]

/-- Nonnegativity of `orderParamPlus`. -/
theorem orderParamPlus_nonneg (N : ℕ) (x θ : Fin N → ℝ) : 0 ≤ orderParamPlus N x θ := by
  rw [orderParamPlus_apply]
  exact Dynamics.kuramotoOrderParam_nonneg N (x + θ)

/-- Upper bound `orderParamPlus ≤ 1`. -/
theorem orderParamPlus_le_one (N : ℕ) (x θ : Fin N → ℝ) : orderParamPlus N x θ ≤ 1 := by
  rw [orderParamPlus_apply]
  exact Dynamics.kuramotoOrderParam_le_one N (x + θ)

/-- Nonnegativity of `orderParamMinus`. -/
theorem orderParamMinus_nonneg (N : ℕ) (x θ : Fin N → ℝ) : 0 ≤ orderParamMinus N x θ := by
  rw [orderParamMinus_apply]
  exact Dynamics.kuramotoOrderParam_nonneg N (x - θ)

/-- Upper bound `orderParamMinus ≤ 1`. -/
theorem orderParamMinus_le_one (N : ℕ) (x θ : Fin N → ℝ) : orderParamMinus N x θ ≤ 1 := by
  rw [orderParamMinus_apply]
  exact Dynamics.kuramotoOrderParam_le_one N (x - θ)

/-- Nonnegativity of `pinOrderX`. -/
theorem pinOrderX_nonneg (N : ℕ) (x α : Fin N → ℝ) : 0 ≤ pinOrderX N x α := by
  rw [pinOrderX_apply]
  exact Dynamics.kuramotoOrderParam_nonneg N (x - α)

/-- Upper bound `pinOrderX ≤ 1`. -/
theorem pinOrderX_le_one (N : ℕ) (x α : Fin N → ℝ) : pinOrderX N x α ≤ 1 := by
  rw [pinOrderX_apply]
  exact Dynamics.kuramotoOrderParam_le_one N (x - α)

/-- Nonnegativity of `pinOrderTheta`. -/
theorem pinOrderTheta_nonneg (N : ℕ) (θ β : Fin N → ℝ) : 0 ≤ pinOrderTheta N θ β := by
  rw [pinOrderTheta_apply]
  exact Dynamics.kuramotoOrderParam_nonneg N (θ - β)

/-- Upper bound `pinOrderTheta ≤ 1`. -/
theorem pinOrderTheta_le_one (N : ℕ) (θ β : Fin N → ℝ) : pinOrderTheta N θ β ≤ 1 := by
  rw [pinOrderTheta_apply]
  exact Dynamics.kuramotoOrderParam_le_one N (θ - β)

/-- Explicit `N = 2` pinned configuration attaining `pinOrderX = 1`. -/
theorem pinOrderX_two_pinned : pinOrderX 2 (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  rw [pinOrderX_apply, sub_self]
  exact Dynamics.kuramotoOrderParam_const (by norm_num) 0

/-- Explicit `N = 2` antipodal configuration attaining `pinOrderX = 0`. -/
theorem pinOrderX_two_antipodal : pinOrderX 2 ![0, Real.pi] (fun _ ↦ 0) = 0 := by
  rw [pinOrderX_apply]
  have hsub : (![0, Real.pi] - (fun _ : Fin 2 ↦ (0 : ℝ))) = ![0, Real.pi] := by
    ext i
    simp
  rw [hsub]
  exact Dynamics.kuramotoOrderParam_two_zero_pi

/-- Explicit `N = 2` pinned configuration attaining `pinOrderTheta = 1`. -/
theorem pinOrderTheta_two_pinned : pinOrderTheta 2 (fun _ ↦ 0) (fun _ ↦ 0) = 1 := by
  rw [pinOrderTheta_apply, sub_self]
  exact Dynamics.kuramotoOrderParam_const (by norm_num) 0

/-- Explicit `N = 2` antipodal configuration attaining `pinOrderTheta = 0`. -/
theorem pinOrderTheta_two_antipodal : pinOrderTheta 2 ![0, Real.pi] (fun _ ↦ 0) = 0 := by
  rw [pinOrderTheta_apply]
  have hsub : (![0, Real.pi] - (fun _ : Fin 2 ↦ (0 : ℝ))) = ![0, Real.pi] := by
    ext i
    simp
  rw [hsub]
  exact Dynamics.kuramotoOrderParam_two_zero_pi

/-- Refutation of the strict lower bound `0 < R_x` for all nonempty finite ensembles. -/
theorem not_forall_zero_lt_pinOrderX :
    ¬ ∀ (N : ℕ) (x α : Fin N → ℝ), 0 < N → 0 < pinOrderX N x α := by
  intro h
  have hlt := h 2 ![0, Real.pi] (fun _ ↦ 0) (by norm_num)
  rw [pinOrderX_two_antipodal] at hlt
  exact lt_irrefl 0 hlt

/-- Refutation of the strict upper bound `R_x < 1` for all nonempty finite ensembles. -/
theorem not_forall_pinOrderX_lt_one :
    ¬ ∀ (N : ℕ) (x α : Fin N → ℝ), 0 < N → pinOrderX N x α < 1 := by
  intro h
  have hlt := h 2 (fun _ ↦ 0) (fun _ ↦ 0) (by norm_num)
  rw [pinOrderX_two_pinned] at hlt
  exact lt_irrefl 1 hlt

/-- Refutation of the strict-inequality claim `0 < R_x < 1` for all nonempty finite ensembles. -/
theorem not_forall_pinOrderX_strict_bounds :
    ¬ ∀ (N : ℕ) (x α : Fin N → ℝ), 0 < N → 0 < pinOrderX N x α ∧ pinOrderX N x α < 1 := by
  intro h
  exact not_forall_pinOrderX_lt_one fun N x α hN ↦ (h N x α hN).2

/-- Refutation of the strict-inequality claim `0 < R_θ < 1` for all nonempty finite ensembles. -/
theorem not_forall_pinOrderTheta_strict_bounds :
    ¬ ∀ (N : ℕ) (θ β : Fin N → ℝ),
      0 < N → 0 < pinOrderTheta N θ β ∧ pinOrderTheta N θ β < 1 := by
  intro h
  have hlt := (h 2 (fun _ ↦ 0) (fun _ ↦ 0) (by norm_num)).2
  rw [pinOrderTheta_two_pinned] at hlt
  exact lt_irrefl 1 hlt

private lemma kuramotoOrderParam_eq_one_of_const_mod_two_pi {N : ℕ} (hN : 0 < N)
    {ϕ : Fin N → ℝ} (C : ℝ) (hϕ : ∀ i : Fin N, ∃ k : ℤ, ϕ i = C + 2 * Real.pi * (k : ℝ)) :
    Dynamics.kuramotoOrderParam N ϕ = 1 := by
  classical
  have hsum :
      (∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ))) =
        ∑ _j : Fin N, Complex.exp (Complex.I * (C : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hϕ j with ⟨k, hk⟩
    have hmul :
        Complex.I * (ϕ j : ℂ) =
          Complex.I * (C : ℂ) + ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      rw [hk]
      push_cast
      ring
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      rw [← zero_add ((k : ℝ) * (2 * Real.pi)), Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [← zero_add ((k : ℝ) * (2 * Real.pi)), Real.sin_add_int_mul_two_pi, Real.sin_zero]
    have hexp : Complex.exp (((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
      rw [Complex.exp_ofReal_mul_I, hcos, hsin]
      simp
    rw [hmul, Complex.exp_add, hexp, mul_one]
  have hmean : Dynamics.kuramotoMeanField N ϕ = Complex.exp (Complex.I * (C : ℂ)) := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Dynamics.kuramotoMeanField_def, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ hN', one_mul]
  rw [Dynamics.kuramotoOrderParam_def, hmean]
  simp

/-- In any nonempty pinned state modulo $2\pi$, both pinning order parameters equal $1$. -/
theorem pinOrder_eq_one_of_pinned {N : ℕ} (hN : 0 < N) (x α θ β : Fin N → ℝ)
    (hx : ∀ i : Fin N, ∃ k : ℤ, x i - α i = 2 * Real.pi * (k : ℝ))
    (hθ : ∀ i : Fin N, ∃ k : ℤ, θ i - β i = 2 * Real.pi * (k : ℝ)) :
    pinOrderX N x α = 1 ∧ pinOrderTheta N θ β = 1 := by
  refine ⟨?_, ?_⟩
  · rw [pinOrderX_apply]
    refine kuramotoOrderParam_eq_one_of_const_mod_two_pi hN 0 fun i ↦ ?_
    simpa [zero_add] using hx i
  · rw [pinOrderTheta_apply]
    refine kuramotoOrderParam_eq_one_of_const_mod_two_pi hN 0 fun i ↦ ?_
    simpa [zero_add] using hθ i

/-- In an anti-phase-wave configuration $x_i + \theta_i = C + 2\pi k_i$, $S_+ = 1$. -/
theorem orderParamPlus_eq_one_of_antiPhaseWave {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ)
    (C : ℝ) (k : Fin N → ℤ) (h : ∀ i : Fin N, x i + θ i = C + 2 * Real.pi * (k i : ℝ)) :
    orderParamPlus N x θ = 1 := by
  rw [orderParamPlus_apply]
  exact kuramotoOrderParam_eq_one_of_const_mod_two_pi hN C fun i ↦ ⟨k i, h i⟩

/-- In an in-phase-wave configuration $x_i - \theta_i = C + 2\pi k_i$, $S_- = 1$. -/
theorem orderParamMinus_eq_one_of_inPhaseWave {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ)
    (C : ℝ) (k : Fin N → ℤ) (h : ∀ i : Fin N, x i - θ i = C + 2 * Real.pi * (k i : ℝ)) :
    orderParamMinus N x θ = 1 := by
  rw [orderParamMinus_apply]
  exact kuramotoOrderParam_eq_one_of_const_mod_two_pi hN C fun i ↦ ⟨k i, h i⟩

/-- Exact anti-phase correlation $x_i = -\theta_i + C$ yields $S_+ = 1$. -/
theorem orderParamPlus_eq_one_of_neg_add_const {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ)
    (C : ℝ) (h : ∀ i : Fin N, x i = -θ i + C) :
    orderParamPlus N x θ = 1 := by
  refine orderParamPlus_eq_one_of_antiPhaseWave hN x θ C 0 fun i ↦ ?_
  simp [h i]

/-- Exact in-phase correlation $x_i = \theta_i + C$ yields $S_- = 1$. -/
theorem orderParamMinus_eq_one_of_add_const {N : ℕ} (hN : 0 < N) (x θ : Fin N → ℝ)
    (C : ℝ) (h : ∀ i : Fin N, x i = θ i + C) :
    orderParamMinus N x θ = 1 := by
  refine orderParamMinus_eq_one_of_inPhaseWave hN x θ C 0 fun i ↦ ?_
  simp [h i]

/-- Explicit $N = 4$ finite pinned-async witness with $(R_x, R_\theta) = (1, 1)$ and
$(S_+, S_-) = (0, 0)$. -/
theorem finite_pinned_async_witness :
    let α : Fin 4 → ℝ := fun j ↦ Real.pi * (j : ℝ) / 2
    let β : Fin 4 → ℝ := fun j ↦ Real.pi * (j : ℝ)
    pinOrderX 4 α α = 1 ∧ pinOrderTheta 4 β β = 1 ∧
      orderParamPlus 4 α β = 0 ∧ orderParamMinus 4 α β = 0 := by
  intro α β
  have hpin := pinOrder_eq_one_of_pinned (N := 4) (by norm_num) α α β β
    (fun i ↦ ⟨0, by simp⟩) (fun i ↦ ⟨0, by simp⟩)
  have hc0 : ((0 : Fin 4) : ℝ) = 0 := by norm_num
  have hc1 : ((1 : Fin 4) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 4) : ℝ) = 2 := by norm_num
  have hc3 : ((3 : Fin 4) : ℝ) = 3 := by norm_num
  have hsumPlus :
      (∑ j : Fin 4, Complex.exp (Complex.I * (((α + β) j : ℝ) : ℂ))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [α, β, Pi.add_apply, hc0, hc1, hc2, hc3]
    have h0 : Complex.exp (Complex.I * ((Real.pi * 0 / 2 + Real.pi * 0 : ℝ) : ℂ)) = 1 := by
      simp
    have h1 :
        Complex.exp (Complex.I * ((Real.pi * 1 / 2 + Real.pi * 1 : ℝ) : ℂ)) = -Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha : Real.pi * 1 / 2 + Real.pi * 1 = Real.pi / 2 + Real.pi := by ring
      rw [ha, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h2 : Complex.exp (Complex.I * ((Real.pi * 2 / 2 + Real.pi * 2 : ℝ) : ℂ)) = -1 := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha : Real.pi * 2 / 2 + Real.pi * 2 = Real.pi + 2 * Real.pi := by ring
      rw [ha, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]
      simp
    have h3 :
        Complex.exp (Complex.I * ((Real.pi * 3 / 2 + Real.pi * 3 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha : Real.pi * 3 / 2 + Real.pi * 3 = Real.pi / 2 + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h0, h1, h2, h3]
    ring
  have hsumMinus :
      (∑ j : Fin 4, Complex.exp (Complex.I * (((α - β) j : ℝ) : ℂ))) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [α, β, Pi.sub_apply, hc0, hc1, hc2, hc3]
    have h0 : Complex.exp (Complex.I * ((Real.pi * 0 / 2 - Real.pi * 0 : ℝ) : ℂ)) = 1 := by
      simp
    have h1 :
        Complex.exp (Complex.I * ((Real.pi * 1 / 2 - Real.pi * 1 : ℝ) : ℂ)) = -Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha : Real.pi * 1 / 2 - Real.pi * 1 = -(Real.pi / 2) := by ring
      rw [ha, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have h2 : Complex.exp (Complex.I * ((Real.pi * 2 / 2 - Real.pi * 2 : ℝ) : ℂ)) = -1 := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha : Real.pi * 2 / 2 - Real.pi * 2 = -Real.pi := by ring
      rw [ha, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      simp
    have h3 :
        Complex.exp (Complex.I * ((Real.pi * 3 / 2 - Real.pi * 3 : ℝ) : ℂ)) = Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      have ha :
          Real.pi * 3 / 2 - Real.pi * 3 = Real.pi / 2 + ((-1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [ha, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [h0, h1, h2, h3]
    ring
  refine ⟨hpin.1, hpin.2, ?_, ?_⟩
  · rw [orderParamPlus_apply, Dynamics.kuramotoOrderParam_def,
      Dynamics.kuramotoMeanField_def, hsumPlus]
    simp
  · rw [orderParamMinus_apply, Dynamics.kuramotoOrderParam_def,
      Dynamics.kuramotoMeanField_def, hsumMinus]
    simp

/-- In a synchronized state $x_i = c_1$ and $\theta_i = c_2$ ($N > 0$), $S_+ = S_- = 1$. -/
theorem orderParam_eq_one_of_sync {N : ℕ} (hN : 0 < N) (c₁ c₂ : ℝ) :
    orderParamPlus N (fun _ ↦ c₁) (fun _ ↦ c₂) = 1 ∧
      orderParamMinus N (fun _ ↦ c₁) (fun _ ↦ c₂) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [orderParamPlus_apply]
    exact Dynamics.kuramotoOrderParam_const hN (c₁ + c₂)
  · rw [orderParamMinus_apply]
    exact Dynamics.kuramotoOrderParam_const hN (c₁ - c₂)

/-! ### 3. Exact Order-Parameter Reformulation ($b = 1$) -/

private lemma kuramotoMeanField_mul_exp_neg_im (N : ℕ) (ϕ : Fin N → ℝ) (φ : ℝ) :
    (Dynamics.kuramotoMeanField N ϕ * Complex.exp (-Complex.I * (φ : ℂ))).im =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (ϕ j - φ) := by
  rw [Dynamics.kuramotoMeanField_def, mul_assoc, Finset.sum_mul]
  have hsum :
      (∑ j : Fin N, Complex.exp (Complex.I * (ϕ j : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) =
        ∑ j : Fin N, Complex.exp (((ϕ j - φ : ℝ) : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsum, ← Complex.ofReal_inv (N : ℝ), Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- Complex order-parameter reformulation of the spatial velocity equation ($b = 1$). -/
theorem swarmalatorXVel_eq_complex (N : ℕ) (E J : ℝ) (α x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorXVel N 1 E J α x θ i =
      E + Real.sin (α i - x i) +
        (J / 2) *
          ((orderMeanPlus N x θ * Complex.exp (-Complex.I * ((x i + θ i : ℝ) : ℂ))).im +
            (orderMeanMinus N x θ * Complex.exp (-Complex.I * ((x i - θ i : ℝ) : ℂ))).im) := by
  rw [swarmalatorXVel_apply, one_mul, orderMeanPlus_apply, orderMeanMinus_apply,
    kuramotoMeanField_mul_exp_neg_im, kuramotoMeanField_mul_exp_neg_im]
  have hcomb :
      (J / 2) * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x + θ) j - (x i + θ i)) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x - θ) j - (x i - θ i))) =
        (J / (N : ℝ)) * ∑ j : Fin N,
          ((Real.sin ((x j + θ j) - (x i + θ i)) +
            Real.sin ((x j - θ j) - (x i - θ i))) / 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hcomb]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (x j + θ j) - (x i + θ i) = (x j - x i) + (θ j - θ i) := by ring
  have hm : (x j - θ j) - (x i - θ i) = (x j - x i) - (θ j - θ i) := by ring
  rw [hp, hm, Real.sin_add (x j - x i) (θ j - θ i), Real.sin_sub (x j - x i) (θ j - θ i)]
  ring

/-- Complex order-parameter reformulation of the phase velocity equation ($b = 1$). -/
theorem swarmalatorThetaVel_eq_complex (N : ℕ) (E K : ℝ) (β x θ : Fin N → ℝ) (i : Fin N) :
    swarmalatorThetaVel N 1 E K β x θ i =
      E + Real.sin (β i - θ i) +
        (K / 2) *
          ((orderMeanPlus N x θ * Complex.exp (-Complex.I * ((x i + θ i : ℝ) : ℂ))).im -
            (orderMeanMinus N x θ * Complex.exp (-Complex.I * ((x i - θ i : ℝ) : ℂ))).im) := by
  rw [swarmalatorThetaVel_apply, one_mul, orderMeanPlus_apply, orderMeanMinus_apply,
    kuramotoMeanField_mul_exp_neg_im, kuramotoMeanField_mul_exp_neg_im]
  have hcomb :
      (K / 2) * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x + θ) j - (x i + θ i)) -
          (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin ((x - θ) j - (x i - θ i))) =
        (K / (N : ℝ)) * ∑ j : Fin N,
          ((Real.sin ((x j + θ j) - (x i + θ i)) -
            Real.sin ((x j - θ j) - (x i - θ i))) / 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hcomb]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hp : (x j + θ j) - (x i + θ i) = (θ j - θ i) + (x j - x i) := by ring
  have hm : (x j - θ j) - (x i - θ i) = -((θ j - θ i) - (x j - x i)) := by ring
  rw [hp, hm, Real.sin_neg, Real.sin_add (θ j - θ i) (x j - x i),
    Real.sin_sub (θ j - θ i) (x j - x i)]
  ring

/-- Polar decomposition of `orderMeanPlus` using `Complex.arg`. -/
theorem orderMeanPlus_eq_polar_arg (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanPlus N x θ =
      (orderParamPlus N x θ : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (orderMeanPlus N x θ) : ℂ)) := by
  rw [orderParamPlus_eq_norm, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (orderMeanPlus N x θ)).symm

/-- Polar decomposition of `orderMeanMinus` using `Complex.arg`. -/
theorem orderMeanMinus_eq_polar_arg (N : ℕ) (x θ : Fin N → ℝ) :
    orderMeanMinus N x θ =
      (orderParamMinus N x θ : ℂ) *
        Complex.exp (Complex.I * (Complex.arg (orderMeanMinus N x θ) : ℂ)) := by
  rw [orderParamMinus_eq_norm, mul_comm Complex.I]
  exact (Complex.norm_mul_exp_arg_mul_I (orderMeanMinus N x θ)).symm

/-- Existence of a real polar phase angle $\Phi_+$ for `orderMeanPlus`. -/
theorem exists_orderMeanPlus_polar (N : ℕ) (x θ : Fin N → ℝ) :
    ∃ Φ_plus : ℝ,
      orderMeanPlus N x θ =
        (orderParamPlus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_plus : ℂ)) :=
  ⟨Complex.arg (orderMeanPlus N x θ), orderMeanPlus_eq_polar_arg N x θ⟩

/-- Existence of a real polar phase angle $\Phi_-$ for `orderMeanMinus`. -/
theorem exists_orderMeanMinus_polar (N : ℕ) (x θ : Fin N → ℝ) :
    ∃ Φ_minus : ℝ,
      orderMeanMinus N x θ =
        (orderParamMinus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_minus : ℂ)) :=
  ⟨Complex.arg (orderMeanMinus N x θ), orderMeanMinus_eq_polar_arg N x θ⟩

private lemma polar_mul_exp_neg_im {W : ℂ} {S Φ φ : ℝ}
    (hW : W = (S : ℂ) * Complex.exp (Complex.I * (Φ : ℂ))) :
    (W * Complex.exp (-Complex.I * (φ : ℂ))).im = S * Real.sin (Φ - φ) := by
  rw [hW, mul_assoc, ← Complex.exp_add]
  have hexp :
      Complex.I * (Φ : ℂ) + -Complex.I * (φ : ℂ) = ((Φ - φ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Polar-angle order-parameter reformulation of the spatial velocity ($b = 1$). -/
theorem swarmalatorXVel_eq_polar (N : ℕ) (E J : ℝ) (α x θ : Fin N → ℝ)
    {Φ_plus Φ_minus : ℝ}
    (hplus :
      orderMeanPlus N x θ =
        (orderParamPlus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_plus : ℂ)))
    (hminus :
      orderMeanMinus N x θ =
        (orderParamMinus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_minus : ℂ)))
    (i : Fin N) :
    swarmalatorXVel N 1 E J α x θ i =
      E + Real.sin (α i - x i) +
        (J / 2) * orderParamPlus N x θ * Real.sin (Φ_plus - (x i + θ i)) +
        (J / 2) * orderParamMinus N x θ * Real.sin (Φ_minus - (x i - θ i)) := by
  rw [swarmalatorXVel_eq_complex, polar_mul_exp_neg_im hplus, polar_mul_exp_neg_im hminus]
  ring

/-- Polar-angle order-parameter reformulation of the phase velocity ($b = 1$). -/
theorem swarmalatorThetaVel_eq_polar (N : ℕ) (E K : ℝ) (β x θ : Fin N → ℝ)
    {Φ_plus Φ_minus : ℝ}
    (hplus :
      orderMeanPlus N x θ =
        (orderParamPlus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_plus : ℂ)))
    (hminus :
      orderMeanMinus N x θ =
        (orderParamMinus N x θ : ℂ) * Complex.exp (Complex.I * (Φ_minus : ℂ)))
    (i : Fin N) :
    swarmalatorThetaVel N 1 E K β x θ i =
      E + Real.sin (β i - θ i) +
        (K / 2) * orderParamPlus N x θ * Real.sin (Φ_plus - (x i + θ i)) -
        (K / 2) * orderParamMinus N x θ * Real.sin (Φ_minus - (x i - θ i)) := by
  rw [swarmalatorThetaVel_eq_complex, polar_mul_exp_neg_im hplus, polar_mul_exp_neg_im hminus]
  ring

end Papers.arxiv_2312_07014
