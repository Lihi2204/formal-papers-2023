module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Numerical Discretization, Absorbing Boundaries, and Courant Condition (Appendix B)

This module formalizes Appendix B (`\label{AppendixB}`, Eqs. `(B.1)–(B.4)`) of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Second-order central finite-difference spatial Laplacian `(B.2)` (`discreteSpatialLaplacian`),
  `C²` convergence as `Δx → 0`, and `O(Δx^2)` Taylor truncation bound `≤ M Δx^2 / 12` on `C⁴`
  profiles.
- Explicit leapfrog time-stepping update `(B.1)–(B.2)` (`leapfrogNext`), discrete wave-equation
  rearrangement, and `C²` consistency with `phi4WaveOp`.
- Absorbing boundary residuals `(B.3)–(B.4)` (`absorbingResidualRight`, `absorbingResidualLeft`),
  exact absorption of right- and left-moving traveling profiles, and monochromatic residuals.
- Courant stability condition `Δt / Δx < 0.5` and lattice-point consistency checks for `L = 30`,
  `N_space = 1600`, `Δx = 0.0375`, and `Δt = L / (10 (N_space + 2))`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped Topology

/-! ## Numerical Discretization and Absorbing Boundary Conditions `(B.1)–(B.4)` -/

/-- Second-order central finite-difference spatial Laplacian `(B.2)`. -/
noncomputable def discreteSpatialLaplacian (φ : ℝ → ℝ → ℝ) (dx x t : ℝ) : ℝ :=
  (φ (x + dx) t - 2 * φ x t + φ (x - dx) t) / dx ^ 2

theorem discreteSpatialLaplacian_def : discreteSpatialLaplacian = fun φ dx x t ↦
    (φ (x + dx) t - 2 * φ x t + φ (x - dx) t) / dx ^ 2 := by rfl

@[simp] theorem discreteSpatialLaplacian_apply (φ : ℝ → ℝ → ℝ) (dx x t : ℝ) :
    discreteSpatialLaplacian φ dx x t = (φ (x + dx) t - 2 * φ x t + φ (x - dx) t) / dx ^ 2 := by
  rfl

/-- Explicit leapfrog time-stepping update for `(B.1)–(B.2)`. -/
noncomputable def leapfrogNext (φ_prev φ_curr : ℝ → ℝ) (dt dx x : ℝ) : ℝ :=
  2 * φ_curr x - φ_prev x +
    dt ^ 2 * ((φ_curr (x + dx) - 2 * φ_curr x + φ_curr (x - dx)) / dx ^ 2 -
      2 * φ_curr x * (φ_curr x ^ 2 - 1))

theorem leapfrogNext_def : leapfrogNext = fun φ_prev φ_curr dt dx x ↦
    2 * φ_curr x - φ_prev x +
      dt ^ 2 * ((φ_curr (x + dx) - 2 * φ_curr x + φ_curr (x - dx)) / dx ^ 2 -
        2 * φ_curr x * (φ_curr x ^ 2 - 1)) := by rfl

@[simp] theorem leapfrogNext_apply (φ_prev φ_curr : ℝ → ℝ) (dt dx x : ℝ) :
    leapfrogNext φ_prev φ_curr dt dx x = 2 * φ_curr x - φ_prev x +
      dt ^ 2 * ((φ_curr (x + dx) - 2 * φ_curr x + φ_curr (x - dx)) / dx ^ 2 -
        2 * φ_curr x * (φ_curr x ^ 2 - 1)) := by rfl

/-- Right absorbing boundary residual `(∂_t ϕ + ∂_x ϕ)|_{x = L/2, t}` in `(B.3)`. -/
noncomputable def absorbingResidualRight (φ : ℝ → ℝ → ℝ) (L t : ℝ) : ℝ :=
  deriv (fun s ↦ φ (L / 2) s) t + deriv (fun y ↦ φ y t) (L / 2)

theorem absorbingResidualRight_def : absorbingResidualRight = fun φ L t ↦
    deriv (fun s ↦ φ (L / 2) s) t + deriv (fun y ↦ φ y t) (L / 2) := by rfl

@[simp] theorem absorbingResidualRight_apply (φ : ℝ → ℝ → ℝ) (L t : ℝ) :
    absorbingResidualRight φ L t =
      deriv (fun s ↦ φ (L / 2) s) t + deriv (fun y ↦ φ y t) (L / 2) := by rfl

/-- Left absorbing boundary residual `(∂_t ϕ - ∂_x ϕ)|_{x = -L/2, t}` in `(B.4)`. -/
noncomputable def absorbingResidualLeft (φ : ℝ → ℝ → ℝ) (L t : ℝ) : ℝ :=
  deriv (fun s ↦ φ (-L / 2) s) t - deriv (fun y ↦ φ y t) (-L / 2)

theorem absorbingResidualLeft_def : absorbingResidualLeft = fun φ L t ↦
    deriv (fun s ↦ φ (-L / 2) s) t - deriv (fun y ↦ φ y t) (-L / 2) := by rfl

@[simp] theorem absorbingResidualLeft_apply (φ : ℝ → ℝ → ℝ) (L t : ℝ) :
    absorbingResidualLeft φ L t =
      deriv (fun s ↦ φ (-L / 2) s) t - deriv (fun y ↦ φ y t) (-L / 2) := by rfl

/-- Consistency of `discreteSpatialLaplacian` `(B.2)` as `Δx → 0` for any `C²` spatial profile. -/
theorem tendsto_discreteSpatialLaplacian {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφ : ContDiff ℝ 2 (fun y ↦ φ y t)) :
    Tendsto (fun dx : ℝ ↦ discreteSpatialLaplacian φ dx x t) (𝓝[≠] 0)
      (𝓝 (deriv (deriv (fun y ↦ φ y t)) x)) := by
  let f : ℝ → ℝ := fun y ↦ φ y t
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le (f := f)
    (a := x - 1) (b := x + 1) (fun z _ ↦ hφ.contDiffAt) (by linarith : 0 < ε / 3)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos hδ))] with dx hdx0 hball
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hdx0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
  have h1 := abs_lt.mp (lt_of_lt_of_le hball (min_le_left _ _))
  have hp := hbd x ⟨by linarith, by linarith⟩ (x + dx) ⟨by linarith, by linarith⟩
    (by simpa [abs_lt] using lt_of_lt_of_le hball (min_le_right _ _))
  have hm := hbd x ⟨by linarith, by linarith⟩ (x - dx) ⟨by linarith, by linarith⟩
    (by simpa [abs_neg, abs_lt] using lt_of_lt_of_le hball (min_le_right _ _))
  rw [TauCeti.taylorWithinEval_univ_two, show x + dx - x = dx by ring] at hp
  rw [TauCeti.taylorWithinEval_univ_two, show x - dx - x = -dx by ring] at hm
  have hcomb : discreteSpatialLaplacian φ dx x t - deriv (deriv f) x =
      ((f (x + dx) - (f x + deriv f x * dx + 1 / 2 * deriv (deriv f) x * dx ^ 2)) +
        (f (x - dx) - (f x + deriv f x * (-dx) + 1 / 2 * deriv (deriv f) x * (-dx) ^ 2))) /
        dx ^ 2 := by
    rw [discreteSpatialLaplacian_apply]; dsimp only [f]; field_simp [hdx0]; ring
  rw [Real.dist_eq, hcomb, abs_div, abs_of_pos (sq_pos_of_ne_zero hdx0)]
  have htri : |f (x + dx) - (f x + deriv f x * dx + 1 / 2 * deriv (deriv f) x * dx ^ 2) +
      (f (x - dx) - (f x + deriv f x * (-dx) + 1 / 2 * deriv (deriv f) x * (-dx) ^ 2))| ≤
      (2 * (ε / 3)) * dx ^ 2 := by
    linarith [abs_add_le
      (f (x + dx) - (f x + deriv f x * dx + 1 / 2 * deriv (deriv f) x * dx ^ 2))
      (f (x - dx) - (f x + deriv f x * (-dx) + 1 / 2 * deriv (deriv f) x * (-dx) ^ 2))]
  calc _ ≤ (2 * (ε / 3)) * dx ^ 2 / dx ^ 2 :=
        div_le_div_of_nonneg_right htri (sq_nonneg dx)
    _ = 2 * (ε / 3) := by field_simp [hdx0]
    _ < ε := by linarith

/-- Second-order `O(Δx^2)` Taylor truncation bound `≤ M Δx^2 / 12` for `discreteSpatialLaplacian`
on `C⁴` spatial profiles. -/
theorem abs_discreteSpatialLaplacian_sub_secondDeriv_le {φ : ℝ → ℝ → ℝ} {x t dx M : ℝ}
    (hdx : dx ≠ 0) (hφ : ContDiff ℝ 4 (fun y ↦ φ y t))
    (hM : ∀ y ∈ Icc (x - |dx|) (x + |dx|), |iteratedDeriv 4 (fun z ↦ φ z t) y| ≤ M) :
    |discreteSpatialLaplacian φ dx x t - deriv (deriv (fun y ↦ φ y t)) x| ≤
      M * dx ^ 2 / 12 := by
  let f : ℝ → ℝ := fun y ↦ φ y t
  have hsub : ∀ s : ℝ, |s| ≤ |dx| → uIoo x (x + s) ⊆ Icc (x - |dx|) (x + |dx|) := fun s hs y hy ↦ by
    rw [Set.uIoo, Set.mem_Ioo] at hy
    exact ⟨le_trans (le_inf (by linarith [abs_nonneg dx]) (by linarith [(abs_le.mp hs).1])) hy.1.le,
      le_trans hy.2.le (sup_le (by linarith [abs_nonneg dx]) (by linarith [(abs_le.mp hs).2]))⟩
  have hp := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 3) (M := M) (x₀ := x) (x := x + dx)
    (fun z _ ↦ hφ.contDiffAt) (fun z hz ↦ hM z (hsub dx le_rfl hz))
  have hm := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 3) (M := M) (x₀ := x) (x := x - dx)
    (fun z _ ↦ hφ.contDiffAt) (fun z hz ↦ hM z (hsub (-dx) (by rw [abs_neg]) hz))
  have h3 : ∀ y : ℝ, taylorWithinEval f 3 univ x y =
      f x + deriv f x * (y - x) + 1 / 2 * deriv (deriv f) x * (y - x) ^ 2 +
        1 / 6 * iteratedDeriv 3 f x * (y - x) ^ 3 := fun y ↦ by
    rw [taylorWithinEval_succ, TauCeti.taylorWithinEval_univ_two]
    norm_num [Nat.factorial, smul_eq_mul]; ring
  have h4 : |dx| ^ 4 = dx ^ 4 := by
    calc |dx| ^ 4 = (|dx| ^ 2) ^ 2 := by ring
      _ = (dx ^ 2) ^ 2 := by rw [sq_abs]
      _ = dx ^ 4 := by ring
  rw [h3, show x + dx - x = dx by ring, h4] at hp
  rw [h3, show x - dx - x = -dx by ring, abs_neg, h4] at hm
  norm_num [Nat.factorial] at hp hm
  have hcomb : discreteSpatialLaplacian φ dx x t - deriv (deriv f) x =
      ((f (x + dx) - (f x + deriv f x * dx + 1 / 2 * deriv (deriv f) x * dx ^ 2 +
          1 / 6 * iteratedDeriv 3 f x * dx ^ 3)) +
        (f (x - dx) - (f x + -(deriv f x * dx) + 1 / 2 * deriv (deriv f) x * dx ^ 2 +
          1 / 6 * iteratedDeriv 3 f x * (-dx) ^ 3))) / dx ^ 2 := by
    rw [discreteSpatialLaplacian_apply]; dsimp only [f]; field_simp [hdx]; ring
  rw [hcomb, abs_div, abs_of_pos (sq_pos_of_ne_zero hdx)]
  have htri := (abs_add_le
    (f (x + dx) - (f x + deriv f x * dx + 1 / 2 * deriv (deriv f) x * dx ^ 2 +
      1 / 6 * iteratedDeriv 3 f x * dx ^ 3))
    (f (x - dx) - (f x + -(deriv f x * dx) + 1 / 2 * deriv (deriv f) x * dx ^ 2 +
      1 / 6 * iteratedDeriv 3 f x * (-dx) ^ 3))).trans (by linarith : _ ≤ M * dx ^ 4 / 12)
  calc _ ≤ (M * dx ^ 4 / 12) / dx ^ 2 := div_le_div_of_nonneg_right htri (sq_nonneg dx)
    _ = M * dx ^ 2 / 12 := by field_simp [hdx]

/-- Exact discrete wave-equation rearrangement `(B.1)–(B.2)` of `leapfrogNext`. -/
theorem leapfrogNext_discrete_wave_eq {φ_prev φ_curr : ℝ → ℝ} {dt dx x : ℝ}
    (hdt : dt ≠ 0) (hdx : dx ≠ 0) :
    (leapfrogNext φ_prev φ_curr dt dx x - 2 * φ_curr x + φ_prev x) / dt ^ 2 -
      (φ_curr (x + dx) - 2 * φ_curr x + φ_curr (x - dx)) / dx ^ 2 +
      2 * φ_curr x * (φ_curr x ^ 2 - 1) = 0 := by
  rw [leapfrogNext_apply]; field_simp [hdt, hdx]; ring

/-- Consistency of the leapfrog wave-equation discretization `(B.1)–(B.2)` for any `C²` classical
solution of `phi4WaveOp φ x t = 0`. -/
theorem tendsto_leapfrog_truncation_zero {φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hφx : ContDiff ℝ 2 (fun y ↦ φ y t)) (hφt : ContDiff ℝ 2 (fun s ↦ φ x s))
    (hsol : phi4WaveOp φ x t = 0) :
    Tendsto (fun p : ℝ × ℝ ↦
      (φ x (t + p.1) - 2 * φ x t + φ x (t - p.1)) / p.1 ^ 2 -
        discreteSpatialLaplacian φ p.2 x t + 2 * φ x t * (φ x t ^ 2 - 1))
      (𝓝[≠] (0 : ℝ) ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun dt : ℝ ↦ (φ x (t + dt) - 2 * φ x t + φ x (t - dt)) / dt ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (fun s ↦ φ x s)) t)) :=
    tendsto_discreteSpatialLaplacian (φ := fun s _ ↦ φ x s) (x := t) (t := 0) hφt
  have hx : Tendsto (fun dx : ℝ ↦ discreteSpatialLaplacian φ dx x t)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (fun y ↦ φ y t)) x)) :=
    tendsto_discreteSpatialLaplacian hφx
  have hzero : deriv (deriv (fun s ↦ φ x s)) t - deriv (deriv (fun y ↦ φ y t)) x +
      2 * φ x t * (φ x t ^ 2 - 1) = 0 := by
    simpa [phi4WaveOp_apply] using hsol
  have htend := ((ht.comp (tendsto_fst (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ)))).sub
    (hx.comp (tendsto_snd (f := 𝓝[≠] (0 : ℝ)) (g := 𝓝[≠] (0 : ℝ))))).add
    (tendsto_const_nhds (x := 2 * φ x t * (φ x t ^ 2 - 1)))
  rwa [hzero] at htend

/-- Any right-moving traveling profile `f(x - t)` satisfies the right absorbing boundary condition
`(B.3)`. -/
theorem absorbingResidualRight_traveling_right {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (L t : ℝ) : absorbingResidualRight (fun x t ↦ f (x - t)) L t = 0 := by
  rw [absorbingResidualRight_apply]
  have h1 : HasDerivAt (fun s ↦ f (L / 2 - s)) (-deriv f (L / 2 - t)) t :=
    ((hf (L / 2 - t)).hasDerivAt.comp t
      ((hasDerivAt_const t (L / 2)).sub (hasDerivAt_id t))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ f (y - t)) (deriv f (L / 2 - t)) (L / 2) :=
    ((hf (L / 2 - t)).hasDerivAt.comp (L / 2)
      ((hasDerivAt_id (L / 2)).sub_const t)).congr_deriv (by ring)
  rw [h1.deriv, h2.deriv]; ring

/-- Any left-moving traveling profile `g(x + t)` satisfies the left absorbing boundary condition
`(B.4)`. -/
theorem absorbingResidualLeft_traveling_left {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (L t : ℝ) : absorbingResidualLeft (fun x t ↦ g (x + t)) L t = 0 := by
  rw [absorbingResidualLeft_apply]
  have h1 : HasDerivAt (fun s ↦ g (-L / 2 + s)) (deriv g (-L / 2 + t)) t :=
    ((hg (-L / 2 + t)).hasDerivAt.comp t
      ((hasDerivAt_const t (-L / 2)).add (hasDerivAt_id t))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y ↦ g (y + t)) (deriv g (-L / 2 + t)) (-L / 2) :=
    ((hg (-L / 2 + t)).hasDerivAt.comp (-L / 2)
      ((hasDerivAt_id (-L / 2)).add_const t)).congr_deriv (by ring)
  rw [h1.deriv, h2.deriv]; ring

/-- Exact right-boundary residual `(B.3)` for a right-moving monochromatic wave
`A cos(ω t - k x - δ)`, vanishing when the phase velocity `ω / k = 1`. -/
theorem absorbingResidualRight_wave (A ω k δ L t : ℝ) :
    absorbingResidualRight (fun x s ↦ A * Real.cos (ω * s - k * x - δ)) L t =
      A * (k - ω) * Real.sin (ω * t - k * (L / 2) - δ) := by
  rw [absorbingResidualRight_apply]
  have h1 : HasDerivAt (fun s ↦ A * Real.cos (ω * s - k * (L / 2) - δ))
      (-A * ω * Real.sin (ω * t - k * (L / 2) - δ)) t :=
    (((Real.hasDerivAt_cos _).comp t
      ((((hasDerivAt_id t).const_mul ω).sub_const _).sub_const _)).const_mul A).congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun y ↦ A * Real.cos (ω * t - k * y - δ))
      (A * k * Real.sin (ω * t - k * (L / 2) - δ)) (L / 2) :=
    (((Real.hasDerivAt_cos _).comp (L / 2)
      (((hasDerivAt_const _ (ω * t)).sub ((hasDerivAt_id (L / 2)).const_mul k)).sub_const
        _)).const_mul A).congr_deriv (by simp only [id_eq, Pi.sub_apply]; ring)
  rw [h1.deriv, h2.deriv]; ring

/-- Exact left-boundary residual `(B.4)` for a left-moving monochromatic wave
`A cos(ω t + k x - δ)`, vanishing when `ω = k`. -/
theorem absorbingResidualLeft_wave (A ω k δ L t : ℝ) :
    absorbingResidualLeft (fun x s ↦ A * Real.cos (ω * s + k * x - δ)) L t =
      A * (k - ω) * Real.sin (ω * t + k * (-L / 2) - δ) := by
  rw [absorbingResidualLeft_apply]
  have h1 : HasDerivAt (fun s ↦ A * Real.cos (ω * s + k * (-L / 2) - δ))
      (-A * ω * Real.sin (ω * t + k * (-L / 2) - δ)) t :=
    (((Real.hasDerivAt_cos _).comp t
      ((((hasDerivAt_id t).const_mul ω).add_const _).sub_const _)).const_mul A).congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun y ↦ A * Real.cos (ω * t + k * y - δ))
      (-A * k * Real.sin (ω * t + k * (-L / 2) - δ)) (-L / 2) :=
    (((Real.hasDerivAt_cos _).comp (-L / 2)
      (((hasDerivAt_const _ (ω * t)).add ((hasDerivAt_id (-L / 2)).const_mul k)).sub_const
        _)).const_mul A).congr_deriv (by simp only [id_eq, Pi.add_apply]; ring)
  rw [h1.deriv, h2.deriv]; ring

/-- Courant stability condition `Δt / Δx < 0.5` for `L = 30`, `N_space = 1600`, `Δx = 0.0375`. -/
theorem courant_ratio_lt_half : (30 : ℝ) / (10 * ((1600 : ℝ) + 2)) / 0.0375 < 0.5 := by
  norm_num

/-- Lattice-point check for `[0, L]` or `[-L/2, L/2]`: `30 / 0.0375 = 800 ≠ 1600`. -/
theorem lattice_single_width_div_dx : (30 : ℝ) / 0.0375 = 800 ∧ (800 : ℝ) ≠ 1600 := by
  norm_num

/-- Lattice-point reconciliation: `N_space = 1600` corresponds either to symmetric domain
`[-L, L]` of total width `2 * 30 = 60` with `Δx = 0.0375` or to `[-L/2, L/2]` with half-step
`0.0375 / 2 = 0.01875`. -/
theorem lattice_symmetric_width_div_dx :
    2 * (30 : ℝ) / 0.0375 = 1600 ∧ (30 : ℝ) / (0.0375 / 2) = 1600 := by
  norm_num

/-- Courant condition `Δt / Δx < 0.5` also holds under the half-step `Δx = 0.01875`. -/
theorem courant_ratio_half_dx_lt_half :
    (30 : ℝ) / (10 * ((1600 : ℝ) + 2)) / (0.0375 / 2) < 0.5 := by
  norm_num

end Papers.arxiv_2305_00497
