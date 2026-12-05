module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice,
"Error propagation in an explicit and an implicit numerical method for Volterra
integro-differential equations", arXiv:2307.12196v1, https://arxiv.org/abs/2307.12196v1.
Original paper copyright (c) 2023 J. S. C. Prentice, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_12196.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Error Propagation, Convergence, and Roundoff Analysis for the Implicit Volterra IDE Method

This module formalizes the error propagation recurrence, first-order global convergence, inverse
local-error reconstruction sequence, asymptotic consistency, and general/roundoff upper bounds for
the implicit Euler-trapezium discretization of first-order scalar Volterra integro-differential
equations
$$y'(x) = f(x, y(x)) + \int_{x_0}^x K(x, y(t), t)\,dt, \qquad x \in [x_0, x_f].$$

## Main declarations

* `Papers.arxiv_2307_12196.implicitDenom`, `Papers.arxiv_2307_12196.implicitAlphaInit`,
  `Papers.arxiv_2307_12196.implicitAlpha`, `Papers.arxiv_2307_12196.implicitModifiedError`,
  `Papers.arxiv_2307_12196.implicitModifiedErrorGen`,
  `Papers.arxiv_2307_12196.implicitGlobalError_one_mul_gen`,
  `Papers.arxiv_2307_12196.implicitGlobalError_one_mul`,
  `Papers.arxiv_2307_12196.implicitGlobalError_one_gen`,
  `Papers.arxiv_2307_12196.implicitGlobalError_one`,
  `Papers.arxiv_2307_12196.implicitGlobalError_eq_of_mul`,
  `Papers.arxiv_2307_12196.implicitGlobalError_succ_mul_gen`,
  `Papers.arxiv_2307_12196.implicitGlobalError_succ_mul`,
  `Papers.arxiv_2307_12196.implicitGlobalError_succ_gen`,
  `Papers.arxiv_2307_12196.implicitGlobalError_succ`,
  `implicitGlobalError_two`, `implicitGlobalError_three`,
  `Papers.arxiv_2307_12196.implicitGlobalError_succ_xIndep`,
  `Papers.arxiv_2307_12196.implicit_errata_outer_node_counterexample`,
  `Papers.arxiv_2307_12196.tendsto_implicitDenom_one`,
  `Papers.arxiv_2307_12196.tendsto_implicitAlpha_one`,
  `Papers.arxiv_2307_12196.implicitStepRatio_scaling`,
  `Papers.arxiv_2307_12196.abs_implicitGlobalError_le_closedLoop`,
  `Papers.arxiv_2307_12196.abs_implicitGlobalError_le_of_c2`,
  `Papers.arxiv_2307_12196.tendsto_max_implicitGlobalError_zero`,
  `Papers.arxiv_2307_12196.implicitLocalError_reconstruct_one`,
  `Papers.arxiv_2307_12196.implicitLocalError_reconstruct_two`,
  `Papers.arxiv_2307_12196.implicitLocalError_reconstruct_three`,
  `Papers.arxiv_2307_12196.implicitLocalError_reconstruct_succ`,
  `Papers.arxiv_2307_12196.tendsto_implicitLocalError_zero`,
  `Papers.arxiv_2307_12196.abs_implicitRecurrence_le_geom_sum`,
  `Papers.arxiv_2307_12196.abs_implicitRoundoffBound`,
  `Papers.arxiv_2307_12196.abs_implicitRoundoffBound_pos`,
  `Papers.arxiv_2307_12196.abs_implicitRoundoffBound_neg`.

## Source correspondence

`arXiv:2307.12196v1` (`Volterra_IDE_general_error_prop.tex`):
* Section 4.1 (eq. (7), lines 434–489): `implicitDenom`, `implicitAlphaInit`,
  `implicitAlpha`, `implicitModifiedError`, `implicitGlobalError_one`, `implicitGlobalError_two`,
  `implicitGlobalError_three`, `implicitGlobalError_succ`, `implicitGlobalError_succ_xIndep`.
* Section 4.3 (lines 568–580): `tendsto_implicitDenom_one`, `tendsto_implicitAlpha_one`,
  `implicitStepRatio_scaling`, `abs_implicitGlobalError_le_closedLoop`,
  `abs_implicitGlobalError_le_of_c2`, `tendsto_max_implicitGlobalError_zero`.
* Section 5 (eq. (9), implicit counterpart at line 617):
  `implicitLocalError_reconstruct_one`, `implicitLocalError_reconstruct_two`,
  `implicitLocalError_reconstruct_three`, `implicitLocalError_reconstruct_succ`.
* Section 8.1 (lines 704–742, 772–773) and Section 8.2 (lines 775–799):
  `tendsto_implicitLocalError_zero`, `abs_implicitRecurrence_le_geom_sum`,
  `abs_implicitRoundoffBound`, `abs_implicitRoundoffBound_pos`, `abs_implicitRoundoffBound_neg`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2307_12196

/-! ### 1. Implicit Error Propagation Recurrence -/

section ImplicitErrorPropagation

/-- Implicit error-propagation denominator
`1 - h * f_y x_{i+1} ξ - (h ^ 2 / 2) * K_y x_{i+1} η_next x_{i+1}` isolating `Δ_{i+1}` after
Mean Value Theorem linearization at `x_{i+1} = volterraNode x₀ h (i + 1)`. -/
noncomputable def implicitDenom (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_next : ℝ) : ℝ :=
  1 - h * f_y (volterraNode x₀ h (i + 1)) ξ -
    (h ^ 2 / 2) * K_y (volterraNode x₀ h (i + 1)) η_next (volterraNode x₀ h (i + 1))

/-- Definitional unfolding of `implicitDenom`. -/
theorem implicitDenom_def (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_next : ℝ) :
    implicitDenom f_y K_y x₀ h i ξ η_next =
      1 - h * f_y (volterraNode x₀ h (i + 1)) ξ -
        (h ^ 2 / 2) * K_y (volterraNode x₀ h (i + 1)) η_next (volterraNode x₀ h (i + 1)) := rfl

/-- Initial implicit error-amplification factor `α̃̃_1 = 1 / implicitDenom f_y K_y x₀ h 0 ξ₁ η₁`
governing the first step `Δ_1 = α̃̃_1 * ε_1` when `Δ_0 = 0`. -/
noncomputable def implicitAlphaInit (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (ξ₁ η₁ : ℝ) : ℝ :=
  1 / implicitDenom f_y K_y x₀ h 0 ξ₁ η₁

/-- Definitional unfolding of `implicitAlphaInit`. -/
theorem implicitAlphaInit_def (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (ξ₁ η₁ : ℝ) :
    implicitAlphaInit f_y K_y x₀ h ξ₁ η₁ = 1 / implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ := rfl

/-- Step-to-step implicit error-amplification factor
`α̃̃_i = (1 + h ^ 2 * K_y x_{i+1} η_curr x_i) / implicitDenom f_y K_y x₀ h i ξ η_next`
for a general kernel `K(x, y, t)` at step `i`. -/
noncomputable def implicitAlpha (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_curr η_next : ℝ) : ℝ :=
  (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) η_curr (volterraNode x₀ h i)) /
    implicitDenom f_y K_y x₀ h i ξ η_next

/-- Definitional unfolding of `implicitAlpha`. -/
theorem implicitAlpha_def (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_curr η_next : ℝ) :
    implicitAlpha f_y K_y x₀ h i ξ η_curr η_next =
      (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) η_curr (volterraNode x₀ h i)) /
        implicitDenom f_y K_y x₀ h i ξ η_next := rfl

/-- Modified forcing term `ε̃̃_{i+1}` in the implicit error recurrence
`Δ_{i+1} = ε̃̃_{i+1} + α̃̃_i Δ_i` when `Δ_0 = 0`, combining the local truncation error `ε_loc`
with strict history quadrature terms `1 ≤ j < i` evaluated at outer node `x_{i+1}`. -/
noncomputable def implicitModifiedError (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) (ξ : ℝ) : ℝ :=
  (ε_loc + ∑ j ∈ Finset.Ico 1 i,
      Δ j * h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) /
    implicitDenom f_y K_y x₀ h i ξ (η (i + 1))

/-- Definitional unfolding of `implicitModifiedError`. -/
theorem implicitModifiedError_def (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) (ξ : ℝ) :
    implicitModifiedError ε_loc f_y K_y x₀ h Δ η i ξ =
      (ε_loc + ∑ j ∈ Finset.Ico 1 i,
          Δ j * h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) /
        implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) := rfl

@[simp, grind =]
theorem implicitModifiedError_zero (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (ξ : ℝ) : implicitModifiedError ε_loc f_y K_y x₀ h Δ η 0 ξ =
      ε_loc / implicitDenom f_y K_y x₀ h 0 ξ (η 1) := by simp [implicitModifiedError]

/-- At `i = 0`, `implicitModifiedError` coincides with `implicitAlphaInit` times `ε_loc`. -/
theorem implicitModifiedError_zero_eq_implicitAlphaInit_mul (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ)
    (K_y : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) (Δ η : ℕ → ℝ) (ξ : ℝ) :
    implicitModifiedError ε_loc f_y K_y x₀ h Δ η 0 ξ =
      implicitAlphaInit f_y K_y x₀ h ξ (η 1) * ε_loc := by
  rw [implicitModifiedError_zero, implicitAlphaInit_def, one_div_mul_eq_div]

@[simp, grind =]
theorem implicitModifiedError_one (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (ξ : ℝ) : implicitModifiedError ε_loc f_y K_y x₀ h Δ η 1 ξ =
      ε_loc / implicitDenom f_y K_y x₀ h 1 ξ (η 2) := by simp [implicitModifiedError]

/-- Evaluation of `implicitModifiedError` at `i = 2` (single interior history node `j = 1`). -/
theorem implicitModifiedError_two (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (ξ : ℝ) :
    implicitModifiedError ε_loc f_y K_y x₀ h Δ η 2 ξ =
      (ε_loc + Δ 1 * h ^ 2 * K_y (volterraNode x₀ h 3) (η 1) (volterraNode x₀ h 1)) /
        implicitDenom f_y K_y x₀ h 2 ξ (η 3) := by
  rw [implicitModifiedError_def, Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- General-initial-error variant of `implicitModifiedError` for `i ≥ 1`, retaining the initial
quadrature boundary contribution `(h ^ 2 / 2) * Δ 0 * K_y x_{i+1} (η 0) x₀`. -/
noncomputable def implicitModifiedErrorGen (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) (ξ : ℝ) : ℝ :=
  (ε_loc + (h ^ 2 / 2) * Δ 0 * K_y (volterraNode x₀ h (i + 1)) (η 0) x₀ +
      ∑ j ∈ Finset.Ico 1 i,
        Δ j * h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) /
    implicitDenom f_y K_y x₀ h i ξ (η (i + 1))

/-- Definitional unfolding of `implicitModifiedErrorGen`. -/
theorem implicitModifiedErrorGen_def (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) (ξ : ℝ) :
    implicitModifiedErrorGen ε_loc f_y K_y x₀ h Δ η i ξ =
      (ε_loc + (h ^ 2 / 2) * Δ 0 * K_y (volterraNode x₀ h (i + 1)) (η 0) x₀ +
          ∑ j ∈ Finset.Ico 1 i,
            Δ j * h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) /
        implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) := rfl

/-- When `Δ 0 = 0`, `implicitModifiedErrorGen` reduces to `implicitModifiedError`. -/
theorem implicitModifiedErrorGen_eq_implicitModifiedError (ε_loc : ℝ) (f_y : ℝ → ℝ → ℝ)
    (K_y : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ) {Δ : ℕ → ℝ} (hΔ₀ : Δ 0 = 0) (η : ℕ → ℝ) (i : ℕ) (ξ : ℝ) :
    implicitModifiedErrorGen ε_loc f_y K_y x₀ h Δ η i ξ =
      implicitModifiedError ε_loc f_y K_y x₀ h Δ η i ξ := by
  rw [implicitModifiedErrorGen_def, implicitModifiedError_def, hΔ₀, mul_zero, zero_mul, add_zero]

private lemma implicit_exists_Icc_eq_mul_sub {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ u ∈ Set.Icc a b, HasDerivWithinAt g (g' u) (Set.Icc a b) u) :
    ∃ c ∈ Set.Icc a b, g b - g a = g' c * (b - a) := by
  have hcont : ContinuousOn g (Set.Icc a b) := fun u hu ↦ (hg u hu).continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo a b, HasDerivAt g (g' u) u := fun u hu ↦
    (hg u (Set.Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hcont hderiv
  exact ⟨c, Set.Ioo_subset_Icc_self hc, ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope).symm⟩

private lemma implicit_exists_uIcc_eq_mul_sub {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ u ∈ Set.uIcc a b, HasDerivWithinAt g (g' u) (Set.uIcc a b) u) :
    ∃ c ∈ Set.uIcc a b, g b - g a = g' c * (b - a) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIcc_of_lt hab] at hg ⊢; exact implicit_exists_Icc_eq_mul_sub hab hg
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · rw [Set.uIcc_comm, Set.uIcc_of_lt hba] at hg ⊢
    obtain ⟨c, hc, h_eq⟩ := implicit_exists_Icc_eq_mul_sub hba hg
    exact ⟨c, hc, by linarith⟩

private lemma implicitGlobalError_step_mvt
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hw : IsImplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j ≤ i + 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) * volterraGlobalError w y x₀ h (i + 1) =
        implicitLocalError f K y x₀ h i + volterraGlobalError w y x₀ h i +
          (h ^ 2 / 2) * (volterraGlobalError w y x₀ h 0 *
              K_y (volterraNode x₀ h (i + 1)) (η 0) x₀ +
            ∑ j ∈ Finset.Ico 1 (i + 1),
              2 * (volterraGlobalError w y x₀ h j *
                K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j))) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := implicit_exists_uIcc_eq_mul_sub hf
  have hK_ex : ∀ j ≤ i + 1, ∃ c ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      K (volterraNode x₀ h (i + 1)) (w j) (volterraNode x₀ h j) -
          K (volterraNode x₀ h (i + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
        K_y (volterraNode x₀ h (i + 1)) c (volterraNode x₀ h j) *
          (w j - y (volterraNode x₀ h j)) := fun j hj ↦ implicit_exists_uIcc_eq_mul_sub (hK j hj)
  let η : ℕ → ℝ := fun j ↦ if hj : j ≤ i + 1 then (hK_ex j hj).choose else 0
  have hη_mem : ∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j) := by
    intro j hj; simp only [η, hj, ↓reduceDIte]; exact (hK_ex j hj).choose_spec.1
  have hη_eq : ∀ j ≤ i + 1,
      K (volterraNode x₀ h (i + 1)) (w j) (volterraNode x₀ h j) -
          K (volterraNode x₀ h (i + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
        K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j) *
          volterraGlobalError w y x₀ h j := fun j hj ↦ by
    simp only [η, hj, ↓reduceDIte, volterraGlobalError_def]; exact (hK_ex j hj).choose_spec.2
  refine ⟨ξ, hξ_mem, η, hη_mem, ?_⟩
  have hstep := volterraGlobalError_succ_sub_implicitLocalError hw y i
  rw [implicitVolterraStepRHS_sub, volterraTrapeziumSum_sub_succ] at hstep
  simp only [volterraExactSeq_apply, volterraNode_zero] at hstep
  have h0 := hη_eq 0 (Nat.zero_le (i + 1)); rw [volterraNode_zero] at h0
  have hi1 := hη_eq (i + 1) (le_refl (i + 1))
  have hsum : ∑ j ∈ Finset.Ico 1 (i + 1),
      2 * (K (volterraNode x₀ h (i + 1)) (w j) (volterraNode x₀ h j) -
        K (volterraNode x₀ h (i + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j)) =
      ∑ j ∈ Finset.Ico 1 (i + 1), 2 * (volterraGlobalError w y x₀ h j *
        K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hη_eq j (Finset.mem_Ico.mp hj).2.le]; ring
  rw [h0, hi1, hsum, hξ_eq] at hstep
  have hΔi : w i - y (volterraNode x₀ h i) = volterraGlobalError w y x₀ h i :=
    (volterraGlobalError_def w y x₀ h i).symm
  have hΔi1 : w (i + 1) - y (volterraNode x₀ h (i + 1)) = volterraGlobalError w y x₀ h (i + 1) :=
    (volterraGlobalError_def w y x₀ h (i + 1)).symm
  rw [hΔi, hΔi1] at hstep; rw [implicitDenom_def]; linarith

private lemma hasDerivWithinAt_uIcc_of_globalError_zero
    {g : ℝ → ℝ} {c : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {x₀ h : ℝ}
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0) :
    ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 0)) (w 0),
      HasDerivWithinAt g c (Set.uIcc (y (volterraNode x₀ h 0)) (w 0)) u := by
  have hw₀ : w 0 = y x₀ := sub_eq_zero.mp (by rwa [volterraGlobalError_zero] at hΔ₀)
  rw [volterraNode_zero, hw₀, Set.uIcc_self]
  intro u hu
  rw [Set.mem_singleton_iff.mp hu, hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact HasFDerivWithinAt.of_not_accPt
    (by rw [accPt_iff_clusterPt, inf_principal]; simp [ClusterPt])

private lemma hasDerivWithinAt_uIcc_le_two {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ}
    {y : ℝ → ℝ} (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 1))
        (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 1))
        (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 2))
        (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 2))
        (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u) :
    ∀ j, 1 ≤ j → j ≤ 2 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u := fun j _ _ ↦ by
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl <;> assumption

private lemma hasDerivWithinAt_uIcc_le_three {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ}
    {y : ℝ → ℝ} (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 1))
        (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 1))
        (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 2))
        (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 2))
        (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hK₃ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 3))
        (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 3))
        (Set.uIcc (y (volterraNode x₀ h 3)) (w 3)) u) :
    ∀ j, 1 ≤ j → j ≤ 3 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u := fun j _ _ ↦ by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl <;> assumption

/-- Un-divided Mean Value Theorem error equation at step `i = 0` (`x_1`) for arbitrary initial
error `Δ_0`. -/
theorem implicitGlobalError_one_mul_gen
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u)
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₀ : ∀ u ∈ Set.uIcc (y x₀) (w 0), HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 1) s x₀)
      (K_y (volterraNode x₀ h 1) u x₀) (Set.uIcc (y x₀) (w 0)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), ∃ η₀ ∈ Set.uIcc (y x₀) (w 0),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ * volterraGlobalError w y x₀ h 1 =
          implicitLocalError f K y x₀ h 0 +
            (1 + (h ^ 2 / 2) * K_y (volterraNode x₀ h 1) η₀ x₀) *
              volterraGlobalError w y x₀ h 0 := by
  have hK : ∀ j ≤ 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u := fun j hj ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simpa only [volterraNode_zero] using hK₀
    · exact hK₁
  obtain ⟨ξ₁, hξ₁, η, hη, heq⟩ := implicitGlobalError_step_mvt (i := 0) hw hf hK
  refine ⟨ξ₁, hξ₁, η 0, by simpa only [volterraNode_zero] using hη 0 (Nat.zero_le 1),
    η 1, hη 1 (le_refl 1), ?_⟩
  simp only [zero_add, Finset.Ico_self, Finset.sum_empty, add_zero] at heq; linarith

/-- Un-divided Mean Value Theorem error equation at step `i = 0` (`x_1`) when `Δ_0 = 0`:
`implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ * Δ_1 = ε_1`. -/
theorem implicitGlobalError_one_mul
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u)
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ * volterraGlobalError w y x₀ h 1 =
          implicitLocalError f K y x₀ h 0 := by
  have hK₀ : ∀ u ∈ Set.uIcc (y x₀) (w 0), HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 1) s x₀)
      (K_y (volterraNode x₀ h 1) u x₀) (Set.uIcc (y x₀) (w 0)) u := fun u hu ↦ by
    simpa only [volterraNode_zero] using
      hasDerivWithinAt_uIcc_of_globalError_zero (c := K_y (volterraNode x₀ h 1) u x₀) hΔ₀ u
        (by simpa only [volterraNode_zero] using hu)
  obtain ⟨ξ₁, hξ₁, _, _, η₁, hη₁, heq⟩ := implicitGlobalError_one_mul_gen hw hf hK₀ hK₁
  exact ⟨ξ₁, hξ₁, η₁, hη₁, by rw [hΔ₀, mul_zero, add_zero] at heq; exact heq⟩

/-- Divided Mean Value Theorem error formula at `x_1` for general initial error `Δ_0` when
`implicitDenom` is nonvanishing on `Set.uIcc (y x_1) (w 1)`. -/
theorem implicitGlobalError_one_gen
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u)
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₀ : ∀ u ∈ Set.uIcc (y x₀) (w 0), HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h 1) s x₀)
      (K_y (volterraNode x₀ h 1) u x₀) (Set.uIcc (y x₀) (w 0)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), implicitDenom f_y K_y x₀ h 0 u v ≠ 0) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), ∃ η₀ ∈ Set.uIcc (y x₀) (w 0),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        volterraGlobalError w y x₀ h 1 =
          (implicitLocalError f K y x₀ h 0 + (1 + (h ^ 2 / 2) * K_y (volterraNode x₀ h 1) η₀ x₀) *
              volterraGlobalError w y x₀ h 0) / implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ := by
  obtain ⟨ξ₁, hξ₁, η₀, hη₀, η₁, hη₁, heq⟩ := implicitGlobalError_one_mul_gen hw hf hK₀ hK₁
  exact ⟨ξ₁, hξ₁, η₀, hη₀, η₁, hη₁, eq_div_of_mul_eq (hdenom ξ₁ hξ₁ η₁ hη₁) (by linarith)⟩

/-- Divided Mean Value Theorem error formula at `x_1` when `Δ_0 = 0`:
`Δ_1 = implicitAlphaInit f_y K_y x₀ h ξ₁ η₁ * ε_1`. -/
theorem implicitGlobalError_one
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u)
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), implicitDenom f_y K_y x₀ h 0 u v ≠ 0) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        volterraGlobalError w y x₀ h 1 =
          implicitAlphaInit f_y K_y x₀ h ξ₁ η₁ * implicitLocalError f K y x₀ h 0 := by
  obtain ⟨ξ₁, hξ₁, η₁, hη₁, heq⟩ := implicitGlobalError_one_mul hw hΔ₀ hf hK₁
  refine ⟨ξ₁, hξ₁, η₁, hη₁, ?_⟩
  rw [implicitAlphaInit_def, one_div_mul_eq_div]
  exact eq_div_of_mul_eq (hdenom ξ₁ hξ₁ η₁ hη₁) (by linarith)

/-- Pointwise algebraic division step converting the un-divided implicit error equation into
`Δ (i + 1) = implicitModifiedError ... + implicitAlpha ... * Δ i` whenever `implicitDenom ≠ 0`. -/
theorem implicitGlobalError_eq_of_mul
    {ε_loc : ℝ} {f_y : ℝ → ℝ → ℝ} {K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ}
    {Δ η : ℕ → ℝ} {i : ℕ} {ξ : ℝ}
    (hdenom : implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) ≠ 0)
    (hmul : implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) * Δ (i + 1) =
      ε_loc + (∑ j ∈ Finset.Ico 1 i,
          Δ j * h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) +
        (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η i) (volterraNode x₀ h i)) * Δ i) :
    Δ (i + 1) = implicitModifiedError ε_loc f_y K_y x₀ h Δ η i ξ +
      implicitAlpha f_y K_y x₀ h i ξ (η i) (η (i + 1)) * Δ i := by
  rw [implicitModifiedError_def, implicitAlpha_def, div_mul_eq_mul_div, ← add_div]
  exact eq_div_of_mul_eq hdenom (by linarith)

/-- Un-divided Mean Value Theorem error propagation equation for step `i ≥ 1` and arbitrary
initial error `Δ_0` (requiring no nonvanishing condition on `implicitDenom`). -/
theorem implicitGlobalError_succ_mul_gen
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hw : IsImplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j ≤ i + 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) * volterraGlobalError w y x₀ h (i + 1) =
        implicitLocalError f K y x₀ h i +
          (h ^ 2 / 2) * volterraGlobalError w y x₀ h 0 * K_y (volterraNode x₀ h (i + 1)) (η 0) x₀ +
          (∑ j ∈ Finset.Ico 1 i, volterraGlobalError w y x₀ h j * h ^ 2 *
              K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) +
          (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η i) (volterraNode x₀ h i)) *
            volterraGlobalError w y x₀ h i := by
  obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_step_mvt hw hf hK
  refine ⟨ξ, hξ, η, hη, ?_⟩
  rw [Finset.sum_Ico_succ_top hi] at heq
  have hsum : (h ^ 2 / 2) * ∑ j ∈ Finset.Ico 1 i,
      2 * (volterraGlobalError w y x₀ h j *
        K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) =
      ∑ j ∈ Finset.Ico 1 i, volterraGlobalError w y x₀ h j * h ^ 2 *
        K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Un-divided Mean Value Theorem error propagation equation when `Δ_0 = 0` (valid for every
`i : ℕ` without any nonvanishing condition on `implicitDenom`). -/
theorem implicitGlobalError_succ_mul
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j, 1 ≤ j → j ≤ i + 1 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) * volterraGlobalError w y x₀ h (i + 1) =
        implicitLocalError f K y x₀ h i +
          (∑ j ∈ Finset.Ico 1 i, volterraGlobalError w y x₀ h j * h ^ 2 *
              K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j)) +
          (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η i) (volterraNode x₀ h i)) *
            volterraGlobalError w y x₀ h i := by
  have hK_all : ∀ j ≤ i + 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact fun u hu ↦ hasDerivWithinAt_uIcc_of_globalError_zero hΔ₀ u hu
    · exact hK j hj_pos hj
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_step_mvt (i := 0) hw hf hK_all
    refine ⟨ξ, hξ, η, hη, ?_⟩
    simp only [zero_add, Finset.Ico_self, Finset.sum_empty, Finset.Ico_eq_empty_of_le
      (Nat.zero_le 1), hΔ₀, zero_mul, mul_zero, add_zero] at heq ⊢
    exact heq
  · obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_succ_mul_gen hi_pos hw hf hK_all
    exact ⟨ξ, hξ, η, hη, by rw [hΔ₀] at heq; linarith⟩

/-- Divided Mean Value Theorem error recurrence for step `i ≥ 1` and general initial error `Δ_0`
when `implicitDenom` is nonvanishing on `Set.uIcc (y x_{i+1}) (w (i + 1))`. -/
theorem implicitGlobalError_succ_gen
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hw : IsImplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j ≤ i + 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
        implicitDenom f_y K_y x₀ h i u v ≠ 0) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      volterraGlobalError w y x₀ h (i + 1) =
        implicitModifiedErrorGen (implicitLocalError f K y x₀ h i) f_y K_y x₀ h
            (volterraGlobalError w y x₀ h) η i ξ +
          implicitAlpha f_y K_y x₀ h i ξ (η i) (η (i + 1)) *
            volterraGlobalError w y x₀ h i := by
  obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_succ_mul_gen hi hw hf hK
  refine ⟨ξ, hξ, η, hη, ?_⟩
  rw [implicitModifiedErrorGen_def, implicitAlpha_def,
    div_mul_eq_mul_div (1 + _) (implicitDenom _ _ _ _ _ _ _) _, ← add_div]
  exact eq_div_of_mul_eq (hdenom ξ hξ (η (i + 1)) (hη (i + 1) (le_refl (i + 1)))) (by linarith)

/-- Divided Mean Value Theorem implicit error propagation recurrence
`Δ_{i+1} = implicitModifiedError ε_{i+1} ... + implicitAlpha ... * Δ_i` when `Δ_0 = 0` and
`implicitDenom` is nonvanishing on `Set.uIcc (y x_{i+1}) (w (i + 1))`. -/
theorem implicitGlobalError_succ
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j, 1 ≤ j → j ≤ i + 1 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
        implicitDenom f_y K_y x₀ h i u v ≠ 0) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      volterraGlobalError w y x₀ h (i + 1) =
        implicitModifiedError (implicitLocalError f K y x₀ h i) f_y K_y x₀ h
            (volterraGlobalError w y x₀ h) η i ξ +
          implicitAlpha f_y K_y x₀ h i ξ (η i) (η (i + 1)) *
            volterraGlobalError w y x₀ h i := by
  obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_succ_mul hw hΔ₀ hf hK
  exact ⟨ξ, hξ, η, hη, implicitGlobalError_eq_of_mul
    (hdenom ξ hξ (η (i + 1)) (hη (i + 1) (le_refl (i + 1)))) heq⟩

/-- Explicit implicit global error formula at `x_2` (`i = 1`, `Δ_0 = 0`), with kernel derivative
at node `x_1` evaluated at outer node `x_2 = volterraNode x₀ h 2`. -/
theorem implicitGlobalError_two
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (f (volterraNode x₀ h 2)) (f_y (volterraNode x₀ h 2) u)
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 2))
      (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 2))
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), implicitDenom f_y K_y x₀ h 1 u v ≠ 0) :
    ∃ ξ₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
          volterraGlobalError w y x₀ h 2 =
            (implicitLocalError f K y x₀ h 1 + volterraGlobalError w y x₀ h 1 *
                (1 + h ^ 2 * K_y (volterraNode x₀ h 2) η₁ (volterraNode x₀ h 1))) /
              implicitDenom f_y K_y x₀ h 1 ξ₂ η₂ := by
  obtain ⟨ξ₂, hξ₂, η, hη, heq⟩ := implicitGlobalError_succ (i := 1) hw hΔ₀ hf
    (hasDerivWithinAt_uIcc_le_two hK₁ hK₂) hdenom
  refine ⟨ξ₂, hξ₂, η 1, hη 1 (by omega), η 2, hη 2 (le_refl 2), ?_⟩
  rw [heq, implicitModifiedError_one, implicitAlpha_def, div_mul_eq_mul_div, ← add_div]
  congr 1; ring

/-- Explicit implicit global error formula at `x_3` (`i = 2`, `Δ_0 = 0`), with kernel derivatives
at `x_1` and `x_2` evaluated at outer node `x_3 = volterraNode x₀ h 3`. -/
theorem implicitGlobalError_three
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3), HasDerivWithinAt
      (f (volterraNode x₀ h 3)) (f_y (volterraNode x₀ h 3) u)
      (Set.uIcc (y (volterraNode x₀ h 3)) (w 3)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 2))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 2))
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hK₃ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 3))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 3))
      (Set.uIcc (y (volterraNode x₀ h 3)) (w 3)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3), implicitDenom f_y K_y x₀ h 2 u v ≠ 0) :
    ∃ ξ₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
          ∃ η₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
            volterraGlobalError w y x₀ h 3 =
              (implicitLocalError f K y x₀ h 2 + volterraGlobalError w y x₀ h 2 *
                    (1 + h ^ 2 * K_y (volterraNode x₀ h 3) η₂ (volterraNode x₀ h 2)) +
                  volterraGlobalError w y x₀ h 1 * h ^ 2 *
                    K_y (volterraNode x₀ h 3) η₁ (volterraNode x₀ h 1)) /
                implicitDenom f_y K_y x₀ h 2 ξ₃ η₃ := by
  obtain ⟨ξ₃, hξ₃, η, hη, heq⟩ := implicitGlobalError_succ (i := 2) hw hΔ₀ hf
    (hasDerivWithinAt_uIcc_le_three hK₁ hK₂ hK₃) hdenom
  refine ⟨ξ₃, hξ₃, η 1, hη 1 (by omega), η 2, hη 2 (by omega), η 3, hη 3 (le_refl 3), ?_⟩
  rw [heq, implicitModifiedError_two, implicitAlpha_def, div_mul_eq_mul_div, ← add_div]
  congr 1; ring

/-- Specialization of `implicitGlobalError_succ` to `x`-independent kernels
`K = fun _ u t ↦ κ u t`, where `K_y x_{i+1} (η j) x_j = K_y x_j (η j) x_j = κ_y (η j) x_j`. -/
theorem implicitGlobalError_succ_xIndep
    {f f_y κ κ_y : ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hw : IsImplicitVolterraSeq f (fun _ u t ↦ κ u t) x₀ h w)
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hκ : ∀ j, 1 ≤ j → j ≤ i + 1 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ κ s (volterraNode x₀ h j)) (κ_y u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u)
    (hdenom : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      ∀ v ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
        1 - h * f_y (volterraNode x₀ h (i + 1)) u -
          (h ^ 2 / 2) * κ_y v (volterraNode x₀ h (i + 1)) ≠ 0) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      volterraGlobalError w y x₀ h (i + 1) =
        (implicitLocalError f (fun _ u t ↦ κ u t) y x₀ h i +
            ∑ j ∈ Finset.Ico 1 i,
              volterraGlobalError w y x₀ h j * h ^ 2 * κ_y (η j) (volterraNode x₀ h j)) /
          (1 - h * f_y (volterraNode x₀ h (i + 1)) ξ -
            (h ^ 2 / 2) * κ_y (η (i + 1)) (volterraNode x₀ h (i + 1))) +
        ((1 + h ^ 2 * κ_y (η i) (volterraNode x₀ h i)) /
            (1 - h * f_y (volterraNode x₀ h (i + 1)) ξ -
              (h ^ 2 / 2) * κ_y (η (i + 1)) (volterraNode x₀ h (i + 1)))) *
          volterraGlobalError w y x₀ h i := by
  simpa only [implicitModifiedError_def, implicitAlpha_def, implicitDenom_def] using
    implicitGlobalError_succ (K_y := fun _ u t ↦ κ_y u t) hw hΔ₀ hf hκ hdenom

end ImplicitErrorPropagation

/-! ### 2. Smooth Polynomial Counterexample for Outer Kernel Node -/

section ImplicitErrataCounterexample

private noncomputable def implicitErrataF : ℝ → ℝ → ℝ := fun x _ ↦ 2 * x + x ^ 2 + x ^ 4 / 3
private noncomputable def implicitErrataK : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ -(x * u)
private noncomputable def implicitErrataY : ℝ → ℝ := fun x ↦ 1 + x ^ 2

private noncomputable def implicitErrataSeq : ℕ → ℝ
  | 0 => 1
  | i + 1 =>
    let x_next : ℝ := ((i + 1 : ℕ) : ℝ)
    let hist : ℝ := 1 + ∑ j ∈ Finset.Ico 1 (i + 1),
      2 * (if _hj : j ≤ i then implicitErrataSeq j else 0)
    (implicitErrataSeq i + implicitErrataF x_next 0 - (x_next / 2) * hist) / (1 + x_next / 2)
termination_by n => n

private lemma isImplicitVolterraSeq_implicitErrataSeq :
    IsImplicitVolterraSeq implicitErrataF implicitErrataK 0 1 implicitErrataSeq := by
  intro i
  have hzero : implicitErrataSeq 0 = 1 := by rw [implicitErrataSeq]
  have hstep : implicitErrataSeq (i + 1) =
      (implicitErrataSeq i + implicitErrataF (((i + 1 : ℕ) : ℝ)) 0 -
        ((((i + 1 : ℕ) : ℝ)) / 2) *
          (1 + ∑ j ∈ Finset.Ico 1 (i + 1), 2 * implicitErrataSeq j)) /
        (1 + (((i + 1 : ℕ) : ℝ)) / 2) := by
    conv_lhs => rw [implicitErrataSeq]
    have hsum_eq : ∑ j ∈ Finset.Ico 1 (i + 1),
        2 * (if _hj : j ≤ i then implicitErrataSeq j else 0) =
        ∑ j ∈ Finset.Ico 1 (i + 1), 2 * implicitErrataSeq j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2]
    change (implicitErrataSeq i + implicitErrataF ((i + 1 : ℕ) : ℝ) 0 -
      ((i + 1 : ℕ) : ℝ) / 2 * (1 + ∑ j ∈ Finset.Ico 1 (i + 1),
        2 * (if _hj : j ≤ i then implicitErrataSeq j else 0))) /
      (1 + ((i + 1 : ℕ) : ℝ) / 2) = _
    rw [hsum_eq]
  have hnode : ∀ k : ℕ, volterraNode 0 1 k = (k : ℝ) := fun k ↦ by simp [volterraNode_def]
  rw [implicitVolterraStepRHS_def, volterraTrapeziumSum_succ, hnode, hzero]
  have hsum : ∑ j ∈ Finset.Ico 1 (i + 1),
      2 * implicitErrataK ((i + 1 : ℕ) : ℝ) (implicitErrataSeq j) (volterraNode 0 1 j) =
      -(((i + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Ico 1 (i + 1), 2 * implicitErrataSeq j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [implicitErrataK]; ring
  rw [hsum]; dsimp only [implicitErrataK]
  have hf_eq : ∀ u, implicitErrataF (((i + 1 : ℕ) : ℝ)) u =
      implicitErrataF (((i + 1 : ℕ) : ℝ)) 0 := fun _ ↦ rfl
  rw [hf_eq (implicitErrataSeq (i + 1))]
  have hpos : (1 : ℝ) + (((i + 1 : ℕ) : ℝ)) / 2 ≠ 0 := by positivity
  rw [hstep]; field_simp [hpos]; ring

/-- Smooth polynomial Volterra IDE counterexample demonstrating that for an `x`-dependent kernel
`K(x, y, t) = -x * y`, evaluating `K_y` at outer node `x_1` rather than `x_2` in the step `i = 1`
(`x_2`) implicit error formula fails for every choice of Mean Value Theorem points `ξ₂, η₁, η₂`. -/
theorem implicit_errata_outer_node_counterexample :
    ∃ (f f_y : ℝ → ℝ → ℝ) (K K_y : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (w : ℕ → ℝ),
      IsVolterraIDESolutionOn f K 0 2 y ∧ IsImplicitVolterraSeq f K 0 1 w ∧
      volterraGlobalError w y 0 1 0 = 0 ∧
      (∀ x u, HasDerivAt (f x) (f_y x u) u) ∧
      (∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u) ∧
      (∀ ξ₂ η₂, implicitDenom f_y K_y 0 1 1 ξ₂ η₂ ≠ 0) ∧
      ∀ ξ₂ η₁ η₂,
        (implicitLocalError f K y 0 1 1 + volterraGlobalError w y 0 1 1 *
            (1 + (1 : ℝ) ^ 2 * K_y (volterraNode 0 1 1) η₁ (volterraNode 0 1 1))) /
          implicitDenom f_y K_y 0 1 1 ξ₂ η₂ ≠ volterraGlobalError w y 0 1 2 := by
  refine ⟨implicitErrataF, fun _ _ ↦ 0, implicitErrataK, fun x _ _ ↦ -x,
    implicitErrataY, implicitErrataSeq, ?_, isImplicitVolterraSeq_implicitErrataSeq, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine IsVolterraIDESolutionOn.of_hasDerivAt
      (continuous_const.add (continuous_pow 2)).continuousOn (fun x _ ↦
        Continuous.intervalIntegrable
          (by dsimp only [implicitErrataK, implicitErrataY]; fun_prop) 0 x) (fun x _ ↦ ?_)
    have hint_eq : ∫ t in (0 : ℝ)..x, implicitErrataK x (implicitErrataY t) t =
        -x ^ 2 - x ^ 4 / 3 := by
      let G : ℝ → ℝ := fun t ↦ -(x * t) - x * t ^ 3 / 3
      have hG : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt G (implicitErrataK x (implicitErrataY t) t) t := fun t _ ↦ by
        dsimp only [G, implicitErrataK, implicitErrataY]
        convert (((hasDerivAt_id' t).const_mul x).neg).sub
          ((((hasDerivAt_pow 3 t).const_mul x).div_const 3)) using 1; ring
      have hint : IntervalIntegrable (fun t ↦ implicitErrataK x (implicitErrataY t) t)
          MeasureTheory.volume 0 x := Continuous.intervalIntegrable
        (by dsimp only [implicitErrataK, implicitErrataY]; fun_prop) 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]; dsimp only [G]; ring
    rw [hint_eq]
    change HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2)
      (implicitErrataF x (implicitErrataY x) + (-x ^ 2 - x ^ 4 / 3)) x
    dsimp only [implicitErrataF]
    convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
  · rw [volterraGlobalError_zero]
    have hw0 : implicitErrataSeq 0 = 1 := by rw [implicitErrataSeq]
    rw [hw0]; dsimp only [implicitErrataY]; norm_num
  · intro x u; dsimp only [implicitErrataF]; exact hasDerivAt_const u _
  · intro x u _
    have hd : HasDerivAt (fun s : ℝ ↦ -(x * s)) (-x) u := by
      convert ((hasDerivAt_id' u).const_mul x).neg using 1; ring
    exact hd
  · intro ξ₂ η₂; rw [implicitDenom_def, volterraNode_def]; norm_num
  · intro ξ₂ η₁ η₂
    have hw0 : implicitErrataSeq 0 = 1 := by rw [implicitErrataSeq]
    have hw1 : implicitErrataSeq 1 = 23 / 9 := by
      have h0 := isImplicitVolterraSeq_implicitErrataSeq 0
      rw [implicitVolterraStepRHS_zero, hw0, volterraNode_one] at h0
      dsimp only [implicitErrataF, implicitErrataK] at h0; linarith
    have hw2 : implicitErrataSeq 2 = 44 / 9 := by
      have h1 := isImplicitVolterraSeq_implicitErrataSeq 1
      rw [implicitVolterraStepRHS_def, volterraTrapeziumSum_two, hw0, hw1] at h1
      simp only [volterraNode_def] at h1; dsimp only [implicitErrataF, implicitErrataK] at h1
      linarith
    have hε2 : implicitLocalError implicitErrataF implicitErrataK implicitErrataY 0 1 1 =
        1 / 3 := by
      rw [implicitLocalError_def, implicitVolterraStepRHS_def, volterraTrapeziumSum_two]
      simp only [volterraExactSeq_apply, volterraNode_def]
      dsimp only [implicitErrataF, implicitErrataK, implicitErrataY]; norm_num
    have hΔ1 : volterraGlobalError implicitErrataSeq implicitErrataY 0 1 1 = 5 / 9 := by
      rw [volterraGlobalError_def, hw1, volterraNode_def]; dsimp only [implicitErrataY]; norm_num
    have hΔ2 : volterraGlobalError implicitErrataSeq implicitErrataY 0 1 2 = -1 / 9 := by
      rw [volterraGlobalError_def, hw2, volterraNode_def]; dsimp only [implicitErrataY]; norm_num
    rw [hε2, hΔ1, hΔ2, implicitDenom_def]; simp only [volterraNode_def]; norm_num

end ImplicitErrataCounterexample

/-! ### 3. Implicit Order, Step-Ratio Scaling, and Closed-Loop Global Convergence -/

section ImplicitOrderAndConvergence

/-- As `h → 0`, `implicitDenom` tends to `1` along any family of step indices and Mean Value
Theorem points along which `f_y` and `K_y` remain bounded. -/
theorem tendsto_implicitDenom_one
    {f_y : ℝ → ℝ → ℝ} {K_y : ℝ → ℝ → ℝ → ℝ} {x₀ M_f M_K : ℝ}
    {idx : ℝ → ℕ} {ξ η_next : ℝ → ℝ}
    (hf_bdd : ∀ h, |f_y (volterraNode x₀ h (idx h + 1)) (ξ h)| ≤ M_f)
    (hK_bdd : ∀ h,
      |K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1))| ≤ M_K) :
    Tendsto (fun h ↦ implicitDenom f_y K_y x₀ h (idx h) (ξ h) (η_next h)) (nhds 0) (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun h ↦ |h| * M_f + (h ^ 2 / 2) * M_K
  have hg_tendsto : Tendsto g (nhds 0) (nhds 0) := by
    have ht : Tendsto g (nhds 0) (nhds (|0| * M_f + ((0 : ℝ) ^ 2 / 2) * M_K)) :=
      ((continuous_abs.tendsto 0).mul_const M_f).add
        ((((continuous_pow 2).tendsto 0).div_const 2).mul_const M_K)
    simpa only [abs_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero] using ht
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hg_tendsto
  rw [Real.norm_eq_abs, implicitDenom_def]
  have heq : 1 - h * f_y (volterraNode x₀ h (idx h + 1)) (ξ h) - (h ^ 2 / 2) *
        K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1)) - 1 =
      -(h * f_y (volterraNode x₀ h (idx h + 1)) (ξ h)) - (h ^ 2 / 2) *
        K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1)) := by ring
  rw [heq]
  calc
    |-(h * f_y (volterraNode x₀ h (idx h + 1)) (ξ h)) - (h ^ 2 / 2) *
        K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1))|
        ≤ |h * f_y (volterraNode x₀ h (idx h + 1)) (ξ h)| + |(h ^ 2 / 2) *
            K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1))| := by
          simpa only [abs_neg] using abs_sub (-(h * f_y (volterraNode x₀ h (idx h + 1)) (ξ h)))
            ((h ^ 2 / 2) * K_y (volterraNode x₀ h (idx h + 1)) (η_next h)
              (volterraNode x₀ h (idx h + 1)))
    _ ≤ g h := add_le_add
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bdd h) (abs_nonneg h))
        (by rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg h) zero_le_two)]
            exact mul_le_mul_of_nonneg_left (hK_bdd h) (div_nonneg (sq_nonneg h) zero_le_two))

/-- As `h → 0`, the implicit amplification factor `implicitAlpha` tends to `1` along any family of
step indices and Mean Value Theorem points along which `f_y` and `K_y` remain bounded. -/
theorem tendsto_implicitAlpha_one
    {f_y : ℝ → ℝ → ℝ} {K_y : ℝ → ℝ → ℝ → ℝ} {x₀ M_f M_K₁ M_K₂ : ℝ}
    {idx : ℝ → ℕ} {ξ η_curr η_next : ℝ → ℝ}
    (hf_bdd : ∀ h, |f_y (volterraNode x₀ h (idx h + 1)) (ξ h)| ≤ M_f)
    (hK₁_bdd : ∀ h,
      |K_y (volterraNode x₀ h (idx h + 1)) (η_curr h) (volterraNode x₀ h (idx h))| ≤ M_K₁)
    (hK₂_bdd : ∀ h,
      |K_y (volterraNode x₀ h (idx h + 1)) (η_next h) (volterraNode x₀ h (idx h + 1))| ≤ M_K₂) :
    Tendsto (fun h ↦ implicitAlpha f_y K_y x₀ h (idx h) (ξ h) (η_curr h) (η_next h))
      (nhds 0) (nhds 1) := by
  have hnum : Tendsto (fun h ↦
      1 + h ^ 2 * K_y (volterraNode x₀ h (idx h + 1)) (η_curr h) (volterraNode x₀ h (idx h)))
      (nhds 0) (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let g : ℝ → ℝ := fun h ↦ h ^ 2 * M_K₁
    have hg_tendsto : Tendsto g (nhds 0) (nhds 0) := by
      have ht : Tendsto g (nhds 0) (nhds ((0 : ℝ) ^ 2 * M_K₁)) :=
        ((continuous_pow 2).tendsto 0).mul_const M_K₁
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using ht
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun h ↦ ?_) hg_tendsto
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left (hK₁_bdd h) (sq_nonneg h)
  have hden := tendsto_implicitDenom_one hf_bdd hK₂_bdd
  have hdiv : Tendsto (fun h ↦
      (1 + h ^ 2 * K_y (volterraNode x₀ h (idx h + 1)) (η_curr h) (volterraNode x₀ h (idx h))) /
        implicitDenom f_y K_y x₀ h (idx h) (ξ h) (η_next h))
      (nhds 0) (nhds (1 / 1)) := hnum.div hden one_ne_zero
  simpa only [implicitAlpha_def, div_one] using hdiv

/-- Step-ratio scaling for the implicit Volterra method: if two uniform grids reach the same target
point `x_d = volterraNode x₀ h₁ m₁ = volterraNode x₀ h₂ m₂` with `m₂ ≠ 0`, then `h₂` and the
first-order error model `C_avg * (x_d - x₀) * h` scale by the step-count ratio `(m₁ : ℝ) / m₂`. -/
theorem implicitStepRatio_scaling
    {x₀ x_d h₁ h₂ : ℝ} {m₁ m₂ : ℕ}
    (hm₁ : volterraNode x₀ h₁ m₁ = x_d) (hm₂ : volterraNode x₀ h₂ m₂ = x_d)
    (hm₂_ne : m₂ ≠ 0) (C_avg : ℝ) :
    h₂ = ((m₁ : ℝ) / (m₂ : ℝ)) * h₁ ∧
      C_avg * (x_d - x₀) * h₂ = (C_avg * (x_d - x₀) * h₁) * ((m₁ : ℝ) / (m₂ : ℝ)) := by
  have hm₂_cast : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂_ne
  have hprod : (m₂ : ℝ) * h₂ = (m₁ : ℝ) * h₁ := by rw [volterraNode_def] at hm₁ hm₂; linarith
  have hh₂ : h₂ = ((m₁ : ℝ) / (m₂ : ℝ)) * h₁ := by
    rw [div_mul_eq_mul_div]; exact eq_div_of_mul_eq hm₂_cast (by linarith)
  exact ⟨hh₂, by rw [hh₂]; ring⟩

private noncomputable def implicitErrorEnvelope (Δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => |Δ 0|
  | k + 1 => max (implicitErrorEnvelope Δ k) |Δ (k + 1)|

private lemma implicitErrorEnvelope_nonneg (Δ : ℕ → ℝ) (k : ℕ) :
    0 ≤ implicitErrorEnvelope Δ k := by
  induction k with
  | zero => exact abs_nonneg _
  | succ k ih => exact ih.trans (le_max_left _ _)

private lemma abs_le_implicitErrorEnvelope (Δ : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    |Δ j| ≤ implicitErrorEnvelope Δ k := by
  induction k with
  | zero => obtain rfl := Nat.le_zero.mp hjk; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_max_right _ _
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (le_max_left _ _)

private lemma mul_sum_range_succ {c r : ℝ} {k : ℕ} :
    c + (1 + r) * (c * ∑ m ∈ Finset.range k, (1 + r) ^ m) =
      c * ∑ m ∈ Finset.range (k + 1), (1 + r) ^ m := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  have hpow : (1 + r) * ∑ m ∈ Finset.range k, c * (1 + r) ^ m =
      c * ∑ m ∈ Finset.range k, (1 + r) ^ (m + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
  have hrhs : c * (∑ m ∈ Finset.range k, (1 + r) ^ (m + 1) + 1) =
      c + c * ∑ m ∈ Finset.range k, (1 + r) ^ (m + 1) := by ring
  linarith

private lemma implicitEnvelope_step_bound
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} {w : ℕ → ℝ}
    {x₀ x_f h L_f L_K C_loc : ℝ} {N k : ℕ}
    (hx₀ : x₀ ≤ x_f) (hN_one : (1 : ℝ) ≤ (N : ℝ)) (hh_nn : 0 ≤ h) (hNh : (N : ℝ) * h = x_f - x₀)
    (hnode_N : volterraNode x₀ h N ≤ x_f) (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K) (hCloc : 0 ≤ C_loc)
    (hsmall : h * (L_f + (h / 2) * L_K) ≤ 1 / 2)
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hw₀ : w 0 = y x₀) (hk : k < N)
    (hloc_k : |implicitLocalError f K y x₀ h k| ≤ C_loc * h ^ 2)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|) :
    implicitErrorEnvelope (volterraGlobalError w y x₀ h) (k + 1) ≤
      2 * C_loc * h ^ 2 + (1 + h * (2 * L_f + 3 * (x_f - x₀) * L_K)) *
        implicitErrorEnvelope (volterraGlobalError w y x₀ h) k := by
  let Δ := volterraGlobalError w y x₀ h
  let B := implicitErrorEnvelope Δ
  let Λ := 2 * L_f + 3 * (x_f - x₀) * L_K
  have hh_le_len : h ≤ x_f - x₀ := by have h1 := mul_le_mul_of_nonneg_right hN_one hh_nn; linarith
  have hlen : 0 ≤ x_f - x₀ := sub_nonneg.mpr hx₀
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hx_k1 : volterraNode x₀ h (k + 1) ∈ Set.Icc x₀ x_f :=
    volterraNode_mem_Icc hh_nn (Nat.succ_le_of_lt hk) hnode_N
  have hid := volterraGlobalError_succ_sub_implicitLocalError hw y k
  rw [implicitVolterraStepRHS_sub, volterraTrapeziumSum_sub_succ] at hid
  simp only [volterraExactSeq_apply, volterraNode_zero] at hid
  rw [hw₀, sub_self, zero_add] at hid
  have hΔk1_eq : Δ (k + 1) = implicitLocalError f K y x₀ h k + Δ k +
      h * (f (volterraNode x₀ h (k + 1)) (w (k + 1)) -
        f (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1)))) +
      (h ^ 2 / 2) * (∑ j ∈ Finset.Ico 1 (k + 1),
        2 * (K (volterraNode x₀ h (k + 1)) (w j) (volterraNode x₀ h j) -
          K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j))) +
      (h ^ 2 / 2) * (K (volterraNode x₀ h (k + 1)) (w (k + 1)) (volterraNode x₀ h (k + 1)) -
        K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1)))
          (volterraNode x₀ h (k + 1))) := by
    dsimp only [Δ]; rw [← volterraGlobalError_def w y x₀ h k] at hid; linarith
  have hf_est : |h * (f (volterraNode x₀ h (k + 1)) (w (k + 1)) -
      f (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1))))| ≤
      h * L_f * |Δ (k + 1)| := by
    rw [abs_mul, abs_of_nonneg hh_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf_lip _ hx_k1 _ _) hh_nn
  have hh2_nn : 0 ≤ h ^ 2 / 2 := div_nonneg (sq_nonneg h) zero_le_two
  have hK_next_est : |(h ^ 2 / 2) * (K (volterraNode x₀ h (k + 1)) (w (k + 1))
        (volterraNode x₀ h (k + 1)) - K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1)))
        (volterraNode x₀ h (k + 1)))| ≤ (h ^ 2 / 2) * L_K * |Δ (k + 1)| := by
    rw [abs_mul, abs_of_nonneg hh2_nn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK_lip _ hx_k1 _ hx_k1 _ _) hh2_nn
  have hBk_nn : 0 ≤ B k := implicitErrorEnvelope_nonneg Δ k
  have hsum_est : |(h ^ 2 / 2) * ∑ j ∈ Finset.Ico 1 (k + 1),
      2 * (K (volterraNode x₀ h (k + 1)) (w j) (volterraNode x₀ h j) -
        K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j))| ≤
      h * (x_f - x₀) * L_K * B k := by
    rw [abs_mul, abs_of_nonneg hh2_nn]
    have hinner : |∑ j ∈ Finset.Ico 1 (k + 1),
        2 * (K (volterraNode x₀ h (k + 1)) (w j) (volterraNode x₀ h j) -
          K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j))| ≤
        ∑ _j ∈ Finset.Ico 1 (k + 1), 2 * (L_K * B k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hx_j : volterraNode x₀ h j ∈ Set.Icc x₀ x_f :=
        volterraNode_mem_Icc hh_nn (hj_le_k.trans hk.le) hnode_N
      rw [abs_mul, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left ((hK_lip _ hx_k1 _ hx_j _ _).trans
        (mul_le_mul_of_nonneg_left (abs_le_implicitErrorEnvelope Δ hj_le_k) hLK)) zero_le_two
    have hcard : ∑ _j ∈ Finset.Ico 1 (k + 1), (2 * (L_K * B k)) = (k : ℝ) * (2 * (L_K * B k)) := by
      simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_right, nsmul_eq_mul]
    have hkh_le : (k : ℝ) * h ≤ x_f - x₀ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hh_nn).trans_eq hNh
    calc
      (h ^ 2 / 2) * |∑ j ∈ Finset.Ico 1 (k + 1),
          2 * (K (volterraNode x₀ h (k + 1)) (w j) (volterraNode x₀ h j) -
            K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j))|
          ≤ (h ^ 2 / 2) * ((k : ℝ) * (2 * (L_K * B k))) :=
            mul_le_mul_of_nonneg_left (hinner.trans_eq hcard) hh2_nn
      _ = ((k : ℝ) * h) * (h * L_K * B k) := by ring
      _ ≤ (x_f - x₀) * (h * L_K * B k) := mul_le_mul_of_nonneg_right hkh_le (by positivity)
      _ = h * (x_f - x₀) * L_K * B k := by ring
  have hBk_le : |Δ k| ≤ B k := abs_le_implicitErrorEnvelope Δ (le_refl k)
  have htri : |Δ (k + 1)| ≤ C_loc * h ^ 2 + B k + h * L_f * |Δ (k + 1)| +
      h * (x_f - x₀) * L_K * B k + (h ^ 2 / 2) * L_K * |Δ (k + 1)| := by
    set s₁ := implicitLocalError f K y x₀ h k
    set s₂ := Δ k
    set s₃ := h * (f (volterraNode x₀ h (k + 1)) (w (k + 1)) -
      f (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1))))
    set s₄ := (h ^ 2 / 2) * ∑ j ∈ Finset.Ico 1 (k + 1),
      2 * (K (volterraNode x₀ h (k + 1)) (w j) (volterraNode x₀ h j) -
        K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h j)) (volterraNode x₀ h j))
    set s₅ := (h ^ 2 / 2) * (K (volterraNode x₀ h (k + 1)) (w (k + 1))
      (volterraNode x₀ h (k + 1)) - K (volterraNode x₀ h (k + 1)) (y (volterraNode x₀ h (k + 1)))
      (volterraNode x₀ h (k + 1)))
    have h12345 : |s₁ + s₂ + s₃ + s₄ + s₅| ≤ |s₁| + |s₂| + |s₃| + |s₄| + |s₅| := by
      linarith [abs_add_le (s₁ + s₂ + s₃ + s₄) s₅, abs_add_le (s₁ + s₂ + s₃) s₄,
        abs_add_le (s₁ + s₂) s₃, abs_add_le s₁ s₂]
    have hΔ_s : Δ (k + 1) = s₁ + s₂ + s₃ + s₄ + s₅ := hΔk1_eq
    have hf_est' := hf_est; have hK_next_est' := hK_next_est
    rw [hΔ_s] at hf_est' hK_next_est' ⊢
    linarith [h12345, hf_est', hK_next_est', hsum_est, hBk_le, hloc_k]
  set d : ℝ := 1 - h * L_f - (h ^ 2 / 2) * L_K
  have hd_half : 1 / 2 ≤ d := by dsimp only [d]; linarith
  have hd_pos : 0 < d := by linarith
  have hd_mul : d * |Δ (k + 1)| ≤ C_loc * h ^ 2 + (1 + h * (x_f - x₀) * L_K) * B k := by
    dsimp only [d]; linarith
  have hcoeff : 1 + h * (x_f - x₀) * L_K ≤ d * (1 + h * Λ) := by
    have h1 : L_f + (h / 2) * L_K + (x_f - x₀) * L_K ≤ (1 / 2 : ℝ) * Λ := by
      dsimp only [Λ]
      have hhL : (h / 2) * L_K ≤ ((x_f - x₀) / 2) * L_K :=
        mul_le_mul_of_nonneg_right (by linarith) hLK
      linarith
    have hr : h * (L_f + (h / 2) * L_K + (x_f - x₀) * L_K) ≤ d * (h * Λ) :=
      ((mul_le_mul_of_nonneg_left h1 hh_nn).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hd_half (mul_nonneg hh_nn hΛ_nn))
    have hid_d : 1 + h * (x_f - x₀) * L_K = d + h * (L_f + (h / 2) * L_K + (x_f - x₀) * L_K) := by
      dsimp only [d]; ring
    linarith
  have hcloc_d : C_loc * h ^ 2 ≤ d * (2 * C_loc * h ^ 2) := by
    have h2 : (1 : ℝ) ≤ 2 * d := by linarith
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ C_loc * h ^ 2)).trans_eq (by ring)
  have hd_rhs : d * |Δ (k + 1)| ≤ d * (2 * C_loc * h ^ 2 + (1 + h * Λ) * B k) := by
    have hm := mul_le_mul_of_nonneg_right hcoeff hBk_nn; linarith
  have hΔ_bound : |Δ (k + 1)| ≤ 2 * C_loc * h ^ 2 + (1 + h * Λ) * B k :=
    le_of_mul_le_mul_left hd_rhs hd_pos
  have hB_prev : B k ≤ 2 * C_loc * h ^ 2 + (1 + h * Λ) * B k := by
    have h1 : 0 ≤ 2 * C_loc * h ^ 2 := by positivity
    have h2 : 0 ≤ h * Λ * B k := by positivity
    linarith
  exact max_le hB_prev hΔ_bound

/-- **Closed-Loop First-Order Global Error Bound** for the implicit Volterra IDE discretization:
if `x₀ ≤ x_f`, `0 < N`, `h = (x_f - x₀) / N`, `h * (L_f + (h / 2) * L_K) ≤ 1 / 2`, `w 0 = y x₀`,
the local truncation error satisfies `|implicitLocalError f K y x₀ h i| ≤ C_loc * h ^ 2` for
`i < N`, and `f`, `K` are `L_f`-, `L_K`-Lipschitz in the state variable on `[x₀, x_f]`, then every
nodal global error `i ≤ N` satisfies a closed-loop `O(h)` bound with step-independent constant. -/
theorem abs_implicitGlobalError_le_closedLoop
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} {w : ℕ → ℝ}
    {x₀ x_f h L_f L_K C_loc : ℝ} {N : ℕ}
    (hx₀ : x₀ ≤ x_f) (hN : 0 < N) (hh : h = (x_f - x₀) / (N : ℝ))
    (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K) (hCloc : 0 ≤ C_loc)
    (hsmall : h * (L_f + (h / 2) * L_K) ≤ 1 / 2)
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hw₀ : w 0 = y x₀)
    (hloc : ∀ i < N, |implicitLocalError f K y x₀ h i| ≤ C_loc * h ^ 2)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|) :
    ∀ i ≤ N,
      |volterraGlobalError w y x₀ h i| ≤
        2 * C_loc * (x_f - x₀) *
          Real.exp ((2 * L_f + 3 * (x_f - x₀) * L_K) * (x_f - x₀)) * h := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlen : 0 ≤ x_f - x₀ := sub_nonneg.mpr hx₀
  have hh_nn : 0 ≤ h := by rw [hh]; exact div_nonneg hlen hN_pos.le
  have hNh : (N : ℝ) * h = x_f - x₀ := by rw [hh]; exact mul_div_cancel₀ _ hN_pos.ne'
  have hnode_N : volterraNode x₀ h N ≤ x_f := by rw [volterraNode_def, hNh]; linarith
  let Δ := volterraGlobalError w y x₀ h
  let B := implicitErrorEnvelope Δ
  let Λ := 2 * L_f + 3 * (x_f - x₀) * L_K
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hB₀ : B 0 = 0 := by
    dsimp only [B, implicitErrorEnvelope, Δ]; rw [volterraGlobalError_zero, hw₀, sub_self, abs_zero]
  have hB_geom : ∀ k ≤ N,
      B k ≤ (2 * C_loc * h ^ 2) * ∑ m ∈ Finset.range k, (1 + h * Λ) ^ m := by
    intro k hk
    induction k with
    | zero => simp [hB₀]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have h1r : 0 ≤ 1 + h * Λ := by positivity
      calc
        B (k + 1) ≤ 2 * C_loc * h ^ 2 + (1 + h * Λ) * B k :=
          implicitEnvelope_step_bound hx₀ hN_one hh_nn hNh hnode_N hLf hLK hCloc hsmall hw hw₀
            hk_lt (hloc k hk_lt) hf_lip hK_lip
        _ ≤ 2 * C_loc * h ^ 2 +
            (1 + h * Λ) * ((2 * C_loc * h ^ 2) * ∑ m ∈ Finset.range k, (1 + h * Λ) ^ m) := by
          gcongr; exact ih hk_lt.le
        _ = (2 * C_loc * h ^ 2) * ∑ m ∈ Finset.range (k + 1), (1 + h * Λ) ^ m :=
          mul_sum_range_succ
  intro i hi
  have hexp_term : ∀ m ∈ Finset.range i, (1 + h * Λ) ^ m ≤ Real.exp (Λ * (x_f - x₀)) := by
    intro m hm
    have hm_le : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((Finset.mem_range.mp hm).le.trans hi)
    have hmNh : (m : ℝ) * h ≤ x_f - x₀ := (mul_le_mul_of_nonneg_right hm_le hh_nn).trans_eq hNh
    calc
      (1 + h * Λ) ^ m ≤ (Real.exp (h * Λ)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) m
      _ = Real.exp ((m : ℝ) * (h * Λ)) := (Real.exp_nat_mul (h * Λ) m).symm
      _ ≤ Real.exp (Λ * (x_f - x₀)) := Real.exp_le_exp.mpr <| by
        calc
          (m : ℝ) * (h * Λ) = Λ * ((m : ℝ) * h) := by ring
          _ ≤ Λ * (x_f - x₀) := mul_le_mul_of_nonneg_left hmNh hΛ_nn
  have hsum_exp : ∑ m ∈ Finset.range i, (1 + h * Λ) ^ m ≤
      (i : ℝ) * Real.exp (Λ * (x_f - x₀)) :=
    (Finset.sum_le_sum hexp_term).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hih_le : (i : ℝ) * h ≤ x_f - x₀ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh_nn).trans_eq hNh
  calc
    |volterraGlobalError w y x₀ h i| ≤ B i := abs_le_implicitErrorEnvelope Δ (le_refl i)
    _ ≤ (2 * C_loc * h ^ 2) * ∑ m ∈ Finset.range i, (1 + h * Λ) ^ m := hB_geom i hi
    _ ≤ (2 * C_loc * h ^ 2) * ((i : ℝ) * Real.exp (Λ * (x_f - x₀))) :=
        mul_le_mul_of_nonneg_left hsum_exp (by positivity)
    _ = 2 * C_loc * ((i : ℝ) * h) * Real.exp (Λ * (x_f - x₀)) * h := by ring
    _ ≤ 2 * C_loc * (x_f - x₀) * Real.exp (Λ * (x_f - x₀)) * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hih_le (by positivity)) (Real.exp_pos _).le) hh_nn

/-- Quantitative closed-loop `O(h)` global error bound for the implicit Volterra IDE method under
`C^2` smoothness of `y` and the kernel slice integrands on `[x₀, x_f]`. -/
theorem abs_implicitGlobalError_le_of_c2
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ} {w : ℕ → ℝ}
    {x₀ x_f h L_f L_K M_D M_Q : ℝ} {N : ℕ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hx₀ : x₀ ≤ x_f) (hN : 0 < N) (hh : h = (x_f - x₀) / (N : ℝ))
    (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K)
    (hsmall : h * (L_f + (h / 2) * L_K) ≤ 1 / 2)
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hw₀ : w 0 = y x₀)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x,
      HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|) :
    ∀ i ≤ N,
      |volterraGlobalError w y x₀ h i| ≤
        2 * (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * (x_f - x₀) *
          Real.exp ((2 * L_f + 3 * (x_f - x₀) * L_K) * (x_f - x₀)) * h := by
  have hx₀_mem : x₀ ∈ Set.Icc x₀ x_f := Set.left_mem_Icc.mpr hx₀
  have hMD_nn : 0 ≤ M_D := (abs_nonneg (y'' x₀)).trans (hM_D x₀ hx₀_mem)
  have hMQ_nn : 0 ≤ M_Q := (abs_nonneg (g'' x₀ x₀)).trans (hM_Q x₀ hx₀_mem x₀ ⟨le_rfl, le_rfl⟩)
  have hCloc_nn : 0 ≤ M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12 := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_nn : 0 ≤ h := by rw [hh]; exact div_nonneg (sub_nonneg.mpr hx₀) hN_pos.le
  have hnode_N : volterraNode x₀ h N ≤ x_f := by
    rw [volterraNode_def, hh, mul_div_cancel₀ _ hN_pos.ne']; linarith
  refine abs_implicitGlobalError_le_closedLoop hx₀ hN hh hLf hLK hCloc_nn hsmall hw hw₀
    (fun i hi ↦ ?_) hf_lip hK_lip
  have hxi1_le : volterraNode x₀ h (i + 1) ≤ x_f :=
    (volterraNode_mono hh_nn (Nat.succ_le_of_lt hi)).trans hnode_N
  have hxi1_mem : volterraNode x₀ h (i + 1) ∈ Set.Icc x₀ x_f :=
    volterraNode_mem_Icc hh_nn (Nat.succ_le_of_lt hi) hnode_N
  exact abs_implicitLocalError_le_mul_sq hy_sol hh_nn hxi1_le hy hy' hM_D
    (hg _ hxi1_mem) (hg' _ hxi1_mem) (hg'' _ hxi1_mem) (hM_Q _ hxi1_mem)

/-- **Uniform First-Order Global Convergence** of the implicit Volterra IDE method: as the grid
refinement count `N → ∞` (`h_N = (x_f - x₀) / N`), there exists a family of numerical sequences
`w N` that is eventually the unique solution of `IsImplicitVolterraSeq` with `w N 0 = y x₀` and
whose maximum nodal global error across `{0, ..., N}` converges to `0`. -/
theorem tendsto_max_implicitGlobalError_zero
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ}
    {x₀ x_f L_f L_K M_D M_Q : ℝ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hx₀ : x₀ ≤ x_f) (hLf : 0 ≤ L_f) (hLK : 0 ≤ L_K)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x,
      HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q)
    (hf_lip : ∀ x ≥ x₀, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ≥ x₀, ∀ t ≥ x₀, ∀ u v, |K x u t - K x v t| ≤ L_K * |u - v|) :
    ∃ w : ℕ → ℕ → ℝ,
      (∀ᶠ N in atTop,
        w N 0 = y x₀ ∧ IsImplicitVolterraSeq f K x₀ ((x_f - x₀) / (N : ℝ)) (w N) ∧
          ∀ u, u 0 = y x₀ ∧ IsImplicitVolterraSeq f K x₀ ((x_f - x₀) / (N : ℝ)) u → u = w N) ∧
      Tendsto
        (fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦
          |volterraGlobalError (w N) y x₀ ((x_f - x₀) / (N : ℝ)) i|)
        atTop (nhds 0) := by
  let h : ℕ → ℝ := fun N ↦ (x_f - x₀) / (N : ℝ)
  have hh_tendsto : Tendsto h atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hq_tendsto : Tendsto (fun N ↦ h N * (L_f + (h N / 2) * L_K)) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = 0 * (L_f + (0 / 2) * L_K) := by norm_num
    rw [h0]; exact hh_tendsto.mul (tendsto_const_nhds.add ((hh_tendsto.div_const 2).mul_const L_K))
  have hev_small : ∀ᶠ N in atTop, 0 < N ∧ h N * (L_f + (h N / 2) * L_K) ≤ 1 / 2 := by
    filter_upwards [eventually_gt_atTop 0,
      hq_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN hsmall
    exact ⟨hN, hsmall⟩
  have hex_N : ∀ N, 0 < N ∧ h N * (L_f + (h N / 2) * L_K) ≤ 1 / 2 →
      ∃! u : ℕ → ℝ, u 0 = y x₀ ∧ IsImplicitVolterraSeq f K x₀ (h N) u := by
    intro N ⟨_, hsmall⟩
    have hh_nn : 0 ≤ h N := div_nonneg (sub_nonneg.mpr hx₀) (Nat.cast_nonneg N)
    refine existsUnique_isImplicitVolterraSeq hh_nn hLf hLK (by linarith)
      (fun i u v ↦ hf_lip _ ?_ u v) (fun i u v ↦ hK_lip _ ?_ _ ?_ u v) (y x₀)
    all_goals
      simpa only [volterraNode_zero] using volterraNode_mono (x₀ := x₀) hh_nn (Nat.zero_le _)
  classical
  let w : ℕ → ℕ → ℝ := fun N ↦
    if hP : 0 < N ∧ h N * (L_f + (h N / 2) * L_K) ≤ 1 / 2 then (hex_N N hP).choose else fun _ ↦ 0
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hev_small] with N hP
    have hwN : w N = (hex_N N hP).choose := by dsimp only [w]; split_ifs; rfl
    rw [hwN]
    exact ⟨(hex_N N hP).choose_spec.1.1, (hex_N N hP).choose_spec.1.2,
      (hex_N N hP).choose_spec.2⟩
  · let C_glob : ℝ := 2 * (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * (x_f - x₀) *
      Real.exp ((2 * L_f + 3 * (x_f - x₀) * L_K) * (x_f - x₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hh_tendsto.const_mul C_glob)
      (Eventually.of_forall fun N ↦ (abs_nonneg _).trans
        (Finset.le_sup' (fun i ↦ |volterraGlobalError (w N) y x₀ (h N) i|)
          (Finset.mem_range.mpr (Nat.succ_pos N)))) ?_
    filter_upwards [hev_small] with N hP
    have hwN : w N = (hex_N N hP).choose := by dsimp only [w]; split_ifs; rfl
    have hspec := (hex_N N hP).choose_spec.1; rw [← hwN] at hspec
    refine Finset.sup'_le Finset.nonempty_range_add_one _ fun i hi ↦
      abs_implicitGlobalError_le_of_c2 hy_sol hx₀ hP.1 rfl hLf hLK hP.2 hspec.2 hspec.1
        hy hy' hM_D hg hg' hg'' hM_Q (fun x hx ↦ hf_lip x hx.1)
        (fun x hx t ht ↦ hK_lip x hx.1 t ht.1) i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end ImplicitOrderAndConvergence

/-! ### 4. Implicit Inverse Local-Error Reconstruction Sequence -/

section ImplicitLocalErrorReconstruction

/-- Inverse reconstruction of the first implicit local error `ε_1` from `Δ_1` when `Δ_0 = 0`:
`ε_1 = implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ * Δ_1`. -/
theorem implicitLocalError_reconstruct_one
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u)
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 1) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), implicitLocalError f K y x₀ h 0 =
        implicitDenom f_y K_y x₀ h 0 ξ₁ η₁ * volterraGlobalError w y x₀ h 1 := by
  obtain ⟨ξ₁, hξ₁, η₁, hη₁, heq⟩ := implicitGlobalError_one_mul hw hΔ₀ hf hK₁
  exact ⟨ξ₁, hξ₁, η₁, hη₁, heq.symm⟩

/-- Inverse reconstruction of the second implicit local error `ε_2` from `Δ_1` and `Δ_2` when
`Δ_0 = 0`. -/
theorem implicitLocalError_reconstruct_two
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (f (volterraNode x₀ h 2)) (f_y (volterraNode x₀ h 2) u)
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 2) s (volterraNode x₀ h 2))
      (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h 2))
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u) :
    ∃ ξ₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
          implicitLocalError f K y x₀ h 1 =
            implicitDenom f_y K_y x₀ h 1 ξ₂ η₂ * volterraGlobalError w y x₀ h 2 -
              (1 + h ^ 2 * K_y (volterraNode x₀ h 2) η₁ (volterraNode x₀ h 1)) *
                volterraGlobalError w y x₀ h 1 := by
  obtain ⟨ξ₂, hξ₂, η, hη, heq⟩ := implicitGlobalError_succ_mul (i := 1) hw hΔ₀ hf
    (hasDerivWithinAt_uIcc_le_two hK₁ hK₂)
  refine ⟨ξ₂, hξ₂, η 1, hη 1 (by omega), η 2, hη 2 (le_refl 2), ?_⟩
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at heq; linarith

/-- Inverse reconstruction of the third implicit local error `ε_3` from `Δ_1`, `Δ_2`, and `Δ_3`
when `Δ_0 = 0`. -/
theorem implicitLocalError_reconstruct_three
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3), HasDerivWithinAt
      (f (volterraNode x₀ h 3)) (f_y (volterraNode x₀ h 3) u)
      (Set.uIcc (y (volterraNode x₀ h 3)) (w 3)) u)
    (hK₁ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 1))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 1))
      (Set.uIcc (y (volterraNode x₀ h 1)) (w 1)) u)
    (hK₂ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 2))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 2))
      (Set.uIcc (y (volterraNode x₀ h 2)) (w 2)) u)
    (hK₃ : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3), HasDerivWithinAt
      (fun s ↦ K (volterraNode x₀ h 3) s (volterraNode x₀ h 3))
      (K_y (volterraNode x₀ h 3) u (volterraNode x₀ h 3))
      (Set.uIcc (y (volterraNode x₀ h 3)) (w 3)) u) :
    ∃ ξ₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
          ∃ η₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
            implicitLocalError f K y x₀ h 2 =
              implicitDenom f_y K_y x₀ h 2 ξ₃ η₃ * volterraGlobalError w y x₀ h 3 -
                (1 + h ^ 2 * K_y (volterraNode x₀ h 3) η₂ (volterraNode x₀ h 2)) *
                  volterraGlobalError w y x₀ h 2 -
                h ^ 2 * volterraGlobalError w y x₀ h 1 *
                  K_y (volterraNode x₀ h 3) η₁ (volterraNode x₀ h 1) := by
  obtain ⟨ξ₃, hξ₃, η, hη, heq⟩ := implicitGlobalError_succ_mul (i := 2) hw hΔ₀ hf
    (hasDerivWithinAt_uIcc_le_three hK₁ hK₂ hK₃)
  refine ⟨ξ₃, hξ₃, η 1, hη 1 (by omega), η 2, hη 2 (by omega), η 3, hη 3 (le_refl 3), ?_⟩
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at heq; linarith

/-- General inverse reconstruction of `implicitLocalError f K y x₀ h i` (`ε_{i+1}`) in terms of
global errors `Δ_1, ..., Δ_{i+1}` and partial derivatives `f_y`, `K_y` when `Δ_0 = 0`. -/
theorem implicitLocalError_reconstruct_succ
    {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ} {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ}
    (hw : IsImplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)),
      HasDerivWithinAt (f (volterraNode x₀ h (i + 1))) (f_y (volterraNode x₀ h (i + 1)) u)
        (Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1))) u)
    (hK : ∀ j, 1 ≤ j → j ≤ i + 1 → ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivWithinAt (fun s ↦ K (volterraNode x₀ h (i + 1)) s (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h (i + 1)) u (volterraNode x₀ h j))
        (Set.uIcc (y (volterraNode x₀ h j)) (w j)) u) :
    ∃ ξ ∈ Set.uIcc (y (volterraNode x₀ h (i + 1))) (w (i + 1)), ∃ η : ℕ → ℝ,
      (∀ j ≤ i + 1, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
      implicitLocalError f K y x₀ h i =
        implicitDenom f_y K_y x₀ h i ξ (η (i + 1)) * volterraGlobalError w y x₀ h (i + 1) -
          (1 + h ^ 2 * K_y (volterraNode x₀ h (i + 1)) (η i) (volterraNode x₀ h i)) *
            volterraGlobalError w y x₀ h i -
          ∑ j ∈ Finset.Ico 1 i, h ^ 2 * volterraGlobalError w y x₀ h j *
            K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j) := by
  obtain ⟨ξ, hξ, η, hη, heq⟩ := implicitGlobalError_succ_mul hw hΔ₀ hf hK
  exact ⟨ξ, hξ, η, hη, by
    have hsum : ∑ j ∈ Finset.Ico 1 i, volterraGlobalError w y x₀ h j * h ^ 2 *
          K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j) =
        ∑ j ∈ Finset.Ico 1 i, h ^ 2 * volterraGlobalError w y x₀ h j *
          K_y (volterraNode x₀ h (i + 1)) (η j) (volterraNode x₀ h j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith⟩

end ImplicitLocalErrorReconstruction

/-! ### 5. Implicit Consistency and General / Roundoff Upper Bounds -/

section ImplicitConsistencyAndRoundoff

/-- **Asymptotic Consistency** of the implicit Volterra IDE method: under uniform `C^2` bounds on
`[x₀, x_f]` (`x₀ < x_f`), for any step index `i : ℕ`, `implicitLocalError f K y x₀ h i → 0` as
`h → 0` within `Set.Ioi 0`. -/
theorem tendsto_implicitLocalError_zero
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ x_f M_D M_Q : ℝ}
    {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y) (hx₀ : x₀ < x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x,
      HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q) (i : ℕ) :
    Tendsto (fun h ↦ implicitLocalError f K y x₀ h i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let C : ℝ := M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12
  have hquad : Tendsto (fun h : ℝ ↦ C * h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have ht : Tendsto (fun h : ℝ ↦ C * h ^ 2) (nhds 0) (nhds (C * (0 : ℝ) ^ 2)) :=
      ((continuous_pow 2).tendsto 0).const_mul C
    rw [show C * (0 : ℝ) ^ 2 = 0 by ring] at ht; exact ht.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquad
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr hx₀)
    (Nat.cast_pos.mpr (Nat.succ_pos i)))] with h hh
  rw [sub_zero, Real.norm_eq_abs]
  have hh_nn : 0 ≤ h := hh.1.le
  have hxi1_le : volterraNode x₀ h (i + 1) ≤ x_f := by
    rw [volterraNode_def]
    have hi_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hmul := (mul_lt_mul_of_pos_left hh.2 hi_pos).le.trans_eq (mul_div_cancel₀ _ hi_pos.ne')
    linarith
  have hxi1_mem : volterraNode x₀ h (i + 1) ∈ Set.Icc x₀ x_f :=
    ⟨by simpa only [volterraNode_zero] using volterraNode_mono hh_nn (Nat.zero_le (i + 1)), hxi1_le⟩
  exact abs_implicitLocalError_le_mul_sq hy_sol hh_nn hxi1_le hy hy' hM_D
    (hg _ hxi1_mem) (hg' _ hxi1_mem) (hg'' _ hxi1_mem) (hM_Q _ hxi1_mem)

/-- General triangle-inequality geometric-sum upper bound for the implicit error recurrence
`Δ 1 = ε_tt 0`, `Δ (k + 1) = ε_tt k + α k * Δ k` (`1 ≤ k ≤ i`): if `|ε_tt k| ≤ ε_max` and
`|α k| ≤ α_bar`, then `|Δ (i + 1)| ≤ ε_max * ∑ m ∈ Finset.range (i + 1), α_bar ^ m`. -/
theorem abs_implicitRecurrence_le_geom_sum
    {Δ ε_tt α : ℕ → ℝ} {ε_max α_bar : ℝ} {i : ℕ} (hΔ₁ : Δ 1 = ε_tt 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ i → Δ (k + 1) = ε_tt k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tt k| ≤ ε_max) (hα : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ α_bar) :
    |Δ (i + 1)| ≤ ε_max * ∑ m ∈ Finset.range (i + 1), α_bar ^ m := by
  induction i with
  | zero => rw [zero_add, hΔ₁, Finset.sum_range_one, pow_zero, mul_one]; exact hε 0 le_rfl
  | succ j ih =>
    have hα_nn : 0 ≤ α_bar := (abs_nonneg (α 1)).trans (hα 1 le_rfl (Nat.succ_pos j))
    have hprev := ih (fun k hk1 hkj ↦ hstep k hk1 (hkj.trans (Nat.le_succ j)))
      (fun k hkj ↦ hε k (hkj.trans (Nat.le_succ j)))
      (fun k hk1 hkj ↦ hα k hk1 (hkj.trans (Nat.le_succ j)))
    rw [hstep (j + 1) (Nat.succ_pos j) le_rfl]
    calc
      |ε_tt (j + 1) + α (j + 1) * Δ (j + 1)|
          ≤ |ε_tt (j + 1)| + |α (j + 1) * Δ (j + 1)| := abs_add_le _ _
      _ = |ε_tt (j + 1)| + |α (j + 1)| * |Δ (j + 1)| := by rw [abs_mul]
      _ ≤ ε_max + α_bar * (ε_max * ∑ m ∈ Finset.range (j + 1), α_bar ^ m) :=
          add_le_add (hε (j + 1) le_rfl)
            (mul_le_mul (hα (j + 1) (Nat.succ_pos j) le_rfl) hprev (abs_nonneg _) hα_nn)
      _ = ε_max * ∑ m ∈ Finset.range (j + 2), α_bar ^ m := by
          have hm := mul_sum_range_succ (c := ε_max) (r := α_bar - 1) (k := j + 1)
          simpa only [add_sub_cancel, show j + 1 + 1 = j + 2 from rfl] using hm

/-- Unified roundoff-perturbed implicit global error bound for `Δ 1 = ε_tt 0 + μ 0`,
`Δ (k + 1) = ε_tt k + μ k + α k * Δ k` (`|ε_tt k| ≤ C_tt * h ^ 2`, `|μ k| ≤ μ_max`) covering both
positive-rate (`0 < L`) and contractive (`L < 0`, `0 ≤ 1 + h * L`) regimes. -/
theorem abs_implicitRoundoffBound
    {Δ ε_tt μ α : ℕ → ℝ} {x₀ h C_tt μ_max L : ℝ} {i : ℕ}
    (hh : 0 < h) (hL_ne : L ≠ 0) (hα_bar_nn : 0 ≤ 1 + h * L) (hΔ₁ : Δ 1 = ε_tt 0 + μ 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ i → Δ (k + 1) = ε_tt k + μ k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tt k| ≤ C_tt * h ^ 2) (hμ : ∀ k ≤ i, |μ k| ≤ μ_max)
    (hα : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 + h * L) :
    |Δ (i + 1)| ≤ (C_tt * h / |L| + μ_max / (h * |L|)) *
          |(1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| ∧
      (0 < L → |Δ (i + 1)| ≤ (C_tt * h / L + μ_max / (h * L)) *
          (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1)) := by
  have htot : ∀ k ≤ i, |ε_tt k + μ k| ≤ C_tt * h ^ 2 + μ_max := fun k hk ↦
    (abs_add_le _ _).trans (add_le_add (hε k hk) (hμ k hk))
  have htot_nn : 0 ≤ C_tt * h ^ 2 + μ_max := (abs_nonneg _).trans (htot 0 (Nat.zero_le i))
  have hgeom := abs_implicitRecurrence_le_geom_sum hΔ₁ hstep htot hα
  have hα_ne_one : 1 + h * L ≠ 1 := fun heq ↦ mul_ne_zero hh.ne' hL_ne (by linarith)
  have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m :=
    Finset.sum_nonneg fun m _ ↦ pow_nonneg hα_bar_nn m
  have hsum_eq : ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m =
      |(1 + h * L) ^ (i + 1) - 1| / (h * |L|) := by
    have hg := geom_sum_eq hα_ne_one (i + 1)
    have habs : ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m =
        |((1 + h * L) ^ (i + 1) - 1) / (1 + h * L - 1)| := by
      rw [← hg, abs_of_nonneg hsum_nonneg]
    rw [habs, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos hh]
  have hnode_div : (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1) = h * L := by
    have hi_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [volterraNode_sub_x₀, Nat.cast_add, Nat.cast_one]; field_simp [hi_ne]
  have hL_abs_pos : 0 < |L| := abs_pos.mpr hL_ne
  have hpref_abs : (C_tt * h ^ 2 + μ_max) / (h * |L|) = C_tt * h / |L| + μ_max / (h * |L|) := by
    have hh_ne := hh.ne'; have hLa_ne := hL_abs_pos.ne'; field_simp [hh_ne, hLa_ne]
  refine ⟨?_, fun hL_pos ↦ ?_⟩
  · calc
      |Δ (i + 1)| ≤ (C_tt * h ^ 2 + μ_max) * ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m := hgeom
      _ = ((C_tt * h ^ 2 + μ_max) / (h * |L|)) * |(1 + h * L) ^ (i + 1) - 1| := by
          rw [hsum_eq, mul_div_assoc']; ring
      _ = (C_tt * h / |L| + μ_max / (h * |L|)) *
            |(1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| := by
          rw [hpref_abs, hnode_div]
  · have hg := geom_sum_eq hα_ne_one (i + 1); rw [add_sub_cancel_left] at hg
    have hexp : (1 + h * L) ^ (i + 1) ≤ Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) := by
      calc
        (1 + h * L) ^ (i + 1) ≤ (Real.exp (h * L)) ^ (i + 1) :=
          pow_le_pow_left₀ hα_bar_nn (by linarith [Real.add_one_le_exp (h * L)]) (i + 1)
        _ = Real.exp (((i + 1 : ℕ) : ℝ) * (h * L)) := (Real.exp_nat_mul (h * L) (i + 1)).symm
        _ = Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) := by
            rw [volterraNode_sub_x₀, mul_assoc]
    have hpref_pos : (C_tt * h ^ 2 + μ_max) / (h * L) = C_tt * h / L + μ_max / (h * L) := by
      have hh_ne := hh.ne'; have hL_ne' := hL_pos.ne'; field_simp [hh_ne, hL_ne']
    have hdiv_nn : 0 ≤ (C_tt * h ^ 2 + μ_max) / (h * L) :=
      div_nonneg htot_nn (mul_pos hh hL_pos).le
    calc
      |Δ (i + 1)| ≤ (C_tt * h ^ 2 + μ_max) * ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m := hgeom
      _ = ((C_tt * h ^ 2 + μ_max) / (h * L)) * ((1 + h * L) ^ (i + 1) - 1) := by
          rw [hg, mul_div_assoc']; ring
      _ ≤ ((C_tt * h ^ 2 + μ_max) / (h * L)) *
            (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) hdiv_nn
      _ = (C_tt * h / L + μ_max / (h * L)) *
            (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1) := by rw [hpref_pos]

/-- Positive-rate (`0 < L`) exponential roundoff-and-truncation upper bound for the implicit
Volterra IDE error recurrence. -/
theorem abs_implicitRoundoffBound_pos
    {Δ ε_tt μ α : ℕ → ℝ} {x₀ h C_tt μ_max L : ℝ} {i : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hΔ₁ : Δ 1 = ε_tt 0 + μ 0) (hstep : ∀ k, 1 ≤ k → k ≤ i → Δ (k + 1) = ε_tt k + μ k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tt k| ≤ C_tt * h ^ 2) (hμ : ∀ k ≤ i, |μ k| ≤ μ_max)
    (hα : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 + h * L) :
    |Δ (i + 1)| ≤ (C_tt * h / L + μ_max / (h * L)) *
        (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1) :=
  (abs_implicitRoundoffBound (x₀ := x₀) hh hL.ne' (by positivity) hΔ₁ hstep hε hμ hα).2 hL

/-- Contractive (`L < 0`, `0 ≤ α k ≤ 1 + h * L`) finite-step roundoff-and-truncation upper bound
for the implicit Volterra IDE error recurrence. -/
theorem abs_implicitRoundoffBound_neg
    {Δ ε_tt μ α : ℕ → ℝ} {x₀ h C_tt μ_max L : ℝ} {i : ℕ}
    (hh : 0 < h) (hL : L < 0) (hα_bar_nn : 0 ≤ 1 + h * L) (hΔ₁ : Δ 1 = ε_tt 0 + μ 0)
    (hstep : ∀ k, 1 ≤ k → k ≤ i → Δ (k + 1) = ε_tt k + μ k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tt k| ≤ C_tt * h ^ 2) (hμ : ∀ k ≤ i, |μ k| ≤ μ_max)
    (hα_nn : ∀ k, 1 ≤ k → k ≤ i → 0 ≤ α k) (hα_le : ∀ k, 1 ≤ k → k ≤ i → α k ≤ 1 + h * L) :
    |Δ (i + 1)| ≤ (C_tt * h / |L| + μ_max / (h * |L|)) *
        |(1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| :=
  (abs_implicitRoundoffBound (x₀ := x₀) hh hL.ne hα_bar_nn hΔ₁ hstep hε hμ
    (fun k hk1 hki ↦ by rw [abs_of_nonneg (hα_nn k hk1 hki)]; exact hα_le k hk1 hki)).1

end ImplicitConsistencyAndRoundoff

end Papers.arxiv_2307_12196
