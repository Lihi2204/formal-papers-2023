module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.InvariantSurfaces

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trajectory Confinement and Quartic Branch Structure on Invariant Surfaces

Formalization of trajectory confinement onto the invariant surfaces of `InvariantSurfaces` and the
quartic branch structure of the Heisenberg Kepler invariant-surface equation (Section 3):
- Confinement of cylindrical Kepler trajectories to `invariantSurfaceCyl`, `invariantSurfaceCart`,
  `invariantSurfaceCartBounded` (for $H < 0$), the minimum-energy ellipsoid ($J = 0$), and the
  degenerate horizontal line ($F_3 = 0$).
- Quartic polynomial identity obtained by isolating the Korányi radical and squaring, axis root
  selection for positive energy $H > 0$, negative-energy two-sheet axis phenomenon, and an explicit
  unbounded outer branch refuting boundedness, compactness, and $S^2$-homeomorphism of the raw
  unsliced negative-energy locus `invariantSurfaceCart`.

## Main declarations

- **Trajectory confinement**: `trajectory_mem_invariantSurfaceCyl`,
  `trajectory_mem_invariantSurfaceCart`, `trajectory_mem_invariantSurfaceCartBounded`,
  `trajectory_ellipsoid_of_min_energy`, `trajectory_degenerate_line_of_F3_eq_zero`.
- **Quartic identity & branch counterexamples**: `quartic_eq_of_mem_invariantSurfaceCart`,
  `quartic_eq_of_mem_invariantSurfaceCyl`, `quartic_axis_roots_of_pos_energy`,
  `invariantSurfaceCart_neg_energy_two_axis_sheets`, `unbounded_sheet_mem_invariantSurfaceCyl`,
  `not_bdd_invariantSurfaceCart_of_neg_energy`, `not_isCompact_invariantSurfaceCart_of_neg_energy`,
  `isEmpty_homeomorph_sphere_invariantSurfaceCart_of_neg_energy`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- `\label{PropSurfaces}`, `\eqref{EqSurface}`, `\eqref{EqSurfaceMinH}`,
  `\eqref{EqSurfaceMinF3}` (trajectory invariance): `trajectory_mem_invariantSurfaceCyl`,
  `trajectory_mem_invariantSurfaceCart`, `trajectory_mem_invariantSurfaceCartBounded`,
  `trajectory_ellipsoid_of_min_energy`, `trajectory_degenerate_line_of_F3_eq_zero`.
- Quartic remark after `\label{PropSurfaces}` and item 1(a) of `\label{ThSurfaceGeometry}`:
  `quartic_eq_of_mem_invariantSurfaceCart`, `quartic_eq_of_mem_invariantSurfaceCyl`,
  `quartic_axis_roots_of_pos_energy`, `invariantSurfaceCart_neg_energy_two_axis_sheets`,
  `unbounded_sheet_mem_invariantSurfaceCyl`, `not_bdd_invariantSurfaceCart_of_neg_energy`,
  `not_isCompact_invariantSurfaceCart_of_neg_energy`,
  `isEmpty_homeomorph_sphere_invariantSurfaceCart_of_neg_energy`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- In the remark following the invariant-surface theorem and in item 1(a) of the surface geometry
  corollary, when $H < 0$ both branches of the $z^2$-quadratic solve the unsquared surface
  equation (`invariantSurfaceCart_neg_energy_two_axis_sheets`), and the raw locus is unbounded
  and non-compact (`not_bdd_invariantSurfaceCart_of_neg_energy`), so it is not homeomorphic to
  $S^2$ (`isEmpty_homeomorph_sphere_invariantSurfaceCart_of_neg_energy`). Restricting by the
  Korányi energy bound $\rho(x, y, z)^2 \le k / |H|$ selects the compact inner sheet
  `invariantSurfaceCartBounded` (`trajectory_mem_invariantSurfaceCartBounded`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. Trajectory Confinement on Invariant Surfaces -/

section TrajectoryConfinement

private lemma is_const_on_isPreconnected_of_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivWithinAt f 0 s t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : f t = f t₀ := by
  have hord : s.OrdConnected := isPreconnected_iff_ordConnected.mp hs
  have hcont : ContinuousOn f s := fun x hx ↦ (hf x hx).continuousWithinAt
  have hseg : ∀ a b, a ∈ s → b ∈ s → a < b → f b = f a := fun a b ha hb hab ↦ by
    have hsub : Icc a b ⊆ s := hord.out ha hb
    refine constant_of_has_deriv_right_zero (hcont.mono hsub) (fun x hx ↦ ?_) b
      (right_mem_Icc.mpr hab.le)
    exact ((hf x (hsub (mem_Icc_of_Ico hx))).mono hsub).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)
  rcases lt_trichotomy t₀ t with hlt | rfl | hgt
  · exact hseg t₀ t ht₀ ht hlt
  · rfl
  · exact (hseg t t₀ ht ht₀ hgt).symm

private lemma const_on_traj_of_line_deriv {k : ℝ} {F : (Fin 5 → ℝ) → ℝ}
    (hd : ∀ u : Fin 5 → ℝ, u 0 ≠ 0 →
      DifferentiableAt ℝ F u ∧ HasDerivAt (fun τ : ℝ ↦ F (u + τ • cylKeplerField k u)) 0 0)
    {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    F (γ t) = F (γ t₀) := by
  refine is_const_on_isPreconnected_of_zero (f := fun τ ↦ F (γ τ)) hs (fun x hx ↦ ?_) ht₀ ht
  obtain ⟨hdiff, hline⟩ := hd (γ x) (hr x hx)
  have hl : HasDerivAt (fun τ : ℝ ↦ γ x + τ • cylKeplerField k (γ x))
      (cylKeplerField k (γ x)) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (γ x)).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (cylKeplerField k (γ x)))
  have hf0 : HasFDerivAt F (fderiv ℝ F (γ x)) (γ x + (0 : ℝ) • cylKeplerField k (γ x)) := by
    simpa using hdiff.hasFDerivAt
  have hzero : fderiv ℝ F (γ x) (cylKeplerField k (γ x)) = 0 :=
    (hf0.comp_hasDerivAt (0 : ℝ) hl).unique hline
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivWithinAt x (hγ x hx)
  rwa [hzero] at hcomp

private lemma hasDerivAt_coord_field (k : ℝ) (u : Fin 5 → ℝ) (i : Fin 5) :
    HasDerivAt (fun t : ℝ ↦ (u + t • cylKeplerField k u) i) (cylKeplerField k u i) 0 := by
  have heq : (fun t : ℝ ↦ (u + t • cylKeplerField k u) i) =
      fun t : ℝ ↦ u i + t * cylKeplerField k u i := funext fun t ↦ by simp [smul_eq_mul]
  rw [heq]
  simpa using (hasDerivAt_const (0 : ℝ) (u i)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (cylKeplerField k u i))

private lemma differentiableAt_fin5_local (u : Fin 5 → ℝ) (i : Fin 5) :
    DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ w i) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt

private lemma fderiv_firstIntegral_A_B_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    let A := fun w : Fin 5 → ℝ ↦
      w 3 * w 4 * w 0 - 2 * (w 3) ^ 2 * w 2 + 2 * (w 4) ^ 2 * w 2 / (w 0) ^ 2
    let B := fun w : Fin 5 → ℝ ↦
      4 * w 3 * w 4 * w 2 / w 0 - (w 4) ^ 2 + k * (w 0) ^ 2 / √((w 0) ^ 4 + 16 * (w 2) ^ 2)
    HasDerivAt (fun t : ℝ ↦ A (u + t • cylKeplerField k u))
      (-(2 * u 4 / (u 0) ^ 2) * B u) 0 ∧
      HasDerivAt (fun t : ℝ ↦ B (u + t • cylKeplerField k u))
        ((2 * u 4 / (u 0) ^ 2) * A u) 0 ∧
      DifferentiableAt ℝ A u ∧ DifferentiableAt ℝ B u := by
  have hpos : 0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity
  have hsne : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 :=
    Real.sq_sqrt hpos.le
  have h0 := hasDerivAt_coord_field k u 0
  have h2 := hasDerivAt_coord_field k u 2
  have h3 := hasDerivAt_coord_field k u 3
  have h4 := hasDerivAt_coord_field k u 4
  have hd_line : HasDerivAt (fun t : ℝ ↦ (u + t • cylKeplerField k u) 0 ^ 4 +
      16 * (u + t • cylKeplerField k u) 2 ^ 2)
      (4 * (u 0) ^ 3 * u 3 + 16 * u 2 * u 4) 0 := by
    refine ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).congr_deriv ?_
    simp only [zero_smul, add_zero, cylKeplerField_zero, cylKeplerField_two]; ring
  have hs_line : HasDerivAt (fun t : ℝ ↦ √((u + t • cylKeplerField k u) 0 ^ 4 +
      16 * (u + t • cylKeplerField k u) 2 ^ 2))
      ((4 * (u 0) ^ 3 * u 3 + 16 * u 2 * u 4) / (2 * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) 0 :=
    (hd_line.sqrt (by simpa using hpos.ne')).congr_deriv (by simp)
  have hA_deriv : HasDerivAt (fun t : ℝ ↦
      (u + t • cylKeplerField k u) 3 * (u + t • cylKeplerField k u) 4 *
        (u + t • cylKeplerField k u) 0 -
      2 * (u + t • cylKeplerField k u) 3 ^ 2 * (u + t • cylKeplerField k u) 2 +
      2 * (u + t • cylKeplerField k u) 4 ^ 2 * (u + t • cylKeplerField k u) 2 /
        (u + t • cylKeplerField k u) 0 ^ 2)
      (-(2 * u 4 / (u 0) ^ 2) * (4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
        k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2))) 0 := by
    have hp3 := (((h4.fun_pow 2).const_mul 2).fun_mul h2).fun_div (h0.fun_pow 2)
      (by simpa using pow_ne_zero 2 hu)
    refine ((((h3.fun_mul h4).fun_mul h0).fun_sub
      (((h3.fun_pow 2).const_mul 2).fun_mul h2)).fun_add hp3).congr_deriv ?_
    simp only [zero_smul, add_zero, cylKeplerField_zero, cylKeplerField_two,
      cylKeplerField_three, cylKeplerField_four]
    field_simp [hu, hpos.ne', hsne]
    ring
  have hB_deriv : HasDerivAt (fun t : ℝ ↦
      4 * (u + t • cylKeplerField k u) 3 * (u + t • cylKeplerField k u) 4 *
        (u + t • cylKeplerField k u) 2 / (u + t • cylKeplerField k u) 0 -
      (u + t • cylKeplerField k u) 4 ^ 2 +
      k * (u + t • cylKeplerField k u) 0 ^ 2 /
        √((u + t • cylKeplerField k u) 0 ^ 4 + 16 * (u + t • cylKeplerField k u) 2 ^ 2))
      ((2 * u 4 / (u 0) ^ 2) * (u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 +
        2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2)) 0 := by
    have hq1 := (((h3.const_mul 4).fun_mul h4).fun_mul h2).fun_div h0 (by simpa using hu)
    have hq3 := ((h0.fun_pow 2).const_mul k).fun_div hs_line (by simpa using hsne)
    refine ((hq1.fun_sub (h4.fun_pow 2)).fun_add hq3).congr_deriv ?_
    simp only [zero_smul, add_zero, cylKeplerField_zero, cylKeplerField_two,
      cylKeplerField_three, cylKeplerField_four]
    have hcube : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 3 =
        ((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
      rw [pow_succ, hsq]
    field_simp [hu, hpos.ne', hsne]
    rw [hcube, hsq]
    ring
  have hd0 := differentiableAt_fin5_local u 0
  have hd2 := differentiableAt_fin5_local u 2
  have hd3 := differentiableAt_fin5_local u 3
  have hd4 := differentiableAt_fin5_local u 4
  have hds : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ √((w 0) ^ 4 + 16 * (w 2) ^ 2)) u :=
    ((hd0.fun_pow 4).fun_add ((hd2.fun_pow 2).const_mul 16)).sqrt hpos.ne'
  have hdA : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦
      w 3 * w 4 * w 0 - 2 * (w 3) ^ 2 * w 2 + 2 * (w 4) ^ 2 * w 2 / (w 0) ^ 2) u := by
    have hdiv := (((hd4.fun_pow 2).const_mul 2).fun_mul hd2).fun_mul
      ((hd0.fun_pow 2).fun_inv (pow_ne_zero 2 hu))
    refine (((hd3.fun_mul hd4).fun_mul hd0).fun_sub
      (((hd3.fun_pow 2).const_mul 2).fun_mul hd2)).fun_add ?_
    simpa only [div_eq_mul_inv] using hdiv
  have hdB : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦
      4 * w 3 * w 4 * w 2 / w 0 - (w 4) ^ 2 + k * (w 0) ^ 2 / √((w 0) ^ 4 + 16 * (w 2) ^ 2)) u := by
    have h1 : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ 4 * w 3 * w 4 * w 2 / w 0) u := by
      simpa only [div_eq_mul_inv] using
        (((hd3.const_mul 4).fun_mul hd4).fun_mul hd2).fun_mul (hd0.fun_inv hu)
    have h3 : DifferentiableAt ℝ
        (fun w : Fin 5 → ℝ ↦ k * (w 0) ^ 2 / √((w 0) ^ 4 + 16 * (w 2) ^ 2)) u := by
      simpa only [div_eq_mul_inv] using
        ((hd0.fun_pow 2).const_mul k).fun_mul (hds.fun_inv hsne)
    exact (h1.fun_sub (hd4.fun_pow 2)).fun_add h3
  exact ⟨hA_deriv, hB_deriv, hdA, hdB⟩

private lemma firstIntegralF1_F2_const_on_traj (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF1 k (γ t) = firstIntegralF1 k (γ t₀) ∧
      firstIntegralF2 k (γ t) = firstIntegralF2 k (γ t₀) := by
  have hdF1 : ∀ u : Fin 5 → ℝ, u 0 ≠ 0 → DifferentiableAt ℝ (firstIntegralF1 k) u ∧
      HasDerivAt (fun τ : ℝ ↦ firstIntegralF1 k (u + τ • cylKeplerField k u)) 0 0 := by
    intro u hu
    obtain ⟨hA, hB, hdA, hdB⟩ := fderiv_firstIntegral_A_B_cylKeplerField k hu
    have h1 := hasDerivAt_coord_field k u 1
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * (u + τ • cylKeplerField k u) 1))
        (-Real.sin (2 * u 1) * (2 * (u 4 / (u 0) ^ 2))) 0 := by
      simpa [cylKeplerField_one] using (h1.const_mul 2).cos
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * (u + τ • cylKeplerField k u) 1))
        (Real.cos (2 * u 1) * (2 * (u 4 / (u 0) ^ 2))) 0 := by
      simpa [cylKeplerField_one] using (h1.const_mul 2).sin
    have hd1 := differentiableAt_fin5_local u 1
    refine ⟨?_, ?_⟩
    · have heq : firstIntegralF1 k = fun w : Fin 5 → ℝ ↦ _ * Real.cos (2 * w 1) +
          _ * Real.sin (2 * w 1) := funext fun w ↦ firstIntegralF1_def k w
      rw [heq]
      exact (hdA.fun_mul (Real.differentiableAt_cos.comp u (hd1.const_mul 2))).fun_add
        (hdB.fun_mul (Real.differentiableAt_sin.comp u (hd1.const_mul 2)))
    · have heq : (fun τ : ℝ ↦ firstIntegralF1 k (u + τ • cylKeplerField k u)) =
          fun τ : ℝ ↦ _ * Real.cos (2 * (u + τ • cylKeplerField k u) 1) +
            _ * Real.sin (2 * (u + τ • cylKeplerField k u) 1) :=
        funext fun τ ↦ firstIntegralF1_def k _
      rw [heq]
      refine ((hA.fun_mul hcos).fun_add (hB.fun_mul hsin)).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
  have hdF2 : ∀ u : Fin 5 → ℝ, u 0 ≠ 0 → DifferentiableAt ℝ (firstIntegralF2 k) u ∧
      HasDerivAt (fun τ : ℝ ↦ firstIntegralF2 k (u + τ • cylKeplerField k u)) 0 0 := by
    intro u hu
    obtain ⟨hA, hB, hdA, hdB⟩ := fderiv_firstIntegral_A_B_cylKeplerField k hu
    have h1 := hasDerivAt_coord_field k u 1
    have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (2 * (u + τ • cylKeplerField k u) 1))
        (-Real.sin (2 * u 1) * (2 * (u 4 / (u 0) ^ 2))) 0 := by
      simpa [cylKeplerField_one] using (h1.const_mul 2).cos
    have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (2 * (u + τ • cylKeplerField k u) 1))
        (Real.cos (2 * u 1) * (2 * (u 4 / (u 0) ^ 2))) 0 := by
      simpa [cylKeplerField_one] using (h1.const_mul 2).sin
    have hd1 := differentiableAt_fin5_local u 1
    refine ⟨?_, ?_⟩
    · have heq : firstIntegralF2 k = fun w : Fin 5 → ℝ ↦ -_ * Real.sin (2 * w 1) +
          _ * Real.cos (2 * w 1) := funext fun w ↦ firstIntegralF2_def k w
      rw [heq]
      exact (hdA.neg.fun_mul (Real.differentiableAt_sin.comp u (hd1.const_mul 2))).fun_add
        (hdB.fun_mul (Real.differentiableAt_cos.comp u (hd1.const_mul 2)))
    · have heq : (fun τ : ℝ ↦ firstIntegralF2 k (u + τ • cylKeplerField k u)) =
          fun τ : ℝ ↦ -_ * Real.sin (2 * (u + τ • cylKeplerField k u) 1) +
            _ * Real.cos (2 * (u + τ • cylKeplerField k u) 1) :=
        funext fun τ ↦ firstIntegralF2_def k _
      rw [heq]
      refine ((hA.fun_neg.fun_mul hsin).fun_add (hB.fun_mul hcos)).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
  exact ⟨const_on_traj_of_line_deriv hdF1 hs hγ hr ht₀ ht,
    const_on_traj_of_line_deriv hdF2 hs hγ hr ht₀ ht⟩

private lemma firstIntegralF3_const_on_traj (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF3 k (γ t) = firstIntegralF3 k (γ t₀) := by
  refine const_on_traj_of_line_deriv (fun u hu ↦ ?_) hs hγ hr ht₀ ht
  have hpos : 0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity
  have hsne : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hcube : √((u 0) ^ 4 + 16 * (u 2) ^ 2) ^ 3 =
      ((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
    rw [pow_succ, hsq]
  have hd0 := differentiableAt_fin5_local u 0
  have hd2 := differentiableAt_fin5_local u 2
  have hd3 := differentiableAt_fin5_local u 3
  have hd4 := differentiableAt_fin5_local u 4
  have hds : DifferentiableAt ℝ (fun w : Fin 5 → ℝ ↦ √((w 0) ^ 4 + 16 * (w 2) ^ 2)) u :=
    ((hd0.fun_pow 4).fun_add ((hd2.fun_pow 2).const_mul 16)).sqrt hpos.ne'
  have h0 := hasDerivAt_coord_field k u 0
  have h2 := hasDerivAt_coord_field k u 2
  have h3 := hasDerivAt_coord_field k u 3
  have h4 := hasDerivAt_coord_field k u 4
  have hd_line : HasDerivAt (fun t : ℝ ↦ (u + t • cylKeplerField k u) 0 ^ 4 +
      16 * (u + t • cylKeplerField k u) 2 ^ 2) (4 * (u 0) ^ 3 * u 3 + 16 * u 2 * u 4) 0 := by
    refine ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).congr_deriv ?_
    simp only [zero_smul, add_zero, cylKeplerField_zero, cylKeplerField_two]; ring
  have hs_line : HasDerivAt (fun t : ℝ ↦ √((u + t • cylKeplerField k u) 0 ^ 4 +
      16 * (u + t • cylKeplerField k u) 2 ^ 2))
      ((4 * (u 0) ^ 3 * u 3 + 16 * u 2 * u 4) / (2 * √((u 0) ^ 4 + 16 * (u 2) ^ 2))) 0 :=
    (hd_line.sqrt (by simpa using hpos.ne')).congr_deriv (by simp)
  refine ⟨?_, ?_⟩
  · have heq : firstIntegralF3 k = fun w : Fin 5 → ℝ ↦
        (2 * w 2 * w 3 - w 0 * w 4) ^ 2 +
          4 * (w 2) ^ 2 * ((w 4) ^ 2 * ((w 0) ^ 2)⁻¹ +
            2 * k * (√((w 0) ^ 4 + 16 * (w 2) ^ 2))⁻¹) :=
      funext fun w ↦ by rw [firstIntegralF3_def]; simp only [div_eq_mul_inv]
    rw [heq]
    have ht1 := (((hd2.const_mul 2).fun_mul hd3).fun_sub (hd0.fun_mul hd4)).fun_pow 2
    have ht2 := ((hd2.fun_pow 2).const_mul 4).fun_mul
      (((hd4.fun_pow 2).fun_mul ((hd0.fun_pow 2).fun_inv (pow_ne_zero 2 hu))).fun_add
        ((hds.fun_inv hsne).const_mul (2 * k)))
    exact ht1.fun_add ht2
  · have heq : (fun τ : ℝ ↦ firstIntegralF3 k (u + τ • cylKeplerField k u)) = fun τ : ℝ ↦
        (2 * (u + τ • cylKeplerField k u) 2 * (u + τ • cylKeplerField k u) 3 -
          (u + τ • cylKeplerField k u) 0 * (u + τ • cylKeplerField k u) 4) ^ 2 +
          4 * (u + τ • cylKeplerField k u) 2 ^ 2 *
            ((u + τ • cylKeplerField k u) 4 ^ 2 / (u + τ • cylKeplerField k u) 0 ^ 2 +
            2 * k / √((u + τ • cylKeplerField k u) 0 ^ 4 +
              16 * (u + τ • cylKeplerField k u) 2 ^ 2)) :=
      funext fun τ ↦ firstIntegralF3_def k _
    rw [heq]
    have ht1 := (((h2.const_mul 2).fun_mul h3).fun_sub (h0.fun_mul h4)).fun_pow 2
    have hq1 := (h4.fun_pow 2).fun_div (h0.fun_pow 2) (by simpa using pow_ne_zero 2 hu)
    have hq2 := (hasDerivAt_const (0 : ℝ) (2 * k)).fun_div hs_line (by simpa using hsne)
    refine (ht1.fun_add (((h2.fun_pow 2).const_mul 4).fun_mul (hq1.fun_add hq2))).congr_deriv ?_
    simp only [zero_smul, add_zero, cylKeplerField_zero, cylKeplerField_two,
      cylKeplerField_three, cylKeplerField_four]
    set s := √((u 0) ^ 4 + 16 * (u 2) ^ 2)
    have hsne' : s ≠ 0 := hsne
    have hsq' : s ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 := hsq
    have hcube' : s ^ 3 = ((u 0) ^ 4 + 16 * (u 2) ^ 2) * s := hcube
    field_simp [hu, hpos.ne', hsne']
    rw [hcube', hsq']
    ring

/-- Trajectory version of the cylindrical invariant surface theorem: every trajectory of
`cylKeplerField k` on a preconnected set `s` avoiding `r = 0` stays on the fixed surface
determined by its initial invariants at `t₀ ∈ s`. -/
theorem trajectory_mem_invariantSurfaceCyl (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (γ t 0, γ t 1, γ t 2) ∈
      invariantSurfaceCyl k (cylHamiltonian k (γ t₀)) (firstIntegralF3 k (γ t₀))
        (phaseOffset (firstIntegralF1 k (γ t₀)) (firstIntegralF2 k (γ t₀))) := by
  have hH := cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ ht
  obtain ⟨hF1, hF2⟩ := firstIntegralF1_F2_const_on_traj k hs hγ hr ht₀ ht
  have hF3 := firstIntegralF3_const_on_traj k hs hγ hr ht₀ ht
  rw [← hH, ← hF1, ← hF2, ← hF3]
  exact mem_invariantSurfaceCyl_of_pos k (hr t ht)

/-- Trajectory version of the Cartesian invariant surface theorem. -/
theorem trajectory_mem_invariantSurfaceCart (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (γ t 0 * Real.cos (γ t 1), γ t 0 * Real.sin (γ t 1), γ t 2) ∈
      invariantSurfaceCart k (cylHamiltonian k (γ t₀)) (firstIntegralF3 k (γ t₀))
        (phaseOffset (firstIntegralF1 k (γ t₀)) (firstIntegralF2 k (γ t₀))) :=
  (cylToCart_pos_mem_invariantSurfaceCart_iff _ _ _ _ _ _ _).mpr
    (trajectory_mem_invariantSurfaceCyl k hs hγ hr ht₀ ht)

/-- Trajectory version of the bounded Cartesian invariant surface theorem when
`cylHamiltonian k (γ t₀) < 0`. -/
theorem trajectory_mem_invariantSurfaceCartBounded {k : ℝ} {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hH : cylHamiltonian k (γ t₀) < 0) {t : ℝ} (ht : t ∈ s) :
    (γ t 0 * Real.cos (γ t 1), γ t 0 * Real.sin (γ t 1), γ t 2) ∈
      invariantSurfaceCartBounded k (cylHamiltonian k (γ t₀)) (firstIntegralF3 k (γ t₀))
        (phaseOffset (firstIntegralF1 k (γ t₀)) (firstIntegralF2 k (γ t₀))) := by
  have hHc := cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ ht
  obtain ⟨hF1, hF2⟩ := firstIntegralF1_F2_const_on_traj k hs hγ hr ht₀ ht
  have hF3 := firstIntegralF3_const_on_traj k hs hγ hr ht₀ ht
  rw [← hHc, ← hF1, ← hF2, ← hF3]
  exact mem_invariantSurfaceCartBounded_of_neg_hamiltonian (hr t ht) (hHc ▸ hH)

/-- Trajectory version of the minimum-energy ellipsoid identity (`J = 0`, `F₃ > 0`, `k > 0`). -/
theorem trajectory_ellipsoid_of_min_energy {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hF3 : 0 < firstIntegralF3 k (γ t₀)) (hJ : firstIntegralJ k (γ t₀) = 0)
    {t : ℝ} (ht : t ∈ s) :
    4 * k ^ 2 * (γ t 2) ^ 2 + k * firstIntegralF3 k (γ t₀) * (γ t 0) ^ 2 =
      firstIntegralF3 k (γ t₀) ^ 2 := by
  obtain ⟨hF1, hF2⟩ := firstIntegralF1_F2_const_on_traj k hs hγ hr ht₀ ht
  have hF3c := firstIntegralF3_const_on_traj k hs hγ hr ht₀ ht
  have hJt : firstIntegralJ k (γ t) = 0 := by
    rw [firstIntegralJ_def, hF1, hF2, ← firstIntegralJ_def, hJ]
  rw [← hF3c]
  exact ellipsoid_eq_of_min_energy hk (hr t ht) (hF3c ▸ hF3) hJt

/-- Trajectory version of the degenerate horizontal line (`F₃ = 0`, `k > 0`). -/
theorem trajectory_degenerate_line_of_F3_eq_zero {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hF3 : firstIntegralF3 k (γ t₀) = 0) {t : ℝ} (ht : t ∈ s) :
    let θ₀ := phaseOffset (firstIntegralF1 k (γ t₀)) (firstIntegralF2 k (γ t₀))
    γ t 2 = 0 ∧ (∃ n : ℤ, γ t 1 - θ₀ = n * Real.pi) ∧
      (γ t 0 * Real.cos (γ t 1)) * Real.sin θ₀ -
        (γ t 0 * Real.sin (γ t 1)) * Real.cos θ₀ = 0 := by
  obtain ⟨hF1, hF2⟩ := firstIntegralF1_F2_const_on_traj k hs hγ hr ht₀ ht
  have hF3c := firstIntegralF3_const_on_traj k hs hγ hr ht₀ ht
  have hres := degenerate_line_of_F3_eq_zero hk (hr t ht) (hF3c.trans hF3)
  simpa only [hF1, hF2] using hres

end TrajectoryConfinement

/-! ### 2. Quartic Identity, Branch Structure, and Unbounded Sheet Counterexample -/

section QuarticAndBranches

/-- Every point on `invariantSurfaceCart k H F₃ θ₀` satisfies the quartic equation obtained by
isolating the Korányi radical and squaring. -/
theorem quartic_eq_of_mem_invariantSurfaceCart {k H F₃ θ₀ x y z : ℝ}
    (hp : (x, y, z) ∈ invariantSurfaceCart k H F₃ θ₀) :
    k ^ 2 * ((x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2) =
      (F₃ - 8 * z ^ 2 * H + √(k ^ 2 + 2 * H * F₃) *
        (Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y)) ^ 2 := by
  rw [mem_invariantSurfaceCart_iff] at hp
  have hrad : k * √((x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2) =
      F₃ - 8 * z ^ 2 * H + √(k ^ 2 + 2 * H * F₃) *
        (Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y) := by
    linarith
  rw [← hrad, mul_pow, Real.sq_sqrt (by positivity)]

/-- Every point on `invariantSurfaceCyl k H F₃ θ₀` satisfies the cylindrical quartic equation. -/
theorem quartic_eq_of_mem_invariantSurfaceCyl {k H F₃ θ₀ r θ z : ℝ}
    (hp : (r, θ, z) ∈ invariantSurfaceCyl k H F₃ θ₀) :
    k ^ 2 * (r ^ 4 + 16 * z ^ 2) =
      (F₃ - 8 * z ^ 2 * H +
        √(k ^ 2 + 2 * H * F₃) * r ^ 2 * Real.cos (2 * (θ - θ₀))) ^ 2 := by
  rw [mem_invariantSurfaceCyl_iff] at hp
  have hrad : k * √(r ^ 4 + 16 * z ^ 2) =
      F₃ - 8 * z ^ 2 * H + √(k ^ 2 + 2 * H * F₃) * r ^ 2 * Real.cos (2 * (θ - θ₀)) := by
    linarith
  rw [← hrad, mul_pow, Real.sq_sqrt (by positivity)]

/-- For positive energy `H > 0` (`k > 0, F₃ > 0`), at `(x, y) = (0, 0)` the quartic equation has
two distinct positive `z^2`-roots `w₁ < w₂`, of which only the smaller root `w₁` solves
`invariantSurfaceCart k H F₃ θ₀`. -/
theorem quartic_axis_roots_of_pos_energy {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : 0 < H) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let w₁ := ((J - k) / (4 * H)) ^ 2
    let w₂ := ((J + k) / (4 * H)) ^ 2
    0 < w₁ ∧ w₁ < w₂ ∧
      16 * k ^ 2 * w₁ = (F₃ - 8 * H * w₁) ^ 2 ∧
      16 * k ^ 2 * w₂ = (F₃ - 8 * H * w₂) ^ 2 ∧
      (∀ z : ℝ, (0, 0, z) ∈ invariantSurfaceCart k H F₃ θ₀ ↔ z ^ 2 = w₁) ∧
      (∀ z : ℝ, z ^ 2 = w₂ → (0, 0, z) ∉ invariantSurfaceCart k H F₃ θ₀) := by
  intro J w₁ w₂
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt (by positivity)
  have hk_lt_J : k < J := by
    rw [← Real.sqrt_sq hk.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith [mul_pos hH hF3])
  have hw1_pos : 0 < w₁ := sq_pos_of_pos (div_pos (by linarith) (by positivity))
  have hw1_lt_w2 : w₁ < w₂ := by
    dsimp [w₁, w₂]
    exact sq_lt_sq' (by
      have : 0 < (J - k) / (4 * H) := div_pos (by linarith) (by positivity)
      have : 0 < (J + k) / (4 * H) := div_pos (by linarith) (by positivity)
      linarith) (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hq1 : 16 * k ^ 2 * w₁ = (F₃ - 8 * H * w₁) ^ 2 := by
    have hlin : F₃ - 8 * H * w₁ = 4 * k * ((J - k) / (4 * H)) := by
      dsimp [w₁]
      field_simp [hH.ne']
      ring_nf
      rw [hJsq]
      ring
    rw [hlin, mul_pow]
    dsimp [w₁]
    ring
  have hq2 : 16 * k ^ 2 * w₂ = (F₃ - 8 * H * w₂) ^ 2 := by
    have hlin : F₃ - 8 * H * w₂ = -(4 * k * ((J + k) / (4 * H))) := by
      dsimp [w₂]
      field_simp [hH.ne']
      ring_nf
      rw [hJsq]
      ring
    rw [hlin, neg_sq, mul_pow]
    dsimp [w₂]
    ring
  have hmem_iff : ∀ z : ℝ, (0, 0, z) ∈ invariantSurfaceCart k H F₃ θ₀ ↔ z ^ 2 = w₁ := by
    intro z
    rw [mem_invariantSurfaceCart_iff]
    have h16 : √((0 ^ 2 + 0 ^ 2) ^ 2 + 16 * z ^ 2) = 4 * |z| := by
      rw [show (0 ^ 2 + 0 ^ 2) ^ 2 + 16 * z ^ 2 = (4 * |z|) ^ 2 by rw [mul_pow, sq_abs]; norm_num]
      exact Real.sqrt_sq (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self,
      mul_zero] at h16 ⊢
    rw [h16]
    constructor
    · intro hz
      have hquad : 8 * H * |z| ^ 2 + 4 * k * |z| - F₃ = 0 := by
        rw [sq_abs]; linarith
      have hfac : 2 * H * (4 * |z| - (J - k) / H) * (4 * |z| + (J + k) / H) =
          4 * (8 * H * |z| ^ 2 + 4 * k * |z| - F₃) := by
        field_simp [hH.ne']
        ring_nf
        rw [hJsq]
        ring
      have hz4 : 4 * |z| - (J - k) / H = 0 := by
        have hmul0 : 2 * H * (4 * |z| - (J - k) / H) * (4 * |z| + (J + k) / H) = 0 := by
          rw [hfac, hquad, mul_zero]
        have hpos_sum : 0 < 4 * |z| + (J + k) / H := by positivity
        rcases mul_eq_zero.mp hmul0 with hL | hR
        · exact (mul_eq_zero.mp hL).resolve_left (by positivity)
        · exact absurd hR hpos_sum.ne'
      have habs : |z| = (J - k) / (4 * H) := by
        field_simp [hH.ne'] at hz4 ⊢
        linarith
      rw [← sq_abs z, habs]
    · intro hzw
      have h4z : |z| = (J - k) / (4 * H) := by
        rw [← Real.sqrt_sq (abs_nonneg z), sq_abs, hzw, Real.sqrt_sq]
        exact div_nonneg (by linarith) (by positivity)
      have hquad : 8 * H * |z| ^ 2 + 4 * k * |z| = F₃ := by
        rw [h4z]
        field_simp [hH.ne']
        ring_nf
        rw [hJsq]
        ring
      have hfac : 8 * z ^ 2 * H + k * (4 * |z|) - 0 = 8 * H * |z| ^ 2 + 4 * k * |z| := by
        rw [sq_abs]; ring
      rw [hfac, hquad]
  refine ⟨hw1_pos, hw1_lt_w2, hq1, hq2, hmem_iff, ?_⟩
  intro z hzw2 hz_mem
  have hzw1 := (hmem_iff z).mp hz_mem
  linarith [hw1_lt_w2]

/-- Negative-energy two-sheet axis phenomenon (`k > 0, F₃ > 0, -k^2 / (2 F₃) < H < 0`):
both distinct positive heights `z₁ = (k - J) / (4 |H|)` and `z₂ = (k + J) / (4 |H|)` solve the
unsquared surface equation `invariantSurfaceCart k H F₃ θ₀`, while only the inner sheet `z₁`
satisfies the Korányi energy bound `rhoSq p ≤ k / |H|`. -/
theorem invariantSurfaceCart_neg_energy_two_axis_sheets {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_lb : -k ^ 2 / (2 * F₃) < H) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let z₁ := (k - J) / (4 * |H|)
    let z₂ := (k + J) / (4 * |H|)
    0 < z₁ ∧ z₁ < z₂ ∧
      (0, 0, z₁) ∈ invariantSurfaceCart k H F₃ θ₀ ∧
      (0, 0, z₂) ∈ invariantSurfaceCart k H F₃ θ₀ ∧
      rhoSq (0, 0, z₁) ≤ k / |H| ∧
      k / |H| < rhoSq (0, 0, z₂) := by
  intro J z₁ z₂
  have habsH : |H| = -H := abs_of_neg hH
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have hdisc : 0 < k ^ 2 + 2 * H * F₃ := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * F₃)).mp hH_lb
    linarith
  have hJ_pos : 0 < J := Real.sqrt_pos.mpr hdisc
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt hdisc.le
  have hJ_lt_k : J < k := by
    rw [← Real.sqrt_sq hk.le]
    exact Real.sqrt_lt_sqrt hdisc.le (by nlinarith)
  have hz1_pos : 0 < z₁ := div_pos (by linarith) (by positivity)
  have hz1_lt_z2 : z₁ < z₂ := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hmem : ∀ z : ℝ, 0 < z →
      (8 * z ^ 2 * H + 4 * k * z = F₃) → (0, 0, z) ∈ invariantSurfaceCart k H F₃ θ₀ := by
    intro z hz hval
    rw [mem_invariantSurfaceCart_iff]
    have h16 : √((0 ^ 2 + 0 ^ 2) ^ 2 + 16 * z ^ 2) = 4 * z := by
      rw [show (0 ^ 2 + 0 ^ 2) ^ 2 + 16 * z ^ 2 = (4 * z) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_self,
      mul_zero, sub_zero] at h16 ⊢
    rw [h16]
    linarith
  have hz1_eq : 8 * z₁ ^ 2 * H + 4 * k * z₁ = F₃ := by
    dsimp [z₁]
    rw [habsH]
    field_simp [hH.ne]
    linarith [hJsq]
  have hz2_eq : 8 * z₂ ^ 2 * H + 4 * k * z₂ = F₃ := by
    dsimp [z₂]
    rw [habsH]
    field_simp [hH.ne]
    linarith [hJsq]
  have hrho1 : rhoSq (0, 0, z₁) = (k - J) / |H| := by
    rw [rhoSq_def]
    dsimp only
    rw [show ((0 : ℝ) ^ 2 + 0 ^ 2) ^ 2 + 16 * z₁ ^ 2 = (4 * z₁) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    dsimp [z₁]
    ring
  have hrho2 : rhoSq (0, 0, z₂) = (k + J) / |H| := by
    rw [rhoSq_def]
    dsimp only
    rw [show ((0 : ℝ) ^ 2 + 0 ^ 2) ^ 2 + 16 * z₂ ^ 2 = (4 * z₂) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    dsimp [z₂]
    ring
  refine ⟨hz1_pos, hz1_lt_z2, hmem z₁ hz1_pos hz1_eq, hmem z₂ (hz1_pos.trans hz1_lt_z2) hz2_eq,
    ?_, ?_⟩
  · rw [hrho1]
    exact div_le_div_of_nonneg_right (by linarith) hposH.le
  · rw [hrho2]
    exact div_lt_div_of_pos_right (by linarith) hposH

/-- Explicit unbounded outer branch along `θ = θ₀ + π / 2` for negative energy `H < 0`
(`k > 0`, `F₃ > 0`, `-k^2 / (2 F₃) ≤ H`): for every `r : ℝ`, `(r, θ₀ + π / 2, z_out(r))` lies
in `invariantSurfaceCyl k H F₃ θ₀`. -/
theorem unbounded_sheet_mem_invariantSurfaceCyl {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) (r : ℝ) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let c := (k + J) / |H|
    let z := √(2 * r ^ 2 * c + c ^ 2) / 4
    (r, θ₀ + Real.pi / 2, z) ∈ invariantSurfaceCyl k H F₃ θ₀ := by
  intro J c z
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have habsH : |H| = -H := abs_of_neg hH
  have hdisc : 0 ≤ k ^ 2 + 2 * H * F₃ := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * F₃)).mp hH_le
    linarith
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt hdisc
  have hJnn : 0 ≤ J := Real.sqrt_nonneg _
  have hcpos : 0 < c := div_pos (by linarith) hposH
  have h16z : 16 * z ^ 2 = 2 * r ^ 2 * c + c ^ 2 := by
    dsimp [z]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hrad : √(r ^ 4 + 16 * z ^ 2) = r ^ 2 + c := by
    rw [h16z, show r ^ 4 + (2 * r ^ 2 * c + c ^ 2) = (r ^ 2 + c) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hcos : Real.cos (2 * (θ₀ + Real.pi / 2 - θ₀)) = -1 := by
    rw [show 2 * (θ₀ + Real.pi / 2 - θ₀) = Real.pi by ring, Real.cos_pi]
  rw [mem_invariantSurfaceCyl_iff, hrad, hcos]
  have hz2 : 8 * z ^ 2 = (2 * r ^ 2 * c + c ^ 2) / 2 := by linarith
  have hJeq : √(k ^ 2 + 2 * H * F₃) = J := rfl
  rw [hz2, hJeq]
  dsimp [c]
  rw [habsH]
  field_simp [hH.ne]
  linarith [hJsq]

/-- Counterexample refuting compactness/boundedness of the raw surface `invariantSurfaceCart` for
`H < 0`: when `k > 0, F₃ > 0, -k^2 / (2 F₃) ≤ H < 0`, `invariantSurfaceCart k H F₃ θ₀` is
unbounded. -/
theorem not_bdd_invariantSurfaceCart_of_neg_energy {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) :
    ¬ Bornology.IsBounded (invariantSurfaceCart k H F₃ θ₀) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ × ℝ)
  let r : ℝ := 2 * max R 0 + 2
  let J := √(k ^ 2 + 2 * H * F₃)
  let c := (k + J) / |H|
  let z := √(2 * r ^ 2 * c + c ^ 2) / 4
  let p : ℝ × ℝ × ℝ :=
    (r * Real.cos (θ₀ + Real.pi / 2), r * Real.sin (θ₀ + Real.pi / 2), z)
  have hp_mem : p ∈ invariantSurfaceCart k H F₃ θ₀ :=
    (cylToCart_pos_mem_invariantSurfaceCart_iff _ _ _ _ _ _ _).mpr
      (unbounded_sheet_mem_invariantSurfaceCyl hk hF3 hH hH_le r)
  have hp_ball : ‖p‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hp_mem
  have hnorm1 : |p.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using (norm_prod_le_iff.mp (le_rfl : ‖p‖ ≤ ‖p‖)).1
  have hnorm2 : |p.2.1| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using
      (norm_prod_le_iff.mp (norm_prod_le_iff.mp (le_rfl : ‖p‖ ≤ ‖p‖)).2).1
  have hsq1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg p.1]) hnorm1
  have hsq2 : p.2.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg p.2.1]) hnorm2
  have hsum : p.1 ^ 2 + p.2.1 ^ 2 = r ^ 2 := by
    dsimp [p]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + Real.pi / 2)
  have h2le : r ^ 2 ≤ 2 * (max R 0) ^ 2 := by
    have hnorm_le : ‖p‖ ≤ max R 0 := hp_ball.trans (le_max_left R 0)
    have hsq_le : ‖p‖ ^ 2 ≤ (max R 0) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg p, le_max_right R 0]) hnorm_le
    linarith
  have hm0 : 0 ≤ max R 0 := le_max_right R 0
  have hr_gt : 2 * (max R 0) ^ 2 < r ^ 2 := by
    dsimp [r]; nlinarith
  linarith

/-- When `H < 0` (`k > 0, F₃ > 0, -k^2 / (2 F₃) ≤ H`), the raw unsliced locus
`invariantSurfaceCart k H F₃ θ₀` is not compact. -/
theorem not_isCompact_invariantSurfaceCart_of_neg_energy {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) :
    ¬ IsCompact (invariantSurfaceCart k H F₃ θ₀) := fun hc ↦
  not_bdd_invariantSurfaceCart_of_neg_energy hk hF3 hH hH_le hc.isBounded

/-- When `H < 0` (`k > 0, F₃ > 0, -k^2 / (2 F₃) ≤ H`), the raw unsliced locus
`invariantSurfaceCart k H F₃ θ₀` is not homeomorphic to `S^2`. -/
theorem isEmpty_homeomorph_sphere_invariantSurfaceCart_of_neg_energy {k H F₃ θ₀ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) :
    IsEmpty (invariantSurfaceCart k H F₃ θ₀ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hrange : Set.range (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (e.symm x).1) =
      invariantSurfaceCart k H F₃ θ₀ := by
    ext q
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e.symm x).2, fun hq ↦ ⟨e ⟨q, hq⟩, by simp⟩⟩
  exact not_isCompact_invariantSurfaceCart_of_neg_energy hk hF3 hH hH_le
    (hrange ▸ isCompact_range (continuous_subtype_val.comp e.symm.continuous))

end QuarticAndBranches

end HeisenbergKepler

end Papers.arxiv_2311_15746
