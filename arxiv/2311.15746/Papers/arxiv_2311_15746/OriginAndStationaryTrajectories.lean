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

public import Papers.arxiv_2311_15746.KeplerBoundedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# First-Integral Conservation, Origin-Approaching Trajectories, and Stationary Solutions

Classification and explicit witnesses for degenerate ($F_3 = 0$) and stationary trajectories of
the Heisenberg Kepler equations of motion:

1. **First-integral conservation**: `firstIntegralF1`, `firstIntegralF2`, and `firstIntegralF3`
   are constant along any cylindrical Kepler trajectory on a preconnected set avoiding $r = 0$.
2. **Trajectories approaching or passing through the origin**: every cylindrical trajectory
   approaching $(r, z) = (0, 0)$ lies in the degenerate case $F_3 = 0$, hence satisfies
   $z \equiv 0$, $p_S \equiv 0$, constant azimuth $\theta$, and $\dot{r}^2 / 2 = H + k / r^2$.
   An explicit zero-energy radial ejection/collision witness is constructed on $(0, \infty)$.
3. **Stationary solutions**: no off-axis stationary points exist for
   `cylKeplerField`, while on Cartesian phase space away from the origin the stationary points are
   precisely $(0, 0, z, 0, 0)$ with $z \neq 0$, satisfying $H < 0$, $z = \pm k / (4 H)$, and
   $J = 0$.

## Main declarations

- **First-integral conservation**: `firstIntegral_const_on_trajectory`.
- **Origin-approaching trajectories & radial witness**: `trajectory_approaching_origin`,
  `trajectory_approaching_origin_cartLine`, `trajectory_approaching_origin_deriv_sq`,
  `trajectory_approaching_origin_of_tendsto`, `radialZeroEnergyTrajectory`,
  `radialZeroEnergyTrajectory_def`, `radialZeroEnergyTrajectory_zero`,
  `radialZeroEnergyTrajectory_one`, `radialZeroEnergyTrajectory_two`,
  `radialZeroEnergyTrajectory_three`, `radialZeroEnergyTrajectory_four`,
  `radialZeroEnergyTrajectory_solves`.
- **Stationary solutions**: `cylKeplerField_ne_zero`,
  `not_hasDerivWithinAt_const_cylKeplerField`, `not_hasDerivAt_const_cylKeplerField`,
  `cartKeplerField_eq_zero_iff`, `hasDerivAt_const_cartKeplerField_iff`,
  `stationary_zAxis_invariants`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Quadratic first-integral conservation: `firstIntegral_const_on_trajectory`.
- Unlabelled origin-passing theorem (lines 928–945): `trajectory_approaching_origin`,
  `trajectory_approaching_origin_cartLine`, `trajectory_approaching_origin_deriv_sq`,
  `trajectory_approaching_origin_of_tendsto`, `radialZeroEnergyTrajectory_solves`.
- Theorem 3.8 (lines 951–972): `cylKeplerField_ne_zero`,
  `not_hasDerivWithinAt_const_cylKeplerField`, `not_hasDerivAt_const_cylKeplerField`,
  `cartKeplerField_eq_zero_iff`, `hasDerivAt_const_cartKeplerField_iff`,
  `stationary_zAxis_invariants`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. First-Integral Conservation Along Cylindrical Trajectories -/

section FirstIntegralConservation

private lemma is_const_on_isPreconnected_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {s : Set ℝ}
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

private lemma cylDenom_pos {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity

private lemma cartDenom_pos {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    0 < ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2 := by
  by_contra hle; push Not at hle
  have hsq1 : 0 ≤ ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ 16 * (q 2) ^ 2 := by positivity
  have h1 : ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 = 0 := by linarith
  have hxy : (q 0) ^ 2 + (q 1) ^ 2 = 0 := sq_eq_zero_iff.mp h1
  have h0 : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)])
  have h1' : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])
  have h2' : q 2 = 0 := sq_eq_zero_iff.mp (by linarith : (q 2) ^ 2 = 0)
  exact hq (by simp [cartPos_apply, h0, h1', h2'])

private lemma firstIntegralF1_F2_hasDerivWithinAt (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ (cylKeplerField k (γ t)) s t) (hr : γ t 0 ≠ 0) :
    HasDerivWithinAt (fun τ ↦ firstIntegralF1 k (γ τ)) 0 s t ∧
      HasDerivWithinAt (fun τ ↦ firstIntegralF2 k (γ τ)) 0 s t := by
  have hpi := hasDerivWithinAt_pi.mp hγ
  have h0 : HasDerivWithinAt (fun τ ↦ γ τ 0) (γ t 3) s t := by
    simpa only [cylKeplerField_zero] using hpi 0
  have h1 : HasDerivWithinAt (fun τ ↦ γ τ 1) (γ t 4 / (γ t 0) ^ 2) s t := by
    simpa only [cylKeplerField_one] using hpi 1
  have h2 : HasDerivWithinAt (fun τ ↦ γ τ 2) (γ t 4 / 2) s t := by
    simpa only [cylKeplerField_two] using hpi 2
  have h3 := hpi 3; rw [cylKeplerField_three] at h3
  have h4 := hpi 4; rw [cylKeplerField_four] at h4
  have hpos := cylDenom_pos hr
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  have hsq : √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) ^ 2 = (γ t 0) ^ 4 + 16 * (γ t 2) ^ 2 :=
    Real.sq_sqrt hpos.le
  set A := fun τ ↦ γ τ 3 * γ τ 4 * γ τ 0 - 2 * (γ τ 3) ^ 2 * γ τ 2 +
    2 * (γ τ 4) ^ 2 * γ τ 2 / (γ τ 0) ^ 2
  set B := fun τ ↦ 4 * γ τ 3 * γ τ 4 * γ τ 2 / γ τ 0 - (γ τ 4) ^ 2 +
    k * (γ τ 0) ^ 2 / √((γ τ 0) ^ 4 + 16 * (γ τ 2) ^ 2)
  have hsqd' : HasDerivWithinAt (fun τ ↦ √((γ τ 0) ^ 4 + 16 * (γ τ 2) ^ 2))
      ((2 * (γ t 0) ^ 3 * γ t 3 + 8 * γ t 2 * γ t 4) /
        √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2)) s t := by
    have hden' : HasDerivWithinAt (fun τ ↦ (γ τ 0) ^ 4 + 16 * (γ τ 2) ^ 2)
        (4 * (γ t 0) ^ 3 * γ t 3 + 16 * γ t 2 * γ t 4) s t :=
      ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).congr_deriv (by ring)
    refine (hden'.sqrt hpos.ne').congr_deriv ?_; field_simp [hsne]; ring
  have hA : HasDerivWithinAt A (-2 * (γ t 4 / (γ t 0) ^ 2) * B t) s t := by
    refine ((((h3.fun_mul h4).fun_mul h0).fun_sub
      (((h3.fun_pow 2).const_mul 2).fun_mul h2)).fun_add
      ((((h4.fun_pow 2).const_mul 2).fun_mul h2).fun_div
        (h0.fun_pow 2) (pow_ne_zero 2 hr))).congr_deriv ?_
    dsimp only [B]; field_simp [hr, hpos.ne', hsne]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hB : HasDerivWithinAt B (2 * (γ t 4 / (γ t 0) ^ 2) * A t) s t := by
    refine ((((((h3.const_mul 4).fun_mul h4).fun_mul h2).fun_div h0 hr).fun_sub
      (h4.fun_pow 2)).fun_add (((h0.fun_pow 2).const_mul k).fun_div hsqd' hsne)).congr_deriv ?_
    dsimp only [A]; field_simp [hr, hpos.ne', hsne]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hcube : √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) ^ 3 =
        ((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) * √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) := by
      rw [pow_succ, hsq]
    rw [hcube, hsq]; ring
  have hcos := (h1.const_mul 2).cos
  have hsin := (h1.const_mul 2).sin
  have hF1_eq : (fun τ ↦ firstIntegralF1 k (γ τ)) =
      fun τ ↦ A τ * Real.cos (2 * γ τ 1) + B τ * Real.sin (2 * γ τ 1) :=
    funext fun τ ↦ firstIntegralF1_def k (γ τ)
  have hF2_eq : (fun τ ↦ firstIntegralF2 k (γ τ)) =
      fun τ ↦ -A τ * Real.sin (2 * γ τ 1) + B τ * Real.cos (2 * γ τ 1) :=
    funext fun τ ↦ firstIntegralF2_def k (γ τ)
  rw [hF1_eq, hF2_eq]
  exact ⟨((hA.fun_mul hcos).fun_add (hB.fun_mul hsin)).congr_deriv (by ring),
    ((hA.fun_neg.fun_mul hsin).fun_add (hB.fun_mul hcos)).congr_deriv (by ring)⟩

/-- Conservation of the quadratic first integrals `F₁`, `F₂`, and `F₃` along any trajectory of
`cylKeplerField k` on a preconnected set `s ⊆ ℝ` avoiding `r = 0`. -/
theorem firstIntegral_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    firstIntegralF1 k (γ t) = firstIntegralF1 k (γ t₀) ∧
      firstIntegralF2 k (γ t) = firstIntegralF2 k (γ t₀) ∧
      firstIntegralF3 k (γ t) = firstIntegralF3 k (γ t₀) := by
  have hF1 : ∀ τ ∈ s, firstIntegralF1 k (γ τ) = firstIntegralF1 k (γ t₀) := fun τ hτ ↦
    is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun y ↦ firstIntegralF1 k (γ y))
      hs (fun x hx ↦ (firstIntegralF1_F2_hasDerivWithinAt k (hγ x hx) (hr x hx)).1) ht₀ hτ
  have hF2 : ∀ τ ∈ s, firstIntegralF2 k (γ τ) = firstIntegralF2 k (γ t₀) := fun τ hτ ↦
    is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun y ↦ firstIntegralF2 k (γ y))
      hs (fun x hx ↦ (firstIntegralF1_F2_hasDerivWithinAt k (hγ x hx) (hr x hx)).2) ht₀ hτ
  have hH : ∀ τ ∈ s, cylHamiltonian k (γ τ) = cylHamiltonian k (γ t₀) := fun τ hτ ↦
    cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ hτ
  have hF3 : ∀ τ ∈ s, firstIntegralF3 k (γ τ) = firstIntegralF3 k (γ t₀) := by
    intro τ hτ
    refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero
      (f := fun y ↦ firstIntegralF3 k (γ y)) hs (fun x hx ↦ ?_) ht₀ hτ
    set H₀ := cylHamiltonian k (γ t₀)
    set F₁₀ := firstIntegralF1 k (γ t₀)
    set F₂₀ := firstIntegralF2 k (γ t₀)
    have hpi := hasDerivWithinAt_pi.mp (hγ x hx)
    have h0 : HasDerivWithinAt (fun y ↦ γ y 0) (γ x 3) s x := by
      simpa only [cylKeplerField_zero] using hpi 0
    have h1 : HasDerivWithinAt (fun y ↦ γ y 1) (γ x 4 / (γ x 0) ^ 2) s x := by
      simpa only [cylKeplerField_one] using hpi 1
    have h2 : HasDerivWithinAt (fun y ↦ γ y 2) (γ x 4 / 2) s x := by
      simpa only [cylKeplerField_two] using hpi 2
    have hpos := cylDenom_pos (hr x hx)
    have hsne := Real.sqrt_ne_zero'.mpr hpos
    have hden' : HasDerivWithinAt (fun y ↦ (γ y 0) ^ 4 + 16 * (γ y 2) ^ 2)
        (4 * (γ x 0) ^ 3 * γ x 3 + 16 * γ x 2 * γ x 4) s x :=
      ((h0.fun_pow 4).fun_add ((h2.fun_pow 2).const_mul 16)).congr_deriv (by ring)
    have hcomb := (((((h2.fun_pow 2).const_mul 8).mul_const H₀).fun_add
      ((hden'.sqrt hpos.ne').const_mul k)).fun_sub
      ((h0.fun_pow 2).fun_mul (((h1.const_mul 2).sin.const_mul F₁₀).fun_add
        ((h1.const_mul 2).cos.const_mul F₂₀)))).congr_of_mem
      (fun y hy ↦ (eqSurfProof1 k (hr y hy)).trans (by rw [hH y hy, hF1 y hy, hF2 y hy])) hx
    refine hcomb.congr_deriv ?_
    have hHx : H₀ = cylHamiltonian k (γ x) := (hH x hx).symm
    have hF1x : F₁₀ = firstIntegralF1 k (γ x) := (hF1 x hx).symm
    have hF2x : F₂₀ = firstIntegralF2 k (γ x) := (hF2 x hx).symm
    rw [hHx, hF1x, hF2x, cylHamiltonian_def, firstIntegralF1_def, firstIntegralF2_def]
    set A := γ x 3 * γ x 4 * γ x 0 - 2 * (γ x 3) ^ 2 * γ x 2 +
      2 * (γ x 4) ^ 2 * γ x 2 / (γ x 0) ^ 2
    set B := 4 * γ x 3 * γ x 4 * γ x 2 / γ x 0 - (γ x 4) ^ 2 +
      k * (γ x 0) ^ 2 / √((γ x 0) ^ 4 + 16 * (γ x 2) ^ 2)
    have htrig1 : (A * Real.cos (2 * γ x 1) + B * Real.sin (2 * γ x 1)) * Real.sin (2 * γ x 1) +
        (-A * Real.sin (2 * γ x 1) + B * Real.cos (2 * γ x 1)) * Real.cos (2 * γ x 1) = B := by
      linear_combination B * Real.cos_sq_add_sin_sq (2 * γ x 1)
    have htrig2 : (A * Real.cos (2 * γ x 1) + B * Real.sin (2 * γ x 1)) *
          (Real.cos (2 * γ x 1) * (2 * (γ x 4 / (γ x 0) ^ 2))) +
        (-A * Real.sin (2 * γ x 1) + B * Real.cos (2 * γ x 1)) *
          (-(Real.sin (2 * γ x 1)) * (2 * (γ x 4 / (γ x 0) ^ 2))) =
        2 * (γ x 4 / (γ x 0) ^ 2) * A := by
      linear_combination 2 * (γ x 4 / (γ x 0) ^ 2) * A * Real.cos_sq_add_sin_sq (2 * γ x 1)
    rw [htrig1, htrig2]; dsimp only [A, B]
    field_simp [hr x hx, hpos.ne', hsne]; ring
  exact ⟨hF1 t ht, hF2 t ht, hF3 t ht⟩

end FirstIntegralConservation

/-! ### 2. Trajectories Approaching or Passing Through the Origin -/

section OriginTrajectories

/-- Trajectories of Eq. (3.1) approaching the origin $(r, z) = (0, 0)$ satisfy
$F_3 = 0$, $z \equiv 0$, $p_S \equiv 0$, constant azimuth $\theta$, and the radial energy law
$\dot{r}^2 / 2 = H + k / r^2$. -/
theorem trajectory_approaching_origin {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (horig : ∀ ε > 0, ∃ t ∈ s, √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) < ε) :
    firstIntegralF3 k (γ t₀) = 0 ∧
      (∀ t ∈ s, firstIntegralF3 k (γ t) = 0) ∧
      (∀ t ∈ s, γ t 2 = 0) ∧
      (∀ t ∈ s, γ t 4 = 0) ∧
      (∀ t ∈ s, γ t 1 = γ t₀ 1) ∧
      (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ γ τ 0) (γ t 3) s t ∧
        (γ t 3) ^ 2 / 2 = cylHamiltonian k (γ t₀) + k / (γ t 0) ^ 2) := by
  have hF3₀ : firstIntegralF3 k (γ t₀) = 0 := by
    by_contra hne
    have hpos_F3 : 0 < firstIntegralF3 k (γ t₀) :=
      lt_of_le_of_ne (firstIntegralF3_nonneg hk.le (γ t₀)) (Ne.symm hne)
    set H₀ := cylHamiltonian k (γ t₀)
    set F₁₀ := firstIntegralF1 k (γ t₀)
    set F₂₀ := firstIntegralF2 k (γ t₀)
    set F₃₀ := firstIntegralF3 k (γ t₀)
    set C : ℝ := |H₀| / 2 + k + |F₁₀| + |F₂₀| + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨t, ht, hρ⟩ := horig (min 1 (F₃₀ / C)) (lt_min one_pos (div_pos hpos_F3 hC_pos))
    set ρ : ℝ := √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_lt_one : ρ < 1 := lt_of_lt_of_le hρ (min_le_left _ _)
    have hρ_lt_div : ρ < F₃₀ / C := lt_of_lt_of_le hρ (min_le_right _ _)
    have hρ_sq : ρ ^ 2 = (γ t 0) ^ 4 + 16 * (γ t 2) ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_le : (γ t 0) ^ 2 ≤ ρ := by
      have hsq : ((γ t 0) ^ 2) ^ 2 ≤ ρ ^ 2 := by rw [hρ_sq]; nlinarith [sq_nonneg (γ t 2)]
      nlinarith [sq_nonneg (γ t 0)]
    have hz2_le : 16 * (γ t 2) ^ 2 ≤ ρ ^ 2 := by
      rw [hρ_sq]; linarith [sq_nonneg ((γ t 0) ^ 2)]
    obtain ⟨hF1t, hF2t, hF3t⟩ := firstIntegral_const_on_trajectory k hs hγ hr ht₀ ht
    have hHt := cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ ht
    have hsurf := eqSurfProof1 k (hr t ht)
    rw [hF1t, hF2t, hF3t, hHt] at hsurf
    have htrig_abs : |F₁₀ * Real.sin (2 * γ t 1) + F₂₀ * Real.cos (2 * γ t 1)| ≤
        |F₁₀| + |F₂₀| := by
      have habs := abs_add_le (F₁₀ * Real.sin (2 * γ t 1)) (F₂₀ * Real.cos (2 * γ t 1))
      rw [abs_mul, abs_mul] at habs
      have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * γ t 1)) (abs_nonneg F₁₀)
      have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * γ t 1)) (abs_nonneg F₂₀)
      linarith
    have hbound1 : 8 * (γ t 2) ^ 2 * H₀ ≤ (|H₀| / 2) * ρ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self H₀) (by positivity : 0 ≤ 8 * (γ t 2) ^ 2)
      nlinarith [abs_nonneg H₀]
    have hbound2 : -(γ t 0) ^ 2 * (F₁₀ * Real.sin (2 * γ t 1) + F₂₀ * Real.cos (2 * γ t 1)) ≤
        ρ * (|F₁₀| + |F₂₀|) := by
      have h1 : -(γ t 0) ^ 2 * (F₁₀ * Real.sin (2 * γ t 1) + F₂₀ * Real.cos (2 * γ t 1)) ≤
          (γ t 0) ^ 2 * |F₁₀ * Real.sin (2 * γ t 1) + F₂₀ * Real.cos (2 * γ t 1)| := by
        nlinarith [neg_le_abs (F₁₀ * Real.sin (2 * γ t 1) + F₂₀ * Real.cos (2 * γ t 1)),
          sq_nonneg (γ t 0)]
      have h2 := mul_le_mul_of_nonneg_left htrig_abs (sq_nonneg (γ t 0))
      have h3 := mul_le_mul_of_nonneg_right hr2_le (by positivity : 0 ≤ |F₁₀| + |F₂₀|)
      linarith
    have hρ2_le : ρ ^ 2 ≤ ρ := by nlinarith
    have hF3_le : F₃₀ ≤ ρ * C := by
      have h1 := mul_le_mul_of_nonneg_left hρ2_le (by positivity : 0 ≤ |H₀| / 2)
      dsimp [C]; nlinarith
    linarith [(lt_div_iff₀ hC_pos).mp hρ_lt_div]
  have hF3_all : ∀ t ∈ s, firstIntegralF3 k (γ t) = 0 := fun t ht ↦ by
    rw [(firstIntegral_const_on_trajectory k hs hγ hr ht₀ ht).2.2, hF3₀]
  have hz_all : ∀ t ∈ s, γ t 2 = 0 := fun t ht ↦ by
    have hF3t := hF3_all t ht
    rw [firstIntegralF3_def] at hF3t
    have hden_pos : 0 < √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) :=
      Real.sqrt_pos.mpr (cylDenom_pos (hr t ht))
    have hfac_pos : 0 < (γ t 4) ^ 2 / (γ t 0) ^ 2 +
        2 * k / √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) :=
      add_pos_of_nonneg_of_pos (by positivity) (div_pos (by positivity) hden_pos)
    have hzero : 4 * (γ t 2) ^ 2 *
        ((γ t 4) ^ 2 / (γ t 0) ^ 2 + 2 * k / √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2)) = 0 := by
      nlinarith [sq_nonneg (2 * γ t 2 * γ t 3 - γ t 0 * γ t 4), sq_nonneg (γ t 2)]
    exact sq_eq_zero_iff.mp (by linarith [(mul_eq_zero.mp hzero).resolve_right hfac_pos.ne'])
  have hpS_all : ∀ t ∈ s, γ t 4 = 0 := fun t ht ↦ by
    have hF3t := hF3_all t ht
    rw [firstIntegralF3_def, hz_all t ht] at hF3t
    exact (mul_eq_zero.mp (by nlinarith : γ t 0 * γ t 4 = 0)).resolve_left (hr t ht)
  have hθ_all : ∀ t ∈ s, γ t 1 = γ t₀ 1 := fun t ht ↦ by
    refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero (f := fun τ ↦ γ τ 1)
      hs (fun x hx ↦ ?_) ht₀ ht
    have hpi := hasDerivWithinAt_pi.mp (hγ x hx) 1
    rwa [cylKeplerField_one, hpS_all x hx, zero_div] at hpi
  refine ⟨hF3₀, hF3_all, hz_all, hpS_all, hθ_all, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have hpi := hasDerivWithinAt_pi.mp (hγ t ht) 0; rwa [cylKeplerField_zero] at hpi
  · have hHt := cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ ht
    rw [cylHamiltonian_def, hz_all t ht, hpS_all t ht] at hHt
    have hsqrt4 : √((γ t 0) ^ 4 + 16 * 0 ^ 2) = (γ t 0) ^ 2 := by
      have heq : (γ t 0) ^ 4 + 16 * (0 : ℝ) ^ 2 = ((γ t 0) ^ 2) ^ 2 := by ring
      rw [heq, Real.sqrt_sq (sq_nonneg (γ t 0))]
    rw [hsqrt4] at hHt
    have h0d : (0 : ℝ) ^ 2 / (γ t 0) ^ 2 = 0 := by simp
    rw [h0d, add_zero] at hHt; linarith

/-- Under the hypotheses of `trajectory_approaching_origin`, the Cartesian trajectory lies on a
straight horizontal line through the origin in the plane $z = 0$. -/
theorem trajectory_approaching_origin_cartLine {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (horig : ∀ ε > 0, ∃ t ∈ s, √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) < ε) :
    ∀ t ∈ s, cartPos (cylToCart (γ t)) =
      (γ t 0 * Real.cos (γ t₀ 1), γ t 0 * Real.sin (γ t₀ 1), 0) := by
  obtain ⟨_, _, hz, _, hθ, _⟩ := trajectory_approaching_origin hk hs hγ hr ht₀ horig
  intro t ht
  rw [cartPos_apply, cylToCart_zero, cylToCart_one, cylToCart_two, hθ t ht, hz t ht]

/-- Open-domain derivative form of the radial energy identity along any trajectory approaching the
origin. -/
theorem trajectory_approaching_origin_deriv_sq {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ}
    {s : Set ℝ} (hs_open : IsOpen s) (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (horig : ∀ ε > 0, ∃ t ∈ s, √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) < ε) :
    ∀ t ∈ s, (deriv (fun τ ↦ γ τ 0) t) ^ 2 / 2 = cylHamiltonian k (γ t₀) + k / (γ t 0) ^ 2 := by
  obtain ⟨_, _, _, _, _, hr_eq⟩ := trajectory_approaching_origin hk hs hγ hr ht₀ horig
  intro t ht
  rw [((hr_eq t ht).1.hasDerivAt (hs_open.mem_nhds ht)).deriv]
  exact (hr_eq t ht).2

/-- Filter-limit version of `trajectory_approaching_origin`: if $(r(t), z(t)) \to (0, 0)$ along a
nontrivial filter $l$ supported on $s$, then $F_3 = 0$, $z \equiv 0$, $p_S \equiv 0$, $\theta$ is
constant, and $\dot{r}^2 / 2 = H + k / r^2$. -/
theorem trajectory_approaching_origin_of_tendsto {k : ℝ} (hk : 0 < k) {γ : ℝ → Fin 5 → ℝ}
    {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {l : Filter ℝ} [Filter.NeBot l]
    (hsl : s ∈ l) (htend : Filter.Tendsto (fun t ↦ (γ t 0, γ t 2)) l (𝓝 (0, 0))) :
    firstIntegralF3 k (γ t₀) = 0 ∧
      (∀ t ∈ s, firstIntegralF3 k (γ t) = 0) ∧
      (∀ t ∈ s, γ t 2 = 0) ∧
      (∀ t ∈ s, γ t 4 = 0) ∧
      (∀ t ∈ s, γ t 1 = γ t₀ 1) ∧
      (∀ t ∈ s, HasDerivWithinAt (fun τ ↦ γ τ 0) (γ t 3) s t ∧
        (γ t 3) ^ 2 / 2 = cylHamiltonian k (γ t₀) + k / (γ t 0) ^ 2) := by
  refine trajectory_approaching_origin hk hs hγ hr ht₀ fun ε hε ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦ √(p.1 ^ 4 + 16 * p.2 ^ 2)) := by fun_prop
  have hlim : Filter.Tendsto (fun t ↦ √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2)) l (𝓝 0) := by
    have h0 : √((0 : ℝ) ^ 4 + 16 * 0 ^ 2) = 0 := by norm_num
    simpa only [Function.comp_def, h0] using (hcont.continuousAt (x := (0, 0))).tendsto.comp htend
  have hev : ∀ᶠ t in l, √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) < ε := hlim (Iio_mem_nhds hε)
  obtain ⟨t, ht_lt, ht_s⟩ := (hev.and hsl).exists
  exact ⟨t, ht_s, ht_lt⟩

/-- Explicit zero-energy radial ejection/collision trajectory on $(0, \infty)$ at constant azimuth
$\theta_0$, given by $r(t) = \sqrt{2 \sqrt{2 k} \, t}$ and $p_R(t) = \sqrt{2 k} / r(t)$. -/
noncomputable def radialZeroEnergyTrajectory (k θ₀ t : ℝ) : Fin 5 → ℝ :=
  ![√(2 * √(2 * k) * t), θ₀, 0, √(2 * k) / √(2 * √(2 * k) * t), 0]

lemma radialZeroEnergyTrajectory_def (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t =
      ![√(2 * √(2 * k) * t), θ₀, 0, √(2 * k) / √(2 * √(2 * k) * t), 0] := by rfl

@[simp, grind =] lemma radialZeroEnergyTrajectory_zero (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t 0 = √(2 * √(2 * k) * t) := by rfl
@[simp, grind =] lemma radialZeroEnergyTrajectory_one (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t 1 = θ₀ := by rfl
@[simp, grind =] lemma radialZeroEnergyTrajectory_two (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t 2 = 0 := by rfl
@[simp, grind =] lemma radialZeroEnergyTrajectory_three (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t 3 = √(2 * k) / √(2 * √(2 * k) * t) := by rfl
@[simp, grind =] lemma radialZeroEnergyTrajectory_four (k θ₀ t : ℝ) :
    radialZeroEnergyTrajectory k θ₀ t 4 = 0 := by rfl

/-- For `0 < k` and `θ₀ : ℝ`, `radialZeroEnergyTrajectory k θ₀` is a non-degenerate solution of
Eq. (3.1) on `Ioi 0` with `F₃ = 0`, `H = 0`, `z = 0`, `θ = θ₀`, and
`(r(t), z(t)) → (0, 0)` as `t → 0⁺`. -/
theorem radialZeroEnergyTrajectory_solves {k : ℝ} (hk : 0 < k) (θ₀ : ℝ) :
    (∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (radialZeroEnergyTrajectory k θ₀)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t)) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), 0 < radialZeroEnergyTrajectory k θ₀ t 0) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        radialZeroEnergyTrajectory k θ₀ t 1 = θ₀ ∧ radialZeroEnergyTrajectory k θ₀ t 2 = 0) ∧
      (∀ t ∈ Ioi (0 : ℝ),
        firstIntegralF3 k (radialZeroEnergyTrajectory k θ₀ t) = 0 ∧
        cylHamiltonian k (radialZeroEnergyTrajectory k θ₀ t) = 0) ∧
      Filter.Tendsto
        (fun t ↦ (radialZeroEnergyTrajectory k θ₀ t 0, radialZeroEnergyTrajectory k θ₀ t 2))
        (𝓝[>] 0) (𝓝 (0, 0)) := by
  have hr_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < radialZeroEnergyTrajectory k θ₀ t 0 := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    rw [radialZeroEnergyTrajectory_zero, Real.sqrt_pos]; positivity
  have hode : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (radialZeroEnergyTrajectory k θ₀)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t)) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have h2k_pos : 0 < √(2 * k) := Real.sqrt_pos.mpr (by positivity)
    have hlin_pos : 0 < 2 * √(2 * k) * t := by positivity
    have hlin : HasDerivAt (fun τ ↦ 2 * √(2 * k) * τ) (2 * √(2 * k)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * √(2 * k))
    have hr_ne : √(2 * √(2 * k) * t) ≠ 0 := (Real.sqrt_pos.mpr hlin_pos).ne'
    have h2k_sq : √(2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
    have hsqrt4 : √(√(2 * √(2 * k) * t) ^ 4 + 16 * 0 ^ 2) = √(2 * √(2 * k) * t) ^ 2 := by
      have h4 : √(2 * √(2 * k) * t) ^ 4 + 16 * (0 : ℝ) ^ 2 = (√(2 * √(2 * k) * t) ^ 2) ^ 2 := by
        ring
      rw [h4, Real.sqrt_sq (sq_nonneg _)]
    have hc0 : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 0)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t) 0) t := by
      rw [cylKeplerField_zero, radialZeroEnergyTrajectory_three]
      refine (hlin.sqrt hlin_pos.ne').congr_deriv ?_; field_simp
    have hc1 : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 1)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t) 1) t := by
      rw [cylKeplerField_one, radialZeroEnergyTrajectory_four, zero_div]
      exact hasDerivAt_const t θ₀
    have hc2 : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 2)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t) 2) t := by
      rw [cylKeplerField_two, radialZeroEnergyTrajectory_four, zero_div]; exact hasDerivAt_const t 0
    have hc3 : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 3)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t) 3) t := by
      have hc0' : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 0)
          (√(2 * k) / √(2 * √(2 * k) * t)) t := by
        simpa only [cylKeplerField_zero, radialZeroEnergyTrajectory_three] using hc0
      rw [cylKeplerField_three, radialZeroEnergyTrajectory_zero, radialZeroEnergyTrajectory_two,
        radialZeroEnergyTrajectory_four, hsqrt4]
      refine ((hasDerivAt_const t (√(2 * k))).fun_div hc0' hr_ne).congr_deriv ?_
      rw [radialZeroEnergyTrajectory_zero]; field_simp [hr_ne]; rw [h2k_sq]; ring
    have hc4 : HasDerivAt (fun τ ↦ radialZeroEnergyTrajectory k θ₀ τ 4)
        (cylKeplerField k (radialZeroEnergyTrajectory k θ₀ t) 4) t := by
      rw [cylKeplerField_four, radialZeroEnergyTrajectory_two, mul_zero, zero_div]
      exact hasDerivAt_const t 0
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  have hinv : ∀ t ∈ Ioi (0 : ℝ),
      firstIntegralF3 k (radialZeroEnergyTrajectory k θ₀ t) = 0 ∧
      cylHamiltonian k (radialZeroEnergyTrajectory k θ₀ t) = 0 := fun t ht ↦ by
    have hr_ne : √(2 * √(2 * k) * t) ≠ 0 := (hr_pos t ht).ne'
    have h2k_sq : √(2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
    refine ⟨by simp [firstIntegralF3_def], ?_⟩
    rw [cylHamiltonian_def]
    simp only [radialZeroEnergyTrajectory_zero, radialZeroEnergyTrajectory_two,
      radialZeroEnergyTrajectory_three, radialZeroEnergyTrajectory_four]
    have h4 : √(2 * √(2 * k) * t) ^ 4 + 16 * (0 : ℝ) ^ 2 = (√(2 * √(2 * k) * t) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg _)]; field_simp [hr_ne]; rw [h2k_sq]; ring
  have hlim : Filter.Tendsto
      (fun t ↦ (radialZeroEnergyTrajectory k θ₀ t 0, radialZeroEnergyTrajectory k θ₀ t 2))
      (𝓝[>] 0) (𝓝 (0, 0)) := by
    have hcont : Continuous
        (fun t ↦ (radialZeroEnergyTrajectory k θ₀ t 0, radialZeroEnergyTrajectory k θ₀ t 2)) := by
      simp only [radialZeroEnergyTrajectory_zero, radialZeroEnergyTrajectory_two]; fun_prop
    have h0 : (radialZeroEnergyTrajectory k θ₀ 0 0, radialZeroEnergyTrajectory k θ₀ 0 2) =
        (0, 0) := by simp [radialZeroEnergyTrajectory_zero, radialZeroEnergyTrajectory_two]
    simpa only [h0] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨hode, hr_pos, fun t _ ↦ ⟨rfl, rfl⟩, hinv, hlim⟩

end OriginTrajectories

/-! ### 3. Stationary Solutions -/

section StationarySolutions

/-- No off-axis stationary points exist for `cylKeplerField k` when `0 < k`. -/
theorem cylKeplerField_ne_zero {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    cylKeplerField k u ≠ 0 := by
  intro hzero
  have h2 : cylKeplerField k u 2 = 0 := congrFun hzero 2
  have h3 : cylKeplerField k u 3 = 0 := congrFun hzero 3
  rw [cylKeplerField_two] at h2
  have hpS : u 4 = 0 := by linarith
  rw [cylKeplerField_three, hpS] at h3
  have hpos := cylDenom_pos hu
  have hnum : -2 * k * (u 0) ^ 3 /
      (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2)) = 0 := by simpa using h3
  have hden_ne : (((u 0) ^ 4 + 16 * (u 2) ^ 2) * √((u 0) ^ 4 + 16 * (u 2) ^ 2)) ≠ 0 :=
    mul_ne_zero hpos.ne' (Real.sqrt_ne_zero'.mpr hpos)
  have hmul : -2 * k * (u 0) ^ 3 = 0 := (div_eq_zero_iff.mp hnum).resolve_right hden_ne
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hk.ne') (pow_ne_zero 3 hu)) hmul

/-- No constant curve with `u 0 ≠ 0` satisfies the cylindrical Kepler equations on any set at a
point of unique differentiability (e.g. any nontrivial interval). -/
theorem not_hasDerivWithinAt_const_cylKeplerField {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ}
    (hu : u 0 ≠ 0) {s : Set ℝ} {t : ℝ} (ht : UniqueDiffWithinAt ℝ s t) :
    ¬ HasDerivWithinAt (fun _ : ℝ ↦ u) (cylKeplerField k u) s t := fun h ↦
  cylKeplerField_ne_zero hk hu (UniqueDiffWithinAt.eq_deriv s ht h (hasDerivWithinAt_const t s u))

/-- No constant curve with `u 0 ≠ 0` satisfies the cylindrical Kepler equations globally at `t`. -/
theorem not_hasDerivAt_const_cylKeplerField {k : ℝ} (hk : 0 < k) {u : Fin 5 → ℝ}
    (hu : u 0 ≠ 0) (t : ℝ) :
    ¬ HasDerivAt (fun _ : ℝ ↦ u) (cylKeplerField k u) t := fun h ↦
  not_hasDerivWithinAt_const_cylKeplerField hk hu uniqueDiffWithinAt_univ h.hasDerivWithinAt

/-- Classification of stationary points of `cartKeplerField k` away from the origin for `0 < k`:
`cartKeplerField k q = 0` iff `q` lies on the vertical axis `Oz \ {0}` with zero horizontal
momenta (`q 0 = 0 ∧ q 1 = 0 ∧ q 3 = 0 ∧ q 4 = 0 ∧ q 2 ≠ 0`). -/
theorem cartKeplerField_eq_zero_iff {k : ℝ} (hk : 0 < k) {q : Fin 5 → ℝ} (hq : cartPos q ≠ 0) :
    cartKeplerField k q = 0 ↔ q 0 = 0 ∧ q 1 = 0 ∧ q 3 = 0 ∧ q 4 = 0 ∧ q 2 ≠ 0 := by
  constructor
  · intro hzero
    have h0 : cartKeplerField k q 0 = 0 := congrFun hzero 0
    have h1 : cartKeplerField k q 1 = 0 := congrFun hzero 1
    have h3 : cartKeplerField k q 3 = 0 := congrFun hzero 3
    have h4 : cartKeplerField k q 4 = 0 := congrFun hzero 4
    rw [cartKeplerField_zero] at h0; rw [cartKeplerField_one] at h1
    rw [cartKeplerField_three] at h3; rw [cartKeplerField_four] at h4
    have hpos := cartDenom_pos hq
    have hden_ne : ((((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2) *
        √(((q 0) ^ 2 + (q 1) ^ 2) ^ 2 + 16 * (q 2) ^ 2)) ≠ 0 :=
      mul_ne_zero hpos.ne' (Real.sqrt_ne_zero'.mpr hpos)
    have hnum3 : 8 * k * q 1 * q 2 - 2 * k * q 0 * ((q 0) ^ 2 + (q 1) ^ 2) = 0 :=
      (div_eq_zero_iff.mp h3).resolve_right hden_ne
    have hnum4 : 2 * k * q 1 * ((q 0) ^ 2 + (q 1) ^ 2) + 8 * k * q 0 * q 2 = 0 := by
      have hneg := (div_eq_zero_iff.mp h4).resolve_right hden_ne; linarith
    have hr4 : 2 * k * ((q 0) ^ 2 + (q 1) ^ 2) ^ 2 = 0 := by
      linear_combination -(q 0) * hnum3 + (q 1) * hnum4
    have hr2 : (q 0) ^ 2 + (q 1) ^ 2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hr4).resolve_left (by positivity))
    have hqx : q 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 1)])
    have hqy : q 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0)])
    exact ⟨hqx, hqy, h0, h1, fun hz ↦ hq (by simp [cartPos_apply, hqx, hqy, hz])⟩
  · rintro ⟨hx, hy, hpX, hpY, _⟩
    ext i; fin_cases i <;> simp [cartKeplerField_zero, cartKeplerField_one, cartKeplerField_two,
      cartKeplerField_three, cartKeplerField_four, hx, hy, hpX, hpY]

/-- A constant curve `t ↦ q` solves the Cartesian Kepler equations away from the origin iff
`q = ![0, 0, q 2, 0, 0]` with `q 2 ≠ 0`. -/
theorem hasDerivAt_const_cartKeplerField_iff {k : ℝ} (hk : 0 < k) {q : Fin 5 → ℝ}
    (hq : cartPos q ≠ 0) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ q) (cartKeplerField k q) t ↔ q = ![0, 0, q 2, 0, 0] ∧ q 2 ≠ 0 := by
  constructor
  · intro h
    obtain ⟨hx, hy, hpX, hpY, hz⟩ :=
      (cartKeplerField_eq_zero_iff hk hq).mp ((hasDerivAt_const t q).unique h).symm
    refine ⟨?_, hz⟩; ext i; fin_cases i <;> simp [hx, hy, hpX, hpY]
  · rintro ⟨hqeq, hz⟩
    rw [(cartKeplerField_eq_zero_iff hk hq).mpr
      ⟨by rw [hqeq]; rfl, by rw [hqeq]; rfl, by rw [hqeq]; rfl, by rw [hqeq]; rfl, hz⟩]
    exact hasDerivAt_const t q

/-- Energy, vertical coordinate relation $z = \pm k / (4 H)$, and minimal-energy identity $J = 0$
for every stationary point `(0, 0, z, 0, 0)` with `z ≠ 0` and `0 < k`. -/
theorem stationary_zAxis_invariants {k z : ℝ} (hk : 0 < k) (hz : z ≠ 0) :
    cartHamiltonian k ![0, 0, z, 0, 0] < 0 ∧
      (z = k / (4 * cartHamiltonian k ![0, 0, z, 0, 0]) ∨
        z = -k / (4 * cartHamiltonian k ![0, 0, z, 0, 0])) ∧
      k ^ 2 + 2 * cartHamiltonian k ![0, 0, z, 0, 0] * (8 * k * z ^ 2 / √(16 * z ^ 2)) = 0 := by
  have hsqrt : √(16 * z ^ 2) = 4 * |z| := by
    have heq : 16 * z ^ 2 = (4 * |z|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hsqrt_ne : √(16 * z ^ 2) ≠ 0 := by rw [hsqrt]; positivity
  have hsq : √(16 * z ^ 2) ^ 2 = 16 * z ^ 2 := Real.sq_sqrt (by positivity)
  have hH : cartHamiltonian k ![0, 0, z, 0, 0] = -k / √(16 * z ^ 2) := by
    rw [cartHamiltonian_def, keplerPotential_def, cartPos_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring_nf
  refine ⟨by rw [hH, hsqrt]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hk) (by positivity),
    ?_, ?_⟩
  · rw [hH, hsqrt]
    rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
    · left; rw [abs_of_neg hz_neg]; field_simp [hk.ne', hz_neg.ne]
    · right; rw [abs_of_pos hz_pos]; field_simp [hk.ne', hz_pos.ne']
  · rw [hH]; field_simp [hsqrt_ne]; linear_combination (k ^ 2) * hsq

end StationarySolutions

end HeisenbergKepler

end Papers.arxiv_2311_15746
