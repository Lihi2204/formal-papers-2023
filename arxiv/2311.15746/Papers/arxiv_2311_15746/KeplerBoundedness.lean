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

public import Papers.arxiv_2311_15746.NoncanonicalPoisson
public import Papers.arxiv_2311_15746.KeplerModel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heisenberg Kepler Energy Conservation, Boundedness, and Quadratic Invariants

Formalization of energy conservation along cylindrical Kepler trajectories, Korányi-norm
boundedness for negative energy, explicit formulas and algebraic syzygy
for the quadratic first integrals $F_1, F_2, F_3$, invariant
surface algebraic identity, and benchmark trajectory invariants.

## Main declarations

- **Energy & boundedness**: `fderiv_cylHamiltonian_cylKeplerField`,
  `cylHamiltonian_const_on_trajectory`, `pos_of_cylHamiltonian_neg`,
  `cylHamiltonian_neg_imp_koranyi_le`, `thBounded_cyl`, `thBounded_cyl_koranyiNormSymm`.
- **First integrals & invariant surface identity**: `firstIntegralF1`, `firstIntegralF2`,
  `firstIntegralF3`, `firstIntegralF3_nonneg`, `firstIntegralF1_sq_add_firstIntegralF2_sq`,
  `eqSurfProof1`, `figTrajectoryInit`, `cylToCart_figTrajectoryInit`, `figTrajectory_invariants`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- `\label{ThBounded}`: `cylHamiltonian_neg_imp_koranyi_le`, `thBounded_cyl`,
  `thBounded_cyl_koranyiNormSymm`.
- `\label{PropSecondOrder}` & `\label{EqIntegralRelation}`: `firstIntegralF1`,
  `firstIntegralF2`, `firstIntegralF3`, `firstIntegralF1_sq_add_firstIntegralF2_sq`.
- `\label{EqSurfProof1}`: `eqSurfProof1`.
- `\label{FigTrajectory}`: `figTrajectoryInit`, `figTrajectory_invariants`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

private lemma cylDenom_pos {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    0 < (u 0) ^ 4 + 16 * (u 2) ^ 2 := by positivity

/-! ### 4. Energy Conservation and Boundedness for Negative Energy -/

section EnergyAndBoundedness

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

/-- Directional derivative of `cylHamiltonian k` along `cylKeplerField k` vanishes identically on
`{u | u 0 ≠ 0}`. -/
theorem fderiv_cylHamiltonian_cylKeplerField (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    fderiv ℝ (cylHamiltonian k) u (cylKeplerField k u) = 0 := by
  rw [Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct, Fin.sum_univ_five]
  obtain ⟨h3, h4, _, h0, h1, h2⟩ := cylKeplerField_eq_hamiltonian k hu
  have hpd0 : Dynamics.partialDeriv 0 (cylHamiltonian k) u = -cylKeplerField k u 3 := by
    linarith
  have hpd2 : Dynamics.partialDeriv 2 (cylHamiltonian k) u =
      -(cylKeplerField k u 4 / ((u 0) ^ 2 / 2)) := by
    rw [h1, zero_add] at h2
    have hr2 : (u 0) ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hu) (by norm_num)
    field_simp [hr2] at h2 ⊢; linarith
  simp only [Dynamics.grad_apply, hpd0, h1, hpd2, h3, h4, cylKeplerField_zero,
    cylKeplerField_one, cylKeplerField_two, cylKeplerField_three, cylKeplerField_four]
  have hpos := cylDenom_pos hu
  have hsne := Real.sqrt_ne_zero'.mpr hpos
  field_simp [hu, hpos.ne', hsne]
  ring

/-- Conservation of energy: `cylHamiltonian k` is constant along any trajectory of
`cylKeplerField k` on a preconnected set `s ⊆ ℝ` avoiding `r = 0`. -/
theorem cylHamiltonian_const_on_trajectory (k : ℝ) {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    cylHamiltonian k (γ t) = cylHamiltonian k (γ t₀) := by
  refine is_const_on_isPreconnected_of_hasDerivWithinAt_zero
    (f := fun τ ↦ cylHamiltonian k (γ τ)) hs (fun x hx ↦ ?_) ht₀ ht
  have hcomp := (differentiableAt_cylHamiltonian k (hr x hx)).hasFDerivAt.comp_hasDerivWithinAt x
    (hγ x hx)
  rw [fderiv_cylHamiltonian_cylKeplerField k (hr x hx)] at hcomp
  exact hcomp

/-- Negative Hamiltonian on `{u | u 0 ≠ 0}` implies `0 < k`. -/
theorem pos_of_cylHamiltonian_neg {k : ℝ} {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hH : cylHamiltonian k u < 0) : 0 < k := by
  have hspos : 0 < √((u 0) ^ 4 + 16 * (u 2) ^ 2) := Real.sqrt_pos.mpr (cylDenom_pos hu)
  have hkin : 0 ≤ ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 := by positivity
  rw [cylHamiltonian_def] at hH
  have hdiv : 0 < k / √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by linarith
  exact (div_pos_iff_of_pos_right hspos).mp hdiv

/-- Pointwise boundedness inequality: for `u 0 ≠ 0` and `cylHamiltonian k u < 0`
(which in particular forces `0 < k`), `√((u 0)^4 + 16 (u 2)^2) ≤ k / |cylHamiltonian k u|`. -/
theorem cylHamiltonian_neg_imp_koranyi_le {k : ℝ} {u : Fin 5 → ℝ} (hu : u 0 ≠ 0)
    (hH : cylHamiltonian k u < 0) :
    √((u 0) ^ 4 + 16 * (u 2) ^ 2) ≤ k / |cylHamiltonian k u| := by
  have hpos := cylDenom_pos hu
  have hspos : 0 < √((u 0) ^ 4 + 16 * (u 2) ^ 2) := Real.sqrt_pos.mpr hpos
  have hkin : 0 ≤ ((u 3) ^ 2 + (u 4) ^ 2 / (u 0) ^ 2) / 2 := by positivity
  have hineq : |cylHamiltonian k u| ≤ k / √((u 0) ^ 4 + 16 * (u 2) ^ 2) := by
    rw [abs_of_neg hH, cylHamiltonian_def]
    linarith
  have hHpos : 0 < |cylHamiltonian k u| := abs_pos.mpr hH.ne
  have hmul : √((u 0) ^ 4 + 16 * (u 2) ^ 2) * |cylHamiltonian k u| ≤ k := by
    rw [mul_comm]
    exact (le_div_iff₀ hspos).mp hineq
  exact (le_div_iff₀ hHpos).mpr hmul

/-- Trajectory boundedness for negative energy: any solution of the cylindrical Kepler equations on
a preconnected set `s` avoiding `r = 0` with initial energy `H₀ = cylHamiltonian k (γ t₀) < 0`
satisfies `√(r(t)^4 + 16 z(t)^2) ≤ k / |H₀|` for all `t ∈ s`. -/
theorem thBounded_cyl {k : ℝ} {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hH : cylHamiltonian k (γ t₀) < 0) :
    ∀ t ∈ s, √((γ t 0) ^ 4 + 16 * (γ t 2) ^ 2) ≤ k / |cylHamiltonian k (γ t₀)| := by
  intro t ht
  have hconst := cylHamiltonian_const_on_trajectory k hs hγ hr ht₀ ht
  rw [← hconst]
  exact cylHamiltonian_neg_imp_koranyi_le (hr t ht) (hconst ▸ hH)

/-- Korányi-norm formulation of trajectory boundedness for negative energy:
`Heisenberg.koranyiNormSymm (γ t 0 * cos (γ t 1), γ t 0 * sin (γ t 1), γ t 2) ^ 2 ≤ k / |H₀|`. -/
theorem thBounded_cyl_koranyiNormSymm {k : ℝ} {γ : ℝ → Fin 5 → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivWithinAt γ (cylKeplerField k (γ t)) s t)
    (hr : ∀ t ∈ s, γ t 0 ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hH : cylHamiltonian k (γ t₀) < 0) :
    ∀ t ∈ s, Heisenberg.koranyiNormSymm
      (γ t 0 * Real.cos (γ t 1), γ t 0 * Real.sin (γ t 1), γ t 2) ^ 2 ≤
        k / |cylHamiltonian k (γ t₀)| := by
  intro t ht
  rw [← rhoSq_eq_koranyiNormSymm_sq, rhoSq_def]
  have hxy : (γ t 0 * Real.cos (γ t 1)) ^ 2 + (γ t 0 * Real.sin (γ t 1)) ^ 2 = (γ t 0) ^ 2 := by
    linear_combination (γ t 0) ^ 2 * Real.cos_sq_add_sin_sq (γ t 1)
  have h4 : ((γ t 0) ^ 2) ^ 2 = (γ t 0) ^ 4 := by ring
  dsimp only
  rw [hxy, h4]
  exact thBounded_cyl hs hγ hr ht₀ hH t ht

end EnergyAndBoundedness

/-! ### 5. Quadratic First Integrals, Invariant Surface Identity, and Figure Witness -/

section ConservedQuantities

/-- First quadratic first integral `F₁` of the cylindrical Kepler system:
`(p_R p_S r - 2 p_R^2 z + 2 p_S^2 z / r^2) cos(2θ) +
(4 p_R p_S z / r - p_S^2 + k r^2 / √(r^4 + 16 z^2)) sin(2θ)`. -/
noncomputable def firstIntegralF1 (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  (u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) *
      Real.cos (2 * u 1) +
    (4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
        k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) *
      Real.sin (2 * u 1)

lemma firstIntegralF1_def (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralF1 k u =
      (u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) *
          Real.cos (2 * u 1) +
        (4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
            k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) *
          Real.sin (2 * u 1) := rfl

/-- Second quadratic first integral `F₂` of the cylindrical Kepler system:
`-(p_R p_S r - 2 p_R^2 z + 2 p_S^2 z / r^2) sin(2θ) +
(4 p_R p_S z / r - p_S^2 + k r^2 / √(r^4 + 16 z^2)) cos(2θ)`. -/
noncomputable def firstIntegralF2 (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  -(u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) *
      Real.sin (2 * u 1) +
    (4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
        k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) *
      Real.cos (2 * u 1)

lemma firstIntegralF2_def (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralF2 k u =
      -(u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2) *
          Real.sin (2 * u 1) +
        (4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 +
            k * (u 0) ^ 2 / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) *
          Real.cos (2 * u 1) := rfl

/-- Third quadratic first integral `F₃` of the cylindrical Kepler system:
`(2 z p_R - r p_S)^2 + 4 z^2 (p_S^2 / r^2 + 2 k / √(r^4 + 16 z^2))`. -/
noncomputable def firstIntegralF3 (k : ℝ) (u : Fin 5 → ℝ) : ℝ :=
  (2 * u 2 * u 3 - u 0 * u 4) ^ 2 +
    4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2))

lemma firstIntegralF3_def (k : ℝ) (u : Fin 5 → ℝ) :
    firstIntegralF3 k u =
      (2 * u 2 * u 3 - u 0 * u 4) ^ 2 +
        4 * (u 2) ^ 2 * ((u 4) ^ 2 / (u 0) ^ 2 + 2 * k / √((u 0) ^ 4 + 16 * (u 2) ^ 2)) := rfl

/-- Nonnegativity of `firstIntegralF3` whenever `0 ≤ k`. -/
theorem firstIntegralF3_nonneg {k : ℝ} (hk : 0 ≤ k) (u : Fin 5 → ℝ) :
    0 ≤ firstIntegralF3 k u := by
  rw [firstIntegralF3_def]
  positivity

/-- Algebraic relation `F₁^2 + F₂^2 = 2 H F₃ + k^2` on `{u | u 0 ≠ 0}`. -/
theorem firstIntegralF1_sq_add_firstIntegralF2_sq (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    firstIntegralF1 k u ^ 2 + firstIntegralF2 k u ^ 2 =
      2 * cylHamiltonian k u * firstIntegralF3 k u + k ^ 2 := by
  rw [firstIntegralF1_def, firstIntegralF2_def, cylHamiltonian_def, firstIntegralF3_def]
  have hpos := cylDenom_pos hu
  set s := √((u 0) ^ 4 + 16 * (u 2) ^ 2)
  have hsne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : s ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 := Real.sq_sqrt hpos.le
  set A := u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2
  set B := 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / s
  have htrig : (A * Real.cos (2 * u 1) + B * Real.sin (2 * u 1)) ^ 2 +
      (-A * Real.sin (2 * u 1) + B * Real.cos (2 * u 1)) ^ 2 = A ^ 2 + B ^ 2 := by
    linear_combination (A ^ 2 + B ^ 2) * Real.cos_sq_add_sin_sq (2 * u 1)
  rw [htrig]
  dsimp only [A, B]
  field_simp [hu, hsne]
  linear_combination -(k ^ 2 * (u 0) ^ 4) * hsq

/-- Fundamental surface identity relating `F₃`, `H`, `F₁`, and `F₂` on `{u | u 0 ≠ 0}`:
`F₃ = 8 z^2 H + k √(r^4 + 16 z^2) - r^2 (F₁ sin(2θ) + F₂ cos(2θ))`. -/
theorem eqSurfProof1 (k : ℝ) {u : Fin 5 → ℝ} (hu : u 0 ≠ 0) :
    firstIntegralF3 k u =
      8 * (u 2) ^ 2 * cylHamiltonian k u + k * √((u 0) ^ 4 + 16 * (u 2) ^ 2) -
        (u 0) ^ 2 *
          (firstIntegralF1 k u * Real.sin (2 * u 1) +
            firstIntegralF2 k u * Real.cos (2 * u 1)) := by
  rw [firstIntegralF3_def, cylHamiltonian_def, firstIntegralF1_def, firstIntegralF2_def]
  have hpos := cylDenom_pos hu
  set s := √((u 0) ^ 4 + 16 * (u 2) ^ 2)
  have hsne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hsq : s ^ 2 = (u 0) ^ 4 + 16 * (u 2) ^ 2 := Real.sq_sqrt hpos.le
  set A := u 3 * u 4 * u 0 - 2 * (u 3) ^ 2 * u 2 + 2 * (u 4) ^ 2 * u 2 / (u 0) ^ 2
  set B := 4 * u 3 * u 4 * u 2 / u 0 - (u 4) ^ 2 + k * (u 0) ^ 2 / s
  have htrig : (A * Real.cos (2 * u 1) + B * Real.sin (2 * u 1)) * Real.sin (2 * u 1) +
      (-A * Real.sin (2 * u 1) + B * Real.cos (2 * u 1)) * Real.cos (2 * u 1) = B := by
    linear_combination B * Real.cos_sq_add_sin_sq (2 * u 1)
  rw [htrig]
  dsimp only [B]
  field_simp [hu, hsne]
  linear_combination -(2 * k * (u 0) ^ 2) * hsq

/-- Initial cylindrical state `(r, θ, z, p_R, p_S) = (1, 0, 0, 0, 1/10)` corresponding to the
benchmark orbit with Cartesian initial values `(1, 0, 0, 0, 1/10)`. -/
noncomputable def figTrajectoryInit : Fin 5 → ℝ := ![1, 0, 0, 0, 1 / 10]

lemma figTrajectoryInit_def : figTrajectoryInit = ![1, 0, 0, 0, 1 / 10] := rfl

/-- `cylToCart figTrajectoryInit` equals the Cartesian initial state `(1, 0, 0, 0, 1/10)`. -/
theorem cylToCart_figTrajectoryInit :
    cylToCart figTrajectoryInit = ![1, 0, 0, 0, 1 / 10] := by
  ext i
  fin_cases i <;> simp [figTrajectoryInit]

/-- Invariants at `figTrajectoryInit` for `k = 1`: `H = -199/200 < 0`, `F₁ = 0`, `F₂ = 99/100`,
`F₃ = 1/100 > 0`, and `F₁^2 + F₂^2 = (99/100)^2 > 0`. -/
theorem figTrajectory_invariants :
    cylHamiltonian 1 figTrajectoryInit = -199 / 200 ∧
      cylHamiltonian 1 figTrajectoryInit < 0 ∧
      firstIntegralF1 1 figTrajectoryInit = 0 ∧
      firstIntegralF2 1 figTrajectoryInit = 99 / 100 ∧
      firstIntegralF3 1 figTrajectoryInit = 1 / 100 ∧
      firstIntegralF1 1 figTrajectoryInit ^ 2 + firstIntegralF2 1 figTrajectoryInit ^ 2 =
        (99 / 100) ^ 2 := by
  simp only [figTrajectoryInit, cylHamiltonian_def, firstIntegralF1_def, firstIntegralF2_def,
    firstIntegralF3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end ConservedQuantities

end HeisenbergKepler

end Papers.arxiv_2311_15746
