module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Positivity of Solutions and Bounded Invariant Region

This module formalizes Sections 3.1 and 3.2 (Theorems 1 and 2) of `arXiv:2304.08251v1`
(*Stability analysis and optimal control of an HIV/AIDS epidemic model* by Nouar Chorfi,
Salem Abdelmalek, and Samir Bendoukha):

* **Positivity of solutions (Section 3.1, Theorem 1)**: differential inequalities along
  trajectories of the HIV/AIDS system, integrating-factor exponential decay lower bounds for
  $S(t)$, $I_1(t)$, $I_2(t)$, and $A(t)$, forward invariance of the nonnegative orthant
  $\mathbb{R}_+^4$, and strict positivity for strictly positive initial data.
* **Bounded invariant region (Section 3.2, Theorem 2)**: the total population balance identity
  $N'(t) = Q_0 - \mu N(t) - \alpha A(t)$, the differential inequality $N'(t) \le Q_0 - \mu N(t)$,
  the explicit integrating-factor envelope $N(t) \le N(0) e^{-\mu t} + (Q_0 / \mu)(1 - e^{-\mu t})$,
  the asymptotic upper bound $\limsup_{t \to \infty} N(t) \le Q_0 / \mu$, and positive invariance
  of the feasible region $\Upsilon$.

## Main declarations

* `Papers.arxiv_2304_08251.susceptible_deriv_add_eq`
* `Papers.arxiv_2304_08251.susceptible_exp_lower_bound_of_deriv_ineq`
* `Papers.arxiv_2304_08251.susceptible_exp_lower_bound`
* `Papers.arxiv_2304_08251.infected1_exp_lower_bound`
* `Papers.arxiv_2304_08251.infected2_exp_lower_bound`
* `Papers.arxiv_2304_08251.aids_exp_lower_bound`
* `Papers.arxiv_2304_08251.positivity_of_solutions`
* `Papers.arxiv_2304_08251.strict_positivity_of_solutions`
* `Papers.arxiv_2304_08251.hivVectorField_sum_eq`
* `Papers.arxiv_2304_08251.totalPop_hivVectorField`
* `Papers.arxiv_2304_08251.totalPop_deriv_le`
* `Papers.arxiv_2304_08251.totalPop_le_exp_bound`
* `Papers.arxiv_2304_08251.totalPop_ge_exp_bound`
* `Papers.arxiv_2304_08251.tendsto_totalPop_upper_bound`
* `Papers.arxiv_2304_08251.eventually_totalPop_le_add_eps`
* `Papers.arxiv_2304_08251.feasibleRegion_positivelyInvariant`

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 3.1, Theorem 1 (L162–205), `\label{ineg}` (L171), `\label{ineg 1}` (L183, L187),
    equations (3.4)–(3.6) (L194–201): `susceptible_deriv_add_eq`,
    `susceptible_exp_lower_bound_of_deriv_ineq`, `susceptible_exp_lower_bound`,
    `infected1_exp_lower_bound`, `infected2_exp_lower_bound`, `aids_exp_lower_bound`,
    `positivity_of_solutions`, `strict_positivity_of_solutions`.
  - Section 3.2, Theorem 2 (L209–268), `\label{2.002}` (L238), L243, `\label{2.03}` (L249),
    `\label{2.04}` (L260): `hivVectorField_sum_eq`, `totalPop_hivVectorField`,
    `totalPop_deriv_le`, `totalPop_le_exp_bound`, `totalPop_ge_exp_bound`,
    `tendsto_totalPop_upper_bound`, `eventually_totalPop_le_add_eps`,
    `feasibleRegion_positivelyInvariant`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2304_08251

/-! ### Section 3.1: Positivity of Solutions and Exponential Lower Bounds -/

/-- Exact balance identity for the susceptible compartment:
`S' + (β_m + μ) S = Q₀`. -/
theorem susceptible_deriv_add_eq (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 0 +
      (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x + μ) * x 0 = Q₀ := by
  simp only [hivVectorField_apply_zero]
  ring

/-- Nonnegativity of `S' + (β_m + μ) S` when the recruitment rate `Q₀` is nonnegative. -/
theorem susceptible_deriv_add_nonneg {Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀)
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x 0 +
      (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x + μ) * x 0 := by
  rw [susceptible_deriv_add_eq]
  exact hQ₀

/-- Integrating-factor exponential lower bound for a scalar function `S` satisfying
`0 ≤ S'(s) + (β_m(s) + μ) S(s)` on `(0, t)`. -/
theorem susceptible_exp_lower_bound_of_deriv_ineq {t μ : ℝ} (ht : 0 ≤ t)
    {S S' βm : ℝ → ℝ} (hS_cont : ContinuousOn S (Icc 0 t))
    (hβm_cont : ContinuousOn βm (Icc 0 t))
    (hS_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt S (S' s) s)
    (hineq : ∀ s ∈ Ioo 0 t, 0 ≤ S' s + (βm s + μ) * S s) :
    S 0 * Real.exp (-μ * t - ∫ s in (0 : ℝ)..t, βm s) ≤ S t := by
  have hq_cont : ContinuousOn (fun s ↦ βm s + μ) (Icc 0 t) :=
    hβm_cont.add continuousOn_const
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hS_cont
    (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.intervalIntegrable_of_Icc ht)
    hS_deriv hineq
  have hint : -(∫ s in (0 : ℝ)..t, (βm s + μ)) = -μ * t - ∫ s in (0 : ℝ)..t, βm s := by
    rw [intervalIntegral.integral_add (hβm_cont.intervalIntegrable_of_Icc ht)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rwa [hint] at hcmp

private theorem hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (h : HasDerivAt x v t) (i : Fin 4) :
    HasDerivAt (fun s ↦ x s i) (v i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t h

private theorem continuousOn_coord {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ}
    (hx : ContinuousOn x s) (i : Fin 4) : ContinuousOn (fun t ↦ x t i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx

private theorem continuousOn_totalPop {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ}
    (hx : ContinuousOn x s) : ContinuousOn (fun t ↦ totalPop (x t)) s := by
  simp only [totalPop_apply]
  exact (((continuousOn_coord hx 0).add (continuousOn_coord hx 1)).add
    (continuousOn_coord hx 2)).add (continuousOn_coord hx 3)

private theorem continuousOn_infectionForce {β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} {s : Set ℝ} (hx : ContinuousOn x s)
    (hN : ∀ t ∈ s, totalPop (x t) ≠ 0) :
    ContinuousOn (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x t)) s := by
  simp only [infectionForce_apply]
  have hnum : ContinuousOn (fun t ↦ (1 - u₁) *
      (β₁ * c₁ * x t 1 + β₂ * c₂ * x t 2 + β₃ * c₃ * x t 3)) s := by
    have h0 := continuousOn_coord hx 1
    have h1 := continuousOn_coord hx 2
    have h2 := continuousOn_coord hx 3
    fun_prop
  exact hnum.div (continuousOn_totalPop hx) hN

/-- Susceptible exponential lower bound along any trajectory of the HIV/AIDS ODE system on
`[0, T]` with nonzero total population. -/
theorem susceptible_exp_lower_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hQ₀ : 0 ≤ Q₀) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hN : ∀ s ∈ Icc 0 T, totalPop (x s) ≠ 0) (ht : t ∈ Icc 0 T) :
    x 0 0 * Real.exp (-μ * t -
      ∫ s in (0 : ℝ)..t, infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x s)) ≤ x t 0 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  refine susceptible_exp_lower_bound_of_deriv_ineq ht.1
    ((continuousOn_coord hx_cont 0).mono hsub)
    ((continuousOn_infectionForce hx_cont hN).mono hsub)
    (fun s hs ↦ hasDerivAt_coord (hx_deriv s (hsub_oo hs)) 0)
    (fun s hs ↦ susceptible_deriv_add_nonneg hQ₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s))

/-- Nonnegativity of the weighted infectious contact sum on the nonnegative orthant. -/
theorem weightedInfectious_nonneg {β₁ β₂ β₃ c₁ c₂ c₃ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4)) :
    0 ≤ weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x := by
  rw [weightedInfectious_apply]
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  positivity

/-- Nonnegativity of the total population on the nonnegative orthant. -/
theorem totalPop_nonneg {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4)) :
    0 ≤ totalPop x := by
  rw [totalPop_apply]
  exact add_nonneg (add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)) (hx 3)

/-- Nonnegativity of the force of infection on the nonnegative orthant. -/
theorem infectionForce_nonneg {β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hu₁ : u₁ ≤ 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4)) :
    0 ≤ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x := by
  rw [infectionForce_def]
  have hnum := weightedInfectious_nonneg hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hx
  rw [weightedInfectious_apply] at hnum
  have htot := totalPop_nonneg hx
  rw [totalPop_apply] at htot
  have hu : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁
  positivity

/-- Exponential decay lower bound for the untreated HIV-positive compartment $I_1(t)$ on
`[0, T]`. -/
theorem infected1_exp_lower_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hu₁ : u₁ ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hx_nonneg : ∀ s ∈ Icc 0 T, x s ∈ ODE.nonnegOrthant (Fin 4)) (ht : t ∈ Icc 0 T) :
    x 0 1 * Real.exp (-(θ + δ + μ) * t) ≤ x t 1 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    ((continuousOn_coord hx_cont 1).mono hsub)
    (q := fun _ ↦ θ + δ + μ) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hasDerivAt_coord (hx_deriv s (hsub_oo hs)) 1)
    (fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
      have hβm := infectionForce_nonneg hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hu₁ (hx_nonneg s hsIcc)
      have hS := hx_nonneg s hsIcc 0
      simp only [hivVectorField_apply_one]
      have hprod : 0 ≤ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x s) * x s 0 :=
        mul_nonneg hβm hS
      linarith)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show -(t * (θ + δ + μ)) = -(θ + δ + μ) * t by ring] using hcmp

/-- Exponential decay lower bound for the informed HIV-positive compartment $I_2(t)$ on
`[0, T]`. -/
theorem infected2_exp_lower_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hθ : 0 ≤ θ) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hx_nonneg : ∀ s ∈ Icc 0 T, x s ∈ ODE.nonnegOrthant (Fin 4)) (ht : t ∈ Icc 0 T) :
    x 0 2 * Real.exp (-(π + δ + μ) * t) ≤ x t 2 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    ((continuousOn_coord hx_cont 2).mono hsub)
    (q := fun _ ↦ π + δ + μ) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hasDerivAt_coord (hx_deriv s (hsub_oo hs)) 2)
    (fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
      have hI₁ := hx_nonneg s hsIcc 1
      simp only [hivVectorField_apply_two]
      have hprod : 0 ≤ θ * x s 1 := mul_nonneg hθ hI₁
      linarith)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show -(t * (π + δ + μ)) = -(π + δ + μ) * t by ring] using hcmp

/-- Exponential decay lower bound for the AIDS compartment $A(t)$ on `[0, T]`. -/
theorem aids_exp_lower_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hπ : 0 ≤ π) (hδ : 0 ≤ δ) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hx_nonneg : ∀ s ∈ Icc 0 T, x s ∈ ODE.nonnegOrthant (Fin 4)) (ht : t ∈ Icc 0 T) :
    x 0 3 * Real.exp (-(α + μ) * t) ≤ x t 3 := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    ((continuousOn_coord hx_cont 3).mono hsub)
    (q := fun _ ↦ α + μ) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hasDerivAt_coord (hx_deriv s (hsub_oo hs)) 3)
    (fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
      have hI₁ := hx_nonneg s hsIcc 1
      have hI₂ := hx_nonneg s hsIcc 2
      simp only [hivVectorField_apply_three]
      have hprod : 0 ≤ δ * x s 1 + δ * x s 2 + π * x s 2 := by positivity
      linarith)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show -(t * (α + μ)) = -(α + μ) * t by ring] using hcmp

private theorem norm_hivState_le (a b c d : ℝ) :
    ‖hivState a b c d‖ ≤ |a| + |b| + |c| + |d| := by
  have hrhs : 0 ≤ |a| + |b| + |c| + |d| := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_four, hivState_apply_zero, hivState_apply_one,
    hivState_apply_two, hivState_apply_three]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d,
    sq_abs a, sq_abs b, sq_abs c, sq_abs d]

/-- **Positivity of solutions**: any solution of the HIV/AIDS ODE system on `[0, T]` with
nonnegative initial conditions `x 0 ∈ ODE.nonnegOrthant (Fin 4)` and positive total population
remains in `ODE.nonnegOrthant (Fin 4)` for all `t ∈ [0, T]`. -/
theorem positivity_of_solutions {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hu₁ : u₁ ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 4))
    (hN : ∀ t ∈ Icc 0 T, 0 < totalPop (x t)) :
    ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) := by
  have hN_ne : ∀ t ∈ Icc 0 T, totalPop (x t) ≠ 0 := fun t ht ↦ (hN t ht).ne'
  have hS_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := fun t ht ↦
    (mul_nonneg (hx0 0) (Real.exp_pos _).le).trans
      (susceptible_exp_lower_bound hQ₀ hx_cont hx_deriv hN_ne ht)
  let βm : ℝ → ℝ := fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ (x t)
  let a : ℝ → ℝ := fun t ↦ (1 - u₁) * x t 0 / totalPop (x t)
  have hβm_cont : ContinuousOn βm (Icc 0 T) := continuousOn_infectionForce hx_cont hN_ne
  have ha_cont : ContinuousOn a (Icc 0 T) :=
    ((continuousOn_const.mul (continuousOn_coord hx_cont 0)).div
      (continuousOn_totalPop hx_cont) hN_ne)
  obtain ⟨Mβ, hMβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβm_cont
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn ha_cont
  let v : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun t y ↦
    hivState
      (Q₀ - (βm t + μ) * y 0)
      (a t * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y - (θ + μ + δ) * y 1)
      (θ * y 1 - (δ + μ + π) * y 2)
      (δ * y 1 + δ * y 2 + π * y 2 - (α + μ) * y 3)
  have hv_eq : ∀ t, v t (x t) = hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t) := by
    intro t
    ext i
    fin_cases i <;> simp [v, a, βm, infectionForce_apply, weightedInfectious_apply] <;> ring
  let C0 : ℝ := |Mβ| + |μ|
  let C1 : ℝ := |Ma| * (β₁ * c₁ + β₂ * c₂ + β₃ * c₃) + |θ + μ + δ|
  let C2 : ℝ := |θ| + |δ + μ + π|
  let C3 : ℝ := |δ| + |δ + π| + |α + μ|
  refine ODE.mem_nonnegOrthant_of_inward (v := v) (L := C0 + C1 + C2 + C3)
    hx_cont (fun t ht ↦ (hv_eq t).symm ▸ hx_deriv t ht) hx0 ?_ ?_
  · intro t ht y z
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hβ_le : |βm t| ≤ |Mβ| := (hMβ t htIcc).trans (le_abs_self Mβ)
    have ha_le : |a t| ≤ |Ma| := (hMa t htIcc).trans (le_abs_self Ma)
    have hcoord (i : Fin 4) : |y i - z i| ≤ ‖y - z‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
    have htri (p q r : ℝ) : |p + q + r| ≤ |p| + |q| + |r| :=
      (abs_add_le (p + q) r).trans (add_le_add (abs_add_le p q) le_rfl)
    have htri_sub (p q r : ℝ) : |p + q - r| ≤ |p| + |q| + |r| :=
      (abs_sub (p + q) r).trans (add_le_add (abs_add_le p q) le_rfl)
    have hdiff : v t y - v t z = hivState
        (-(βm t + μ) * (y 0 - z 0))
        (a t * (β₁ * c₁ * (y 1 - z 1) + β₂ * c₂ * (y 2 - z 2) + β₃ * c₃ * (y 3 - z 3)) -
          (θ + μ + δ) * (y 1 - z 1))
        (θ * (y 1 - z 1) - (δ + μ + π) * (y 2 - z 2))
        (δ * (y 1 - z 1) + (δ + π) * (y 2 - z 2) - (α + μ) * (y 3 - z 3)) := by
      ext i
      fin_cases i <;> simp [v, weightedInfectious_apply] <;> ring
    rw [hdiff]
    refine (norm_hivState_le _ _ _ _).trans ?_
    have h0 : |-(βm t + μ) * (y 0 - z 0)| ≤ C0 * ‖y - z‖ := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hβ_le le_rfl))
        (hcoord 0) (abs_nonneg _) (by positivity)
    have h1 : |a t * (β₁ * c₁ * (y 1 - z 1) + β₂ * c₂ * (y 2 - z 2) + β₃ * c₃ * (y 3 - z 3)) -
        (θ + μ + δ) * (y 1 - z 1)| ≤ C1 * ‖y - z‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hw : |β₁ * c₁ * (y 1 - z 1) + β₂ * c₂ * (y 2 - z 2) + β₃ * c₃ * (y 3 - z 3)| ≤
          (β₁ * c₁ + β₂ * c₂ + β₃ * c₃) * ‖y - z‖ := by
        refine (htri _ _ _).trans ?_
        rw [abs_mul (β₁ * c₁), abs_mul (β₂ * c₂), abs_mul (β₃ * c₃),
          abs_of_nonneg (mul_nonneg hβ₁ hc₁), abs_of_nonneg (mul_nonneg hβ₂ hc₂),
          abs_of_nonneg (mul_nonneg hβ₃ hc₃)]
        nlinarith [hcoord 1, hcoord 2, hcoord 3, mul_nonneg hβ₁ hc₁,
          mul_nonneg hβ₂ hc₂, mul_nonneg hβ₃ hc₃]
      have h1a : |a t| * |β₁ * c₁ * (y 1 - z 1) + β₂ * c₂ * (y 2 - z 2) + β₃ * c₃ * (y 3 - z 3)| ≤
          |Ma| * ((β₁ * c₁ + β₂ * c₂ + β₃ * c₃) * ‖y - z‖) :=
        mul_le_mul ha_le hw (abs_nonneg _) (abs_nonneg _)
      have h1b : |θ + μ + δ| * |y 1 - z 1| ≤ |θ + μ + δ| * ‖y - z‖ :=
        mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg _)
      dsimp only [C1]
      linarith
    have h2 : |θ * (y 1 - z 1) - (δ + μ + π) * (y 2 - z 2)| ≤ C2 * ‖y - z‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h2a := mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg θ)
      have h2b := mul_le_mul_of_nonneg_left (hcoord 2) (abs_nonneg (δ + μ + π))
      dsimp only [C2]
      linarith
    have h3 : |δ * (y 1 - z 1) + (δ + π) * (y 2 - z 2) - (α + μ) * (y 3 - z 3)| ≤
        C3 * ‖y - z‖ := by
      refine (htri_sub _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have h3a := mul_le_mul_of_nonneg_left (hcoord 1) (abs_nonneg δ)
      have h3b := mul_le_mul_of_nonneg_left (hcoord 2) (abs_nonneg (δ + π))
      have h3c := mul_le_mul_of_nonneg_left (hcoord 3) (abs_nonneg (α + μ))
      dsimp only [C3]
      linarith
    linarith
  · intro t ht y hy i hyi
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have ha_nonneg : 0 ≤ a t := div_nonneg
      (mul_nonneg (sub_nonneg.mpr hu₁) (hS_nonneg t htIcc)) (hN t htIcc).le
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hyi ⊢
      simp [v, hyi, hQ₀]
    · simp only [Fin.mk_one, Fin.isValue] at hyi ⊢
      simp only [v, hivState_apply_one, hyi, mul_zero, sub_zero]
      exact mul_nonneg ha_nonneg (weightedInfectious_nonneg hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hy)
    · simp only [Fin.reduceFinMk, Fin.isValue] at hyi ⊢
      simp only [v, hivState_apply_two, hyi, mul_zero, sub_zero]
      exact mul_nonneg hθ (hy 1)
    · simp only [Fin.reduceFinMk, Fin.isValue] at hyi ⊢
      simp only [v, hivState_apply_three, hyi, mul_zero, sub_zero]
      have h1 := hy 1
      have h2 := hy 2
      positivity

/-- **Strict positivity of solutions**: if all initial compartments are strictly positive
(`∀ i : Fin 4, 0 < x 0 i`), then all compartments remain strictly positive on `[0, T]`. -/
theorem strict_positivity_of_solutions {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hu₁ : u₁ ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) t)
    (hx0 : ∀ i : Fin 4, 0 < x 0 i)
    (hN : ∀ t ∈ Icc 0 T, 0 < totalPop (x t)) :
    ∀ t ∈ Icc 0 T, ∀ i : Fin 4, 0 < x t i := by
  have hx_nonneg : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) :=
    positivity_of_solutions hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hu₁
      hx_cont hx_deriv (fun i ↦ (hx0 i).le) hN
  intro t ht i
  fin_cases i
  · exact (mul_pos (hx0 0) (Real.exp_pos _)).trans_le
      (susceptible_exp_lower_bound hQ₀ hx_cont hx_deriv (fun s hs ↦ (hN s hs).ne') ht)
  · exact (mul_pos (hx0 1) (Real.exp_pos _)).trans_le
      (infected1_exp_lower_bound hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hu₁ hx_cont hx_deriv hx_nonneg ht)
  · exact (mul_pos (hx0 2) (Real.exp_pos _)).trans_le
      (infected2_exp_lower_bound hθ hx_cont hx_deriv hx_nonneg ht)
  · exact (mul_pos (hx0 3) (Real.exp_pos _)).trans_le
      (aids_exp_lower_bound hπ hδ hx_cont hx_deriv hx_nonneg ht)

/-! ### Section 3.2: Bounded Invariant Region $\Upsilon$ -/

/-- The sum of the four components of `hivVectorField` equals `Q₀ - μ * totalPop x - α * x 3`. -/
theorem hivVectorField_sum_eq (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x i =
      Q₀ - μ * totalPop x - α * x 3 := by
  simp only [Fin.sum_univ_four, hivVectorField_apply_zero, hivVectorField_apply_one,
    hivVectorField_apply_two, hivVectorField_apply_three, totalPop_apply]
  ring

/-- `totalPop` of `hivVectorField` equals `Q₀ - μ * totalPop x - α * x 3`. -/
theorem totalPop_hivVectorField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    totalPop (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x) =
      Q₀ - μ * totalPop x - α * x 3 := by
  simp only [totalPop_apply, hivVectorField_apply_zero, hivVectorField_apply_one,
    hivVectorField_apply_two, hivVectorField_apply_three]
  ring

/-- Upper differential inequality `N' ≤ Q₀ - μ N` when `0 ≤ α` and `0 ≤ A`. -/
theorem totalPop_deriv_le {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin 4)} (hx3 : 0 ≤ x 3) :
    totalPop (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x) ≤
      Q₀ - μ * totalPop x := by
  rw [totalPop_hivVectorField]
  linarith [mul_nonneg hα hx3]

/-- Lower differential inequality `Q₀ - (μ + α) N ≤ N'` on the nonnegative orthant. -/
theorem totalPop_deriv_ge {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4)) :
    Q₀ - (μ + α) * totalPop x ≤
      totalPop (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ x) := by
  rw [totalPop_hivVectorField, totalPop_apply]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  nlinarith

private theorem hasDerivAt_totalPop {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun s ↦ totalPop (x s)) (totalPop v) t := by
  simp only [totalPop_apply]
  exact (((hasDerivAt_coord h 0).add (hasDerivAt_coord h 1)).add
    (hasDerivAt_coord h 2)).add (hasDerivAt_coord h 3)

/-- Explicit integrating-factor upper bound for the total population `N(t)` on `[0, T]`:
$N(t) \le N(0) e^{-\mu t} + \frac{Q_0}{\mu}(1 - e^{-\mu t})$. -/
theorem totalPop_le_exp_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hx3 : ∀ s ∈ Ioo 0 T, 0 ≤ x s 3) (ht : t ∈ Icc 0 T) :
    totalPop (x t) ≤
      totalPop (x 0) * Real.exp (-μ * t) + (Q₀ / μ) * (1 - Real.exp (-μ * t)) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  let f : ℝ → ℝ := fun s ↦ totalPop (x s) - Q₀ / μ
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    ((continuousOn_totalPop hx_cont).mono hsub).sub continuousOn_const
  have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hf_cont
    (q := fun _ ↦ -μ) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hasDerivAt_totalPop (hx_deriv s (hsub_oo hs))).sub_const (Q₀ / μ))
    (fun s hs ↦ by
      have hle := totalPop_deriv_le (Q₀ := Q₀) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃)
        (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (θ := θ) (π := π) (δ := δ) (μ := μ) (u₁ := u₁)
        hα (hx3 s (hsub_oo hs))
      have hident : Q₀ - μ * totalPop (x s) = -μ * (totalPop (x s) - Q₀ / μ) := by
        field_simp [hμ.ne']
        ring
      linarith)
  simp only [f, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show t * -μ = -μ * t by ring] at hcmp
  linarith

/-- Explicit integrating-factor lower bound for the total population `N(t)` on `[0, T]`:
$N(0) e^{-(\mu + \alpha) t} + \frac{Q_0}{\mu + \alpha}(1 - e^{-(\mu + \alpha) t}) \le N(t)$. -/
theorem totalPop_ge_exp_bound {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T t : ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ s ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x s)) s)
    (hx_nonneg : ∀ s ∈ Icc 0 T, x s ∈ ODE.nonnegOrthant (Fin 4)) (ht : t ∈ Icc 0 T) :
    totalPop (x 0) * Real.exp (-(μ + α) * t) +
      (Q₀ / (μ + α)) * (1 - Real.exp (-(μ + α) * t)) ≤ totalPop (x t) := by
  have hμα : 0 < μ + α := by linarith
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have hsub_oo : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl ht.2
  let f : ℝ → ℝ := fun s ↦ totalPop (x s) - Q₀ / (μ + α)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    ((continuousOn_totalPop hx_cont).mono hsub).sub continuousOn_const
  have hcmp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hf_cont
    (q := fun _ ↦ μ + α) continuousOn_const intervalIntegrable_const
    (fun s hs ↦ (hasDerivAt_totalPop (hx_deriv s (hsub_oo hs))).sub_const (Q₀ / (μ + α)))
    (fun s hs ↦ by
      have hsIcc : s ∈ Icc 0 T := hsub (Ioo_subset_Icc_self hs)
      have hge := totalPop_deriv_ge (Q₀ := Q₀) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃)
        (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (θ := θ) (π := π) (δ := δ) (μ := μ) (u₁ := u₁)
        hα (hx_nonneg s hsIcc)
      have hident : Q₀ - (μ + α) * totalPop (x s) + (μ + α) * f s = 0 := by
        dsimp only [f]
        field_simp [hμα.ne']
        ring
      linarith)
  simp only [f, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show -(t * (μ + α)) = -(μ + α) * t by ring] at hcmp
  linarith

/-- The exponential upper-bound envelope converges to $Q_0 / \mu$ as $t \to \infty$. -/
theorem tendsto_totalPop_upper_bound {Q₀ μ : ℝ} (hμ : 0 < μ) (N₀ : ℝ) :
    Tendsto (fun t ↦ N₀ * Real.exp (-μ * t) + (Q₀ / μ) * (1 - Real.exp (-μ * t)))
      atTop (𝓝 (Q₀ / μ)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) := by
    rw [Real.tendsto_exp_comp_nhds_zero]
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id
  have hlim : Tendsto (fun t ↦ N₀ * Real.exp (-μ * t) + (Q₀ / μ) * (1 - Real.exp (-μ * t)))
      atTop (𝓝 (N₀ * 0 + (Q₀ / μ) * (1 - 0))) :=
    (hexp.const_mul N₀).add ((tendsto_const_nhds.sub hexp).const_mul (Q₀ / μ))
  simpa using hlim

/-- Asymptotic upper bound $\limsup_{t \to \infty} N(t) \le Q_0 / \mu$: for every $\varepsilon > 0$,
eventually $N(t) \le Q_0 / \mu + \varepsilon$. -/
theorem eventually_totalPop_le_add_eps {Q₀ μ : ℝ} (hμ : 0 < μ)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hbound : ∀ t ≥ 0,
      totalPop (x t) ≤ totalPop (x 0) * Real.exp (-μ * t) + (Q₀ / μ) * (1 - Real.exp (-μ * t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, totalPop (x t) ≤ Q₀ / μ + ε := by
  have hlim := (tendsto_totalPop_upper_bound (Q₀ := Q₀) hμ (totalPop (x 0))).eventually
    (Iic_mem_nhds (lt_add_of_pos_right (Q₀ / μ) hε))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim] with t ht0 htle
  exact (hbound t ht0).trans htle

/-- **Positive invariance of the feasible region $\Upsilon$**: any nonnegative trajectory of the
HIV/AIDS ODE system on `[0, T]` starting in `feasibleRegion Q₀ μ` remains in `feasibleRegion Q₀ μ`
for all `t ∈ [0, T]`. -/
theorem feasibleRegion_positivelyInvariant {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T : ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) t)
    (hx0 : x 0 ∈ feasibleRegion Q₀ μ)
    (hx_nonneg : ∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4)) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion Q₀ μ := by
  rw [mem_feasibleRegion_iff] at hx0
  intro t ht
  rw [mem_feasibleRegion_iff]
  refine ⟨hx_nonneg t ht, ?_⟩
  have hle := totalPop_le_exp_bound hμ hα hx_cont hx_deriv
    (fun s hs ↦ hx_nonneg s (Ioo_subset_Icc_self hs) 3) ht
  have hexp_pos : 0 ≤ Real.exp (-μ * t) := (Real.exp_pos _).le
  have hmul : totalPop (x 0) * Real.exp (-μ * t) ≤ (Q₀ / μ) * Real.exp (-μ * t) :=
    mul_le_mul_of_nonneg_right hx0.2 hexp_pos
  linarith

/-- **Positive invariance of the feasible region $\Upsilon$ (from initial data alone)**: any
solution of the HIV/AIDS ODE system on `[0, T]` with nonnegative parameters, positive total
population, and initial state in `feasibleRegion Q₀ μ` remains in `feasibleRegion Q₀ μ` for all
`t ∈ [0, T]`, deriving nonnegativity directly from Theorem 1 (`positivity_of_solutions`). -/
theorem feasibleRegion_positivelyInvariant_of_totalPop_pos
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ T : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) t)
    (hx0 : x 0 ∈ feasibleRegion Q₀ μ)
    (hN : ∀ t ∈ Icc 0 T, 0 < totalPop (x t)) :
    ∀ t ∈ Icc 0 T, x t ∈ feasibleRegion Q₀ μ :=
  feasibleRegion_positivelyInvariant hμ hα hx_cont hx_deriv hx0
    (positivity_of_solutions hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hu₁
      hx_cont hx_deriv (mem_feasibleRegion_iff.mp hx0).1 hN)

end Papers.arxiv_2304_08251
