module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_04229/README.md. -/

public import Papers.arxiv_2305_04229.CosmologicalAdSIntegral
public import Papers.arxiv_2305_04229.CosmologicalAdSRoots
public import Papers.arxiv_2305_04229.GeneralAnsatz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Anti-de Sitter Generalized Laplace–Runge–Lenz Vector at Zero Energy

Formalization of the ODE decoupling, Riccati ansatz, and generalized LRL vector in Section 4.4.1
(`Marek_main5.tex:1024-1047, 1180-1258`) of Batic, Nowakowski, and Abdelhaq, *"New vistas on
the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms: decoupling ODE
coefficients `P₁, P₂`, Riccati equation and solutions `w_±`, solutions `(h, g)`, LRL conservation
and modulus `‖𝒜‖ = ℓ` at `ℰ = 0`, concrete 3D orbit witness, and source discrepancies for
`(1197)` and
`(1201)`. -/

public section

namespace Papers.arxiv_2305_04229

open Filter MeasureTheory Set Topology intervalIntegral TauCeti
open scoped InnerProductSpace Real

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Decoupling ODE `(1026)-(1027)` and Complex Riccati `(1031)-(1040)` -/

/-- First-order decoupling coefficient `P₁(r)` for the zero-energy AdS potential. -/
noncomputable def P1_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  -(1 / r) + (12 * lamAbs * r ^ 3 - 3 * k) / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)
theorem P1_ads_def : P1_ads = fun ℓ k lamAbs r ↦
    -(1 / r) + (12 * lamAbs * r ^ 3 - 3 * k) / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) := by rfl
@[simp, grind =] theorem P1_ads_apply (ℓ k lamAbs r : ℝ) : P1_ads ℓ k lamAbs r =
    -(1 / r) + (12 * lamAbs * r ^ 3 - 3 * k) / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) := by rfl

/-- Zeroth-order decoupling coefficient `P₂(r)` for the zero-energy AdS potential. -/
noncomputable def P2_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  6 * lamAbs * r ^ 2 / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)
theorem P2_ads_def : P2_ads = fun ℓ k lamAbs r ↦
    6 * lamAbs * r ^ 2 / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) := by rfl
@[simp, grind =] theorem P2_ads_apply (ℓ k lamAbs r : ℝ) : P2_ads ℓ k lamAbs r =
    6 * lamAbs * r ^ 2 / (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) := by rfl

theorem P1_ads_eq_odeP1 {ℓ k lamAbs r : ℝ} (hr : r ≠ 0)
    (hQ : 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 ≠ 0) :
    P1_ads ℓ k lamAbs r = odeP1 (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) 0 r := by
  rw [P1_ads_apply, odeP1_apply, V_eff_ads_eq_div ℓ k lamAbs hr, V_eff_ads'_apply]
  set Q := 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2
  field_simp [hr, hQ]; dsimp only [Q]; ring

theorem P2_ads_eq_odeP2 {ℓ k lamAbs r : ℝ} (hr : r ≠ 0)
    (hQ : 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 ≠ 0) :
    P2_ads ℓ k lamAbs r =
      odeP2 (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) (V_eff_ads'' ℓ k lamAbs) 0 ℓ r := by
  rw [P2_ads_apply, odeP2_apply, V_eff_ads_eq_div ℓ k lamAbs hr, V_eff_ads'_apply,
    V_eff_ads''_apply]
  set Q := 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2
  field_simp [hr, hQ]; dsimp only [Q]; ring

/-- Complex Riccati solutions `w_±(r) = ∓ i ℓ / (r √(-2 |λ| r⁴ + 2 k r - ℓ²))`. -/
noncomputable def w_ads (σ ℓ k lamAbs r : ℝ) : ℂ :=
  -(σ : ℂ) * Complex.I *
    ((ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))) : ℝ) : ℂ)
theorem w_ads_def : w_ads = fun (σ ℓ k lamAbs r : ℝ) ↦
    -(σ : ℂ) * Complex.I *
      ((ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))) : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem w_ads_apply (σ ℓ k lamAbs r : ℝ) : w_ads σ ℓ k lamAbs r =
    -(σ : ℂ) * Complex.I *
      ((ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))) : ℝ) : ℂ) := by rfl

/-- On `(r_A, r_B)`, `w_±` matches the factored form `(1040)` and solves the Riccati ODE
`(1035)-(1036)`. -/
theorem w_ads_eq_factored {σ ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) :
    w_ads σ ℓ k lamAbs r =
      -(σ : ℂ) * Complex.I *
        ((ℓ / √(2 * lamAbs) / (r * √((r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
          ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2))) : ℝ) : ℂ) := by
  rw [w_ads_apply]; congr 2
  have hfac : -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) =
      (2 * lamAbs) * ((r - r_A_ads ℓ k lamAbs) * (r_B_ads ℓ k lamAbs - r) *
        ((r - a_ads ℓ k lamAbs) ^ 2 + b_ads ℓ k lamAbs ^ 2)) := by
    rw [ads_turning_quartic_factor hℓ hk hlam hb1 r]; ring
  rw [hfac, Real.sqrt_mul (by positivity : 0 ≤ 2 * lamAbs)]; ring

theorem w_ads_solves_riccati {σ ℓ k lamAbs r : ℝ} (hσ : σ ^ 2 = 1) (hr : r ≠ 0)
    (hnegQ : 0 < -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) :
    ∃ w' : ℂ, HasDerivAt (w_ads σ ℓ k lamAbs) w' r ∧
      (r : ℂ) ^ 2 * ((2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 : ℝ) : ℂ) *
        (w' + w_ads σ ℓ k lamAbs r ^ 2) +
        (r : ℂ) * ((6 * lamAbs * r ^ 4 - 3 * k * r + ℓ ^ 2 : ℝ) : ℂ) *
          w_ads σ ℓ k lamAbs r - (ℓ : ℂ) ^ 2 = 0 := by
  set P : ℝ → ℝ := fun u ↦ -(2 * lamAbs * u ^ 4 - 2 * k * u + ℓ ^ 2)
  have hP_d : HasDerivAt P (-(8 * lamAbs * r ^ 3 - 2 * k)) r := by
    refine (((((hasDerivAt_pow 4 r).const_mul (2 * lamAbs)).sub
      ((hasDerivAt_id r).const_mul (2 * k))).add_const (ℓ ^ 2)).neg).congr_deriv ?_
    ring
  have hsP : √(P r) ≠ 0 := (Real.sqrt_pos.mpr hnegQ).ne'
  have hden_d : HasDerivAt (fun u ↦ u * √(P u))
      (√(P r) + r * (-(8 * lamAbs * r ^ 3 - 2 * k) / (2 * √(P r)))) r := by
    refine ((hasDerivAt_id r).mul ((Real.hasDerivAt_sqrt hnegQ.ne').comp r hP_d)).congr_deriv ?_
    dsimp only [Function.comp_apply, P, id_eq]; ring
  have hu_d : HasDerivAt (fun u ↦ ℓ / (u * √(P u)))
      (-ℓ * (√(P r) + r * (-(8 * lamAbs * r ^ 3 - 2 * k) / (2 * √(P r)))) /
        (r * √(P r)) ^ 2) r := by
    refine ((hden_d.inv (mul_ne_zero hr hsP)).const_mul ℓ |>.congr_of_eventuallyEq
      (.of_forall fun _ ↦ by simp only [Pi.inv_apply, div_eq_mul_inv])).congr_deriv ?_
    ring
  have hw_d : HasDerivAt (w_ads σ ℓ k lamAbs)
      (-(σ : ℂ) * Complex.I *
        ((-ℓ * (√(P r) + r * (-(8 * lamAbs * r ^ 3 - 2 * k) / (2 * √(P r)))) /
          (r * √(P r)) ^ 2 : ℝ) : ℂ)) r :=
    (hu_d.ofReal_comp.const_mul (-(σ : ℂ) * Complex.I)).congr_of_eventuallyEq
      (.of_forall fun u ↦ (w_ads_apply σ ℓ k lamAbs u).symm)
  refine ⟨_, hw_d, ?_⟩
  have hPsq : √(P r) ^ 2 = P r := Real.sq_sqrt hnegQ.le
  have hreal_lin : r ^ 2 * (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) *
      (-ℓ * (√(P r) + r * (-(8 * lamAbs * r ^ 3 - 2 * k) / (2 * √(P r)))) / (r * √(P r)) ^ 2) +
      r * (6 * lamAbs * r ^ 4 - 3 * k * r + ℓ ^ 2) * (ℓ / (r * √(P r))) = 0 := by
    field_simp [hr, hsP]; rw [hPsq]; dsimp only [P]; ring
  have hreal_sq : r ^ 2 * (2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) *
      ((ℓ / (r * √(P r))) ^ 2) + ℓ ^ 2 = 0 := by
    field_simp [hr, hsP]; rw [hPsq]; dsimp only [P]; ring
  have hlinC : (r : ℂ) ^ 2 * ((2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 : ℝ) : ℂ) *
      ((-ℓ * (√(P r) + r * (-(8 * lamAbs * r ^ 3 - 2 * k) / (2 * √(P r)))) /
        (r * √(P r)) ^ 2 : ℝ) : ℂ) +
      (r : ℂ) * ((6 * lamAbs * r ^ 4 - 3 * k * r + ℓ ^ 2 : ℝ) : ℂ) *
        ((ℓ / (r * √(P r)) : ℝ) : ℂ) = 0 := by exact_mod_cast hreal_lin
  have hsqC : (r : ℂ) ^ 2 * ((2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 : ℝ) : ℂ) *
      ((ℓ / (r * √(P r)) : ℝ) : ℂ) ^ 2 + (ℓ : ℂ) ^ 2 = 0 := by exact_mod_cast hreal_sq
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  rw [w_ads_apply]
  have hw2 : (-(σ : ℂ) * Complex.I * ((ℓ / (r * √(P r)) : ℝ) : ℂ)) ^ 2 =
      -((ℓ / (r * √(P r)) : ℝ) : ℂ) ^ 2 := by
    calc (-(σ : ℂ) * Complex.I * ((ℓ / (r * √(P r)) : ℝ) : ℂ)) ^ 2
        = (σ : ℂ) ^ 2 * Complex.I ^ 2 * ((ℓ / (r * √(P r)) : ℝ) : ℂ) ^ 2 := by ring
      _ = -((ℓ / (r * √(P r)) : ℝ) : ℂ) ^ 2 := by rw [hσC, Complex.I_sq]; ring
  rw [hw2]; linear_combination -(σ : ℂ) * Complex.I * hlinC - hsqC

/-! ### Section 2: Solutions `(h, g)`, Conservation `(1194)`, Modulus `‖𝒜‖ = ℓ`, and Boxed Errata -/

/-- First fundamental solution `h₁(r) = r cos(ℐ(r)) / √(-2 |λ| r⁴ + 2 k r - ℓ²)`. -/
noncomputable def h1_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  r * Real.cos (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))
theorem h1_ads_def : h1_ads = fun ℓ k lamAbs r ↦
    r * Real.cos (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) := by
  rfl
@[simp, grind =] theorem h1_ads_apply (ℓ k lamAbs r : ℝ) : h1_ads ℓ k lamAbs r =
    r * Real.cos (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) := by
  rfl

/-- Second fundamental solution `h₂(r) = r sin(ℐ(r)) / √(-2 |λ| r⁴ + 2 k r - ℓ²)`. -/
noncomputable def h2_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  r * Real.sin (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))
theorem h2_ads_def : h2_ads = fun ℓ k lamAbs r ↦
    r * Real.sin (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) := by
  rfl
@[simp, grind =] theorem h2_ads_apply (ℓ k lamAbs r : ℝ) : h2_ads ℓ k lamAbs r =
    r * Real.sin (mathcalI_ads ℓ k lamAbs r) / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) := by
  rfl

/-- First companion function `g₁(r) = -(ℓ / r) sin(ℐ(r))`. -/
noncomputable def g1_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  -(ℓ / r) * Real.sin (mathcalI_ads ℓ k lamAbs r)
theorem g1_ads_def : g1_ads = fun ℓ k lamAbs r ↦
    -(ℓ / r) * Real.sin (mathcalI_ads ℓ k lamAbs r) := by rfl
@[simp, grind =] theorem g1_ads_apply (ℓ k lamAbs r : ℝ) : g1_ads ℓ k lamAbs r =
    -(ℓ / r) * Real.sin (mathcalI_ads ℓ k lamAbs r) := by rfl

/-- Second companion function `g₂(r) = (ℓ / r) cos(ℐ(r))`. -/
noncomputable def g2_ads (ℓ k lamAbs r : ℝ) : ℝ :=
  (ℓ / r) * Real.cos (mathcalI_ads ℓ k lamAbs r)
theorem g2_ads_def : g2_ads = fun ℓ k lamAbs r ↦
    (ℓ / r) * Real.cos (mathcalI_ads ℓ k lamAbs r) := by rfl
@[simp, grind =] theorem g2_ads_apply (ℓ k lamAbs r : ℝ) : g2_ads ℓ k lamAbs r =
    (ℓ / r) * Real.cos (mathcalI_ads ℓ k lamAbs r) := by rfl

/-- General linear combination `h(r) = c₁ h₁(r) + c₂ h₂(r)`. -/
noncomputable def h_ads (c₁ c₂ ℓ k lamAbs r : ℝ) : ℝ :=
  c₁ * h1_ads ℓ k lamAbs r + c₂ * h2_ads ℓ k lamAbs r
theorem h_ads_def : h_ads = fun c₁ c₂ ℓ k lamAbs r ↦
    c₁ * h1_ads ℓ k lamAbs r + c₂ * h2_ads ℓ k lamAbs r := by rfl
@[simp, grind =] theorem h_ads_apply (c₁ c₂ ℓ k lamAbs r : ℝ) : h_ads c₁ c₂ ℓ k lamAbs r =
    c₁ * h1_ads ℓ k lamAbs r + c₂ * h2_ads ℓ k lamAbs r := by rfl

/-- Repaired linear combination `g(r) = c₁ g₁(r) + c₂ g₂(r) = (ℓ/r)(-c₁ sin ℐ + c₂ cos ℐ)`. -/
noncomputable def g_ads (c₁ c₂ ℓ k lamAbs r : ℝ) : ℝ :=
  c₁ * g1_ads ℓ k lamAbs r + c₂ * g2_ads ℓ k lamAbs r
theorem g_ads_def : g_ads = fun c₁ c₂ ℓ k lamAbs r ↦
    c₁ * g1_ads ℓ k lamAbs r + c₂ * g2_ads ℓ k lamAbs r := by rfl
@[simp, grind =] theorem g_ads_apply (c₁ c₂ ℓ k lamAbs r : ℝ) : g_ads c₁ c₂ ℓ k lamAbs r =
    c₁ * g1_ads ℓ k lamAbs r + c₂ * g2_ads ℓ k lamAbs r := by rfl

/-- Complex ansatz `(1031)` / `(1044)` matches `i (h₁ ∓ i h₂)` on `(r_A, r_B)`. -/
theorem ads_ansatz_matches_h1_h2 {σ ℓ k lamAbs r : ℝ} (hσ : σ ^ 2 = 1) (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    Complex.I * ((r / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) : ℝ) : ℂ) *
        Complex.exp (∫ u in r..(r_B_ads ℓ k lamAbs), w_ads σ ℓ k lamAbs u) =
      Complex.I * ((h1_ads ℓ k lamAbs r : ℂ) -
        (σ : ℂ) * Complex.I * (h2_ads ℓ k lamAbs r : ℂ)) := by
  have hint : ∫ u in r..(r_B_ads ℓ k lamAbs), w_ads σ ℓ k lamAbs u =
      -(σ : ℂ) * Complex.I * (mathcalI_ads ℓ k lamAbs r : ℂ) := by
    have hcongr : ∫ u in r..(r_B_ads ℓ k lamAbs), w_ads σ ℓ k lamAbs u =
        ∫ u in r..(r_B_ads ℓ k lamAbs), (-(σ : ℂ) * Complex.I * ((ℓ / √(2 * lamAbs) : ℝ) : ℂ)) *
          ((1 / (u * √(S1_ads ℓ k lamAbs u * S2_ads ℓ k lamAbs u)) : ℝ) : ℂ) :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [w_ads_eq_factored hℓ hk hlam hb1, S1_ads_eq_mul, S2_ads_eq_add_sq]
        push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      mathcalI_ads_eq_integral hℓ hk hlam hb1 hr]
    push_cast; ring
  rw [hint, show -(σ : ℂ) * Complex.I * (mathcalI_ads ℓ k lamAbs r : ℂ) =
      ((-σ * mathcalI_ads ℓ k lamAbs r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1_ads_apply, h2_ads_apply]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp [Real.cos_neg, Real.sin_neg]; ring
  · simp; ring

private lemma ads_Q_pos {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    0 < -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) ∧
      √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) ≠ 0 ∧
      0 < -V_eff_ads ℓ k lamAbs r ∧ 0 < r ∧
      √(2 * (0 - V_eff_ads ℓ k lamAbs r)) =
        √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) / r := by
  obtain ⟨hrA, _, _⟩ := r_A_pos_lt_r_min_lt_r_B hℓ hk hlam hb1
  have hr0 : 0 < r := hrA.trans hr.1
  have hnegV := (neg_V_eff_ads_pos_iff hℓ hk hlam hb1 hr0).mpr hr
  have hQeq : 2 * (0 - V_eff_ads ℓ k lamAbs r) =
      -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) / r ^ 2 := by
    rw [V_eff_ads_eq_div ℓ k lamAbs hr0.ne']; field_simp [hr0.ne']; ring
  have hQ : 0 < -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) := by
    have : 0 < -(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2) / r ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hr0)).mp this
  refine ⟨hQ, (Real.sqrt_pos.mpr hQ).ne', hnegV, hr0, ?_⟩
  rw [hQeq, Real.sqrt_div hQ.le, Real.sqrt_sq hr0.le]

private lemma hasDerivAt_trig_mathcalI (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (fun u ↦ c₁ * Real.cos (mathcalI_ads ℓ k lamAbs u) +
        c₂ * Real.sin (mathcalI_ads ℓ k lamAbs u))
      ((-c₁ * Real.sin (mathcalI_ads ℓ k lamAbs r) + c₂ * Real.cos (mathcalI_ads ℓ k lamAbs r)) *
        (-ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))))) r := by
  have hd := hasDerivAt_mathcalI_ads hℓ hk hlam hb1 hr
  exact ((hd.cos.const_mul c₁).add (hd.sin.const_mul c₂)).congr_deriv (by ring)

private lemma hasDerivAt_sqrt_mul_h_ads (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (fun u ↦ √(2 * (0 - V_eff_ads ℓ k lamAbs u)) * h_ads c₁ c₂ ℓ k lamAbs u)
      (-g_ads c₁ c₂ ℓ k lamAbs r / √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))) r := by
  have hev : (fun u ↦ √(2 * (0 - V_eff_ads ℓ k lamAbs u)) * h_ads c₁ c₂ ℓ k lamAbs u) =ᶠ[nhds r]
      fun u ↦ c₁ * Real.cos (mathcalI_ads ℓ k lamAbs u) +
        c₂ * Real.sin (mathcalI_ads ℓ k lamAbs u) :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
      obtain ⟨_, hsQ, _, hu0, hsq⟩ := ads_Q_pos hℓ hk hlam hb1 hu
      dsimp only; rw [hsq, h_ads_apply, h1_ads_apply, h2_ads_apply]
      generalize √(-(2 * lamAbs * u ^ 4 - 2 * k * u + ℓ ^ 2)) = s at hsQ ⊢
      field_simp [hu0.ne', hsQ]
  refine ((hasDerivAt_trig_mathcalI c₁ c₂ hℓ hk hlam hb1 hr).congr_of_eventuallyEq hev).congr_deriv
    ?_
  obtain ⟨_, hsQ, _, hr0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  rw [g_ads_apply, g1_ads_apply, g2_ads_apply]
  generalize √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) = s at hsQ ⊢
  field_simp [hr0.ne', hsQ]

private lemma hasDerivAt_mul_trig_g_ads (a₁ a₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (fun u ↦ u * ((ℓ / u) * (a₂ * Real.sin (mathcalI_ads ℓ k lamAbs u) +
        a₁ * Real.cos (mathcalI_ads ℓ k lamAbs u))))
      (ℓ * (-a₁ * Real.sin (mathcalI_ads ℓ k lamAbs r) +
          a₂ * Real.cos (mathcalI_ads ℓ k lamAbs r)) *
        (-ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))))) r := by
  have hr0 := (ads_Q_pos hℓ hk hlam hb1 hr).2.2.2.1
  have hev : (fun u ↦ u * ((ℓ / u) * (a₂ * Real.sin (mathcalI_ads ℓ k lamAbs u) +
      a₁ * Real.cos (mathcalI_ads ℓ k lamAbs u)))) =ᶠ[nhds r]
      fun u ↦ ℓ * (a₁ * Real.cos (mathcalI_ads ℓ k lamAbs u) +
        a₂ * Real.sin (mathcalI_ads ℓ k lamAbs u)) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hr0.ne') fun u hu ↦ by
      dsimp only; field_simp [hu]; ring
  exact ((hasDerivAt_trig_mathcalI a₁ a₂ hℓ hk hlam hb1 hr).const_mul ℓ
    |>.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_mul_g_ads (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (fun u ↦ u * g_ads c₁ c₂ ℓ k lamAbs u)
      (ℓ ^ 2 / r ^ 2 * h_ads c₁ c₂ ℓ k lamAbs r) r := by
  have hev : (fun u ↦ u * g_ads c₁ c₂ ℓ k lamAbs u) =ᶠ[nhds r]
      fun u ↦ u * ((ℓ / u) * (-c₁ * Real.sin (mathcalI_ads ℓ k lamAbs u) +
        c₂ * Real.cos (mathcalI_ads ℓ k lamAbs u))) :=
    .of_forall fun u ↦ by dsimp only; rw [g_ads_apply, g1_ads_apply, g2_ads_apply]; ring
  refine ((hasDerivAt_mul_trig_g_ads c₂ (-c₁) hℓ hk hlam hb1 hr).congr_of_eventuallyEq
    hev).congr_deriv ?_
  obtain ⟨_, hsQ, _, hr0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  rw [h_ads_apply, h1_ads_apply, h2_ads_apply]
  generalize √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) = s at hsQ ⊢
  field_simp [hr0.ne', hsQ]; ring

private noncomputable def hDeriv_ads (c₁ c₂ ℓ k lamAbs r : ℝ) : ℝ :=
  (V_eff_ads' ℓ k lamAbs r * h_ads c₁ c₂ ℓ k lamAbs r - g_ads c₁ c₂ ℓ k lamAbs r / r) /
    (2 * (0 - V_eff_ads ℓ k lamAbs r))

private lemma hasDerivAt_h_ads (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    HasDerivAt (h_ads c₁ c₂ ℓ k lamAbs) (hDeriv_ads c₁ c₂ ℓ k lamAbs r) r := by
  obtain ⟨_, hsQ, hnegV, hr0, hsq⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  have hsF : √(2 * (0 - V_eff_ads ℓ k lamAbs r)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hF : HasDerivAt (fun u ↦ √(2 * (0 - V_eff_ads ℓ k lamAbs u)))
      (-V_eff_ads' ℓ k lamAbs r / √(2 * (0 - V_eff_ads ℓ k lamAbs r))) r := by
    refine ((Real.hasDerivAt_sqrt (by linarith : 2 * (0 - V_eff_ads ℓ k lamAbs r) ≠ 0)).comp r
      (((hasDerivAt_V_eff_ads ℓ k lamAbs hr0.ne').const_sub 0).const_mul 2)).congr_deriv ?_
    field_simp [hsF]
  have hev : h_ads c₁ c₂ ℓ k lamAbs =ᶠ[nhds r]
      fun u ↦ (√(2 * (0 - V_eff_ads ℓ k lamAbs u)) * h_ads c₁ c₂ ℓ k lamAbs u) /
        √(2 * (0 - V_eff_ads ℓ k lamAbs u)) :=
    Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by
      have hFu : √(2 * (0 - V_eff_ads ℓ k lamAbs u)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [(ads_Q_pos hℓ hk hlam hb1 hu).2.2.1])).ne'
      dsimp only; field_simp [hFu]
  refine (((hasDerivAt_sqrt_mul_h_ads c₁ c₂ hℓ hk hlam hb1 hr).div hF hsF).congr_of_eventuallyEq
    hev).congr_deriv ?_
  have hq2 : (√(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) / r) ^ 2 =
      2 * (0 - V_eff_ads ℓ k lamAbs r) := by rw [← hsq, Real.sq_sqrt (by linarith)]
  rw [hDeriv_ads, hsq, hq2]
  generalize √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) = s at hsQ ⊢
  field_simp [hsQ, hr0.ne', hnegV.ne']; ring

/-- `g_ads` matches `gFromH` `(1188)` on `(r_A, r_B)`. -/
theorem ads_g_eq_gFromH (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) {h' : ℝ → ℝ}
    (hh : HasDerivAt (h_ads c₁ c₂ ℓ k lamAbs) (h' r) r) :
    gFromH (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) 0 (h_ads c₁ c₂ ℓ k lamAbs) h' r =
      g_ads c₁ c₂ ℓ k lamAbs r := by
  obtain ⟨_, hsQ, hnegV, hr0, hsq⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  rw [gFromH_eq_deriv_sqrt (by linarith : 0 < 0 - V_eff_ads ℓ k lamAbs r)
    (hasDerivAt_V_eff_ads ℓ k lamAbs hr0.ne') hh
    (hasDerivAt_sqrt_mul_h_ads c₁ c₂ hℓ hk hlam hb1 hr), hsq]
  generalize √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2)) = s at hsQ ⊢
  field_simp [hr0.ne', hsQ]

/-- `(h_ads, g_ads)` satisfies `(e1)`, `(e2)`, and `(equah)` on `(r_A, r_B)`. -/
theorem ads_solves_equah_and_e1_e2 (c₁ c₂ : ℝ) {ℓ k lamAbs r : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    let h := h_ads c₁ c₂ ℓ k lamAbs; let g := g_ads c₁ c₂ ℓ k lamAbs
    ∃ h' : ℝ → ℝ, ∃ h'' g' : ℝ, HasDerivAt h (h' r) r ∧ HasDerivAt h' h'' r ∧ HasDerivAt g g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (2 * (0 - V_eff_ads ℓ k lamAbs r) * h' r - V_eff_ads' ℓ k lamAbs r * h r + g r / r = 0) ∧
      ((g r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) ∧
      (h'' + odeP1 (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) 0 r * h' r +
        odeP2 (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) (V_eff_ads'' ℓ k lamAbs) 0 ℓ r *
          h r = 0) ∧
      (h'' + P1_ads ℓ k lamAbs r * h' r + P2_ads ℓ k lamAbs r * h r = 0) := by
  intro h g; obtain ⟨hQ, _, hnegV, hr0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  set h' := hDeriv_ads c₁ c₂ ℓ k lamAbs
  have hh := hasDerivAt_h_ads c₁ c₂ hℓ hk hlam hb1 hr
  have hrg := hasDerivAt_mul_g_ads c₁ c₂ hℓ hk hlam hb1 hr
  have hg_d : HasDerivAt g ((ℓ ^ 2 / r ^ 2 * h r * r - (r * g r) * 1) / r ^ 2) r := by
    refine ((hrg.div (hasDerivAt_id r) hr0.ne').congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_ne.mem_nhds hr0.ne') fun ρ hρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.div_apply, id_eq]; dsimp only [g]; field_simp [hρ]
    · simp only [id_eq]; dsimp only [g, h]
  have hV := hasDerivAt_V_eff_ads ℓ k lamAbs hr0.ne'
  have hV' := hasDerivAt_V_eff_ads' ℓ k lamAbs hr0.ne'
  have hh'_d := ((hV'.mul hh).sub (hg_d.div (hasDerivAt_id r) hr0.ne')).div
    ((hV.const_sub 0).const_mul 2) (by linarith : 2 * (0 - V_eff_ads ℓ k lamAbs r) ≠ 0)
  obtain ⟨h''v, hh'⟩ : ∃ d : ℝ, HasDerivAt h' ((fun _ ↦ d) r) r :=
    ⟨_, hh'_d.congr_of_eventuallyEq (.of_forall fun _ ↦ by
      simp only [Pi.div_apply, Pi.sub_apply, Pi.mul_apply, id_eq, h', hDeriv_ads, g])⟩
  have hVne : V_eff_ads ℓ k lamAbs r ≠ 0 := by linarith
  have he1 : 2 * (0 - V_eff_ads ℓ k lamAbs r) * h' r - V_eff_ads' ℓ k lamAbs r * h r +
      g r / r = 0 := by
    dsimp only [h', g, h]; rw [hDeriv_ads]; field_simp [hVne, hr0.ne']; ring
  have he2 : (g r + r * ((ℓ ^ 2 / r ^ 2 * h r * r - r * g r * 1) / r ^ 2)) -
      ℓ ^ 2 / r ^ 2 * h r = 0 := by field_simp [hr0.ne']; ring
  have hg_eq : ∀ u ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs),
      gFromH (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) 0 h h' u = g u := fun u hu ↦ by
    obtain ⟨_, _, hnegVu, hu0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hu
    have hVune : V_eff_ads ℓ k lamAbs u ≠ 0 := by linarith
    dsimp only [h', h, g]; rw [gFromH_apply, hDeriv_ads]; field_simp [hVune, hu0.ne']; ring
  have hrg_f : HasDerivAt (fun ρ ↦ ρ * gFromH (V_eff_ads ℓ k lamAbs) (V_eff_ads' ℓ k lamAbs) 0
      h h' ρ) (ℓ ^ 2 / r ^ 2 * h r) r := hrg.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ by dsimp only; rw [hg_eq u hu])
  have hode := (equah_iff_e1_e2 (h'' := fun _ ↦ h''v) hr0.ne' (by linarith) hV hV' hh hh'
    hrg_f).mp ⟨by rw [hg_eq r hr]; exact he1, by rw [sub_self]⟩
  have hQne : 2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2 ≠ 0 := by linarith
  refine ⟨h', h''v, _, hh, hh', hg_d, hrg, he1, he2, hode, ?_⟩
  rw [P1_ads_eq_odeP1 hr0.ne' hQne, P2_ads_eq_odeP2 hr0.ne' hQne]; exact hode

/-- Conservation of `genLRL (g_ads ...) (h_ads ...)` along any zero-energy AdS central-force
orbit in `(r_A, r_B)` `(1194)`. -/
theorem ads_genLRL_conserved (c₁ c₂ : ℝ) {m ℓ k lamAbs : ℝ} (hm0 : m ≠ 0) (hℓ0 : 0 < ℓ)
    (hk : 0 < k) (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hr_mem : ‖r t‖ ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs))
    (hNL : m • r'' t = (-m * (k / ‖r t‖ ^ 2 + 2 * lamAbs * ‖r t‖) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_ads ℓ k lamAbs ‖r t‖ = 0) :
    HasDerivAt (fun s ↦ genLRL (g_ads c₁ c₂ ℓ k lamAbs) (h_ads c₁ c₂ ℓ k lamAbs) (r s) (r' s))
      0 t := by
  obtain ⟨h', _, _, hh, _, hg, _, he1, he2, _⟩ :=
    ads_solves_equah_and_e1_e2 c₁ c₂ hℓ0 hk hlam hb1 hr_mem
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  exact hasDerivAt_genLRL_zero (f := fun ρ ↦ -m * (k / ρ ^ 2 + 2 * lamAbs * ρ)) hm0 hr hr' hrt
    hNL hℓ (by rw [V_eff_ads'_apply]; field_simp [hn, hm0]; ring) hE hg hh he1 he2

/-- Squared modulus `(c₁² + c₂²) ℓ²` and branch modulus `‖𝒜‖ = ℓ` `(1194)` on `(r_A, r_B)`. -/
theorem norm_sq_genLRL_ads (c₁ c₂ : ℝ) {ℓ k lamAbs : ℝ} (hℓ0 : 0 < ℓ) (hk : 0 < k)
    (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) {r r' : Vec3}
    (hr_mem : ‖r‖ ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ads ℓ k lamAbs ‖r‖ = 0) :
    ‖genLRL (g_ads c₁ c₂ ℓ k lamAbs) (h_ads c₁ c₂ ℓ k lamAbs) r r'‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 := by
  obtain ⟨hQ, hsQ, _, hr0, _⟩ := ads_Q_pos hℓ0 hk hlam hb1 hr_mem
  rw [norm_sq_genLRL_energy _ _ (V_eff_ads ℓ k lamAbs) hℓ hE,
    show 0 - V_eff_ads ℓ k lamAbs ‖r‖ =
      -(2 * lamAbs * ‖r‖ ^ 4 - 2 * k * ‖r‖ + ℓ ^ 2) / (2 * ‖r‖ ^ 2) by
      rw [V_eff_ads_eq_div ℓ k lamAbs hr0.ne']; field_simp [hr0.ne']; ring,
    g_ads_apply, g1_ads_apply, g2_ads_apply, h_ads_apply, h1_ads_apply, h2_ads_apply]
  have hQsq : √(-(2 * lamAbs * ‖r‖ ^ 4 - 2 * k * ‖r‖ + ℓ ^ 2)) ^ 2 =
      -(2 * lamAbs * ‖r‖ ^ 4 - 2 * k * ‖r‖ + ℓ ^ 2) := Real.sq_sqrt hQ.le
  have hsc := Real.sin_sq_add_cos_sq (mathcalI_ads ℓ k lamAbs ‖r‖)
  generalize (-(2 * lamAbs * ‖r‖ ^ 4 - 2 * k * ‖r‖ + ℓ ^ 2) : ℝ) = q at hQ hQsq hsQ ⊢
  generalize √q = s at hQsq hsQ ⊢
  field_simp [hr0.ne', hsQ]
  rw [hQsq]
  have hsc' : Real.sin (mathcalI_ads ℓ k lamAbs ‖r‖) ^ 2 =
      1 - Real.cos (mathcalI_ads ℓ k lamAbs ‖r‖) ^ 2 := by linarith
  ring_nf; rw [hsc']; ring

theorem norm_genLRL_ads_branches {ℓ k lamAbs : ℝ} (hℓ0 : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lamAbs)
    (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6)) {r r' : Vec3}
    (hr_mem : ‖r‖ ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ads ℓ k lamAbs ‖r‖ = 0) :
    ‖genLRL (g1_ads ℓ k lamAbs) (h1_ads ℓ k lamAbs) r r'‖ = ℓ ∧
      ‖genLRL (g2_ads ℓ k lamAbs) (h2_ads ℓ k lamAbs) r r'‖ = ℓ := by
  have hb_1 := norm_sq_genLRL_ads 1 0 hℓ0 hk hlam hb1 hr_mem hℓ hE
  have hb_2 := norm_sq_genLRL_ads 0 1 hℓ0 hk hlam hb1 hr_mem hℓ hE
  rw [show g_ads 1 0 ℓ k lamAbs = g1_ads ℓ k lamAbs by ext; simp,
    show h_ads 1 0 ℓ k lamAbs = h1_ads ℓ k lamAbs by ext; simp] at hb_1
  rw [show g_ads 0 1 ℓ k lamAbs = g2_ads ℓ k lamAbs by ext; simp,
    show h_ads 0 1 ℓ k lamAbs = h2_ads ℓ k lamAbs by ext; simp] at hb_2
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hℓ0.le).mp (by linarith),
    (sq_eq_sq₀ (norm_nonneg _) hℓ0.le).mp (by linarith)⟩

/-- Erratum `(1201)`: boxed `g_pap(r) = (ℓ/r)(c₁ sin ℐ + c₂ cos ℐ)` drops the minus sign on
`c₁ sin ℐ`; whenever `c₁ ≠ 0`, `(g_pap, h_ads)` fails `(e2)` where `cos ℐ ≠ 0`, fails `(e1)` where
`sin ℐ ≠ 0`, and fails `(e2)` globally on `(r_A, r_B)`, while repaired `g_ads` satisfies both. -/
theorem erratum_ads_1201_and_repaired {c₁ c₂ ℓ k lamAbs r : ℝ} (hc₁ : c₁ ≠ 0) (hℓ : 0 < ℓ)
    (hk : 0 < k) (hlam : 0 < lamAbs) (hb1 : lamAbs < 27 * k ^ 4 / (32 * ℓ ^ 6))
    (hr : r ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs)) :
    let h := h_ads c₁ c₂ ℓ k lamAbs
    let g_pap : ℝ → ℝ := fun u ↦ (ℓ / u) * (c₁ * Real.sin (mathcalI_ads ℓ k lamAbs u) +
      c₂ * Real.cos (mathcalI_ads ℓ k lamAbs u))
    let h' : ℝ → ℝ := fun u ↦ (V_eff_ads' ℓ k lamAbs u * h u - g_ads c₁ c₂ ℓ k lamAbs u / u) /
      (2 * (0 - V_eff_ads ℓ k lamAbs u))
    (∃ gp, HasDerivAt (fun u ↦ u * g_pap u) gp r ∧
      (Real.cos (mathcalI_ads ℓ k lamAbs r) ≠ 0 → gp - ℓ ^ 2 / r ^ 2 * h r ≠ 0)) ∧
      (Real.sin (mathcalI_ads ℓ k lamAbs r) ≠ 0 →
        2 * (0 - V_eff_ads ℓ k lamAbs r) * h' r - V_eff_ads' ℓ k lamAbs r * h r +
          g_pap r / r ≠ 0) ∧
      (¬ ∀ u ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs),
        ∃ gp, HasDerivAt (fun v ↦ v * g_pap v) gp u ∧ gp - ℓ ^ 2 / u ^ 2 * h u = 0) ∧
      (∃ rg', HasDerivAt (fun u ↦ u * g_ads c₁ c₂ ℓ k lamAbs u) rg' r ∧
        2 * (0 - V_eff_ads ℓ k lamAbs r) * h' r - V_eff_ads' ℓ k lamAbs r * h r +
          g_ads c₁ c₂ ℓ k lamAbs r / r = 0 ∧ rg' - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro h g_pap h'
  have hgp_d : ∀ u ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs),
      ∃ gp, HasDerivAt (fun v ↦ v * g_pap v) gp u ∧
        gp - ℓ ^ 2 / u ^ 2 * h u = -(2 * c₁ * ℓ ^ 2 /
          (u * √(-(2 * lamAbs * u ^ 4 - 2 * k * u + ℓ ^ 2)))) *
          Real.cos (mathcalI_ads ℓ k lamAbs u) := fun u hu ↦ by
    obtain ⟨_, hsQu, _, hu0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hu
    refine ⟨_, hasDerivAt_mul_trig_g_ads c₂ c₁ hℓ hk hlam hb1 hu, ?_⟩
    rw [show h u = h_ads c₁ c₂ ℓ k lamAbs u from rfl, h_ads_apply, h1_ads_apply, h2_ads_apply]
    generalize √(-(2 * lamAbs * u ^ 4 - 2 * k * u + ℓ ^ 2)) = su at hsQu ⊢
    field_simp [hu0.ne', hsQu]; ring
  obtain ⟨gp, hgp, hgp_eq⟩ := hgp_d r hr
  obtain ⟨_, hsQ, hnegV, hr0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hr
  have hVne : V_eff_ads ℓ k lamAbs r ≠ 0 := by linarith
  refine ⟨⟨gp, hgp, fun hcos heq ↦ ?_⟩, fun hsin heq ↦ ?_, fun hall ↦ ?_, ?_⟩
  · rw [hgp_eq] at heq
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₁)
      (pow_ne_zero 2 hℓ.ne')) (mul_ne_zero hr0.ne' hsQ))) hcos heq
  · have h_e1 : 2 * (0 - V_eff_ads ℓ k lamAbs r) * h' r - V_eff_ads' ℓ k lamAbs r * h r +
        g_ads c₁ c₂ ℓ k lamAbs r / r = 0 := by
      dsimp only [h', h]; field_simp [hVne, hr0.ne']; ring
    have hdiff : g_pap r / r - g_ads c₁ c₂ ℓ k lamAbs r / r = 0 := by linarith
    dsimp only [g_pap] at hdiff; rw [g_ads_apply, g1_ads_apply, g2_ads_apply] at hdiff
    have h0 : 2 * c₁ * ℓ / r ^ 2 * Real.sin (mathcalI_ads ℓ k lamAbs r) = 0 := by
      field_simp [hr0.ne'] at hdiff ⊢; linear_combination hdiff
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc₁) hℓ.ne')
      (pow_ne_zero 2 hr0.ne')) hsin h0
  · have hcos_all : ∀ u ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs),
        Real.cos (mathcalI_ads ℓ k lamAbs u) = 0 := fun u hu ↦ by
      obtain ⟨gpu, hgpu, hpu⟩ := hall u hu
      obtain ⟨gpu', hgpu', hpu_eq⟩ := hgp_d u hu; rw [hgpu.unique hgpu', hpu_eq] at hpu
      obtain ⟨_, hsQu, _, hu0, _⟩ := ads_Q_pos hℓ hk hlam hb1 hu
      exact (mul_eq_zero.mp hpu).resolve_left (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
        (mul_ne_zero (by norm_num) hc₁) (pow_ne_zero 2 hℓ.ne')) (mul_ne_zero hu0.ne' hsQu)))
    have hcd0 : HasDerivAt (fun u ↦ Real.cos (mathcalI_ads ℓ k lamAbs u)) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Ioo_mem_nhds hr.1 hr.2) fun u hu ↦ hcos_all u hu)
    have hcd := (hasDerivAt_mathcalI_ads hℓ hk hlam hb1 hr).cos
    have hsin0 : Real.sin (mathcalI_ads ℓ k lamAbs r) = 0 := by
      have heq' : -(Real.sin (mathcalI_ads ℓ k lamAbs r) *
          (-ℓ / (r * √(-(2 * lamAbs * r ^ 4 - 2 * k * r + ℓ ^ 2))))) = 0 := by
        rw [← neg_mul]; exact (hcd0.unique hcd).symm
      exact (mul_eq_zero.mp (neg_eq_zero.mp heq')).resolve_right
        (div_ne_zero (neg_ne_zero.mpr hℓ.ne') (mul_ne_zero hr0.ne' hsQ))
    have h1 := Real.sin_sq_add_cos_sq (mathcalI_ads ℓ k lamAbs r)
    rw [hsin0, hcos_all r hr] at h1; norm_num at h1
  · refine ⟨ℓ ^ 2 / r ^ 2 * h r, hasDerivAt_mul_g_ads c₁ c₂ hℓ hk hlam hb1 hr, ?_, sub_self _⟩
    dsimp only [h', h]; field_simp [hVne, hr0.ne']; ring

/-- Erratum `(1197)`: boxed `λ < -27 k² / (512 ℓ⁶)` has both a `k²` exponent typo and reversed
inequality: it excludes the valid zero-energy bound regime `k = 1, ℓ = 1, λ = -1/100` and
admits `k = 1, ℓ = 1, λ = -1` where `V_eff > 0` for all `r > 0` (no zero-energy turning points),
and its unit-vector formula carries an extraneous factor `r` on `r̂_⊥`
(`erratum_boxed_LRL_extra_r`). -/
theorem erratum_ads_1197 :
    let lamGood : ℝ := -(1 / 100); let lamBad : ℝ := -1
    (¬ lamGood < -(27 * (1 : ℝ) ^ 2 / (512 * (1 : ℝ) ^ 6)) ∧
      V_eff_ads 1 1 (-lamGood) (r_min_ads 1 1 (-lamGood)) < 0) ∧
      (lamBad < -(27 * (1 : ℝ) ^ 2 / (512 * (1 : ℝ) ^ 6)) ∧
        ∀ r : ℝ, 0 < r → 0 < V_eff_ads 1 1 (-lamBad) r) ∧
      (∀ (c₁ c₂ ℓ k lamAbs : ℝ) (r r' : Vec3), ‖r‖ ≠ 1 → ‖specAngMomVec r r'‖ ≠ 0 →
        radialSpeed r r' ≠ 0 → h_ads c₁ c₂ ℓ k lamAbs ‖r‖ ≠ 0 →
        genLRL (g_ads c₁ c₂ ℓ k lamAbs) (h_ads c₁ c₂ ℓ k lamAbs) r r' ≠
          (‖r‖ * g_ads c₁ c₂ ℓ k lamAbs ‖r‖) • (‖r‖⁻¹ • r) +
            (‖specAngMomVec r r'‖ * ‖r‖ * radialSpeed r r' *
              h_ads c₁ c₂ ℓ k lamAbs ‖r‖) • (‖rPerp r r'‖⁻¹ • rPerp r r')) := by
  intro lamGood lamBad
  refine ⟨⟨by norm_num [lamGood], ?_⟩, ⟨by norm_num [lamBad], fun r hr ↦ ?_⟩,
    fun c₁ c₂ ℓ k lamAbs r r' hn hℓ hrd hh ↦
      (erratum_boxed_LRL_extra_r (g_ads c₁ c₂ ℓ k lamAbs)
        (h_ads c₁ c₂ ℓ k lamAbs) hn hrd hh hℓ).symm⟩
  · have hw := ads_roots_witness; dsimp only at hw
    simpa [lamGood] using hw.2.2.2.2.2.2.2
  · rw [V_eff_ads_eq_div 1 1 (-lamBad) hr.ne']
    have hnum : 0 < 2 * (-lamBad) * r ^ 4 - 2 * 1 * r + 1 ^ 2 := by
      have hdecomp : 2 * (-lamBad) * r ^ 4 - 2 * 1 * r + 1 ^ 2 =
          2 * (r ^ 2 - 1 / 2) ^ 2 + 2 * (r - 1 / 2) ^ 2 := by dsimp only [lamBad]; ring
      rw [hdecomp]
      by_contra! hle
      have h1 : r ^ 2 - 1 / 2 = 0 := by nlinarith [sq_nonneg (r ^ 2 - 1 / 2), sq_nonneg (r - 1 / 2)]
      have h2 : r - 1 / 2 = 0 := by nlinarith [sq_nonneg (r ^ 2 - 1 / 2), sq_nonneg (r - 1 / 2)]
      nlinarith
    exact div_pos hnum (by positivity)

/-- Concrete 3D orbit witness (`k = 1, ℓ = 1, |λ| = 1/100, m = 1, ℰ = 0`) simultaneously
inhabiting all conservation and modulus hypotheses of `ads_genLRL_conserved` and
`norm_sq_genLRL_ads`. -/
theorem ads_lrl_orbit_witness (c₁ c₂ : ℝ) :
    let ℓ : ℝ := 1; let k : ℝ := 1; let lamAbs : ℝ := 1 / 100
    ∃ r r' r'' : ℝ → Vec3,
      HasDerivAt r (r' 0) 0 ∧ HasDerivAt r' (r'' 0) 0 ∧ r 0 ≠ 0 ∧
      ‖r 0‖ ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs) ∧
      (1 : ℝ) • r'' 0 = (-1 * (k / ‖r 0‖ ^ 2 + 2 * lamAbs * ‖r 0‖) / ‖r 0‖) • r 0 ∧
      ℓ = ‖specAngMomVec (r 0) (r' 0)‖ ∧
      radialSpeed (r 0) (r' 0) ^ 2 / 2 + V_eff_ads ℓ k lamAbs ‖r 0‖ = 0 ∧
      HasDerivAt (fun s ↦ genLRL (g_ads c₁ c₂ ℓ k lamAbs) (h_ads c₁ c₂ ℓ k lamAbs) (r s) (r' s))
        0 0 ∧
      ‖genLRL (g_ads c₁ c₂ ℓ k lamAbs) (h_ads c₁ c₂ ℓ k lamAbs) (r 0) (r' 0)‖ ^ 2 =
        (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 := by
  intro ℓ k lamAbs
  have hw := ads_roots_witness; dsimp only at hw
  obtain ⟨hℓ, hk, hlam, hb1, hrA, hr1, hr2, hVneg⟩ := hw
  set r₀ : ℝ := r_min_ads ℓ k lamAbs
  have hr₀ : 0 < r₀ := hrA.trans hr1
  set vr : ℝ := √(-2 * V_eff_ads ℓ k lamAbs r₀)
  let e₀ : Vec3 := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : Vec3 := EuclideanSpace.single 1 (1 : ℝ)
  let rVec : Vec3 := r₀ • e₀
  let vVec : Vec3 := vr • e₀ + (1 / r₀) • e₁
  let aVec : Vec3 := (-(k / r₀ ^ 2 + 2 * lamAbs * r₀) / r₀) • rVec
  let r : ℝ → Vec3 := fun s ↦ rVec + s • vVec + (s ^ 2 / 2) • aVec
  let r' : ℝ → Vec3 := fun s ↦ vVec + s • aVec
  let r'' : ℝ → Vec3 := fun _ ↦ aVec
  have he0_n : ‖e₀‖ = 1 := by simp [e₀]
  have he1_n : ‖e₁‖ = 1 := by simp [e₁]
  have he00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0_n, one_pow]
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
  have hr0_eq : r 0 = rVec := by simp [r]
  have hr'0_eq : r' 0 = vVec := by simp [r']
  have hnorm_r : ‖r 0‖ = r₀ := by
    rw [hr0_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, he0_n, mul_one]
  have hrt : r 0 ≠ 0 := by rw [← norm_ne_zero_iff, hnorm_r]; exact hr₀.ne'
  have hr_mem : ‖r 0‖ ∈ Set.Ioo (r_A_ads ℓ k lamAbs) (r_B_ads ℓ k lamAbs) := by
    rw [hnorm_r]; exact ⟨hr1, hr2⟩
  have hrad : radialSpeed (r 0) (r' 0) = vr := by
    rw [radialSpeed_apply, hnorm_r, hr0_eq, hr'0_eq]
    simp only [rVec, vVec, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he00, he01, mul_zero, add_zero, mul_one]
    field_simp [hr₀.ne']
  have hperp : rPerp (r 0) (r' 0) = (1 / r₀) • e₁ := by
    rw [rPerp_apply, hrad, hnorm_r, hr0_eq, hr'0_eq]
    dsimp only [rVec, vVec]; rw [smul_smul, div_mul_cancel₀ _ hr₀.ne']; abel
  have hL : ℓ = ‖specAngMomVec (r 0) (r' 0)‖ := by
    rw [norm_specAngMomVec_eq, hnorm_r, hperp, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos zero_lt_one hr₀), he1_n, mul_one, mul_div_cancel₀ _ hr₀.ne']
  have hE : radialSpeed (r 0) (r' 0) ^ 2 / 2 + V_eff_ads ℓ k lamAbs ‖r 0‖ = 0 := by
    rw [hrad, hnorm_r, Real.sq_sqrt (by linarith : 0 ≤ -2 * V_eff_ads ℓ k lamAbs r₀)]; ring
  have hdr : HasDerivAt r (r' 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ rVec + s • vVec) vVec 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vVec).const_add rVec
    have h2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • aVec) 0 0 := by
      have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
      simpa using hs2.smul_const aVec
    exact ((h1.add h2).congr_of_eventuallyEq (.of_forall fun s ↦ rfl)).congr_deriv (by simp [r'])
  have hdr' : HasDerivAt r' (r'' 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ vVec + s • aVec) aVec 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const aVec).const_add vVec
    exact h1.congr_of_eventuallyEq (.of_forall fun s ↦ rfl)
  have hNL : (1 : ℝ) • r'' 0 = (-1 * (k / ‖r 0‖ ^ 2 + 2 * lamAbs * ‖r 0‖) / ‖r 0‖) • r 0 := by
    rw [one_smul, hnorm_r, hr0_eq]; dsimp only [r'', aVec]; congr 1; ring
  exact ⟨r, r', r'', hdr, hdr', hrt, hr_mem, hNL, hL, hE,
    ads_genLRL_conserved c₁ c₂ one_ne_zero hℓ hk hlam hb1 hdr hdr' hrt hr_mem hNL hL hE,
    norm_sq_genLRL_ads c₁ c₂ hℓ hk hlam hb1 hr_mem hL hE⟩

end

end Papers.arxiv_2305_04229
