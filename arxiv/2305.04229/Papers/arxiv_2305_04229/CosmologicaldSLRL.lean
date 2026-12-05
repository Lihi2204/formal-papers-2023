module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_04229.CosmologicaldSRoots
public import Papers.arxiv_2305_04229.CosmologicaldSAsymptotics
public import Papers.arxiv_2305_04229.EllipticIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# de Sitter Potential: Generalized LRL Vector, Elliptic Phases, and Orbits

Formalization of the generalized Laplace–Runge–Lenz vector, Riccati reduction, elliptic phases
`XiHat_ds` / `XiTilde_ds`, orbit equations, critical trajectory `ℰ = V_eff_ds(r_M)`, and
unstable circular orbit in Section 4.4.2 (`Marek_main5.tex` lines
1397–1466 and 1519–1584) of Batic, Nowakowski, and Abdelhaq, *"New vistas on the
Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms.

Source correspondence (`Marek_main5.tex`): `\label{ansatzds1}`, and boxed summary `(1557)`–`(1581)`.

Source discrepancies formalized and repaired in this module:
- Line 1427: complex solutions `h_{±,ℂ}` carry a spurious factor `π` in
  `exp (π i XiHat)` and omit the `±` sign (`erratum_XidS_pi_factor`, repair
  `hComplex_ds_solves_equah`).
- Line 1437: the `h(r)` coefficient in `g(r)` prints `(ℓ² - 2 k r - 2 λ r⁴) / r²` (proportional
  to `V_eff`) instead of `r V_eff'(r) = (-ℓ² + k r - 2 λ r⁴) / r²`
  (`erratum_gFromH_ds_formula`, repair `gFromH_ds_eq`).
- Line 1441: `dF/dr` sign (`erratum_dS_deriv_legendreF_neg`, `hasDerivAt_legendreF_quartic_ds`
  in `EllipticIntegrals`).
- Lines 1448 and 1569: `g₂(r) = +(ℓ/r) cos XiHat` and boxed `g(r) = (ℓ/r)(c₁ sin + c₂ cos)`
  have the wrong sign on `c₂` (`erratum_g2_and_boxed_g_ds_sign`, repair `e1_e2_g_h_ds` with
  `g₂(r) = -(ℓ/r) cos XiHat`).
- Line 1537: `Π(sin δ̂, ξ̂, 1)` (`erratum_legendrePi_one_neg_formula_false`, `legendrePi_one_neg_eq`
  in `EllipticIntegrals`).
-/

public section

namespace Papers.arxiv_2305_04229

open Filter MeasureTheory Set Topology intervalIntegral
open scoped InnerProductSpace Real Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Decoupled ODE Coefficients, Ansatz `(1404)`, and Riccati ODE `(1408)`–`(1413)` -/

/-- First-order ODE coefficient `P₁(r)` `(1399)` for the de Sitter effective potential. -/
noncomputable def P1_ds (ℓ k lam ℰ r : ℝ) : ℝ :=
  -(1 / r) + (12 * lam * r ^ 3 + 6 * ℰ * r + 3 * k) / Q_ds ℓ k lam ℰ r
theorem P1_ds_def : P1_ds = fun ℓ k lam ℰ r ↦
    -(1 / r) + (12 * lam * r ^ 3 + 6 * ℰ * r + 3 * k) / Q_ds ℓ k lam ℰ r := by rfl
@[simp, grind =] theorem P1_ds_apply (ℓ k lam ℰ r : ℝ) :
    P1_ds ℓ k lam ℰ r =
      -(1 / r) + (12 * lam * r ^ 3 + 6 * ℰ * r + 3 * k) / Q_ds ℓ k lam ℰ r := by rfl

/-- Zeroth-order ODE coefficient `P₂(r)` `(1400)` for the de Sitter effective potential. -/
noncomputable def P2_ds (ℓ k lam ℰ r : ℝ) : ℝ := 6 * lam * r ^ 2 / Q_ds ℓ k lam ℰ r
theorem P2_ds_def : P2_ds = fun ℓ k lam ℰ r ↦ 6 * lam * r ^ 2 / Q_ds ℓ k lam ℰ r := by rfl
@[simp, grind =] theorem P2_ds_apply (ℓ k lam ℰ r : ℝ) :
    P2_ds ℓ k lam ℰ r = 6 * lam * r ^ 2 / Q_ds ℓ k lam ℰ r := by rfl

/-- Matching `(1399)` with `GeneralAnsatz.odeP1`. -/
theorem odeP1_ds_eq (ℓ k lam ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) (hQ : Q_ds ℓ k lam ℰ r ≠ 0) :
    odeP1 (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) ℰ r = P1_ds ℓ k lam ℰ r := by
  rw [odeP1_apply, P1_ds_apply, sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hr, V_eff'_ds_apply]
  field_simp [hr, hQ]; rw [Q_ds_apply]; ring

/-- Matching `(1400)` with `GeneralAnsatz.odeP2`. -/
theorem odeP2_ds_eq (ℓ k lam ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) (hQ : Q_ds ℓ k lam ℰ r ≠ 0) :
    odeP2 (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) (V_eff''_ds ℓ k lam) ℰ ℓ r =
      P2_ds ℓ k lam ℰ r := by
  rw [odeP2_apply, P2_ds_apply, sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hr, V_eff'_ds_apply,
    V_eff''_ds_apply]
  field_simp [hr, hQ]; ring

/-- Riccati solution `w_±(r)` `(1413)` with sign `σ` (`σ = ±1`). -/
noncomputable def w_ds (σ ℓ k lam ℰ r : ℝ) : ℂ :=
  ((σ * ℓ / (r * √(Q_ds ℓ k lam ℰ r)) : ℝ) : ℂ) * Complex.I
theorem w_ds_def : w_ds = fun σ ℓ k lam ℰ r ↦
    ((σ * ℓ / (r * √(Q_ds ℓ k lam ℰ r)) : ℝ) : ℂ) * Complex.I := by rfl
@[simp, grind =] theorem w_ds_apply (σ ℓ k lam ℰ r : ℝ) :
    w_ds σ ℓ k lam ℰ r = ((σ * ℓ / (r * √(Q_ds ℓ k lam ℰ r)) : ℝ) : ℂ) * Complex.I := by rfl

/-- Factored form `(1413)` of `w_±(r)` when `Q_ds` factors over four roots. -/
theorem w_ds_eq_factored {σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam)
    (hpoly : Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) :
    w_ds σ ℓ k lam ℰ r =
      ((σ * (ℓ / √(2 * lam)) / (r * √((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))) : ℝ) : ℂ) *
        Complex.I := by
  rw [w_ds_apply, hpoly,
    show 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) =
      (2 * lam) * ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * lam)]
  congr 2; ring

private lemma hasDerivAt_Q_ds (ℓ k lam ℰ r : ℝ) :
    HasDerivAt (Q_ds ℓ k lam ℰ) (8 * lam * r ^ 3 + 4 * ℰ * r + 2 * k) r := by
  have h1 : HasDerivAt (fun ρ ↦ 2 * lam * ρ ^ 4 + 2 * ℰ * ρ ^ 2 + 2 * k * ρ - ℓ ^ 2)
      (8 * lam * r ^ 3 + 4 * ℰ * r + 2 * k) r :=
    (((((hasDerivAt_pow 4 r).const_mul (2 * lam)).add
      ((hasDerivAt_pow 2 r).const_mul (2 * ℰ))).add
      ((hasDerivAt_id r).const_mul (2 * k))).sub_const (ℓ ^ 2)).congr_deriv (by ring)
  exact h1.congr_of_eventuallyEq (.of_forall fun ρ ↦ Q_ds_apply ℓ k lam ℰ ρ)

private lemma hasDerivAt_Q'_ds (k lam ℰ r : ℝ) :
    HasDerivAt (fun ρ ↦ 8 * lam * ρ ^ 3 + 4 * ℰ * ρ + 2 * k) (24 * lam * r ^ 2 + 4 * ℰ) r :=
  ((((hasDerivAt_pow 3 r).const_mul (8 * lam)).add
    ((hasDerivAt_id r).const_mul (4 * ℰ))).add_const (2 * k)).congr_deriv (by ring)

private lemma hasDerivAt_sqrt_Q_ds {ℓ k lam ℰ r : ℝ} (hQ : 0 < Q_ds ℓ k lam ℰ r) :
    HasDerivAt (fun ρ ↦ √(Q_ds ℓ k lam ℰ ρ))
      ((8 * lam * r ^ 3 + 4 * ℰ * r + 2 * k) / (2 * √(Q_ds ℓ k lam ℰ r))) r :=
  ((hasDerivAt_Q_ds ℓ k lam ℰ r).sqrt hQ.ne').congr_deriv (by ring)

private lemma hasDerivAt_r_div_sqrt_Q_ds {ℓ k lam ℰ r : ℝ} (hQ : 0 < Q_ds ℓ k lam ℰ r) :
    HasDerivAt (fun ρ ↦ ρ / √(Q_ds ℓ k lam ℰ ρ))
      ((√(Q_ds ℓ k lam ℰ r) - r * (8 * lam * r ^ 3 + 4 * ℰ * r + 2 * k) /
        (2 * √(Q_ds ℓ k lam ℰ r))) / Q_ds ℓ k lam ℰ r) r := by
  refine ((hasDerivAt_id r).div (hasDerivAt_sqrt_Q_ds hQ) (Real.sqrt_pos.mpr hQ).ne').congr_deriv ?_
  simp only [id_eq, Real.sq_sqrt hQ.le]; ring

private lemma w_ds_sq {σ ℓ k lam ℰ r : ℝ} (hσ : σ ^ 2 = 1) (hQ : 0 < Q_ds ℓ k lam ℰ r) :
    w_ds σ ℓ k lam ℰ r ^ 2 = -(((ℓ ^ 2 / (r ^ 2 * Q_ds ℓ k lam ℰ r) : ℝ) : ℂ)) := by
  rw [w_ds_apply, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, mul_pow, mul_pow,
    hσ, one_mul, Real.sq_sqrt hQ.le]
  ring

/-- Ansatz `(1404)` reduces the complex ODE `(equah)` to the Riccati equation `(1408)`–`(1409)`. -/
theorem equah_ansatz_ds_eq_riccati {ℓ k lam ℰ r : ℝ} (hr : r ≠ 0) (hQ : 0 < Q_ds ℓ k lam ℰ r)
    {Φ w : ℝ → ℂ} {w' : ℂ} (hΦ : ∀ᶠ ρ in 𝓝 r, HasDerivAt Φ (w ρ) ρ)
    (hw : HasDerivAt w w' r) :
    let h : ℝ → ℂ := fun ρ ↦ ((ρ / √(Q_ds ℓ k lam ℰ ρ) : ℝ) : ℂ) * Complex.exp (Φ ρ)
    let Q' : ℝ → ℝ := fun ρ ↦ 8 * lam * ρ ^ 3 + 4 * ℰ * ρ + 2 * k
    let h' : ℝ → ℂ := fun ρ ↦
      h ρ * ((((1 / ρ - Q' ρ / (2 * Q_ds ℓ k lam ℰ ρ) : ℝ) : ℂ)) + w ρ)
    HasDerivAt h (h' r) r ∧
    ∃ h'' : ℂ, HasDerivAt h' h'' r ∧
      h'' + (P1_ds ℓ k lam ℰ r : ℂ) * h' r + (P2_ds ℓ k lam ℰ r : ℂ) * h r =
        (h r / (((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ))) *
          ((((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ)) * (w' + w r ^ 2) +
            (((r * (6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2) : ℝ) : ℂ)) * w r +
            ((ℓ ^ 2 : ℝ) : ℂ)) := by
  intro h Q' h'
  have hQ0 : Q_ds ℓ k lam ℰ r ≠ 0 := hQ.ne'
  have hsQ : √(Q_ds ℓ k lam ℰ r) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hf_d : HasDerivAt (fun u ↦ u / √(Q_ds ℓ k lam ℰ u))
      ((r / √(Q_ds ℓ k lam ℰ r)) * (1 / r - Q' r / (2 * Q_ds ℓ k lam ℰ r))) r := by
    refine (hasDerivAt_r_div_sqrt_Q_ds hQ).congr_deriv ?_
    dsimp only [Q']; field_simp [hr, hQ0, hsQ]; rw [Real.sq_sqrt hQ.le]; ring
  have hh_d : HasDerivAt h (h' r) r := by
    refine ((hf_d.ofReal_comp).mul ((hΦ.self_of_nhds).cexp)).congr_deriv ?_
    dsimp only [h', h]; push_cast; ring
  have hlog_d : HasDerivAt (fun ρ ↦ 1 / ρ - Q' ρ / (2 * Q_ds ℓ k lam ℰ ρ))
      (-(1 / r ^ 2) - (24 * lam * r ^ 2 + 4 * ℰ) / (2 * Q_ds ℓ k lam ℰ r) +
        Q' r ^ 2 / (2 * Q_ds ℓ k lam ℰ r ^ 2)) r := by
    have h1 : HasDerivAt (fun ρ : ℝ ↦ 1 / ρ) (-(1 / r ^ 2)) r := by
      simpa [one_div] using hasDerivAt_inv hr
    have h2 : HasDerivAt (fun ρ ↦ Q' ρ / (2 * Q_ds ℓ k lam ℰ ρ))
        ((24 * lam * r ^ 2 + 4 * ℰ) / (2 * Q_ds ℓ k lam ℰ r) -
          Q' r ^ 2 / (2 * Q_ds ℓ k lam ℰ r ^ 2)) r := by
      refine ((hasDerivAt_Q'_ds k lam ℰ r).div ((hasDerivAt_Q_ds ℓ k lam ℰ r).const_mul 2)
        (by positivity)).congr_deriv ?_
      field_simp [hQ0]; ring
    exact (h1.sub h2).congr_deriv (by ring)
  let L : ℝ := 1 / r - Q' r / (2 * Q_ds ℓ k lam ℰ r)
  let L' : ℝ := -(1 / r ^ 2) - (24 * lam * r ^ 2 + 4 * ℰ) / (2 * Q_ds ℓ k lam ℰ r) +
    Q' r ^ 2 / (2 * Q_ds ℓ k lam ℰ r ^ 2)
  refine ⟨hh_d, _, hh_d.mul ((hlog_d.ofReal_comp).add hw), ?_⟩
  have hcoeff_w : (2 * L + P1_ds ℓ k lam ℰ r : ℝ) =
      (6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2) / (r * Q_ds ℓ k lam ℰ r) := by
    dsimp only [L, Q']; rw [P1_ds_apply]; field_simp [hr, hQ0]; rw [Q_ds_apply]; ring
  have hcoeff_0 : (L' + L ^ 2 + P1_ds ℓ k lam ℰ r * L + P2_ds ℓ k lam ℰ r : ℝ) =
      ℓ ^ 2 / (r ^ 2 * Q_ds ℓ k lam ℰ r) := by
    dsimp only [L, L', Q']; rw [P1_ds_apply, P2_ds_apply]
    field_simp [hr, hQ0]; rw [Q_ds_apply]; ring
  have hcw : ((2 * L + P1_ds ℓ k lam ℰ r : ℝ) : ℂ) =
      ((6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2 : ℝ) : ℂ) /
        ((r * Q_ds ℓ k lam ℰ r : ℝ) : ℂ) := by exact_mod_cast hcoeff_w
  have hc0 : ((L' + L ^ 2 + P1_ds ℓ k lam ℰ r * L + P2_ds ℓ k lam ℰ r : ℝ) : ℂ) =
      ((ℓ ^ 2 : ℝ) : ℂ) / ((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ) := by exact_mod_cast hcoeff_0
  have hne_r : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hne_Q : ((Q_ds ℓ k lam ℰ r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ0
  have hrew : h' r * ((L : ℂ) + w r) + h r * ((L' : ℂ) + w') +
      (P1_ds ℓ k lam ℰ r : ℂ) * h' r + (P2_ds ℓ k lam ℰ r : ℂ) * h r =
      h r * ((w' + w r ^ 2) + ((2 * L + P1_ds ℓ k lam ℰ r : ℝ) : ℂ) * w r +
        ((L' + L ^ 2 + P1_ds ℓ k lam ℰ r * L + P2_ds ℓ k lam ℰ r : ℝ) : ℂ)) := by
    have hh'r : h' r = h r * ((L : ℂ) + w r) := rfl
    rw [hh'r]; push_cast; ring
  rw [hrew, hcw, hc0]; push_cast; field_simp [hne_r, hne_Q]

/-- `w_ds σ` (`σ = ±1`) solves the Riccati differential equation `(1408)`–`(1409)`. -/
theorem w_ds_solves_riccati {σ ℓ k lam ℰ r : ℝ} (hσ : σ ^ 2 = 1) (hr : r ≠ 0)
    (hQ : 0 < Q_ds ℓ k lam ℰ r) :
    ∃ w' : ℂ, HasDerivAt (w_ds σ ℓ k lam ℰ) w' r ∧
      (((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ)) * (w' + w_ds σ ℓ k lam ℰ r ^ 2) +
        (((r * (6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2) : ℝ) : ℂ)) *
          w_ds σ ℓ k lam ℰ r + ((ℓ ^ 2 : ℝ) : ℂ) = 0 := by
  have hsQ : √(Q_ds ℓ k lam ℰ r) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  set Q' := 8 * lam * r ^ 3 + 4 * ℰ * r + 2 * k
  have hden : HasDerivAt (fun ρ ↦ ρ * √(Q_ds ℓ k lam ℰ ρ))
      (√(Q_ds ℓ k lam ℰ r) + r * Q' / (2 * √(Q_ds ℓ k lam ℰ r))) r :=
    ((hasDerivAt_id r).mul (hasDerivAt_sqrt_Q_ds hQ)).congr_deriv (by simp only [id_eq]; ring)
  have hreal : HasDerivAt (fun ρ ↦ σ * ℓ / (ρ * √(Q_ds ℓ k lam ℰ ρ)))
      (-(σ * ℓ / (r * √(Q_ds ℓ k lam ℰ r))) * (1 / r + Q' / (2 * Q_ds ℓ k lam ℰ r))) r := by
    refine (((hden.inv (mul_ne_zero hr hsQ)).const_mul (σ * ℓ)).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ (div_eq_mul_inv _ _).symm)).congr_deriv ?_
    field_simp [hr, hQ.ne', hsQ]; rw [Real.sq_sqrt hQ.le]; ring
  have hw : HasDerivAt (w_ds σ ℓ k lam ℰ)
      (-w_ds σ ℓ k lam ℰ r * (((1 / r + Q' / (2 * Q_ds ℓ k lam ℰ r) : ℝ) : ℂ))) r := by
    refine (((hreal.ofReal_comp).mul_const Complex.I).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ (w_ds_apply σ ℓ k lam ℰ ρ).symm)).congr_deriv ?_
    rw [w_ds_apply]; push_cast; ring
  refine ⟨_, hw, ?_⟩
  have hne_r : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hne_Q : ((Q_ds ℓ k lam ℰ r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
  have hQ_id : Q_ds ℓ k lam ℰ r + r * Q' / 2 =
      6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2 := by
    rw [Q_ds_apply]; dsimp only [Q']; ring
  rw [w_ds_sq hσ hQ, ← hQ_id]; push_cast; field_simp [hne_r, hne_Q]; ring

/-! ### Section 2: Left and Right Elliptic Phases `XiHat_ds` `(1428)` and `XiTilde_ds` `(1465)` -/

/-- Elliptic amplitude sine `sin δ̂(r)` `(1421)` measured from the inner turning point `r₁`. -/
noncomputable def sinDeltaHat_ds (r₀ r₁ r₂ r : ℝ) : ℝ :=
  √((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀)))
theorem sinDeltaHat_ds_def : sinDeltaHat_ds = fun r₀ r₁ r₂ r ↦
    √((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))) := by rfl
@[simp, grind =] theorem sinDeltaHat_ds_apply (r₀ r₁ r₂ r : ℝ) :
    sinDeltaHat_ds r₀ r₁ r₂ r = √((r₂ - r₀) * (r - r₁) / ((r₂ - r₁) * (r - r₀))) := by rfl

/-- Elliptic characteristic `ξ̂` `(1422)` for the left-turning-point integral. -/
noncomputable def xiHat_ds (r₀ r₁ r₂ : ℝ) : ℝ := r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))
theorem xiHat_ds_def : xiHat_ds = fun r₀ r₁ r₂ ↦ r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)) := by rfl
@[simp, grind =] theorem xiHat_ds_apply (r₀ r₁ r₂ : ℝ) :
    xiHat_ds r₀ r₁ r₂ = r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)) := by rfl

/-- Elliptic modulus `κ̂` `(1423)` shared by both left and right representations. -/
noncomputable def kappaHat_ds (r₀ r₁ r₂ r₃ : ℝ) : ℝ :=
  √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀)))
theorem kappaHat_ds_def : kappaHat_ds = fun r₀ r₁ r₂ r₃ ↦
    √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) := by rfl
@[simp, grind =] theorem kappaHat_ds_apply (r₀ r₁ r₂ r₃ : ℝ) :
    kappaHat_ds r₀ r₁ r₂ r₃ = √((r₂ - r₁) * (r₃ - r₀) / ((r₃ - r₁) * (r₂ - r₀))) := by rfl

/-- Left elliptic phase `XiHat_ds(r)` `(1428)` measured from `r₁`. -/
noncomputable def XiHat_ds (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  (√2 * ℓ *
    (r₁ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
        (kappaHat_ds r₀ r₁ r₂ r₃) -
      (r₁ - r₀) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
        (kappaHat_ds r₀ r₁ r₂ r₃) (xiHat_ds r₀ r₁ r₂))) /
    (r₀ * r₁ * √(lam * (r₃ - r₁) * (r₂ - r₀)))
theorem XiHat_ds_def : XiHat_ds = fun ℓ lam r₀ r₁ r₂ r₃ r ↦
    (√2 * ℓ *
      (r₁ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
          (kappaHat_ds r₀ r₁ r₂ r₃) -
        (r₁ - r₀) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
          (kappaHat_ds r₀ r₁ r₂ r₃) (xiHat_ds r₀ r₁ r₂))) /
      (r₀ * r₁ * √(lam * (r₃ - r₁) * (r₂ - r₀))) := by rfl
@[simp, grind =] theorem XiHat_ds_apply (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r =
      (√2 * ℓ *
        (r₁ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
            (kappaHat_ds r₀ r₁ r₂ r₃) -
          (r₁ - r₀) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaHat_ds r₀ r₁ r₂ r))
            (kappaHat_ds r₀ r₁ r₂ r₃) (xiHat_ds r₀ r₁ r₂))) /
        (r₀ * r₁ * √(lam * (r₃ - r₁) * (r₂ - r₀))) := by rfl

/-- Right elliptic amplitude sine `sin δ̃(r)` `(1458)` measured from `r₂`. -/
noncomputable def sinDeltaTilde_ds (r₁ r₂ r₃ r : ℝ) : ℝ :=
  √((r₃ - r₁) * (r₂ - r) / ((r₂ - r₁) * (r₃ - r)))
theorem sinDeltaTilde_ds_def : sinDeltaTilde_ds = fun r₁ r₂ r₃ r ↦
    √((r₃ - r₁) * (r₂ - r) / ((r₂ - r₁) * (r₃ - r))) := by rfl
@[simp, grind =] theorem sinDeltaTilde_ds_apply (r₁ r₂ r₃ r : ℝ) :
    sinDeltaTilde_ds r₁ r₂ r₃ r = √((r₃ - r₁) * (r₂ - r) / ((r₂ - r₁) * (r₃ - r))) := by rfl

/-- Right elliptic characteristic `ξ̃` `(1459)`. -/
noncomputable def xiTilde_ds (r₁ r₂ r₃ : ℝ) : ℝ := r₃ * (r₂ - r₁) / (r₂ * (r₃ - r₁))
theorem xiTilde_ds_def : xiTilde_ds = fun r₁ r₂ r₃ ↦ r₃ * (r₂ - r₁) / (r₂ * (r₃ - r₁)) := by rfl
@[simp, grind =] theorem xiTilde_ds_apply (r₁ r₂ r₃ : ℝ) :
    xiTilde_ds r₁ r₂ r₃ = r₃ * (r₂ - r₁) / (r₂ * (r₃ - r₁)) := by rfl

/-- Right elliptic phase `XiTilde_ds(r)` `(1465)` measured from `r₂`. -/
noncomputable def XiTilde_ds (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  (√2 * ℓ *
    (r₂ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
        (kappaHat_ds r₀ r₁ r₂ r₃) +
      (r₃ - r₂) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
        (kappaHat_ds r₀ r₁ r₂ r₃) (xiTilde_ds r₁ r₂ r₃))) /
    (r₂ * r₃ * √(lam * (r₃ - r₁) * (r₂ - r₀)))
theorem XiTilde_ds_def : XiTilde_ds = fun ℓ lam r₀ r₁ r₂ r₃ r ↦
    (√2 * ℓ *
      (r₂ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
          (kappaHat_ds r₀ r₁ r₂ r₃) +
        (r₃ - r₂) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
          (kappaHat_ds r₀ r₁ r₂ r₃) (xiTilde_ds r₁ r₂ r₃))) /
      (r₂ * r₃ * √(lam * (r₃ - r₁) * (r₂ - r₀))) := by rfl
@[simp, grind =] theorem XiTilde_ds_apply (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r =
      (√2 * ℓ *
        (r₂ * TauCeti.Real.legendreF (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
            (kappaHat_ds r₀ r₁ r₂ r₃) +
          (r₃ - r₂) * TauCeti.Real.legendrePi (Real.arcsin (sinDeltaTilde_ds r₁ r₂ r₃ r))
            (kappaHat_ds r₀ r₁ r₂ r₃) (xiTilde_ds r₁ r₂ r₃))) /
        (r₂ * r₃ * √(lam * (r₃ - r₁) * (r₂ - r₀))) := by rfl

/-- Endpoint value `XiHat_ds ... r₁ = 0`. -/
theorem XiHat_ds_at_r1 (ℓ lam r₀ r₁ r₂ r₃ : ℝ) : XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r₁ = 0 := by
  simp [XiHat_ds_apply, sinDeltaHat_ds_apply, TauCeti.Real.legendreF_zero,
    TauCeti.Real.legendrePi_zero]

/-- Endpoint value `XiTilde_ds ... r₂ = 0`. -/
theorem XiTilde_ds_at_r2 (ℓ lam r₀ r₁ r₂ r₃ : ℝ) : XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r₂ = 0 := by
  simp [XiTilde_ds_apply, sinDeltaTilde_ds_apply, TauCeti.Real.legendreF_zero,
    TauCeti.Real.legendrePi_zero]

/-- Integral representation of `XiHat_ds` via `(1417)`. -/
theorem XiHat_ds_eq_integral {ℓ lam r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r =
      (ℓ / √(2 * lam)) *
        ∫ τ in r₁..r, 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))) := by
  rw [integral_inv_id_mul_sqrt_quartic_ds_left hr₀ hr₁ hr₁₂ hr₂₃ hr, XiHat_ds_apply,
    sinDeltaHat_ds_apply, kappaHat_ds_apply, xiHat_ds_apply,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) lam,
    show lam * (r₃ - r₁) * (r₂ - r₀) = lam * ((r₃ - r₁) * (r₂ - r₀)) by ring,
    Real.sqrt_mul hlam.le]
  have hne : √(2 : ℝ) ≠ 0 ∧ √lam ≠ 0 ∧ √((r₃ - r₁) * (r₂ - r₀)) ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr (by norm_num)).ne', (Real.sqrt_pos.mpr hlam).ne',
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))).ne'⟩
  field_simp [hne.1, hne.2.1, hne.2.2, hr₀.ne, hr₁.ne']; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Integral representation of `XiTilde_ds` via `(1454)`. -/
theorem XiTilde_ds_eq_integral {ℓ lam r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r =
      (ℓ / √(2 * lam)) *
        ∫ τ in r..r₂, 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))) := by
  rw [intervalIntegral.integral_symm r₂ r,
    integral_inv_id_mul_sqrt_quartic_ds_right hr₀ hr₁ hr₁₂ hr₂₃ hr, XiTilde_ds_apply,
    sinDeltaTilde_ds_apply, kappaHat_ds_apply, xiTilde_ds_apply,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) lam,
    show lam * (r₃ - r₁) * (r₂ - r₀) = lam * ((r₃ - r₁) * (r₂ - r₀)) by ring,
    Real.sqrt_mul hlam.le]
  have hne : √(2 : ℝ) ≠ 0 ∧ √lam ≠ 0 ∧ √((r₃ - r₁) * (r₂ - r₀)) ≠ 0 :=
    ⟨(Real.sqrt_pos.mpr (by norm_num)).ne', (Real.sqrt_pos.mpr hlam).ne',
      (Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))).ne'⟩
  field_simp [hne.1, hne.2.1, hne.2.2, (hr₁.trans hr₁₂).ne', ((hr₁.trans hr₁₂).trans hr₂₃).ne']
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- Radial derivative of `XiHat_ds`: `d/dr XiHat_ds = +ℓ / (r √(2 λ W))`. Uses the repaired
`+1/2` sign in `hasDerivAt_legendreF_quartic_ds` (cf. `erratum_dS_deriv_legendreF_neg`). -/
theorem hasDerivAt_XiHat_ds {ℓ lam r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    HasDerivAt (XiHat_ds ℓ lam r₀ r₁ r₂ r₃)
      (ℓ / (r * √(2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)))) r := by
  have hF := hasDerivAt_legendreF_quartic_ds hr₀ hr₁ hr₁₂ hr₂₃ hr
  have hPi := hasDerivAt_legendrePi_quartic_ds hr₀ hr₁ hr₁₂ hr₂₃ hr
  have hcomb := (((hF.const_mul r₁).sub (hPi.const_mul (r₁ - r₀))).const_mul (√2 * ℓ)).div_const
    (r₀ * r₁ * √(lam * (r₃ - r₁) * (r₂ - r₀)))
  refine (hcomb.congr_of_eventuallyEq (.of_forall fun u ↦ by
    simp only [XiHat_ds_apply, sinDeltaHat_ds_apply, kappaHat_ds_apply, xiHat_ds_apply,
      Pi.sub_apply])).congr_deriv ?_
  have ⟨hr₀₂, hr₁₃, hrp⟩ : 0 < r₂ - r₀ ∧ 0 < r₃ - r₁ ∧ 0 < r :=
    ⟨by linarith, by linarith, hr₁.trans hr.1⟩
  have hW : 0 < (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) :=
    mul_pos (mul_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.1])) (by linarith [hr.2]))
      (by linarith [hr.2])
  rw [Real.sqrt_div (mul_nonneg hr₀₂.le hr₁₃.le), Real.sqrt_mul hr₀₂.le (r₃ - r₁),
    show lam * (r₃ - r₁) * (r₂ - r₀) = lam * ((r₃ - r₁) * (r₂ - r₀)) by ring,
    Real.sqrt_mul hlam.le, Real.sqrt_mul hr₁₃.le (r₂ - r₀),
    show 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) =
      (2 * lam) * ((r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * lam), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hr₀.ne, hr₁.ne', hrp.ne', (by linarith : r₁ - r₀ ≠ 0),
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hlam).ne',
    (Real.sqrt_pos.mpr hr₀₂).ne', (Real.sqrt_pos.mpr hr₁₃).ne', (Real.sqrt_pos.mpr hW).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Derivative of `XiHat_ds` expressed in terms of `Q_ds`. -/
theorem hasDerivAt_XiHat_ds_Q {ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) :
    HasDerivAt (XiHat_ds ℓ lam r₀ r₁ r₂ r₃) (ℓ / (r * √(Q_ds ℓ k lam ℰ r))) r := by
  rw [hpoly]; exact hasDerivAt_XiHat_ds hlam hr₀ hr₁ hr₁₂ hr₂₃ hr

private lemma intervalIntegrable_ds_left {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    IntervalIntegrable (fun τ ↦ 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))))
      volume r₁ r := by
  have hg : ContinuousOn (fun u ↦ 1 / (u * √((u - r₀) * (r₂ - u) * (r₃ - u)))) (Icc r₁ r) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ mul_ne_zero (hr₁.trans_le hu.1).ne'
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith [hu.1]) (by linarith [hu.2, hr.2]))
        (by linarith [hu.2, hr.2]))).ne'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hi : IntervalIntegrable (fun x : ℝ ↦ C * (x - r₁) ^ (-1 / 2 : ℝ)) volume r₁ r := by
    simpa only [zero_add, sub_add_cancel] using ((intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := r - r₁) (by norm_num : (-1 : ℝ) < -1 / 2)).comp_sub_right r₁).const_mul C
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hi).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x - r₁ := sub_pos.mpr hx.1
  have hfg : 1 / (x * √((x - r₀) * (x - r₁) * (r₂ - x) * (r₃ - x))) =
      (1 / (x * √((x - r₀) * (r₂ - x) * (r₃ - x)))) / √(x - r₁) := by
    rw [show (x - r₀) * (x - r₁) * (r₂ - x) * (r₃ - x) =
      ((x - r₀) * (r₂ - x) * (r₃ - x)) * (x - r₁) by ring,
      Real.sqrt_mul (mul_pos (mul_pos (by linarith [hx.1]) (by linarith [hx.2, hr.2]))
        (by linarith [hx.2, hr.2])).le, ← mul_assoc, div_div]
  rw [Real.norm_eq_abs, hfg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hx0),
    div_eq_mul_inv, Real.sqrt_eq_rpow (x - r₁), ← Real.rpow_neg hx0.le,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2.le⟩) (Real.rpow_nonneg hx0.le _)

private lemma intervalIntegrable_ds_right {r₀ r₁ r₂ r₃ r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    IntervalIntegrable (fun τ ↦ 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ))))
      volume r r₂ := by
  have hg : ContinuousOn (fun u ↦ 1 / (u * √((u - r₀) * (u - r₁) * (r₃ - u)))) (Icc r r₂) :=
    continuousOn_const.div (by fun_prop) fun u hu ↦ mul_ne_zero (hr₁.trans (hr.1.trans_le hu.1)).ne'
      (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith [hu.1, hr.1])
        (by linarith [hu.1, hr.1])) (by linarith [hu.2]))).ne'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hi : IntervalIntegrable (fun x : ℝ ↦ C * (r₂ - x) ^ (-1 / 2 : ℝ)) volume r r₂ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ C * u ^ (-1 / 2 : ℝ)) volume 0 (r₂ - r) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul C
    simpa only [sub_zero, sub_sub_cancel] using (h0.comp_sub_left r₂).symm
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2.le).mp hi).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < r₂ - x := sub_pos.mpr hx.2
  have hfg : 1 / (x * √((x - r₀) * (x - r₁) * (r₂ - x) * (r₃ - x))) =
      (1 / (x * √((x - r₀) * (x - r₁) * (r₃ - x)))) / √(r₂ - x) := by
    rw [show (x - r₀) * (x - r₁) * (r₂ - x) * (r₃ - x) =
      ((x - r₀) * (x - r₁) * (r₃ - x)) * (r₂ - x) by ring,
      Real.sqrt_mul (mul_pos (mul_pos (by linarith [hx.1, hr.1])
        (by linarith [hx.1, hr.1])) (by linarith [hx.2])).le, ← mul_assoc, div_div]
  rw [Real.norm_eq_abs, hfg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hx0),
    div_eq_mul_inv, Real.sqrt_eq_rpow (r₂ - x), ← Real.rpow_neg hx0.le,
    show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using hC x ⟨hx.1.le, hx.2.le⟩) (Real.rpow_nonneg hx0.le _)

/-- Complementary phase identity: `XiHat_ds(r) + XiTilde_ds(r) = XiHat_ds(r₂)` on `(r₁, r₂)`. -/
theorem XiHat_ds_add_XiTilde_ds {ℓ lam r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂) :
    XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r + XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r =
      XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r₂ := by
  let f : ℝ → ℝ := fun τ ↦ 1 / (τ * √((τ - r₀) * (τ - r₁) * (r₂ - τ) * (r₃ - τ)))
  have hsum : ∀ u ∈ Ioo r₁ r₂,
      XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u + XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ u =
        (ℓ / √(2 * lam)) * ∫ τ in r₁..r₂, f τ := fun u hu ↦ by
    rw [XiHat_ds_eq_integral hlam hr₀ hr₁ hr₁₂ hr₂₃ hu,
      XiTilde_ds_eq_integral hlam hr₀ hr₁ hr₁₂ hr₂₃ hu, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_ds_left hr₀ hr₁ hr₂₃ hu)
        (intervalIntegrable_ds_right hr₀ hr₁ hr₂₃ hu)]
  have hκ2 : kappaHat_ds r₀ r₁ r₂ r₃ ^ 2 < 1 := by
    rw [kappaHat_ds_apply, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by linarith))), div_lt_one (mul_pos (by linarith) (by linarith))]
    nlinarith
  have hξh : xiHat_ds r₀ r₁ r₂ < 1 := by
    rw [xiHat_ds_apply]
    exact lt_trans (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr₀ (by linarith))
      (mul_pos hr₁ (by linarith))) one_pos
  have hξt : xiTilde_ds r₁ r₂ r₃ < 1 := by
    rw [xiTilde_ds_apply, div_lt_one (mul_pos (hr₁.trans hr₁₂) (by linarith))]; nlinarith
  have hcHat : ContinuousAt (XiHat_ds ℓ lam r₀ r₁ r₂ r₃) r₂ := by
    have hs : ContinuousAt (sinDeltaHat_ds r₀ r₁ r₂) r₂ := by
      simp only [sinDeltaHat_ds_def]
      exact Real.continuous_sqrt.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by linarith) (by linarith)))
    simp only [XiHat_ds_def]
    exact (continuousAt_const.mul
      ((((TauCeti.Real.continuous_legendreF hκ2).continuousAt.comp
          (Real.continuous_arcsin.continuousAt.comp hs)).const_mul _).sub
        (((TauCeti.Real.continuous_legendrePi hκ2 hξh).continuousAt.comp
          (Real.continuous_arcsin.continuousAt.comp hs)).const_mul _))).div_const _
  have hcTilde : ContinuousAt (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃) r₂ := by
    have hs : ContinuousAt (sinDeltaTilde_ds r₁ r₂ r₃) r₂ := by
      simp only [sinDeltaTilde_ds_def]
      exact Real.continuous_sqrt.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (by linarith) (by linarith)))
    simp only [XiTilde_ds_def]
    exact (continuousAt_const.mul
      ((((TauCeti.Real.continuous_legendreF hκ2).continuousAt.comp
          (Real.continuous_arcsin.continuousAt.comp hs)).const_mul _).add
        (((TauCeti.Real.continuous_legendrePi hκ2 hξt).continuousAt.comp
          (Real.continuous_arcsin.continuousAt.comp hs)).const_mul _))).div_const _
  have htend1 : Tendsto (fun u ↦ XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u + XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ u)
      (𝓝[<] r₂) (𝓝 (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r₂)) := by
    have h0 := (hcHat.add hcTilde).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio r₂))
    simp only [Pi.add_apply, XiTilde_ds_at_r2, add_zero] at h0
    exact h0
  have htend2 : Tendsto (fun u ↦ XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u + XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ u)
      (𝓝[<] r₂) (𝓝 ((ℓ / √(2 * lam)) * ∫ τ in r₁..r₂, f τ)) :=
    tendsto_const_nhds.congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsLT hr₁₂) fun u hu ↦ (hsum u hu).symm)
  rw [hsum r hr, tendsto_nhds_unique htend2 htend1]

/-- Radial derivative of `XiTilde_ds`: `d/dr XiTilde_ds = -ℓ / (r √(Q_ds))`. -/
theorem hasDerivAt_XiTilde_ds_Q {ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r)) :
    HasDerivAt (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃) (-(ℓ / (r * √(Q_ds ℓ k lam ℰ r)))) r := by
  have hev : XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ =ᶠ[𝓝 r]
      (fun u ↦ XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r₂ - XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun u hu ↦ by
      linarith [XiHat_ds_add_XiTilde_ds (ℓ := ℓ) hlam hr₀ hr₁ hr₁₂ hr₂₃ hu]
  exact ((hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hr hpoly).const_sub _).congr_of_eventuallyEq
    hev

/-! ### Section 3: Complex Solutions & Erratum `(1427)` -/

/-- Repaired complex solutions `h_{±,ℂ}(r) = (r / √Q) exp (±i XiHat_ds(r))` `(1427)`. -/
noncomputable def hComplex_ds (σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) : ℂ :=
  ((r / √(Q_ds ℓ k lam ℰ r) : ℝ) : ℂ) *
    Complex.exp (((σ * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℂ) * Complex.I)
theorem hComplex_ds_def : hComplex_ds = fun σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r ↦
    ((r / √(Q_ds ℓ k lam ℰ r) : ℝ) : ℂ) *
      Complex.exp (((σ * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℂ) * Complex.I) := by rfl
@[simp, grind =] theorem hComplex_ds_apply (σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) :
    hComplex_ds σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r =
      ((r / √(Q_ds ℓ k lam ℰ r) : ℝ) : ℂ) *
        Complex.exp (((σ * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℂ) * Complex.I) := by rfl

/-- Repaired `(1427)`: `hComplex_ds σ` (`σ = ±1`) satisfies the complex ODE `(equah)`. -/
theorem hComplex_ds_solves_equah {σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hσ : σ ^ 2 = 1)
    (hlam : 0 < lam) (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hr : r ∈ Ioo r₁ r₂)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) :
    ∃ h' : ℝ → ℂ, HasDerivAt (hComplex_ds σ ℓ k lam ℰ r₀ r₁ r₂ r₃) (h' r) r ∧
      ∃ h'' : ℂ, HasDerivAt h' h'' r ∧
        h'' + (P1_ds ℓ k lam ℰ r : ℂ) * h' r +
          (P2_ds ℓ k lam ℰ r : ℂ) * hComplex_ds σ ℓ k lam ℰ r₀ r₁ r₂ r₃ r = 0 := by
  have hrp : 0 < r := hr₁.trans hr.1
  have hQ : 0 < Q_ds ℓ k lam ℰ r := by
    rw [hpoly r]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])) (by linarith [hr.2])
  obtain ⟨w', hw, hric⟩ := w_ds_solves_riccati hσ hrp.ne' hQ
  have hΦ : ∀ᶠ ρ in 𝓝 r,
      HasDerivAt (fun u ↦ ((σ * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u : ℝ) : ℂ) * Complex.I)
        (w_ds σ ℓ k lam ℰ ρ) ρ :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
      have hd := (hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hρ (hpoly ρ)).const_mul σ
      refine ((hd.ofReal_comp).mul_const Complex.I).congr_deriv ?_
      rw [w_ds_apply]; push_cast; ring
  obtain ⟨hh, h'', hh', heq⟩ := equah_ansatz_ds_eq_riccati hrp.ne' hQ hΦ hw
  refine ⟨_, hh.congr_of_eventuallyEq (.of_forall fun u ↦ hComplex_ds_apply ..), h'', hh', ?_⟩
  simpa only [hComplex_ds_apply, hric, mul_zero] using heq

/-- Refutation of erratum `(1427)`: the printed formula
`r exp(π i XiHat(r)) / √Q` fails the complex ODE `(equah)` at every `r ∈ (r₁, r₂)` whenever
`ℓ ≠ 0`, with nonzero residual `(1 - π²) ℓ² / (r² Q) * h`. -/
theorem erratum_XidS_pi_factor {ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hℓ : ℓ ≠ 0) (hlam : 0 < lam)
    (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) :
    let h_paper : ℝ → ℂ := fun u ↦
      ((u / √(Q_ds ℓ k lam ℰ u) : ℝ) : ℂ) *
        Complex.exp (((Real.pi * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u : ℝ) : ℂ) * Complex.I)
    ∃ h' : ℝ → ℂ, HasDerivAt h_paper (h' r) r ∧
      ∃ h'' : ℂ, HasDerivAt h' h'' r ∧
        h'' + (P1_ds ℓ k lam ℰ r : ℂ) * h' r + (P2_ds ℓ k lam ℰ r : ℂ) * h_paper r ≠ 0 := by
  intro h_paper
  have hrp : 0 < r := hr₁.trans hr.1
  have hQ : 0 < Q_ds ℓ k lam ℰ r := by
    rw [hpoly r]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])) (by linarith [hr.2])
  obtain ⟨w', hw, hric⟩ := w_ds_solves_riccati (σ := 1) (by norm_num) hrp.ne' hQ
  have hΦ : ∀ᶠ ρ in 𝓝 r,
      HasDerivAt (fun u ↦ ((Real.pi * XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u : ℝ) : ℂ) * Complex.I)
        ((Real.pi : ℂ) * w_ds 1 ℓ k lam ℰ ρ) ρ :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
      have hd := (hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hρ (hpoly ρ)).const_mul Real.pi
      refine ((hd.ofReal_comp).mul_const Complex.I).congr_deriv ?_
      rw [w_ds_apply]; push_cast; ring
  obtain ⟨hh, h'', hh', heq⟩ :=
    equah_ansatz_ds_eq_riccati hrp.ne' hQ hΦ (hw.const_mul (Real.pi : ℂ))
  refine ⟨_, hh, h'', hh', ?_⟩
  rw [heq]
  have hres : (((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * w' + ((Real.pi : ℂ) * w_ds 1 ℓ k lam ℰ r) ^ 2) +
      (((r * (6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2) : ℝ) : ℂ)) *
        ((Real.pi : ℂ) * w_ds 1 ℓ k lam ℰ r) + ((ℓ ^ 2 : ℝ) : ℂ) =
      (((1 - Real.pi ^ 2) * ℓ ^ 2 : ℝ) : ℂ) := by
    have h1 : (((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ)) * w_ds 1 ℓ k lam ℰ r ^ 2 =
        -((ℓ ^ 2 : ℝ) : ℂ) := by
      rw [w_ds_sq (by norm_num) hQ, mul_neg, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hrp.ne') hQ.ne')]
    have hlin : (((r ^ 2 * Q_ds ℓ k lam ℰ r : ℝ) : ℂ)) * w' +
        (((r * (6 * lam * r ^ 4 + 4 * ℰ * r ^ 2 + 3 * k * r - ℓ ^ 2) : ℝ) : ℂ)) *
          w_ds 1 ℓ k lam ℰ r = 0 := by linear_combination hric - h1
    rw [show (((1 - Real.pi ^ 2) * ℓ ^ 2 : ℝ) : ℂ) =
      ((ℓ ^ 2 : ℝ) : ℂ) - (Real.pi : ℂ) ^ 2 * ((ℓ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    linear_combination (Real.pi : ℂ) * hlin + (Real.pi : ℂ) ^ 2 * h1
  rw [hres]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_ne_zero hrp.ne' (Real.sqrt_pos.mpr hQ).ne'))
      (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hrp.ne') hQ.ne')))
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by nlinarith [Real.two_le_pi]) (pow_ne_zero 2 hℓ)))

/-! ### Section 4: Real Solutions `(g_ds, h_ds)`, Errata `(1437)`/`(1448)`, and LRL Conservation -/

/-- First linearly independent real solution `h₁(r)` `(1432)`. -/
noncomputable def h1_ds (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  r * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r)
theorem h1_ds_def : h1_ds = fun ℓ k lam ℰ r₀ r₁ r₂ r₃ r ↦
    r * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl
@[simp, grind =] theorem h1_ds_apply (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) :
    h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r =
      r * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl

/-- Second linearly independent real solution `h₂(r)` `(1433)`. -/
noncomputable def h2_ds (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  r * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r)
theorem h2_ds_def : h2_ds = fun ℓ k lam ℰ r₀ r₁ r₂ r₃ r ↦
    r * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl
@[simp, grind =] theorem h2_ds_apply (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) :
    h2_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r =
      r * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl

/-- General real solution `h(r) = c₁ h₁(r) + c₂ h₂(r)` `(1570)`. -/
noncomputable def h_ds (c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  c₁ * h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r + c₂ * h2_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r
theorem h_ds_def : h_ds = fun c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r ↦
    c₁ * h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r + c₂ * h2_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r := by rfl
@[simp, grind =] theorem h_ds_apply (c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) :
    h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r =
      c₁ * h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r + c₂ * h2_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r := by rfl

/-- First radial function `g₁(r) = (ℓ/r) sin XiHat(r)` `(1446)`. -/
noncomputable def g1_ds (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  (ℓ / r) * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)
theorem g1_ds_def : g1_ds = fun ℓ lam r₀ r₁ r₂ r₃ r ↦
    (ℓ / r) * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl
@[simp, grind =] theorem g1_ds_apply (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    g1_ds ℓ lam r₀ r₁ r₂ r₃ r = (ℓ / r) * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl

/-- Repaired second radial function `g₂(r) = -(ℓ/r) cos XiHat(r)` (repairing `(1448)`). -/
noncomputable def g2_ds (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  -(ℓ / r) * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)
theorem g2_ds_def : g2_ds = fun ℓ lam r₀ r₁ r₂ r₃ r ↦
    -(ℓ / r) * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl
@[simp, grind =] theorem g2_ds_apply (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    g2_ds ℓ lam r₀ r₁ r₂ r₃ r = -(ℓ / r) * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl

/-- Repaired general radial function `g(r) = (ℓ/r)(c₁ sin XiHat - c₂ cos XiHat)`
(repairing boxed `(1569)`). -/
noncomputable def g_ds (c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  (ℓ / r) * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) -
    c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r))
theorem g_ds_def : g_ds = fun c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r ↦
    (ℓ / r) * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) -
      c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)) := by rfl
@[simp, grind =] theorem g_ds_apply (c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r =
      (ℓ / r) * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) -
        c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)) := by rfl

/-- Exact factored form of `gFromH` for the de Sitter potential (repairing the `h` coefficient
in `(1437)` from `(ℓ² - 2 k r - 2 λ r⁴)/r²` to `(-ℓ² + k r - 2 λ r⁴)/r²`). -/
theorem gFromH_ds_eq {ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hr : r ≠ 0)
    (hpoly : Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))
    (h h' : ℝ → ℝ) :
    gFromH (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) ℰ h h' r =
      -(2 * lam / r) * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) * h' r +
        ((-ℓ ^ 2 + k * r - 2 * lam * r ^ 4) / r ^ 2) * h r := by
  rw [gFromH_apply, sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hr, hpoly, V_eff'_ds_apply]
  field_simp [hr]; ring

/-- Refutation of erratum `(1437)`: the printed `h(r)` coefficient `(ℓ² - 2 k r - 2 λ r⁴)/r²`
disagrees with `gFromH` whenever `2 ℓ² ≠ 3 k r` and `h(r) ≠ 0`. -/
theorem erratum_gFromH_ds_formula {ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hr : r ≠ 0)
    (hpoly : Q_ds ℓ k lam ℰ r = 2 * lam * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r))
    {h h' : ℝ → ℝ} (hh : h r ≠ 0) (hne : 2 * ℓ ^ 2 ≠ 3 * k * r) :
    -(2 * lam / r) * (r - r₀) * (r - r₁) * (r₂ - r) * (r₃ - r) * h' r +
        ((ℓ ^ 2 - 2 * k * r - 2 * lam * r ^ 4) / r ^ 2) * h r ≠
      gFromH (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) ℰ h h' r := by
  rw [gFromH_ds_eq hr hpoly h h']
  intro heq
  have h1 : ((2 * ℓ ^ 2 - 3 * k * r) / r ^ 2) * h r = 0 := by
    have : ((ℓ ^ 2 - 2 * k * r - 2 * lam * r ^ 4) / r ^ 2) * h r -
        ((-ℓ ^ 2 + k * r - 2 * lam * r ^ 4) / r ^ 2) * h r = 0 := by linarith
    convert this using 1; field_simp [hr]; ring
  exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero 2 hr)) hh h1

/-- Derivative of `h_ds` and exact reconstruction `gFromH = g_ds` on `(r₁, r₂)`. -/
theorem hasDerivAt_h_ds_and_gFromH {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam)
    (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) :
    ∃ h' : ℝ → ℝ, HasDerivAt (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) (h' r) r ∧
      gFromH (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) ℰ
        (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) h' r =
        g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r := by
  have hrp : 0 < r := hr₁.trans hr.1
  have hQ : 0 < Q_ds ℓ k lam ℰ r := by
    rw [hpoly r]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])) (by linarith [hr.2])
  have hEV : 0 < ℰ - V_eff_ds ℓ k lam r := by
    rw [sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hrp.ne']; positivity
  have hXi := hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hr (hpoly r)
  have htrig : HasDerivAt
      (fun u ↦ c₁ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) +
        c₂ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u))
      ((-c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) +
        c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)) * (ℓ / (r * √(Q_ds ℓ k lam ℰ r)))) r := by
    refine (((Real.hasDerivAt_cos _).comp r hXi).const_mul c₁ |>.add
      (((Real.hasDerivAt_sin _).comp r hXi).const_mul c₂)).congr_deriv (by ring)
  have hh_d : HasDerivAt (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) _ r :=
    ((hasDerivAt_r_div_sqrt_Q_ds hQ).mul htrig).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp only [Pi.mul_apply, h_ds_apply, h1_ds_apply, h2_ds_apply]; ring)
  refine ⟨fun _ ↦ _, hh_d, ?_⟩
  have hsq_eq : (fun u ↦ √(2 * (ℰ - V_eff_ds ℓ k lam u)) * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ u)
      =ᶠ[𝓝 r]
      (fun u ↦ c₁ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) +
        c₂ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u)) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun u hu ↦ by
      have hup : 0 < u := hr₁.trans hu.1
      have hQu : 0 < Q_ds ℓ k lam ℰ u := by
        rw [hpoly u]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
          (by linarith [hu.1])) (by linarith [hu.1])) (by linarith [hu.2])) (by linarith [hu.2])
      dsimp only
      rw [sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hup.ne',
        show 2 * (Q_ds ℓ k lam ℰ u / (2 * u ^ 2)) = Q_ds ℓ k lam ℰ u / u ^ 2 by ring,
        Real.sqrt_div hQu.le, Real.sqrt_sq hup.le, h_ds_apply, h1_ds_apply, h2_ds_apply]
      field_simp [hup.ne', (Real.sqrt_pos.mpr hQu).ne']
  rw [gFromH_eq_deriv_sqrt hEV (hasDerivAt_V_eff_ds ℓ k lam hrp.ne') hh_d
      (htrig.congr_of_eventuallyEq hsq_eq),
    sub_V_eff_ds_eq_Q_div ℓ k lam ℰ hrp.ne',
    show 2 * (Q_ds ℓ k lam ℰ r / (2 * r ^ 2)) = Q_ds ℓ k lam ℰ r / r ^ 2 by ring,
    Real.sqrt_div hQ.le, Real.sqrt_sq hrp.le, g_ds_apply]
  field_simp [hrp.ne', (Real.sqrt_pos.mpr hQ).ne']; ring

/-- Repaired `(g_ds, h_ds)` satisfies both `(e1)` and `(e2)` on `(r₁, r₂)`. -/
theorem e1_e2_g_h_ds {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) :
    ∃ h' g' : ℝ,
      HasDerivAt (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) h' r ∧
      HasDerivAt (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃) g' r ∧
      2 * (ℰ - V_eff_ds ℓ k lam r) * h' -
        V_eff'_ds ℓ k lam r * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r +
        g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r / r = 0 ∧
      (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r + r * g') -
        ℓ ^ 2 / r ^ 2 * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r = 0 := by
  have hrp : 0 < r := hr₁.trans hr.1
  have hQ : 0 < Q_ds ℓ k lam ℰ r := by
    rw [hpoly r]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])) (by linarith [hr.2])
  obtain ⟨hf', hh_d, hg_eq⟩ := hasDerivAt_h_ds_and_gFromH (c₁ := c₁) (c₂ := c₂) hlam hr₀ hr₁ hr₁₂
    hr₂₃ hr hpoly
  have he1 : 2 * (ℰ - V_eff_ds ℓ k lam r) * hf' r -
      V_eff'_ds ℓ k lam r * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r +
      g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r / r = 0 := by
    rw [← hg_eq]; exact e1_gFromH _ _ _ _ ℰ hrp.ne'
  have hXi := hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hr (hpoly r)
  have hrg : HasDerivAt (fun u ↦ u * g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ u)
      (ℓ ^ 2 / r ^ 2 * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r) r := by
    have hev : (fun u ↦ u * g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ u) =ᶠ[𝓝 r]
        (fun u ↦ ℓ * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) -
          c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u))) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hrp) fun u hu ↦ by
        dsimp only; rw [g_ds_apply]; field_simp [hu.ne']
    have hd := ((((Real.hasDerivAt_sin _).comp r hXi).const_mul c₁).sub
      (((Real.hasDerivAt_cos _).comp r hXi).const_mul c₂)).const_mul ℓ
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [h_ds_apply, h1_ds_apply, h2_ds_apply]
    field_simp [hrp.ne', (Real.sqrt_pos.mpr hQ).ne']; ring
  have hg_d : HasDerivAt (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃)
      ((ℓ ^ 2 / r ^ 2 * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r -
        g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r) / r) r := by
    have hev : g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ =ᶠ[𝓝 r]
        (fun u ↦ (u * g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ u) / u) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hrp) fun u hu ↦ by field_simp [hu.ne']
    refine ((hrg.div (hasDerivAt_id r) hrp.ne').congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [id_eq]; field_simp [hrp.ne']
  exact ⟨hf' r, _, hh_d, hg_d, he1, by field_simp [hrp.ne']; ring⟩

/-- Refutation of errata `(1448)` and boxed `(1569)`: the printed sign
`g_paper(r) = (ℓ/r)(c₁ sin XiHat + c₂ cos XiHat)` (in particular `g₂(r) = +(ℓ/r) cos XiHat` for
`c₁ = 0, c₂ = 1`) violates `(e1) ∧ (e2)` at every `r ∈ (r₁, r₂)` whenever `c₂ ≠ 0` and `ℓ ≠ 0`. -/
theorem erratum_g2_and_boxed_g_ds_sign {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ} (hc₂ : c₂ ≠ 0)
    (hℓ : ℓ ≠ 0) (hlam : 0 < lam) (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₂₃ : r₂ < r₃) (hr : r ∈ Ioo r₁ r₂)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) :
    let g_paper : ℝ → ℝ := fun u ↦
      (ℓ / u) * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) +
        c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u))
    ∀ h' g' : ℝ,
      HasDerivAt (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) h' r →
      HasDerivAt g_paper g' r →
      ¬ (2 * (ℰ - V_eff_ds ℓ k lam r) * h' -
          V_eff'_ds ℓ k lam r * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r + g_paper r / r = 0 ∧
        (g_paper r + r * g') -
          ℓ ^ 2 / r ^ 2 * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r = 0) := by
  intro g_paper h' g' hh' hg' ⟨he1_p, he2_p⟩
  have hrp : 0 < r := hr₁.trans hr.1
  have hQ : 0 < Q_ds ℓ k lam ℰ r := by
    rw [hpoly r]; exact mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (by linarith [hr.1])) (by linarith [hr.1])) (by linarith [hr.2])) (by linarith [hr.2])
  obtain ⟨h'0, _, hh0, _, he1_0, _⟩ := e1_e2_g_h_ds (c₁ := c₁) (c₂ := c₂) hlam hr₀ hr₁ hr₁₂ hr₂₃
    hr hpoly
  have hh_eq : h' = h'0 := hh'.unique hh0
  have hcos : Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) = 0 := by
    have hdiff : (g_paper r - g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃ r) / r = 0 := by
      rw [hh_eq] at he1_p; rw [sub_div]; linarith
    have h1 : (2 * c₂ * ℓ / r ^ 2) * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) = 0 := by
      convert hdiff using 1; dsimp only [g_paper]; rw [g_ds_apply]; field_simp [hrp.ne']; ring
    exact (mul_eq_zero.mp h1).resolve_left
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc₂) hℓ) (pow_ne_zero 2 hrp.ne'))
  have hXi := hasDerivAt_XiHat_ds_Q hlam hr₀ hr₁ hr₁₂ hr₂₃ hr (hpoly r)
  have hrg_p : HasDerivAt (fun u ↦ u * g_paper u)
      (ℓ * (c₁ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) -
        c₂ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)) * (ℓ / (r * √(Q_ds ℓ k lam ℰ r)))) r := by
    have hev : (fun u ↦ u * g_paper u) =ᶠ[𝓝 r]
        (fun u ↦ ℓ * (c₁ * Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u) +
          c₂ * Real.cos (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u))) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hrp) fun u hu ↦ by
        dsimp only [g_paper]; field_simp [hu.ne']
    exact ((((((Real.hasDerivAt_sin _).comp r hXi).const_mul c₁).add
      (((Real.hasDerivAt_cos _).comp r hXi).const_mul c₂)).const_mul ℓ).congr_of_eventuallyEq
      hev).congr_deriv (by ring)
  have hrg_eq := ((hasDerivAt_id r).mul hg').unique hrg_p
  simp only [id_eq, one_mul] at hrg_eq
  have hsin : Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) = 0 := by
    have h2 : -(2 * c₂ * ℓ ^ 2 / (r * √(Q_ds ℓ k lam ℰ r))) *
        Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r) = 0 := by
      have : g_paper r + r * g' - ℓ ^ 2 / r ^ 2 * h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ r = 0 := he2_p
      rw [hrg_eq, h_ds_apply, h1_ds_apply, h2_ds_apply, hcos] at this
      convert this using 1; field_simp [hrp.ne', (Real.sqrt_pos.mpr hQ).ne']; ring
    exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (div_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hc₂) (pow_ne_zero 2 hℓ))
      (mul_ne_zero hrp.ne' (Real.sqrt_pos.mpr hQ).ne')))
  have h1 := Real.sin_sq_add_cos_sq (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r)
  rw [hsin, hcos] at h1; norm_num at h1

/-- Conservation of the de Sitter generalized LRL vector `genLRL (g_ds c₁ c₂) (h_ds c₁ c₂)`
along any central-force trajectory with `‖r t‖ ∈ (r₁, r₂)`. -/
theorem hasDerivAt_genLRL_ds_zero {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ : ℝ} (hlam : 0 < lam)
    (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u))
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : (1 : ℝ) • r'' t = ((-(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖)) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_ds ℓ k lam ‖r t‖ = ℰ)
    (hmem : ‖r t‖ ∈ Ioo r₁ r₂) :
    HasDerivAt (fun s ↦ genLRL (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃)
      (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) (r s) (r' s)) 0 t := by
  have hnorm_pos : 0 < ‖r t‖ := hr₁.trans hmem.1
  have hrt : r t ≠ 0 := norm_pos_iff.mp hnorm_pos
  obtain ⟨h', g', hh_d, hg_d, he1, he2⟩ := e1_e2_g_h_ds (c₁ := c₁) (c₂ := c₂) hlam hr₀ hr₁ hr₁₂
    hr₂₃ hmem hpoly
  have hf : -(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖) =
      -(1 : ℝ) * (V_eff'_ds ℓ k lam ‖r t‖ + ℓ ^ 2 / ‖r t‖ ^ 3) := by
    rw [V_eff'_ds_apply]; field_simp [hnorm_pos.ne']; ring
  exact hasDerivAt_genLRL_zero (m := 1) (f := fun u ↦ -(k / u ^ 2 - 2 * lam * u)) one_ne_zero hr
    hr' hrt hNL hℓ hf hE hg_d hh_d he1 he2

/-- Squared modulus identity: `‖𝒜‖² = (c₁² + c₂²) ℓ²` for the de Sitter LRL vector. -/
theorem norm_sq_genLRL_ds {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ : ℝ} {r r' : Vec3}
    (hr : r ≠ 0) (hQ : 0 < Q_ds ℓ k lam ℰ ‖r‖)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ds ℓ k lam ‖r‖ = ℰ) :
    ‖genLRL (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃) (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ ^ 2 =
      (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 := by
  rw [norm_sq_genLRL_energy _ _ (V_eff_ds ℓ k lam) hℓ hE,
    sub_V_eff_ds_eq_Q_div ℓ k lam ℰ (norm_ne_zero_iff.mpr hr),
    g_ds_apply, h_ds_apply, h1_ds_apply, h2_ds_apply]
  set θ := XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖
  have htrig : (c₁ * Real.sin θ - c₂ * Real.cos θ) ^ 2 +
      (c₁ * Real.cos θ + c₂ * Real.sin θ) ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    linear_combination (c₁ ^ 2 + c₂ ^ 2) * Real.sin_sq_add_cos_sq θ
  field_simp [norm_ne_zero_iff.mpr hr, (Real.sqrt_pos.mpr hQ).ne']
  rw [Real.sq_sqrt hQ.le]
  linear_combination ℓ ^ 2 * Q_ds ℓ k lam ℰ ‖r‖ * htrig

/-- Constant modulus `‖𝒜‖ = ℓ` (`L1448`) when `c₁² + c₂² = 1` and `0 ≤ ℓ`. -/
theorem norm_genLRL_ds_eq {c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃ : ℝ} {r r' : Vec3}
    (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (hℓ0 : 0 ≤ ℓ) (hr : r ≠ 0) (hQ : 0 < Q_ds ℓ k lam ℰ ‖r‖)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ds ℓ k lam ‖r‖ = ℰ) :
    ‖genLRL (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃) (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ = ℓ := by
  have hsq := norm_sq_genLRL_ds (c₁ := c₁) (c₂ := c₂) (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃)
    hr hQ hℓ hE
  rw [hc, one_mul] at hsq
  nlinarith [norm_nonneg (genLRL (g_ds c₁ c₂ ℓ lam r₀ r₁ r₂ r₃)
    (h_ds c₁ c₂ ℓ k lam ℰ r₀ r₁ r₂ r₃) r r')]

/-! ### Section 5: Left and Right Implicit Orbit Equations `(1450)`, `(1521)`, `(1463)` -/

/-- Right-turning-point real solution `h₁̃(r) = r cos(XiTilde_ds r) / √Q` matching `(1463)`. -/
noncomputable def h1Tilde_ds (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  r * Real.cos (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r)
theorem h1Tilde_ds_def : h1Tilde_ds = fun ℓ k lam ℰ r₀ r₁ r₂ r₃ r ↦
    r * Real.cos (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl
@[simp, grind =] theorem h1Tilde_ds_apply (ℓ k lam ℰ r₀ r₁ r₂ r₃ r : ℝ) :
    h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ r =
      r * Real.cos (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r) / √(Q_ds ℓ k lam ℰ r) := by rfl

/-- Right-turning-point radial function `g₁̃(r) = -(ℓ/r) sin(XiTilde_ds r)` matching `(1463)`. -/
noncomputable def g1Tilde_ds (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) : ℝ :=
  -(ℓ / r) * Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r)
theorem g1Tilde_ds_def : g1Tilde_ds = fun ℓ lam r₀ r₁ r₂ r₃ r ↦
    -(ℓ / r) * Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl
@[simp, grind =] theorem g1Tilde_ds_apply (ℓ lam r₀ r₁ r₂ r₃ r : ℝ) :
    g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃ r = -(ℓ / r) * Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ r) := by rfl

/-- Left orbit equation `(1450)` and `(1521)`: with `g₁`, `genLRL_orbit_eq` yields
`cos φ = sin (XiHat_ds ‖r‖)`, solved by both `XiHat = π/2 + φ` `(1450)` and
`XiHat = π/2 - φ` `(1521)`. -/
theorem orbit_eq_ds_left {ℓ k lam ℰ r₀ r₁ r₂ r₃ φ : ℝ} {r r' : Vec3} (hℓp : 0 < ℓ)
    (hr : r ≠ 0) (hQ : 0 < Q_ds ℓ k lam ℰ ‖r‖) (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ds ℓ k lam ‖r‖ = ℰ)
    (hφ : ⟪genLRL (g1_ds ℓ lam r₀ r₁ r₂ r₃) (h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r', r⟫_ℝ =
      ‖genLRL (g1_ds ℓ lam r₀ r₁ r₂ r₃) (h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ *
        ‖r‖ * Real.cos φ) :
    Real.cos φ = Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖) ∧
      (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖ = π / 2 + φ →
        Real.cos φ = Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖)) ∧
      (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖ = π / 2 - φ →
        Real.cos φ = Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖)) := by
  have hg : g1_ds ℓ lam r₀ r₁ r₂ r₃ = g_ds 1 0 ℓ lam r₀ r₁ r₂ r₃ := by
    ext u; simp [g1_ds_apply, g_ds_apply]
  have hh : h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ = h_ds 1 0 ℓ k lam ℰ r₀ r₁ r₂ r₃ := by
    ext u; simp [h1_ds_apply, h_ds_apply]
  have hnorm : ‖genLRL (g1_ds ℓ lam r₀ r₁ r₂ r₃) (h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ = ℓ := by
    rw [hg, hh]; exact norm_genLRL_ds_eq (by norm_num) hℓp.le hr hQ hℓ hE
  have horb := genLRL_orbit_eq (g1_ds ℓ lam r₀ r₁ r₂ r₃) (h1_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) hr hφ
  rw [hnorm, g1_ds_apply] at horb
  have hcos : Real.cos φ = Real.sin (XiHat_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖) :=
    mul_left_cancel₀ (div_ne_zero hℓp.ne' (norm_ne_zero_iff.mpr hr))
      (by simpa [mul_div_right_comm] using horb)
  exact ⟨hcos, fun h ↦ by rw [h, add_comm, Real.sin_add_pi_div_two],
    fun h ↦ by rw [h, Real.sin_pi_div_two_sub]⟩

/-- Right-turning-point LRL conservation, modulus `‖𝒜̃‖ = ℓ`, and implicit orbit equation
`(1463)` (`XiTilde_ds = φ - π/2`). -/
theorem orbit_eq_ds_right {ℓ k lam ℰ r₀ r₁ r₂ r₃ φ : ℝ} {r r' : Vec3} (hℓp : 0 < ℓ)
    (hr : r ≠ 0) (hQ : 0 < Q_ds ℓ k lam ℰ ‖r‖) (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_ds ℓ k lam ‖r‖ = ℰ)
    (hφ : ⟪genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃) (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r', r⟫_ℝ =
      ‖genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃) (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ *
        ‖r‖ * Real.cos φ) :
    ‖genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃) (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ = ℓ ∧
      Real.cos φ = -Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖) ∧
      (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖ = φ - π / 2 →
        Real.cos φ = -Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖)) := by
  have hsq : ‖genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃) (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ ^ 2 =
      ℓ ^ 2 := by
    rw [norm_sq_genLRL_energy _ _ (V_eff_ds ℓ k lam) hℓ hE,
      sub_V_eff_ds_eq_Q_div ℓ k lam ℰ (norm_ne_zero_iff.mpr hr),
      g1Tilde_ds_apply, h1Tilde_ds_apply]
    field_simp [norm_ne_zero_iff.mpr hr, (Real.sqrt_pos.mpr hQ).ne']
    rw [Real.sq_sqrt hQ.le]
    linear_combination Q_ds ℓ k lam ℰ ‖r‖ *
      Real.sin_sq_add_cos_sq (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖)
  have hnorm : ‖genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃) (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r'‖ =
      ℓ := by
    nlinarith [norm_nonneg (genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃)
      (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) r r')]
  have horb := genLRL_orbit_eq (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃)
    (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) hr hφ
  rw [hnorm, g1Tilde_ds_apply] at horb
  have hcos : Real.cos φ = -Real.sin (XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ ‖r‖) :=
    mul_left_cancel₀ (div_ne_zero hℓp.ne' (norm_ne_zero_iff.mpr hr)) (by linear_combination horb)
  refine ⟨hnorm, hcos, fun h ↦ ?_⟩
  rw [h, show φ - π / 2 = -(π / 2 - φ) by ring, Real.sin_neg, neg_neg, Real.sin_pi_div_two_sub]

/-- Right-turning-point `(g1Tilde_ds, h1Tilde_ds)` satisfies `(e1)`, `(e2)`, and `genLRL`
conservation on `(r₁, r₂)`. -/
theorem hasDerivAt_genLRL_ds_right_zero {ℓ k lam ℰ r₀ r₁ r₂ r₃ : ℝ} (hlam : 0 < lam)
    (hr₀ : r₀ < 0) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hpoly : ∀ u, Q_ds ℓ k lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u))
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : (1 : ℝ) • r'' t = ((-(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖)) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_ds ℓ k lam ‖r t‖ = ℰ)
    (hmem : ‖r t‖ ∈ Ioo r₁ r₂) :
    HasDerivAt (fun s ↦ genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃)
      (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) (r s) (r' s)) 0 t := by
  set C := XiHat_ds ℓ lam r₀ r₁ r₂ r₃ r₂
  have hev_g : g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃ =ᶠ[𝓝 ‖r t‖]
      g_ds (Real.cos C) (Real.sin C) ℓ lam r₀ r₁ r₂ r₃ :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun u hu ↦ by
      have hsum := XiHat_ds_add_XiTilde_ds (ℓ := ℓ) hlam hr₀ hr₁ hr₁₂ hr₂₃ hu
      rw [g1Tilde_ds_apply, g_ds_apply, show XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ u =
        C - XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u by linarith, Real.sin_sub]; ring
  have hev_h : h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃ =ᶠ[𝓝 ‖r t‖]
      h_ds (Real.cos C) (Real.sin C) ℓ k lam ℰ r₀ r₁ r₂ r₃ :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun u hu ↦ by
      have hsum := XiHat_ds_add_XiTilde_ds (ℓ := ℓ) hlam hr₀ hr₁ hr₁₂ hr₂₃ hu
      rw [h1Tilde_ds_apply, h_ds_apply, h1_ds_apply, h2_ds_apply,
        show XiTilde_ds ℓ lam r₀ r₁ r₂ r₃ u = C - XiHat_ds ℓ lam r₀ r₁ r₂ r₃ u by linarith,
        Real.cos_sub]; ring
  have hev_LRL : (fun s ↦ genLRL (g1Tilde_ds ℓ lam r₀ r₁ r₂ r₃)
      (h1Tilde_ds ℓ k lam ℰ r₀ r₁ r₂ r₃) (r s) (r' s)) =ᶠ[𝓝 t]
      (fun s ↦ genLRL (g_ds (Real.cos C) (Real.sin C) ℓ lam r₀ r₁ r₂ r₃)
        (h_ds (Real.cos C) (Real.sin C) ℓ k lam ℰ r₀ r₁ r₂ r₃) (r s) (r' s)) :=
    Filter.Eventually.mono ((continuous_norm.continuousAt.comp hr.continuousAt).eventually
      (hev_g.and hev_h)) fun s ⟨hg, hh⟩ ↦ by
        simp only [Function.comp_apply] at hg hh
        simp only [genLRL_apply, hg, hh]
  exact (hasDerivAt_genLRL_ds_zero (c₁ := Real.cos C) (c₂ := Real.sin C) hlam hr₀ hr₁ hr₁₂ hr₂₃
    hpoly hr hr' hNL hℓ hE hmem).congr_of_eventuallyEq hev_LRL

/-! ### Section 6: Critical Trajectory `ℰ = V_eff_ds(r_M)` (`L1519`–`1547`) & Non-Vacuity Witness -/

/-- Unstable equilibrium at `r_M`: `V_eff'(r_M) = 0` and `V_eff''(r_M) < 0` (`L1519`). -/
theorem V_eff_ds_unstable_eq_at_rMax {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    V_eff'_ds ℓ k lam (rMax_ds ℓ k lam) = 0 ∧ V_eff''_ds ℓ k lam (rMax_ds ℓ k lam) < 0 := by
  obtain ⟨hrm_pos, hrmM⟩ := rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound
  have hrM_pos : 0 < rMax_ds ℓ k lam := hrm_pos.trans hrmM
  have hcrit := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).2.1
  have hV' : V_eff'_ds ℓ k lam (rMax_ds ℓ k lam) = 0 := by rw [V_eff'_ds_apply, hcrit, zero_div]
  have hrc_lt : 4 * ℓ ^ 2 / (3 * k) < (k / (8 * lam)) ^ ((1 : ℝ) / 3) := by
    have hpow : (4 * ℓ ^ 2 / (3 * k)) ^ 3 < k / (8 * lam) := by
      have h1 : lam * (512 * ℓ ^ 6) < 27 * k ^ 4 :=
        (lt_div_iff₀ (by positivity : 0 < 512 * ℓ ^ 6)).mp hbound
      rw [div_pow, lt_div_iff₀ (by positivity : 0 < 8 * lam),
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (3 * k) ^ 3)]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg (by positivity) _) (by
      rw [← Real.rpow_natCast ((k / (8 * lam)) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by positivity)]
      norm_num; exact hpow)
  set rc : ℝ := (k / (8 * lam)) ^ ((1 : ℝ) / 3)
  have hrc3 : rc ^ 3 = k / (8 * lam) := by
    dsimp [rc]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hcrit_rc : 2 * lam * rc ^ 4 - k * rc + ℓ ^ 2 < 0 := by
    have h1 : 2 * lam * rc ^ 4 = (1 / 4) * k * rc := by
      rw [show rc ^ 4 = rc * rc ^ 3 by ring, hrc3]; field_simp [hlam.ne']; ring
    rw [h1]; have := (div_lt_iff₀ (by positivity : 0 < 3 * k)).mp hrc_lt; linarith
  have hrc_lt_rM : rc < rMax_ds ℓ k lam := by
    have hf := crit_ds_factorization hℓ hk hlam hbound rc
    have hA : 0 < A_ds ℓ k lam := A_ds_pos hℓ hlam
    have hqp : 0 < 2 * lam * ((rc + A_ds ℓ k lam / 4) ^ 2 +
        (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) / (16 * A_ds ℓ k lam ^ 2)) := by
      positivity
    have hprod : (rc - rMin_ds ℓ k lam) * (rc - rMax_ds ℓ k lam) < 0 := by
      by_contra h; push Not at h
      have : 0 ≤ 2 * lam * rc ^ 4 - k * rc + ℓ ^ 2 := by
        rw [hf, show 2 * lam * (rc - rMin_ds ℓ k lam) * (rc - rMax_ds ℓ k lam) * _ =
          ((rc - rMin_ds ℓ k lam) * (rc - rMax_ds ℓ k lam)) *
            (2 * lam * ((rc + A_ds ℓ k lam / 4) ^ 2 +
              (A_ds ℓ k lam ^ 4 + 8 * k * A_ds ℓ k lam / lam) / (16 * A_ds ℓ k lam ^ 2))) by ring]
        exact mul_nonneg h hqp.le
      linarith
    by_contra h; push Not at h
    linarith [mul_nonneg (by linarith : 0 ≤ rc - rMin_ds ℓ k lam)
      (by linarith : 0 ≤ rc - rMax_ds ℓ k lam)]
  have h43 : 4 * ℓ ^ 2 < 3 * k * rMax_ds ℓ k lam := by
    have := (div_lt_iff₀ (by positivity : 0 < 3 * k)).mp (hrc_lt.trans hrc_lt_rM); linarith
  refine ⟨hV', ?_⟩
  rw [V_eff''_ds_apply]; exact div_neg_of_neg_of_pos (by linarith) (pow_pos hrM_pos 4)

/-- Circular unstable orbit of radius `r_M` (`L1519`) solving Newton's equation for `V_ds k lam`
with specific angular momentum `ℓ` and energy `V_eff_ds ℓ k lam r_M`. -/
theorem unstable_circular_orbit_ds {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) :
    let rM := rMax_ds ℓ k lam
    let ω := ℓ / rM ^ 2
    let r : ℝ → Vec3 := fun t ↦
      (rM * Real.cos (ω * t)) • EuclideanSpace.single 0 1 +
        (rM * Real.sin (ω * t)) • EuclideanSpace.single 1 1
    let r' : ℝ → Vec3 := fun t ↦
      (-rM * ω * Real.sin (ω * t)) • EuclideanSpace.single 0 1 +
        (rM * ω * Real.cos (ω * t)) • EuclideanSpace.single 1 1
    let r'' : ℝ → Vec3 := fun t ↦ (-(ω ^ 2)) • r t
    ∀ t : ℝ,
      HasDerivAt r (r' t) t ∧ HasDerivAt r' (r'' t) t ∧
      ‖r t‖ = rM ∧
      (1 : ℝ) • r'' t = ((-(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖)) / ‖r t‖) • r t ∧
      ‖specAngMomVec (r t) (r' t)‖ = ℓ ∧
      radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_ds ℓ k lam ‖r t‖ = V_eff_ds ℓ k lam rM := by
  intro rM ω r r' r'' t
  have hrM_pos : 0 < rM :=
    (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).1.trans
      (rMin_ds_pos_and_lt_rMax hℓ hk hlam hbound).2
  have hcrit := (crit_ds_eq_zero_rMin_rMax hℓ hk hlam hbound).2.1
  let e0 : Vec3 := EuclideanSpace.single 0 1
  let e1 : Vec3 := EuclideanSpace.single 1 1
  have hr : HasDerivAt r (r' t) t := by
    have h1 := (((Real.hasDerivAt_cos (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).const_mul rM).smul_const e0
    have h2 := (((Real.hasDerivAt_sin (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).const_mul rM).smul_const e1
    refine (h1.add h2).congr_deriv ?_
    simp only [r', e0, e1, mul_one]; congr 1 <;> congr 1 <;> ring
  have hr' : HasDerivAt r' (r'' t) t := by
    have h1 := (((Real.hasDerivAt_sin (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).const_mul (-rM * ω)).smul_const e0
    have h2 := (((Real.hasDerivAt_cos (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).const_mul (rM * ω)).smul_const e1
    refine (h1.add h2).congr_deriv ?_
    simp only [r'', r, e0, e1, mul_one, smul_add, smul_smul]; congr 1 <;> congr 1 <;> ring
  have hnorm_sq : ‖r t‖ ^ 2 = rM ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [r, mul_pow, sq_abs]
    linear_combination rM ^ 2 * Real.cos_sq_add_sin_sq (ω * t)
  have hnorm : ‖r t‖ = rM := by nlinarith [norm_nonneg (r t)]
  have hNL : (1 : ℝ) • r'' t = ((-(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖)) / ‖r t‖) • r t := by
    rw [one_smul, hnorm]; dsimp only [r'']
    congr 1; dsimp only [ω]; field_simp [hrM_pos.ne']; linarith
  have hin : ⟪r t, r' t⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [r, r']; ring
  have hrd : radialSpeed (r t) (r' t) = 0 := by rw [radialSpeed_apply, hin, zero_div]
  have hL : ‖specAngMomVec (r t) (r' t)‖ = ℓ := by
    have hL2 : ‖specAngMomVec (r t) (r' t)‖ ^ 2 = ℓ ^ 2 := by
      rw [norm_specAngMomVec_eq, rPerp_apply, hrd, zero_div, zero_smul, sub_zero, hnorm, mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [r', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      simp only [PiLp.ofLp_single, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      have hsc : (-rM * ω * Real.sin (ω * t)) ^ 2 + (rM * ω * Real.cos (ω * t)) ^ 2 =
          (rM * ω) ^ 2 := by linear_combination (rM * ω) ^ 2 * Real.sin_sq_add_cos_sq (ω * t)
      rw [hsc]; dsimp only [ω]; field_simp [hrM_pos.ne']
    nlinarith [norm_nonneg (specAngMomVec (r t) (r' t))]
  refine ⟨hr, hr', hnorm, hNL, hL, ?_⟩
  rw [hrd, hnorm]; ring

/-- Degenerate elliptic parameters `(1525)`–`(1527)` and endpoints `L1534` at `r₂ = r₃ = r_M`. -/
theorem critical_elliptic_params_ds {r₀ r₁ r_M r : ℝ} (hr₀ : r₀ < 0) (hr₁ : 0 < r₁)
    (hr₁M : r₁ < r_M) :
    kappaHat_ds r₀ r₁ r_M r_M = 1 ∧
    sinDeltaHat_ds r₀ r₁ r_M r = √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|))) ∧
    sinDeltaHat_ds r₀ r₁ r_M r₁ = 0 ∧
    sinDeltaHat_ds r₀ r₁ r_M r_M = 1 ∧
    xiHat_ds r₀ r₁ r_M = -(|r₀| * (r_M - r₁)) / (r₁ * (r_M + |r₀|)) ∧
    xiHat_ds r₀ r₁ r_M < 0 := by
  have habs : |r₀| = -r₀ := abs_of_neg hr₀
  have hξneg : xiHat_ds r₀ r₁ r_M < 0 := by
    rw [xiHat_ds_apply]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr₀ (by linarith))
      (mul_pos hr₁ (by linarith))
  refine ⟨by rw [kappaHat_ds_apply, div_self (mul_ne_zero (by linarith) (by linarith)),
      Real.sqrt_one],
    by rw [sinDeltaHat_ds_apply, habs, sub_eq_add_neg r_M r₀, sub_eq_add_neg r r₀],
    by simp [sinDeltaHat_ds_apply],
    by rw [sinDeltaHat_ds_apply, mul_comm (r_M - r₀) (r_M - r₁),
      div_self (mul_ne_zero (by linarith) (by linarith)), Real.sqrt_one],
    by rw [xiHat_ds_apply, habs]; ring, hξneg⟩

/-- Critical phase `XiCrit_ds(r)` `(1541)` at `ℰ = V_eff_ds(r_M)` (`r₂ = r₃ = r_M`). -/
noncomputable def XiCrit_ds (ℓ lam r₀ r₁ r_M r : ℝ) : ℝ :=
  ℓ * √(2 / lam) *
    ((1 / (r_M * √(|r₀| * r₁))) * Real.arctan √(|r₀| * (r - r₁) / (r₁ * (r + |r₀|))) +
      (1 / (r_M * √((r_M + |r₀|) * (r_M - r₁)))) *
        Real.artanh √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|))))
theorem XiCrit_ds_def : XiCrit_ds = fun ℓ lam r₀ r₁ r_M r ↦
    ℓ * √(2 / lam) *
      ((1 / (r_M * √(|r₀| * r₁))) * Real.arctan √(|r₀| * (r - r₁) / (r₁ * (r + |r₀|))) +
        (1 / (r_M * √((r_M + |r₀|) * (r_M - r₁)))) *
          Real.artanh √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|)))) := by rfl
@[simp, grind =] theorem XiCrit_ds_apply (ℓ lam r₀ r₁ r_M r : ℝ) :
    XiCrit_ds ℓ lam r₀ r₁ r_M r =
      ℓ * √(2 / lam) *
        ((1 / (r_M * √(|r₀| * r₁))) * Real.arctan √(|r₀| * (r - r₁) / (r₁ * (r + |r₀|))) +
          (1 / (r_M * √((r_M + |r₀|) * (r_M - r₁)))) *
            Real.artanh √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|)))) := by rfl

/-- Endpoint value `XiCrit_ds ... r₁ = 0` (`L1547`, giving `φ = π/2` at `r = r₁`). -/
theorem XiCrit_ds_at_r1 (ℓ lam r₀ r₁ r_M : ℝ) : XiCrit_ds ℓ lam r₀ r₁ r_M r₁ = 0 := by
  simp [XiCrit_ds_apply]

/-- Evaluation `(1541)`: degenerate `XiHat_ds` at `r₂ = r₃ = r_M` equals `XiCrit_ds` (via
`legendreF_one_eq_artanh` and repaired `legendrePi_one_neg_eq`, cf.
`erratum_legendrePi_one_neg_formula_false`). -/
theorem XiHat_ds_critical_eq {ℓ lam r₀ r₁ r_M r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁M : r₁ < r_M) (hr : r ∈ Ioo r₁ r_M) :
    XiHat_ds ℓ lam r₀ r₁ r_M r_M r = XiCrit_ds ℓ lam r₀ r₁ r_M r := by
  obtain ⟨hκ, _, _, _, _, hξneg⟩ := critical_elliptic_params_ds (r := r) hr₀ hr₁ hr₁M
  set s := sinDeltaHat_ds r₀ r₁ r_M r
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt1 : s < 1 := by
    rw [show s = √((r_M - r₀) * (r - r₁) / ((r_M - r₁) * (r - r₀))) from rfl,
      Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (mul_pos (by linarith) (by linarith [hr.1]))]
    nlinarith [hr.1, hr.2]
  have hδ0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0
  have hδlt : Real.arcsin s < π / 2 := Real.arcsin_lt_pi_div_two.mpr hs_lt1
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (by linarith) hs_lt1.le
  rw [XiHat_ds_apply, hκ, legendreF_one_eq_artanh hδ0 hδlt,
    legendrePi_one_neg_eq hδ0 hδlt hξneg, hsin, XiCrit_ds_apply]
  have habs : |r₀| = -r₀ := abs_of_neg hr₀
  have hmξ : -xiHat_ds r₀ r₁ r_M = (-r₀) * (r_M - r₁) / (r₁ * (r_M - r₀)) := by
    rw [xiHat_ds_apply]; ring
  have h1ξ : 1 + -xiHat_ds r₀ r₁ r_M = r_M * (r₁ - r₀) / (r₁ * (r_M - r₀)) := by
    rw [hmξ]; field_simp [hr₁.ne', (by linarith : r_M - r₀ ≠ 0)]; ring
  have harg : √(-xiHat_ds r₀ r₁ r_M) * s = √(|r₀| * (r - r₁) / (r₁ * (r + |r₀|))) := by
    rw [hmξ, show s = √((r_M - r₀) * (r - r₁) / ((r_M - r₁) * (r - r₀))) from rfl,
      ← Real.sqrt_mul (div_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_nonneg hr₁.le (by linarith))), habs, show r + -r₀ = r - r₀ by ring]
    congr 1; field_simp [(by linarith : r_M - r₁ ≠ 0), (by linarith : r_M - r₀ ≠ 0), hr₁.ne',
      (by linarith [hr.1] : r - r₀ ≠ 0)]
  have hs_abs : s = √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|))) := by
    rw [show s = √((r_M - r₀) * (r - r₁) / ((r_M - r₁) * (r - r₀))) from rfl, habs,
      sub_eq_add_neg r_M r₀, sub_eq_add_neg r r₀]
  rw [harg, h1ξ, hmξ, hs_abs, habs]
  have ⟨hmr₀, hrM0, hrM1, hrMp⟩ : 0 < -r₀ ∧ 0 < r_M - r₀ ∧ 0 < r_M - r₁ ∧ 0 < r_M :=
    ⟨by linarith, by linarith, by linarith, hr₁.trans hr₁M⟩
  rw [show r_M + -r₀ = r_M - r₀ by ring, show r + -r₀ = r - r₀ by ring,
    Real.sqrt_div (mul_nonneg hmr₀.le hrM1.le),
    Real.sqrt_mul hmr₀.le (r_M - r₁), Real.sqrt_mul hr₁.le (r_M - r₀),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    show lam * (r_M - r₁) * (r_M - r₀) = lam * ((r_M - r₁) * (r_M - r₀)) by ring,
    Real.sqrt_mul hlam.le, Real.sqrt_mul hrM1.le (r_M - r₀),
    Real.sqrt_mul hrM0.le (r_M - r₁), Real.sqrt_mul hmr₀.le r₁]
  field_simp [hr₀.ne, hr₁.ne', hrMp.ne', (by linarith : r₁ - r₀ ≠ 0),
    (Real.sqrt_pos.mpr hlam).ne', (Real.sqrt_pos.mpr hmr₀).ne', (Real.sqrt_pos.mpr hr₁).ne',
    (Real.sqrt_pos.mpr hrM0).ne', (Real.sqrt_pos.mpr hrM1).ne']
  ring_nf; rw [Real.sq_sqrt hmr₀.le, Real.sq_sqrt (by linarith : 0 ≤ -r₀ + r_M)]; ring

/-- Integral representation `(1541)` of `XiCrit_ds` via
`EllipticIntegrals.integral_inv_id_mul_sub_mul_sqrt_ds_critical`. -/
theorem XiCrit_ds_eq_integral {ℓ lam r₀ r₁ r_M r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁M : r₁ < r_M) (hr : r ∈ Ioo r₁ r_M) :
    XiCrit_ds ℓ lam r₀ r₁ r_M r =
      (ℓ / √(2 * lam)) *
        ∫ τ in r₁..r, 1 / (τ * (r_M - τ) * √((τ - r₀) * (τ - r₁))) := by
  rw [integral_inv_id_mul_sub_mul_sqrt_ds_critical hr₀ hr₁ hr₁M hr, XiCrit_ds_apply,
    abs_of_neg hr₀, show r_M + -r₀ = r_M - r₀ by ring, show r + -r₀ = r - r₀ by ring,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr hlam).ne', (hr₁.trans hr₁M).ne',
    (Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < -r₀) hr₁)).ne',
    (Real.sqrt_pos.mpr (mul_pos (by linarith : 0 < r_M - r₀) (by linarith : 0 < r_M - r₁))).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Radial derivative of `XiCrit_ds` on `(r₁, r_M)`:
`d/dr XiCrit_ds = ℓ / (r √(Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) r))`. -/
theorem hasDerivAt_XiCrit_ds {ℓ k lam r₀ r₁ r_M r : ℝ} (hlam : 0 < lam) (hr₀ : r₀ < 0)
    (hr₁ : 0 < r₁) (hr₁M : r₁ < r_M) (hr : r ∈ Ioo r₁ r_M)
    (hpoly : Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) r =
      2 * lam * (r - r₀) * (r - r₁) * (r_M - r) ^ 2) :
    HasDerivAt (XiCrit_ds ℓ lam r₀ r₁ r_M)
      (ℓ / (r * √(Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) r))) r := by
  have ⟨hmr₀, hr₁₀, hrM0, hrM1, hrMp⟩ :
      0 < -r₀ ∧ 0 < r₁ - r₀ ∧ 0 < r_M - r₀ ∧ 0 < r_M - r₁ ∧ 0 < r_M :=
    ⟨by linarith, by linarith, by linarith, by linarith, hr₁.trans hr₁M⟩
  have ⟨hrp, hrr₀, hrr₁, hrMr⟩ : 0 < r ∧ 0 < r - r₀ ∧ 0 < r - r₁ ∧ 0 < r_M - r :=
    ⟨hr₁.trans hr.1, by linarith [hr.1], by linarith [hr.1], by linarith [hr.2]⟩
  let p : ℝ → ℝ := fun u ↦ (-r₀) * (u - r₁) / (r₁ * (u - r₀))
  let q : ℝ → ℝ := fun u ↦ (r_M - r₀) * (u - r₁) / ((r_M - r₁) * (u - r₀))
  have hp_d : HasDerivAt p ((-r₀) * (r₁ - r₀) / (r₁ * (r - r₀) ^ 2)) r := by
    refine ((((hasDerivAt_id r).sub_const r₁).const_mul (-r₀)).div
      (((hasDerivAt_id r).sub_const r₀).const_mul r₁)
      (mul_ne_zero hr₁.ne' hrr₀.ne')).congr_deriv ?_
    simp only [id_eq]; field_simp [hr₁.ne', hrr₀.ne']; ring
  have hq_d : HasDerivAt q ((r_M - r₀) * (r₁ - r₀) / ((r_M - r₁) * (r - r₀) ^ 2)) r := by
    refine ((((hasDerivAt_id r).sub_const r₁).const_mul (r_M - r₀)).div
      (((hasDerivAt_id r).sub_const r₀).const_mul (r_M - r₁))
      (mul_ne_zero hrM1.ne' hrr₀.ne')).congr_deriv ?_
    simp only [id_eq]; field_simp [hrM1.ne', hrr₀.ne']; ring
  have hp0 : 0 < p r := div_pos (mul_pos hmr₀ hrr₁) (mul_pos hr₁ hrr₀)
  have hq0 : 0 < q r := div_pos (mul_pos hrM0 hrr₁) (mul_pos hrM1 hrr₀)
  have h1q : 1 - q r = (r₁ - r₀) * (r_M - r) / ((r_M - r₁) * (r - r₀)) := by
    dsimp [q]; field_simp [hrM1.ne', hrr₀.ne']; ring
  have h1p : 1 + p r = (r₁ - r₀) * r / (r₁ * (r - r₀)) := by
    dsimp [p]; field_simp [hr₁.ne', hrr₀.ne']; ring
  have hq1 : q r < 1 := by linarith [show 0 < 1 - q r by rw [h1q]; positivity]
  have hatan : HasDerivAt (fun u ↦ Real.arctan √(p u))
      (((-r₀) * (r₁ - r₀) / (r₁ * (r - r₀) ^ 2)) / (2 * (1 + p r) * √(p r))) r := by
    have hsq : HasDerivAt (fun u ↦ √(p u))
        (((-r₀) * (r₁ - r₀) / (r₁ * (r - r₀) ^ 2)) / (2 * √(p r))) r :=
      (hp_d.sqrt hp0.ne').congr_deriv (by ring)
    refine hsq.arctan.congr_deriv ?_
    rw [Real.sq_sqrt hp0.le]; field_simp [(by linarith : 1 + p r ≠ 0), (Real.sqrt_pos.mpr hp0).ne']
  have hatanh : HasDerivAt (fun u ↦ Real.artanh √(q u))
      (((r_M - r₀) * (r₁ - r₀) / ((r_M - r₁) * (r - r₀) ^ 2)) / (2 * (1 - q r) * √(q r))) r := by
    have hsq : HasDerivAt (fun u ↦ √(q u))
        (((r_M - r₀) * (r₁ - r₀) / ((r_M - r₁) * (r - r₀) ^ 2)) / (2 * √(q r))) r :=
      (hq_d.sqrt hq0.ne').congr_deriv (by ring)
    refine (hsq.artanh ⟨by linarith [Real.sqrt_nonneg (q r)],
      (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq1)⟩).congr_deriv ?_
    rw [Real.sq_sqrt hq0.le]; field_simp [(by linarith : 1 - q r ≠ 0), (Real.sqrt_pos.mpr hq0).ne']
  have hd := ((hatan.const_mul (1 / (r_M * √((-r₀) * r₁)))).add
    (hatanh.const_mul (1 / (r_M * √((r_M - r₀) * (r_M - r₁)))))).const_mul (ℓ * √(2 / lam))
  refine (hd.congr_of_eventuallyEq (.of_forall fun u ↦ by
    simp only [XiCrit_ds_apply, Pi.add_apply, abs_of_neg hr₀, show r_M + -r₀ = r_M - r₀ by ring,
      show u + -r₀ = u - r₀ by ring, p, q])).congr_deriv ?_
  have hp_sq : √(p r) = √((-r₀) * r₁) * √((r - r₀) * (r - r₁)) / (r₁ * (r - r₀)) := by
    dsimp [p]; rw [show (-r₀) * (r - r₁) / (r₁ * (r - r₀)) =
      ((-r₀) * r₁) * ((r - r₀) * (r - r₁)) / (r₁ * (r - r₀)) ^ 2 by field_simp [hr₁.ne', hrr₀.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (mul_pos hr₁ hrr₀).le]
  have hq_sq : √(q r) =
      √((r_M - r₀) * (r_M - r₁)) * √((r - r₀) * (r - r₁)) / ((r_M - r₁) * (r - r₀)) := by
    dsimp [q]; rw [show (r_M - r₀) * (r - r₁) / ((r_M - r₁) * (r - r₀)) =
      ((r_M - r₀) * (r_M - r₁)) * ((r - r₀) * (r - r₁)) / ((r_M - r₁) * (r - r₀)) ^ 2 by
        field_simp [hrM1.ne', hrr₀.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (mul_pos hrM1 hrr₀).le]
  have hQ_sq : √(Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) r) =
      √(2 * lam) * (r_M - r) * √((r - r₀) * (r - r₁)) := by
    rw [hpoly, show 2 * lam * (r - r₀) * (r - r₁) * (r_M - r) ^ 2 =
      ((2 * lam) * (r_M - r) ^ 2) * ((r - r₀) * (r - r₁)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hrMr.le]
  rw [h1p, h1q, hp_sq, hq_sq, hQ_sq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [hr₀.ne, hrp.ne', hrMp.ne', hr₁.ne', hrr₀.ne', hrMr.ne', hrM1.ne', hr₁₀.ne',
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hlam).ne',
    (Real.sqrt_pos.mpr (mul_pos hmr₀ hr₁)).ne', (Real.sqrt_pos.mpr (mul_pos hrM0 hrM1)).ne',
    (Real.sqrt_pos.mpr (mul_pos hrr₀ hrr₁)).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show -(r₀ * r₁) = (-r₀) * r₁ by ring,
    Real.sq_sqrt (mul_pos hmr₀ hr₁).le, Real.sq_sqrt (mul_pos hrM0 hrM1).le]
  field_simp [hr₀.ne, hr₁.ne']; ring

/-- Implicit critical trajectory equation `(1545)` and initial condition `φ = π/2` at `r = r₁`
(`L1547`). -/
theorem crit_orbit_eq_ds {ℓ lam r₀ r₁ r_M r φ : ℝ} (hℓ : 0 < ℓ) (hlam : 0 < lam) :
    XiCrit_ds ℓ lam r₀ r₁ r_M r = π / 2 - φ ↔
      (1 / ℓ) * √(lam / 2) * (π / 2 - φ) =
        (1 / (r_M * √(|r₀| * r₁))) * Real.arctan √(|r₀| * (r - r₁) / (r₁ * (r + |r₀|))) +
          (1 / (r_M * √((r_M + |r₀|) * (r_M - r₁)))) *
            Real.artanh √((r_M + |r₀|) * (r - r₁) / ((r_M - r₁) * (r + |r₀|))) := by
  rw [XiCrit_ds_apply, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div hlam.le]
  have h2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hl : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  constructor <;> intro h
  · rw [← h]; field_simp [hℓ.ne', h2, hl]
  · calc ℓ * (√2 / √lam) * _ = ℓ * (√2 / √lam) * ((1 / ℓ) * (√lam / √2) * (π / 2 - φ)) := by
          rw [← h]
      _ = π / 2 - φ := by field_simp [hℓ.ne', h2, hl]

/-- Conservation of the critical-energy generalized LRL vector (`ℰ = V_eff_ds(r_M)`) on
`(r₁, r_M)`. -/
theorem hasDerivAt_genLRL_crit_ds_zero {ℓ k lam : ℝ} (hℓ : 0 < ℓ) (hk : 0 < k) (hlam : 0 < lam)
    (hbound : lam < 27 * k ^ 4 / (512 * ℓ ^ 6)) {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : (1 : ℝ) • r'' t = ((-(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖)) / ‖r t‖) • r t)
    (hℓ_eq : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_ds ℓ k lam ‖r t‖ =
      V_eff_ds ℓ k lam (rMax_ds ℓ k lam))
    (hmem : ‖r t‖ ∈ Ioo (rCrit1_ds ℓ k lam) (rMax_ds ℓ k lam)) :
    let r₀ := rCrit0_ds ℓ k lam
    let r₁ := rCrit1_ds ℓ k lam
    let r_M := rMax_ds ℓ k lam
    let g_c : ℝ → ℝ := fun u ↦ (ℓ / u) * Real.sin (XiCrit_ds ℓ lam r₀ r₁ r_M u)
    let h_c : ℝ → ℝ := fun u ↦
      u * Real.cos (XiCrit_ds ℓ lam r₀ r₁ r_M u) / √(Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) u)
    HasDerivAt (fun s ↦ genLRL g_c h_c (r s) (r' s)) 0 t := by
  intro r₀ r₁ r_M g_c h_c
  obtain ⟨hr₀, hr₁, hr₁M, hpoly⟩ := Q_ds_critical_factorization hℓ hk hlam hbound
  have hnorm_pos : 0 < ‖r t‖ := hr₁.trans hmem.1
  have hrt : r t ≠ 0 := norm_pos_iff.mp hnorm_pos
  have hQ : 0 < Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) ‖r t‖ := by
    rw [hpoly ‖r t‖]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith [hmem.1]))
      (by linarith [hmem.1])) (pow_pos (by linarith [hmem.2]) 2)
  have hEV : 0 < V_eff_ds ℓ k lam r_M - V_eff_ds ℓ k lam ‖r t‖ := by
    rw [sub_V_eff_ds_eq_Q_div ℓ k lam _ hnorm_pos.ne']; positivity
  have hXi := hasDerivAt_XiCrit_ds hlam hr₀ hr₁ hr₁M hmem (hpoly ‖r t‖)
  have hrg : HasDerivAt (fun u ↦ u * g_c u) (ℓ ^ 2 / ‖r t‖ ^ 2 * h_c ‖r t‖) ‖r t‖ := by
    have hev : (fun u ↦ u * g_c u) =ᶠ[𝓝 ‖r t‖]
        (fun u ↦ ℓ * Real.sin (XiCrit_ds ℓ lam r₀ r₁ r_M u)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hnorm_pos) fun u hu ↦ by
        dsimp only [g_c]; field_simp [hu.ne']
    refine ((((Real.hasDerivAt_sin _).comp ‖r t‖ hXi).const_mul ℓ).congr_of_eventuallyEq
      hev).congr_deriv ?_
    dsimp only [h_c, r₀, r₁, r_M]; field_simp [hnorm_pos.ne', (Real.sqrt_pos.mpr hQ).ne']
  have hg_d : HasDerivAt g_c ((ℓ ^ 2 / ‖r t‖ ^ 2 * h_c ‖r t‖ - g_c ‖r t‖) / ‖r t‖) ‖r t‖ := by
    have hev : g_c =ᶠ[𝓝 ‖r t‖] (fun u ↦ (u * g_c u) / u) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hnorm_pos) fun u hu ↦ by field_simp [hu.ne']
    refine ((hrg.div (hasDerivAt_id ‖r t‖) hnorm_pos.ne').congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [id_eq]; field_simp [hnorm_pos.ne']
  have hcos_d : HasDerivAt (fun u ↦ Real.cos (XiCrit_ds ℓ lam r₀ r₁ r_M u))
      (-Real.sin (XiCrit_ds ℓ lam r₀ r₁ r_M ‖r t‖) *
        (ℓ / (‖r t‖ * √(Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) ‖r t‖)))) ‖r t‖ :=
    ((Real.hasDerivAt_cos _).comp ‖r t‖ hXi).congr_deriv (by ring)
  have hh_d : HasDerivAt h_c _ ‖r t‖ :=
    ((hasDerivAt_r_div_sqrt_Q_ds hQ).mul hcos_d).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp only [Pi.mul_apply, h_c]; ring)
  have hsq_eq : (fun u ↦ √(2 * (V_eff_ds ℓ k lam r_M - V_eff_ds ℓ k lam u)) * h_c u) =ᶠ[𝓝 ‖r t‖]
      (fun u ↦ Real.cos (XiCrit_ds ℓ lam r₀ r₁ r_M u)) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun u hu ↦ by
      have hup : 0 < u := hr₁.trans hu.1
      have hQu : 0 < Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) u := by
        rw [hpoly u]
        exact mul_pos (mul_pos (mul_pos (by positivity) (by linarith [hu.1]))
          (by linarith [hu.1])) (pow_pos (by linarith [hu.2]) 2)
      dsimp only
      rw [sub_V_eff_ds_eq_Q_div ℓ k lam _ hup.ne',
        show 2 * (Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) u / (2 * u ^ 2)) =
          Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) u / u ^ 2 by ring,
        Real.sqrt_div hQu.le, Real.sqrt_sq hup.le]
      dsimp only [h_c]; field_simp [hup.ne', (Real.sqrt_pos.mpr hQu).ne']
  obtain ⟨hc', hh_d'⟩ : ∃ hc' : ℝ, HasDerivAt h_c hc' ‖r t‖ := ⟨_, hh_d⟩
  have hg_from : gFromH (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) (V_eff_ds ℓ k lam r_M)
      h_c (fun _ ↦ hc') ‖r t‖ = g_c ‖r t‖ := by
    rw [gFromH_eq_deriv_sqrt hEV (hasDerivAt_V_eff_ds ℓ k lam hnorm_pos.ne') hh_d'
        (hcos_d.congr_of_eventuallyEq hsq_eq),
      sub_V_eff_ds_eq_Q_div ℓ k lam _ hnorm_pos.ne',
      show 2 * (Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) ‖r t‖ / (2 * ‖r t‖ ^ 2)) =
        Q_ds ℓ k lam (V_eff_ds ℓ k lam r_M) ‖r t‖ / ‖r t‖ ^ 2 by ring,
      Real.sqrt_div hQ.le, Real.sqrt_sq hnorm_pos.le]
    dsimp only [g_c]; field_simp [hnorm_pos.ne', (Real.sqrt_pos.mpr hQ).ne']
  have he1 : 2 * (V_eff_ds ℓ k lam r_M - V_eff_ds ℓ k lam ‖r t‖) * hc' -
      V_eff'_ds ℓ k lam ‖r t‖ * h_c ‖r t‖ + g_c ‖r t‖ / ‖r t‖ = 0 := by
    rw [← hg_from]
    exact e1_gFromH (V_eff_ds ℓ k lam) (V_eff'_ds ℓ k lam) h_c (fun _ ↦ hc')
      (V_eff_ds ℓ k lam r_M) hnorm_pos.ne'
  have hf : -(k / ‖r t‖ ^ 2 - 2 * lam * ‖r t‖) =
      -(1 : ℝ) * (V_eff'_ds ℓ k lam ‖r t‖ + ℓ ^ 2 / ‖r t‖ ^ 3) := by
    rw [V_eff'_ds_apply]; field_simp [hnorm_pos.ne']; ring
  exact hasDerivAt_genLRL_zero (m := 1) (f := fun u ↦ -(k / u ^ 2 - 2 * lam * u)) one_ne_zero hr
    hr' hrt hNL hℓ_eq hf hE hg_d hh_d' he1 (by field_simp [hnorm_pos.ne']; ring)

/-- Concrete non-vacuity witness at `k = ℓ = 1`, `λ = 10⁻³`, `ℰ = -0.182` (`figureNM`):
exhibits a genuine 3D Euclidean phase-space state `(r₀_vec, v₀_vec)` strictly inside `(r₁, r₂)`
satisfying the energy, angular momentum, and modulus equations for `genLRL (g_ds c₁ c₂)
(h_ds c₁ c₂)`. -/
theorem deSitter_lrl_nonvacuity_witness (c₁ c₂ : ℝ) :
    let lam : ℝ := 1 / 1000
    let ℰ : ℝ := -(182 / 1000)
    ∃ r₀ r₁ r₂ r₃ : ℝ,
      r₀ < 0 ∧ 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ u, Q_ds 1 1 lam ℰ u = 2 * lam * (u - r₀) * (u - r₁) * (r₂ - u) * (r₃ - u)) ∧
      ∃ r_vec v_vec : Vec3,
        r_vec ≠ 0 ∧ ‖r_vec‖ ∈ Ioo r₁ r₂ ∧ ‖specAngMomVec r_vec v_vec‖ = 1 ∧
        radialSpeed r_vec v_vec ^ 2 / 2 + V_eff_ds 1 1 lam ‖r_vec‖ = ℰ ∧
        ‖genLRL (g_ds c₁ c₂ 1 lam r₀ r₁ r₂ r₃) (h_ds c₁ c₂ 1 1 lam ℰ r₀ r₁ r₂ r₃)
          r_vec v_vec‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
  intro lam ℰ
  obtain ⟨_, _, _, ⟨r₀, r₁, r₂, r₃, hr0, hr1, hr2, hr3, hpoly⟩, _⟩ := figureNM_ds_witness
  have hQ1 : 0 < Q_ds 1 1 lam ℰ 1 := by rw [Q_ds_apply]; norm_num [lam, ℰ]
  let r_vec : Vec3 := EuclideanSpace.single 0 1
  let v_vec : Vec3 := √(Q_ds 1 1 lam ℰ 1) • EuclideanSpace.single 0 1 +
    EuclideanSpace.single 1 1
  have hr_norm : ‖r_vec‖ = 1 := by
    have h2 : ‖r_vec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [r_vec]
    nlinarith [norm_nonneg r_vec]
  have hr_ne : r_vec ≠ 0 := by intro h; rw [h, norm_zero] at hr_norm; norm_num at hr_norm
  have hin : ⟪r_vec, v_vec⟫_ℝ = √(Q_ds 1 1 lam ℰ 1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [r_vec, v_vec]
  have hrd : radialSpeed r_vec v_vec = √(Q_ds 1 1 lam ℰ 1) := by
    rw [radialSpeed_apply, hin, hr_norm, div_one]
  have hL : ‖specAngMomVec r_vec v_vec‖ = 1 := by
    have hrp : rPerp r_vec v_vec = EuclideanSpace.single 1 1 := by
      rw [rPerp_apply, hrd, hr_norm, div_one]; dsimp only [v_vec, r_vec]; abel
    have h2 : ‖specAngMomVec r_vec v_vec‖ ^ 2 = 1 := by
      rw [norm_specAngMomVec_eq, hr_norm, one_mul, hrp, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (specAngMomVec r_vec v_vec)]
  have hE : radialSpeed r_vec v_vec ^ 2 / 2 + V_eff_ds 1 1 lam ‖r_vec‖ = ℰ := by
    rw [hrd, hr_norm, Real.sq_sqrt hQ1.le, Q_ds_apply, V_eff_ds_apply]; ring
  refine ⟨r₀, r₁, r₂, r₃, by linarith, by linarith, by linarith, by linarith, hpoly,
    r_vec, v_vec, hr_ne, by rw [hr_norm]; exact ⟨by linarith, by linarith⟩, hL, hE, ?_⟩
  simpa using norm_sq_genLRL_ds (c₁ := c₁) (c₂ := c₂) (r₀ := r₀) (r₁ := r₁) (r₂ := r₂) (r₃ := r₃)
    hr_ne (by rwa [hr_norm]) hL.symm hE

end

end Papers.arxiv_2305_04229
