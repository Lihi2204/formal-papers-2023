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

public import Papers.arxiv_2305_04229.CubicInversePotential
public import Papers.arxiv_2305_04229.EllipticIntegrals
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Cubic Inverse Potential: Generalized LRL Vector and Jacobi Elliptic Trajectory

Continuation of Section 4.3 (`Marek_main5.tex:726-828`) of
Batic, Nowakowski, and Abdelhaq, *"New vistas on the Laplace–Runge–Lenz vector"*
(`arXiv:2305.04229`), using standard Lean axioms: decoupling ODE, Riccati ansatz and elliptic
solutions `(h₁, h₂)` and `(g₁, g₂)`, LRL conservation and modulus `‖𝒜‖ = ℓ`, Jacobi elliptic
trajectory `r(φ)`, Figure 4 verification, and errata with sharp repairs (`L727`, `L785`, `L794`,
`L803`).
-/

public section

namespace Papers.arxiv_2305_04229

open Filter Set Topology
open scoped InnerProductSpace Real Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 3: ODE, Riccati Ansatz, Elliptic Solutions, LRL & Conservation (`L726-805`) -/

/-- Source ODE coefficient `P₁(r)` `(727)` (omits factor `2` in second denominator). -/
noncomputable def P1_paper_cubicInv (k ℓ B ℰ r : ℝ) : ℝ :=
  -5 / (2 * r) + (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / Q_cubicInv k ℓ B ℰ r
theorem P1_paper_cubicInv_def : P1_paper_cubicInv = fun k ℓ B ℰ r ↦
    -5 / (2 * r) + (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / Q_cubicInv k ℓ B ℰ r := by rfl
@[simp, grind =] theorem P1_paper_cubicInv_apply (k ℓ B ℰ r : ℝ) : P1_paper_cubicInv k ℓ B ℰ r =
    -5 / (2 * r) + (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / Q_cubicInv k ℓ B ℰ r := by rfl

/-- Repaired ODE coefficient `P₁(r)` matching `GeneralAnsatz.odeP1`. -/
noncomputable def P1_repaired_cubicInv (k ℓ B ℰ r : ℝ) : ℝ :=
  -5 / (2 * r) + (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / (2 * Q_cubicInv k ℓ B ℰ r)
theorem P1_repaired_cubicInv_def : P1_repaired_cubicInv = fun k ℓ B ℰ r ↦ -5 / (2 * r) +
    (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / (2 * Q_cubicInv k ℓ B ℰ r) := by rfl
@[simp, grind =] theorem P1_repaired_cubicInv_apply (k ℓ B ℰ r : ℝ) :
    P1_repaired_cubicInv k ℓ B ℰ r = -5 / (2 * r) +
      (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / (2 * Q_cubicInv k ℓ B ℰ r) := by rfl

/-- Source ODE coefficient `P₂(r)` `(728)`. -/
noncomputable def P2_cubicInv (k ℓ B ℰ r : ℝ) : ℝ :=
  3 * ℓ ^ 2 / (2 * B * r) + 3 / r ^ 2 +
    (6 * |ℰ| * ℓ ^ 2 * r ^ 2 - 3 * (2 * k * ℓ ^ 2 - 4 * |ℰ| * B) * r - 3 * (4 * k * B - ℓ ^ 4)) /
      (2 * B * Q_cubicInv k ℓ B ℰ r)
theorem P2_cubicInv_def : P2_cubicInv = fun k ℓ B ℰ r ↦ 3 * ℓ ^ 2 / (2 * B * r) + 3 / r ^ 2 +
    (6 * |ℰ| * ℓ ^ 2 * r ^ 2 - 3 * (2 * k * ℓ ^ 2 - 4 * |ℰ| * B) * r - 3 * (4 * k * B - ℓ ^ 4)) /
      (2 * B * Q_cubicInv k ℓ B ℰ r) := by rfl
@[simp, grind =] theorem P2_cubicInv_apply (k ℓ B ℰ r : ℝ) : P2_cubicInv k ℓ B ℰ r =
    3 * ℓ ^ 2 / (2 * B * r) + 3 / r ^ 2 +
    (6 * |ℰ| * ℓ ^ 2 * r ^ 2 - 3 * (2 * k * ℓ ^ 2 - 4 * |ℰ| * B) * r - 3 * (4 * k * B - ℓ ^ 4)) /
      (2 * B * Q_cubicInv k ℓ B ℰ r) := by rfl

/-- Riccati solution `w₊(r)` `(741)`. -/
noncomputable def wPlus_cubicInv (k ℓ B ℰ r : ℝ) : ℂ :=
  Complex.I * ℓ / √(r * Q_cubicInv k ℓ B ℰ r)
theorem wPlus_cubicInv_def :
    wPlus_cubicInv = fun k ℓ B ℰ r ↦ Complex.I * ℓ / √(r * Q_cubicInv k ℓ B ℰ r) := by rfl
@[simp, grind =] theorem wPlus_cubicInv_apply (k ℓ B ℰ r : ℝ) :
    wPlus_cubicInv k ℓ B ℰ r = Complex.I * ℓ / √(r * Q_cubicInv k ℓ B ℰ r) := by rfl

/-- Riccati solution `w₋(r)` `(741)`. -/
noncomputable def wMinus_cubicInv (k ℓ B ℰ r : ℝ) : ℂ :=
  -(Complex.I * ℓ) / √(r * Q_cubicInv k ℓ B ℰ r)
theorem wMinus_cubicInv_def :
    wMinus_cubicInv = fun k ℓ B ℰ r ↦ -(Complex.I * ℓ) / √(r * Q_cubicInv k ℓ B ℰ r) := by rfl
@[simp, grind =] theorem wMinus_cubicInv_apply (k ℓ B ℰ r : ℝ) :
    wMinus_cubicInv k ℓ B ℰ r = -(Complex.I * ℓ) / √(r * Q_cubicInv k ℓ B ℰ r) := by rfl

/-- Elliptic modulus `κ` `(748)`. -/
noncomputable def kappa_cubicInv (r₀ r₁ r₂ : ℝ) : ℝ := √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)))
theorem kappa_cubicInv_def :
    kappa_cubicInv = fun r₀ r₁ r₂ ↦ √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))) := by rfl
@[simp, grind =] theorem kappa_cubicInv_apply (r₀ r₁ r₂ : ℝ) :
    kappa_cubicInv r₀ r₁ r₂ = √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))) := by rfl

/-- Elliptic angle `Ω(r)` `(752)` / `(809)`. -/
noncomputable def omega_cubicInv (r₀ r₁ r₂ ℓ ℰ r : ℝ) : ℝ :=
  (√2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀))) *
    TauCeti.Real.legendreF (Real.arcsin √(r₁ * (r₂ - r) / ((r₂ - r₁) * r)))
      (kappa_cubicInv r₀ r₁ r₂)
theorem omega_cubicInv_def : omega_cubicInv = fun r₀ r₁ r₂ ℓ ℰ r ↦
    (√2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀))) * TauCeti.Real.legendreF
      (Real.arcsin √(r₁ * (r₂ - r) / ((r₂ - r₁) * r))) (kappa_cubicInv r₀ r₁ r₂) := by rfl
@[simp, grind =] theorem omega_cubicInv_apply (r₀ r₁ r₂ ℓ ℰ r : ℝ) :
    omega_cubicInv r₀ r₁ r₂ ℓ ℰ r = (√2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀))) *
      TauCeti.Real.legendreF (Real.arcsin √(r₁ * (r₂ - r) / ((r₂ - r₁) * r)))
        (kappa_cubicInv r₀ r₁ r₂) := by rfl

/-- Real basis solution `h₁(r)` `(756)`. -/
noncomputable def h1_cubicInv (k ℓ B ℰ r₀ r₁ r₂ r : ℝ) : ℝ :=
  r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)
theorem h1_cubicInv_def : h1_cubicInv = fun k ℓ B ℰ r₀ r₁ r₂ r ↦
    r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl
@[simp, grind =] theorem h1_cubicInv_apply (k ℓ B ℰ r₀ r₁ r₂ r : ℝ) :
    h1_cubicInv k ℓ B ℰ r₀ r₁ r₂ r =
      r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl

/-- Real basis solution `h₂(r)` `(757)`. -/
noncomputable def h2_cubicInv (k ℓ B ℰ r₀ r₁ r₂ r : ℝ) : ℝ :=
  r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)
theorem h2_cubicInv_def : h2_cubicInv = fun k ℓ B ℰ r₀ r₁ r₂ r ↦
    r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl
@[simp, grind =] theorem h2_cubicInv_apply (k ℓ B ℰ r₀ r₁ r₂ r : ℝ) :
    h2_cubicInv k ℓ B ℰ r₀ r₁ r₂ r =
      r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl

/-- Real basis solution `g₁(r)` `(776)`. -/
noncomputable def g1_cubicInv (r₀ r₁ r₂ ℓ ℰ r : ℝ) : ℝ :=
  -(ℓ / r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)
theorem g1_cubicInv_def : g1_cubicInv = fun r₀ r₁ r₂ ℓ ℰ r ↦
    -(ℓ / r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl
@[simp, grind =] theorem g1_cubicInv_apply (r₀ r₁ r₂ ℓ ℰ r : ℝ) :
    g1_cubicInv r₀ r₁ r₂ ℓ ℰ r = -(ℓ / r) * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl

/-- Real basis solution `g₂(r)` `(777)`. -/
noncomputable def g2_cubicInv (r₀ r₁ r₂ ℓ ℰ r : ℝ) : ℝ :=
  (ℓ / r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)
theorem g2_cubicInv_def : g2_cubicInv = fun r₀ r₁ r₂ ℓ ℰ r ↦
    (ℓ / r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl
@[simp, grind =] theorem g2_cubicInv_apply (r₀ r₁ r₂ ℓ ℰ r : ℝ) :
    g2_cubicInv r₀ r₁ r₂ ℓ ℰ r = (ℓ / r) * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by rfl

/-- Linear combination `h(r)` `(804)`. -/
noncomputable def hLin_cubicInv (k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r : ℝ) : ℝ :=
  r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) *
    (c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) + c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r))
theorem hLin_cubicInv_def : hLin_cubicInv = fun k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r ↦
    r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) * (c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
      c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl
@[simp, grind =] theorem hLin_cubicInv_apply (k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r : ℝ) :
    hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r = r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) *
      (c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
        c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl

/-- Boxed `g(r)` `(803)` as printed (with `+c₁ sin Ω` instead of `-c₁ sin Ω`). -/
noncomputable def gLin_paper_cubicInv (r₀ r₁ r₂ ℓ ℰ c₁ c₂ r : ℝ) : ℝ :=
  (ℓ / r) * (c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
    c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r))
theorem gLin_paper_cubicInv_def : gLin_paper_cubicInv = fun r₀ r₁ r₂ ℓ ℰ c₁ c₂ r ↦ (ℓ / r) *
    (c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
      c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl
@[simp, grind =] theorem gLin_paper_cubicInv_apply (r₀ r₁ r₂ ℓ ℰ c₁ c₂ r : ℝ) :
    gLin_paper_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂ r = (ℓ / r) *
      (c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
        c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl

/-- Repaired linear combination `g(r)` matching `(804)` under `gFromH`. -/
noncomputable def gLin_repaired_cubicInv (r₀ r₁ r₂ ℓ ℰ c₁ c₂ r : ℝ) : ℝ :=
  (ℓ / r) * (-c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
    c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r))
theorem gLin_repaired_cubicInv_def : gLin_repaired_cubicInv = fun r₀ r₁ r₂ ℓ ℰ c₁ c₂ r ↦
    (ℓ / r) * (-c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
      c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl
@[simp, grind =] theorem gLin_repaired_cubicInv_apply (r₀ r₁ r₂ ℓ ℰ c₁ c₂ r : ℝ) :
    gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂ r = (ℓ / r) *
      (-c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) +
        c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) := by rfl

theorem P1_repaired_eq_odeP1 {k ℓ B ℰ r : ℝ} (hE : ℰ < 0) (hr : r ≠ 0)
    (hQ : Q_cubicInv k ℓ B ℰ r ≠ 0) :
    P1_repaired_cubicInv k ℓ B ℰ r =
      odeP1 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ r := by
  rw [P1_repaired_cubicInv_apply, odeP1_apply, energy_sub_V_eff_cubicInv hE hr,
    V_eff'_cubicInv_apply]
  field_simp [hr, hQ]; rw [Q_cubicInv_apply]; ring

/-- Refutation for `(727)`: paper's `P₁` differs from `odeP1` wherever `12kr - 18|ℰ|r² - 3ℓ² ≠ 0`,
and such points exist on every nondegenerate interval `(r₁, r₂)`. -/
theorem erratum_cubicInv_P1_missing_two {k ℓ B ℰ : ℝ} (hE : ℰ < 0) :
    (∀ r, r ≠ 0 → Q_cubicInv k ℓ B ℰ r ≠ 0 → 12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2 ≠ 0 →
      P1_paper_cubicInv k ℓ B ℰ r ≠ odeP1 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ r) ∧
      ∀ {r₁ r₂}, 0 < r₁ → r₁ < r₂ → (∀ r ∈ Ioo r₁ r₂, Q_cubicInv k ℓ B ℰ r ≠ 0) →
        ∃ r ∈ Ioo r₁ r₂,
          P1_paper_cubicInv k ℓ B ℰ r ≠
            odeP1 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ r := by
  have hpt : ∀ r, r ≠ 0 → Q_cubicInv k ℓ B ℰ r ≠ 0 →
      12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2 ≠ 0 →
      P1_paper_cubicInv k ℓ B ℰ r ≠ odeP1 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ r := by
    intro r hr hQ hnum heq
    rw [← P1_repaired_eq_odeP1 hE hr hQ, P1_paper_cubicInv_apply, P1_repaired_cubicInv_apply] at heq
    have hdiff : (12 * k * r - 18 * |ℰ| * r ^ 2 - 3 * ℓ ^ 2) / (2 * Q_cubicInv k ℓ B ℰ r) = 0 := by
      linear_combination heq
    exact (div_eq_zero_iff.mp hdiff).elim hnum (mul_ne_zero two_ne_zero hQ)
  refine ⟨hpt, fun {r₁ r₂} hr₁ hr₁₂ hQ ↦ ?_⟩
  let m1 := (3 * r₁ + r₂) / 4; let m2 := (r₁ + r₂) / 2; let m3 := (r₁ + 3 * r₂) / 4
  have hm1 : m1 ∈ Ioo r₁ r₂ := ⟨by dsimp [m1]; linarith, by dsimp [m1]; linarith⟩
  have hm2 : m2 ∈ Ioo r₁ r₂ := ⟨by dsimp [m2]; linarith, by dsimp [m2]; linarith⟩
  have hm3 : m3 ∈ Ioo r₁ r₂ := ⟨by dsimp [m3]; linarith, by dsimp [m3]; linarith⟩
  by_cases h1 : 12 * k * m1 - 18 * |ℰ| * m1 ^ 2 - 3 * ℓ ^ 2 ≠ 0
  · exact ⟨m1, hm1, hpt m1 (hr₁.trans hm1.1).ne' (hQ m1 hm1) h1⟩
  · by_cases h2 : 12 * k * m2 - 18 * |ℰ| * m2 ^ 2 - 3 * ℓ ^ 2 ≠ 0
    · exact ⟨m2, hm2, hpt m2 (hr₁.trans hm2.1).ne' (hQ m2 hm2) h2⟩
    · by_cases h3 : 12 * k * m3 - 18 * |ℰ| * m3 ^ 2 - 3 * ℓ ^ 2 ≠ 0
      · exact ⟨m3, hm3, hpt m3 (hr₁.trans hm3.1).ne' (hQ m3 hm3) h3⟩
      · exfalso; push Not at h1 h2 h3
        have hzero : 18 * |ℰ| * (r₂ - r₁) ^ 2 / 8 = 0 := by
          dsimp [m1, m2, m3] at h1 h2 h3; linear_combination -(h1 - 2 * h2 + h3)
        have hpos : 0 < 18 * |ℰ| * (r₂ - r₁) ^ 2 / 8 :=
          div_pos (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hE.ne))
            (sq_pos_of_pos (sub_pos.mpr hr₁₂))) (by norm_num)
        linarith

theorem P2_cubicInv_eq_odeP2 {k ℓ B ℰ r : ℝ} (hE : ℰ < 0) (hB : B ≠ 0) (hr : r ≠ 0)
    (hQ : Q_cubicInv k ℓ B ℰ r ≠ 0) :
    P2_cubicInv k ℓ B ℰ r =
      odeP2 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) (V_eff''_cubicInv ℓ k B) ℰ ℓ r := by
  rw [P2_cubicInv_apply, odeP2_apply, energy_sub_V_eff_cubicInv hE hr, V_eff'_cubicInv_apply,
    V_eff''_cubicInv_apply]
  field_simp [hB, hr, hQ]; rw [Q_cubicInv_apply]; ring

private lemma hasDerivAt_w_riccati {k ℓ B ℰ r : ℝ} (σ : ℂ) (hσ : σ ^ 2 = -1) (hr : 0 < r)
    (hQ : 0 < Q_cubicInv k ℓ B ℰ r) :
    let w : ℝ → ℂ := fun ρ ↦ σ * ℓ / √(ρ * Q_cubicInv k ℓ B ℰ ρ)
    let w' : ℂ := -(σ * ℓ * (3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B)) /
      √(r * Q_cubicInv k ℓ B ℰ r) ^ 3
    HasDerivAt w w' r ∧
      (r * Q_cubicInv k ℓ B ℰ r : ℂ) * (w' + w r ^ 2) +
        ((3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B : ℝ) : ℂ) * w r + (ℓ ^ 2 : ℂ) = 0 := by
  intro w w'
  have hrQ : 0 < r * Q_cubicInv k ℓ B ℰ r := mul_pos hr hQ
  set S := √(r * Q_cubicInv k ℓ B ℰ r)
  have hS : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hrQ).ne'
  have hSc : (√(r * Q_cubicInv k ℓ B ℰ r) : ℂ) ≠ 0 := hS
  have hS2 : S ^ 2 = r * Q_cubicInv k ℓ B ℰ r := Real.sq_sqrt hrQ.le
  have hg : HasDerivAt (fun ρ ↦ ρ * Q_cubicInv k ℓ B ℰ ρ)
      (2 * (3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B)) r := by
    have hpoly : (fun ρ ↦ ρ * Q_cubicInv k ℓ B ℰ ρ) =
        fun ρ ↦ 2 * k * ρ ^ 3 - 2 * |ℰ| * ρ ^ 4 - ℓ ^ 2 * ρ ^ 2 + 2 * B * ρ := by
      ext ρ; rw [Q_cubicInv_apply]; ring
    rw [hpoly]
    exact (((((hasDerivAt_pow 3 r).const_mul (2 * k)).sub
      ((hasDerivAt_pow 4 r).const_mul (2 * |ℰ|))).sub
      ((hasDerivAt_pow 2 r).const_mul (ℓ ^ 2))).add
      ((hasDerivAt_id r).const_mul (2 * B))).congr_deriv (by simp; ring)
  have hc : HasDerivAt (fun ρ : ℝ ↦ (√(ρ * Q_cubicInv k ℓ B ℰ ρ) : ℂ))
      (((3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B) / S : ℝ) : ℂ) r :=
    (((Real.hasDerivAt_sqrt hrQ.ne').comp r hg).congr_deriv (by ring)).ofReal_comp
  have hw : HasDerivAt w w' r := by
    refine ((hc.inv hS).const_mul (σ * ℓ)).congr_of_eventuallyEq
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
    dsimp [w', S]; push_cast; field_simp [hS]
  have hS2c : (r * Q_cubicInv k ℓ B ℰ r : ℂ) = (√(r * Q_cubicInv k ℓ B ℰ r) : ℂ) ^ 2 := by
    exact_mod_cast hS2.symm
  refine ⟨hw, ?_⟩
  dsimp [w, w']; rw [hS2c]; push_cast; field_simp [hSc]
  linear_combination (ℓ : ℂ) ^ 2 * (√(r * Q_cubicInv k ℓ B ℰ r) : ℂ) * hσ

theorem hasDerivAt_wPlus_riccati {k ℓ B ℰ r : ℝ} (hr : 0 < r) (hQ : 0 < Q_cubicInv k ℓ B ℰ r) :
    let w' : ℂ := -(Complex.I * ℓ * (3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B)) /
      √(r * Q_cubicInv k ℓ B ℰ r) ^ 3
    HasDerivAt (wPlus_cubicInv k ℓ B ℰ) w' r ∧
      (r * Q_cubicInv k ℓ B ℰ r : ℂ) * (w' + wPlus_cubicInv k ℓ B ℰ r ^ 2) +
        ((3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B : ℝ) : ℂ) *
          wPlus_cubicInv k ℓ B ℰ r + (ℓ ^ 2 : ℂ) = 0 := by
  simpa only [wPlus_cubicInv_def] using hasDerivAt_w_riccati Complex.I Complex.I_sq hr hQ

theorem hasDerivAt_wMinus_riccati {k ℓ B ℰ r : ℝ} (hr : 0 < r) (hQ : 0 < Q_cubicInv k ℓ B ℰ r) :
    let w' : ℂ := -((-Complex.I) * ℓ * (3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B)) /
      √(r * Q_cubicInv k ℓ B ℰ r) ^ 3
    HasDerivAt (wMinus_cubicInv k ℓ B ℰ) w' r ∧
      (r * Q_cubicInv k ℓ B ℰ r : ℂ) * (w' + wMinus_cubicInv k ℓ B ℰ r ^ 2) +
        ((3 * k * r ^ 2 - 4 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + B : ℝ) : ℂ) *
          wMinus_cubicInv k ℓ B ℰ r + (ℓ ^ 2 : ℂ) = 0 := by
  simpa only [wMinus_cubicInv_def, neg_mul] using
    hasDerivAt_w_riccati (-Complex.I) (by rw [neg_sq, Complex.I_sq]) hr hQ

/-- Elliptic integral evaluation `(746)`–`(752)` of `∫_{r}^{r₂} w_±(u) du = ± i Ω(r)`. -/
theorem integral_w_eq_I_mul_omega {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hE : ℰ ≠ 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    ∫ u in r..r₂, wPlus_cubicInv k ℓ B ℰ u = Complex.I * omega_cubicInv r₀ r₁ r₂ ℓ ℰ r ∧
      ∫ u in r..r₂, wMinus_cubicInv k ℓ B ℰ u = -(Complex.I * omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) := by
  have hr₁₂ : r₁ < r₂ := hr.1.trans hr.2
  have haE : 0 < |ℰ| := abs_pos.mpr hE
  have h1p : 0 < r₁ := hr₀.trans hr₀₁; have h02 : 0 < r₂ - r₀ := by linarith
  have h2E : 0 < 2 * |ℰ| := by positivity
  have hint_fn : ∀ σ : ℂ, ∫ u in r..r₂, σ * ℓ / √(u * Q_cubicInv k ℓ B ℰ u) =
      σ * omega_cubicInv r₀ r₁ r₂ ℓ ℰ r := fun σ ↦ by
    have hw_eq : EqOn (fun u ↦ σ * ℓ / √(u * Q_cubicInv k ℓ B ℰ u))
        (fun u ↦ (σ * ℓ / √(2 * |ℰ|)) *
          ((1 / √(u * (u - r₀) * (u - r₁) * (r₂ - u)) : ℝ) : ℂ)) (uIcc r r₂) := by
      intro u hu; rw [uIcc_of_le hr.2.le] at hu; dsimp only
      have hu_nn : 0 ≤ u * (u - r₀) * (u - r₁) * (r₂ - u) :=
        mul_nonneg (mul_nonneg (mul_nonneg ((h1p.trans_le (hr.1.le.trans hu.1)).le)
          (by linarith [hu.1, hr.1])) (by linarith [hu.1, hr.1])) (by linarith [hu.2])
      rw [show u * Q_cubicInv k ℓ B ℰ u = (2 * |ℰ|) * (u * (u - r₀) * (u - r₁) * (r₂ - u)) by
          rw [hQ]; ring, Real.sqrt_mul h2E.le]; push_cast; ring
    have hmul : √(2 * |ℰ|) * √(r₁ * (r₂ - r₀)) = √2 * √(|ℰ| * r₁ * (r₂ - r₀)) := by
      rw [← Real.sqrt_mul h2E.le,
        show 2 * |ℰ| * (r₁ * (r₂ - r₀)) = 2 * (|ℰ| * r₁ * (r₂ - r₀)) by ring,
        Real.sqrt_mul two_pos.le]
    have hcoeff : ℓ / √(2 * |ℰ|) * (2 / √(r₁ * (r₂ - r₀))) =
        √2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀)) := by
      rw [div_mul_div_comm, hmul, div_eq_div_iff (by positivity) (by positivity)]
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
      rw [show √2 * ℓ * (√2 * √(|ℰ| * r₁ * (r₂ - r₀))) =
        ℓ * √2 ^ 2 * √(|ℰ| * r₁ * (r₂ - r₀)) by ring, h2]
    have hcoeff_c : (ℓ : ℂ) / √(2 * |ℰ|) * (2 / √(r₁ * (r₂ - r₀))) =
        √2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀)) := by exact_mod_cast hcoeff
    rw [intervalIntegral.integral_congr hw_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, integral_inv_sqrt_quartic_sec43 hr₀ hr₀₁ hr₁₂ hr,
      omega_cubicInv_apply, kappa_cubicInv_apply]
    push_cast
    linear_combination σ * TauCeti.Real.legendreF
      (Real.arcsin √(r₁ * (r₂ - r) / ((r₂ - r₁) * r)))
      √(r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀))) * hcoeff_c
  exact ⟨by simpa only [wPlus_cubicInv_def] using hint_fn Complex.I,
    by simpa only [wMinus_cubicInv_def, neg_mul] using hint_fn (-Complex.I)⟩

/-- Complex linear combination `(756)`–`(757)` gives `h₁(r)` and `h₂(r)`. -/
theorem complex_ansatz_cubicInv_eq {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hE : ℰ ≠ 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    let amp : ℂ := (r ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ r) : ℝ)
    let hp := amp * Complex.exp (∫ u in r..r₂, wPlus_cubicInv k ℓ B ℰ u)
    let hm := amp * Complex.exp (∫ u in r..r₂, wMinus_cubicInv k ℓ B ℰ u)
    (hp + hm) / 2 = h1_cubicInv k ℓ B ℰ r₀ r₁ r₂ r ∧
      (hp - hm) / (2 * Complex.I) = h2_cubicInv k ℓ B ℰ r₀ r₁ r₂ r := by
  intro amp hp hm
  obtain ⟨hIp, hIm⟩ := integral_w_eq_I_mul_omega hE hr₀ hr₀₁ hr hQ
  set Ω := omega_cubicInv r₀ r₁ r₂ ℓ ℰ r
  have hep : Complex.exp (Complex.I * Ω) = Real.cos Ω + Real.sin Ω * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hem : Complex.exp (-(Complex.I * Ω)) = Real.cos Ω - Real.sin Ω * Complex.I := by
    rw [show -(Complex.I * Ω) = ((-Ω : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  exact ⟨by dsimp [hp, hm, amp]; rw [hIp, hIm, hep, hem, h1_cubicInv_apply]; push_cast; ring,
    by dsimp [hp, hm, amp]; rw [hIp, hIm, hep, hem, h2_cubicInv_apply]; push_cast
       field_simp [Complex.I_ne_zero]; ring⟩

private lemma kappa_sq_lt_one {r₀ r₁ r₂ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) :
    kappa_cubicInv r₀ r₁ r₂ ^ 2 < 1 := by
  have ⟨h1p, h12p, h02p⟩ : 0 < r₁ ∧ 0 < r₂ - r₁ ∧ 0 < r₂ - r₀ :=
    ⟨hr₀.trans hr₀₁, sub_pos.mpr hr₁₂, by linarith⟩
  rw [kappa_cubicInv_apply, Real.sq_sqrt (by positivity), div_lt_one (by positivity)]; nlinarith

/-- Derivative `(765)` of `Ω(r)`: `Ω'(r) = -ℓ / √(r Q(r))`. -/
theorem hasDerivAt_omega_cubicInv {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hE : ℰ ≠ 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    HasDerivAt (omega_cubicInv r₀ r₁ r₂ ℓ ℰ) (-ℓ / √(r * Q_cubicInv k ℓ B ℰ r)) r := by
  have hr₁₂ : r₁ < r₂ := hr.1.trans hr.2
  have h1p : 0 < r₁ := hr₀.trans hr₀₁; have h02 : 0 < r₂ - r₀ := by linarith
  have haE : 0 < |ℰ| := abs_pos.mpr hE
  have hW : 0 < r * (r - r₀) * (r - r₁) * (r₂ - r) :=
    mul_pos (mul_pos (mul_pos (h1p.trans hr.1) (by linarith [hr.1])) (by linarith [hr.1]))
      (by linarith [hr.2])
  refine ((hasDerivAt_legendreF_cubic hr₀ hr₀₁ hr₁₂ hr).const_mul
    (√2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀)))).congr_of_eventuallyEq
      (.of_forall fun u ↦ (omega_cubicInv_apply r₀ r₁ r₂ ℓ ℰ u).symm) |>.congr_deriv ?_
  have hQeq : r * Q_cubicInv k ℓ B ℰ r = 2 * |ℰ| * (r * (r - r₀) * (r - r₁) * (r₂ - r)) := by
    rw [hQ]; ring
  rw [hQeq, Real.sqrt_mul (by positivity : 0 ≤ 2 * |ℰ|), Real.sqrt_mul two_pos.le,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul haE.le,
    Real.sqrt_mul (by positivity)]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr haE).ne',
    (Real.sqrt_pos.mpr h1p).ne', (Real.sqrt_pos.mpr h02).ne', (Real.sqrt_pos.mpr hW).ne']
  rw [Real.sq_sqrt two_pos.le]; ring

/-- Radial factor identity `(766)`. -/
theorem hasDerivAt_cubic_factor_id {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hE : ℰ < 0) (hα : 1 < alpha_cubicInv ℓ k B) (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    let D : ℝ → ℝ := fun u ↦ (u - r₀) * (u - r₁) * (r₂ - u)
    let d : ℝ := r ^ (1 / 2 : ℝ) * (k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B)) /
      (2 * |ℰ| * D r * √(D r))
    HasDerivAt (fun u ↦ u ^ (3 / 2 : ℝ) / √(D u)) d r ∧
      (√(2 * |ℰ|) / r ^ 2) * D r * d =
        k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B) /
          (r ^ (3 / 2 : ℝ) * √(2 * |ℰ| * D r)) := by
  intro D d
  have hrp : 0 < r := (hr₀.trans hr₀₁).trans hr.1
  have hDr : 0 < D r :=
    mul_pos (mul_pos (sub_pos.mpr (hr₀₁.trans hr.1)) (sub_pos.mpr hr.1)) (sub_pos.mpr hr.2)
  have haE : 0 < |ℰ| := abs_pos.mpr hE.ne; have hsD : √(D r) ≠ 0 := (Real.sqrt_pos.mpr hDr).ne'
  have hr32 : r ^ (3 / 2 : ℝ) = r * r ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrp, Real.rpow_one]
  have hr12_sq : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le]; norm_num
  have hD_eq : D = fun u ↦ (2 * k * u ^ 2 - 2 * |ℰ| * u ^ 3 - ℓ ^ 2 * u + 2 * B) / (2 * |ℰ|) := by
    ext u; dsimp [D]; have := hQ u; rw [Q_cubicInv_apply] at this
    field_simp [haE.ne']; linarith
  have hDd : HasDerivAt D ((4 * k * r - 6 * |ℰ| * r ^ 2 - ℓ ^ 2) / (2 * |ℰ|)) r := by
    rw [hD_eq]
    exact ((((((hasDerivAt_pow 2 r).const_mul (2 * k)).sub
      ((hasDerivAt_pow 3 r).const_mul (2 * |ℰ|))).sub
      ((hasDerivAt_id r).const_mul (ℓ ^ 2))).add_const (2 * B)).div_const _).congr_deriv
      (by simp; ring)
  have hnum : HasDerivAt (fun u ↦ u ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * r ^ (1 / 2 : ℝ)) r := by
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := (3 / 2 : ℝ))
  have hfac : k * r ^ 2 - ℓ ^ 2 * r + 3 * B =
      k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B) := by
    have := V_eff'_cubicInv_eq_factored hk hB hα hrp.ne'
    rw [V_eff'_cubicInv_apply] at this
    exact mul_right_cancel₀ (pow_ne_zero 4 hrp.ne')
      ((div_eq_div_iff (pow_ne_zero 4 hrp.ne') (pow_ne_zero 4 hrp.ne')).mp this)
  set Dr := D r
  have hQ_r : 2 * |ℰ| * Dr = 2 * k * r ^ 2 - 2 * |ℰ| * r ^ 3 - ℓ ^ 2 * r + 2 * B := by
    dsimp [Dr, D]; rw [← mul_assoc, ← mul_assoc, ← hQ r, Q_cubicInv_apply]
  have hd : HasDerivAt (fun u ↦ u ^ (3 / 2 : ℝ) / √(D u)) d r := by
    refine (hnum.div ((Real.hasDerivAt_sqrt hDr.ne').comp r hDd) hsD).congr_deriv ?_
    simp only [Function.comp_apply]
    change ((3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) * √Dr -
      r ^ (3 / 2 : ℝ) * (1 / (2 * √Dr) * ((4 * k * r - 6 * |ℰ| * r ^ 2 - ℓ ^ 2) / (2 * |ℰ|)))) /
      √Dr ^ 2 = r ^ (1 / 2 : ℝ) * (k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B)) /
      (2 * |ℰ| * Dr * √Dr)
    rw [hr32, Real.sq_sqrt hDr.le]; field_simp [hsD, hDr.ne', haE.ne']
    rw [Real.sq_sqrt hDr.le]; linear_combination 3 * hQ_r + 2 * hfac
  refine ⟨hd, ?_⟩
  change (√(2 * |ℰ|) / r ^ 2) * Dr * (r ^ (1 / 2 : ℝ) *
    (k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B)) / (2 * |ℰ| * Dr * √Dr)) =
    k * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B) / (r ^ (3 / 2 : ℝ) * √(2 * |ℰ| * Dr))
  rw [hr32, Real.sqrt_mul (by positivity : 0 ≤ 2 * |ℰ|)]
  have hsq2E : √(2 * |ℰ|) ^ 2 = 2 * |ℰ| := Real.sq_sqrt (by positivity)
  field_simp [hrp.ne', hDr.ne', hsD, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * |ℰ|)).ne',
    (Real.rpow_pos_of_pos hrp (1 / 2 : ℝ)).ne']
  rw [hsq2E, hr12_sq]

/-- Reconstruction identity `(761)` matching `GeneralAnsatz.gFromH`. -/
theorem gFromH_cubicInv_eq_761 {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hk : 0 < k) (hB : 0 < B) (hE : ℰ < 0)
    (hα : 1 < alpha_cubicInv ℓ k B) (hr : r ≠ 0) (h h' : ℝ → ℝ)
    (hQ : Q_cubicInv k ℓ B ℰ r = 2 * |ℰ| * (r - r₀) * (r - r₁) * (r₂ - r)) :
    gFromH (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ h h' r =
      -(2 * |ℰ| / r ^ 2) * (r - r₀) * (r - r₁) * (r₂ - r) * h' r +
        k / r ^ 3 * (r - rMin_cubicInv ℓ k B) * (r - rMax_cubicInv ℓ k B) * h r := by
  rw [gFromH_apply, energy_sub_V_eff_cubicInv hE hr, hQ, V_eff'_cubicInv_eq_factored hk hB hα hr]
  field_simp [hr]; ring

private lemma Q_pos_Ioo {k ℓ B ℰ r₀ r₁ r₂ r : ℝ} (hE : ℰ ≠ 0) (hr₀₁ : r₀ < r₁)
    (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    0 < Q_cubicInv k ℓ B ℰ r := by
  have haE : 0 < |ℰ| := abs_pos.mpr hE
  rw [hQ]; exact mul_pos (mul_pos (mul_pos (by positivity)
    (sub_pos.mpr (hr₀₁.trans hr.1))) (sub_pos.mpr hr.1)) (sub_pos.mpr hr.2)

private lemma hasDerivAt_mul_g_comb {k ℓ B ℰ r₀ r₁ r₂ : ℝ} (hE : ℰ ≠ 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) {r : ℝ} (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u))
    (s₁ c₁ c₂ : ℝ) :
    let g : ℝ → ℝ := fun ρ ↦ (ℓ / ρ) * (s₁ * c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
      c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ))
    DifferentiableAt ℝ g r ∧ HasDerivAt (fun ρ ↦ ρ * g ρ)
      (-(ℓ ^ 2 / √(r * Q_cubicInv k ℓ B ℰ r)) *
        (s₁ * c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) -
          c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r))) r := by
  intro g; have hrp : 0 < r := (hr₀.trans hr₀₁).trans hr.1
  have hΩ := hasDerivAt_omega_cubicInv hE hr₀ hr₀₁ hr hQ
  have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[nhds r]
      (fun ρ ↦ ℓ * (s₁ * c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
        c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ))) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hrp) fun ρ (hρ : 0 < ρ) ↦ by
      dsimp [g]; field_simp [hρ.ne']
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (-(ℓ ^ 2 / √(r * Q_cubicInv k ℓ B ℰ r)) *
      (s₁ * c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) -
        c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r))) r :=
    ((((hΩ.sin.const_mul (s₁ * c₁)).add (hΩ.cos.const_mul c₂)).const_mul ℓ).congr_of_eventuallyEq
      hev).congr_deriv (by ring)
  have hevg : g =ᶠ[nhds r] (fun ρ ↦ (ρ * g ρ) / ρ) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hrp) fun ρ (hρ : 0 < ρ) ↦ by field_simp [hρ.ne']
  exact ⟨(hrg.differentiableAt.div differentiableAt_id hrp.ne').congr_of_eventuallyEq hevg, hrg⟩

/-- `(hLin_cubicInv, gLin_repaired_cubicInv)` solves `gFromH`, `(e1)`, `(e2)`, and `(equah)` on
`(r₁, r₂)`. -/
theorem hLin_cubicInv_solves_all {k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r : ℝ} (hE : ℰ < 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr : r ∈ Ioo r₁ r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    let h := hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂
    let g := gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂
    DifferentiableAt ℝ h r ∧ HasDerivAt h (deriv h r) r ∧
      gFromH (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ h (deriv h) r = g r ∧
      (2 * (ℰ - V_eff_cubicInv ℓ k B r) * deriv h r - V_eff'_cubicInv ℓ k B r * h r +
        g r / r = 0) ∧
      HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (g r + r * deriv g r - ℓ ^ 2 / r ^ 2 * h r = 0) ∧
      deriv (deriv h) r +
        odeP1 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ r * deriv h r +
        odeP2 (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B)
          (V_eff''_cubicInv ℓ k B) ℰ ℓ r * h r = 0 := by
  intro h g
  have hdiff_h : ∀ u ∈ Ioo r₁ r₂, DifferentiableAt ℝ h u := fun u hu ↦ by
    have hup : 0 < u := (hr₀.trans hr₀₁).trans hu.1
    have hQu : 0 < Q_cubicInv k ℓ B ℰ u := Q_pos_Ioo hE.ne hr₀₁ hu hQ
    have hQd : DifferentiableAt ℝ (Q_cubicInv k ℓ B ℰ) u := by rw [Q_cubicInv_def]; fun_prop
    have hΩd := (hasDerivAt_omega_cubicInv hE.ne hr₀ hr₀₁ hu hQ).differentiableAt
    have hamp : DifferentiableAt ℝ (fun ρ ↦ ρ ^ (3 / 2 : ℝ) / √(Q_cubicInv k ℓ B ℰ ρ)) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hup.ne')).differentiableAt.div
        (hQd.sqrt hQu.ne') (Real.sqrt_pos.mpr hQu).ne'
    have htrig : DifferentiableAt ℝ (fun ρ ↦ c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
        c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ)) u :=
      (hΩd.cos.const_mul c₁).add (hΩd.sin.const_mul c₂)
    exact (hamp.mul htrig).congr_of_eventuallyEq
      (.of_forall fun _ ↦ by simp [h, hLin_cubicInv_apply])
  have hgFromH_on : ∀ u ∈ Ioo r₁ r₂,
      gFromH (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B) ℰ h (deriv h) u = g u := fun u hu ↦ by
    have hup : 0 < u := (hr₀.trans hr₀₁).trans hu.1
    have hQu : 0 < Q_cubicInv k ℓ B ℰ u := Q_pos_Ioo hE.ne hr₀₁ hu hQ
    have hEV : 0 < ℰ - V_eff_cubicInv ℓ k B u :=
      (energy_sub_V_eff_cubicInv hE hup.ne').symm ▸ div_pos hQu (by positivity)
    have hev : (fun ρ ↦ √(2 * (ℰ - V_eff_cubicInv ℓ k B ρ)) * h ρ) =ᶠ[nhds u]
        (fun ρ ↦ c₁ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
          c₂ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu) fun ρ hρ ↦ by
        have hρp : 0 < ρ := (hr₀.trans hr₀₁).trans hρ.1
        have hQρ : 0 < Q_cubicInv k ℓ B ℰ ρ := Q_pos_Ioo hE.ne hr₀₁ hρ hQ
        have hrp2 : (ρ ^ (3 / 2 : ℝ)) ^ 2 = ρ ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hρp.le]; norm_num
        have hsr : √(2 * (ℰ - V_eff_cubicInv ℓ k B ρ)) =
            √(Q_cubicInv k ℓ B ℰ ρ) / ρ ^ (3 / 2 : ℝ) := by
          rw [energy_sub_V_eff_cubicInv hE hρp.ne',
            show 2 * (Q_cubicInv k ℓ B ℰ ρ / (2 * ρ ^ 3)) = Q_cubicInv k ℓ B ℰ ρ / ρ ^ 3 by ring,
            Real.sqrt_div hQρ.le, ← hrp2, Real.sqrt_sq (Real.rpow_nonneg hρp.le _)]
        dsimp [h]; rw [hLin_cubicInv_apply, hsr]
        field_simp [(Real.sqrt_pos.mpr hQρ).ne', (Real.rpow_pos_of_pos hρp (3 / 2 : ℝ)).ne']
    have hΩ := hasDerivAt_omega_cubicInv hE.ne hr₀ hr₀₁ hu hQ
    have hC := (hΩ.cos.const_mul c₁).add (hΩ.sin.const_mul c₂)
    rw [gFromH_eq_deriv_sqrt hEV (hasDerivAt_V_eff_cubicInv hup.ne')
      (hdiff_h u hu).hasDerivAt (hC.congr_of_eventuallyEq hev)]
    have hsr : √(2 * (ℰ - V_eff_cubicInv ℓ k B u)) = √(Q_cubicInv k ℓ B ℰ u) / (u * √u) := by
      have hu3 : u ^ 3 = (u * √u) ^ 2 := by nlinarith [Real.sq_sqrt hup.le]
      rw [energy_sub_V_eff_cubicInv hE hup.ne',
        show 2 * (Q_cubicInv k ℓ B ℰ u / (2 * u ^ 3)) = Q_cubicInv k ℓ B ℰ u / u ^ 3 by ring,
        Real.sqrt_div hQu.le, hu3, Real.sqrt_sq (by positivity)]
    dsimp [g]; rw [hsr, Real.sqrt_mul hup.le, gLin_repaired_cubicInv_apply]
    field_simp [hup.ne', (Real.sqrt_pos.mpr hup).ne', (Real.sqrt_pos.mpr hQu).ne']
    rw [Real.sq_sqrt hup.le]; ring
  have hrp : 0 < r := (hr₀.trans hr₀₁).trans hr.1
  have hQr : 0 < Q_cubicInv k ℓ B ℰ r := Q_pos_Ioo hE.ne hr₀₁ hr hQ
  have hh := (hdiff_h r hr).hasDerivAt; have hgF := hgFromH_on r hr
  have he1 : 2 * (ℰ - V_eff_cubicInv ℓ k B r) * deriv h r - V_eff'_cubicInv ℓ k B r * h r +
      g r / r = 0 := by rw [← hgF]; exact e1_gFromH _ _ _ _ _ hrp.ne'
  obtain ⟨hg_diff0, hrg0⟩ := hasDerivAt_mul_g_comb hE.ne hr₀ hr₀₁ hr hQ (-1) c₁ c₂
  have hgeq : (fun ρ ↦ (ℓ / ρ) * (-1 * c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
      c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ))) = g := by
    ext ρ; simp [g, gLin_repaired_cubicInv_apply]
  rw [hgeq] at hg_diff0
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    refine (hrg0.congr_of_eventuallyEq (.of_forall fun ρ ↦ by dsimp only; rw [← hgeq])).congr_deriv
      ?_
    have hr32 : r ^ (3 / 2 : ℝ) = r * √r := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrp, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    dsimp [h]; rw [hLin_cubicInv_apply, hr32, Real.sqrt_mul hrp.le]
    field_simp [hrp.ne', (Real.sqrt_pos.mpr hrp).ne', (Real.sqrt_pos.mpr hQr).ne']
    rw [Real.sq_sqrt hrp.le]; ring
  have he2 : g r + r * deriv g r - ℓ ^ 2 / r ^ 2 * h r = 0 := by
    have hd := ((hasDerivAt_id r).mul hg_diff0.hasDerivAt).unique hrg
    simp only [id_eq, one_mul] at hd; linarith
  have hEV : ℰ - V_eff_cubicInv ℓ k B r ≠ 0 :=
    ((energy_sub_V_eff_cubicInv hE hrp.ne').symm ▸ div_pos hQr (by positivity)).ne'
  have hh_deriv_diff : DifferentiableAt ℝ (deriv h) r := by
    have hev : deriv h =ᶠ[nhds r] (fun ρ ↦ (ρ * h ρ * V_eff'_cubicInv ℓ k B ρ - g ρ) /
        (2 * ρ * (ℰ - V_eff_cubicInv ℓ k B ρ))) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
        have hρp : 0 < ρ := (hr₀.trans hr₀₁).trans hρ.1
        have hEVρ : ℰ - V_eff_cubicInv ℓ k B ρ ≠ 0 :=
          ((energy_sub_V_eff_cubicInv hE hρp.ne').symm ▸
            div_pos (Q_pos_Ioo hE.ne hr₀₁ hρ hQ) (by positivity)).ne'
        have hgFρ := hgFromH_on ρ hρ; rw [gFromH_apply] at hgFρ
        field_simp [hρp.ne', hEVρ]; linarith
    have hdV := (hasDerivAt_V_eff_cubicInv (ℓ := ℓ) (k := k) (B := B) hrp.ne').differentiableAt
    have hdV' := (hasDerivAt_V_eff'_cubicInv (ℓ := ℓ) (k := k) (B := B) hrp.ne').differentiableAt
    exact ((((differentiableAt_id.mul (hdiff_h r hr)).mul hdV').sub hg_diff0).div
      ((differentiableAt_id.const_mul 2).mul (hdV.const_sub ℰ))
      (mul_ne_zero (mul_ne_zero two_ne_zero hrp.ne') hEV)).congr_of_eventuallyEq hev
  have hrg_gFH : HasDerivAt (fun ρ ↦ ρ * gFromH (V_eff_cubicInv ℓ k B) (V_eff'_cubicInv ℓ k B)
      ℰ h (deriv h) ρ) (ℓ ^ 2 / r ^ 2 * h r) r :=
    hrg.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
      dsimp only; rw [hgFromH_on ρ hρ])
  have hequah := (equah_iff_e1_e2 hrp.ne' hEV (hasDerivAt_V_eff_cubicInv hrp.ne')
    (hasDerivAt_V_eff'_cubicInv hrp.ne') hh hh_deriv_diff.hasDerivAt hrg_gFH).mp
      ⟨by rw [hgF]; exact he1, sub_self _⟩
  exact ⟨hdiff_h r hr, hh, hgF, he1, hrg, he2, hequah⟩

/-- Conservation and modulus `‖𝒜‖ = ℓ` `(779)` for `(gLin_repaired, hLin)` and `(g₁, h₁)`,
`(g₂, h₂)`. -/
theorem cubicInv_LRL_conserved_and_modulus {m k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ : ℝ} (hm : m ≠ 0)
    (hℓ : 0 < ℓ) (hE : ℰ < 0) (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u))
    {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t)
    (hr' : HasDerivAt r' (r'' t) t) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ_eq : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hf : f ‖r t‖ = -m * (V_eff'_cubicInv ℓ k B ‖r t‖ + ℓ ^ 2 / ‖r t‖ ^ 3))
    (hEn : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_cubicInv ℓ k B ‖r t‖ = ℰ)
    (hmem : ‖r t‖ ∈ Ioo r₁ r₂) :
    HasDerivAt (fun s ↦ genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂)
      (hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂) (r s) (r' s)) 0 t ∧
    ‖genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂)
      (hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂) (r t) (r' t)‖ ^ 2 = (c₁ ^ 2 + c₂ ^ 2) * ℓ ^ 2 ∧
    HasDerivAt (fun s ↦ genLRL (g1_cubicInv r₀ r₁ r₂ ℓ ℰ)
      (h1_cubicInv k ℓ B ℰ r₀ r₁ r₂) (r s) (r' s)) 0 t ∧
    ‖genLRL (g1_cubicInv r₀ r₁ r₂ ℓ ℰ) (h1_cubicInv k ℓ B ℰ r₀ r₁ r₂) (r t) (r' t)‖ = ℓ ∧
    HasDerivAt (fun s ↦ genLRL (g2_cubicInv r₀ r₁ r₂ ℓ ℰ)
      (h2_cubicInv k ℓ B ℰ r₀ r₁ r₂) (r s) (r' s)) 0 t ∧
    ‖genLRL (g2_cubicInv r₀ r₁ r₂ ℓ ℰ) (h2_cubicInv k ℓ B ℰ r₀ r₁ r₂) (r t) (r' t)‖ = ℓ := by
  have hcons : ∀ a b : ℝ,
      HasDerivAt (fun s ↦ genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ a b)
        (hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ a b) (r s) (r' s)) 0 t ∧
      ‖genLRL (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ a b)
        (hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ a b) (r t) (r' t)‖ ^ 2 = (a ^ 2 + b ^ 2) * ℓ ^ 2 := by
    intro a b
    have hsol := hLin_cubicInv_solves_all (c₁ := a) (c₂ := b) hE hr₀ hr₀₁ hmem hQ
    have hrt : r t ≠ 0 := by
      intro h0; have := (hr₀.trans hr₀₁).trans hmem.1; rw [h0, norm_zero] at this; linarith
    have hrp : 0 < ‖r t‖ := norm_pos_iff.mpr hrt
    have hQp : 0 < Q_cubicInv k ℓ B ℰ ‖r t‖ := Q_pos_Ioo hE.ne hr₀₁ hmem hQ
    have hEV : 2 * (ℰ - V_eff_cubicInv ℓ k B ‖r t‖) = Q_cubicInv k ℓ B ℰ ‖r t‖ / ‖r t‖ ^ 3 := by
      rw [energy_sub_V_eff_cubicInv hE hrp.ne']; ring
    have hg : HasDerivAt (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ a b)
        (deriv (gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ a b) ‖r t‖) ‖r t‖ := by
      have hdiff := (hasDerivAt_mul_g_comb hE.ne hr₀ hr₀₁ hmem hQ (-1) a b).1
      exact (hdiff.congr_of_eventuallyEq (.of_forall fun _ ↦ by
        simp [gLin_repaired_cubicInv_apply])).hasDerivAt
    refine ⟨hasDerivAt_genLRL_zero hm hr hr' hrt hNL hℓ_eq hf hEn hg hsol.2.1
      hsol.2.2.2.1 hsol.2.2.2.2.2.1, ?_⟩
    rw [norm_sq_genLRL_energy _ _ _ hℓ_eq hEn, show 2 * ℓ ^ 2 *
        hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ a b ‖r t‖ ^ 2 * (ℰ - V_eff_cubicInv ℓ k B ‖r t‖) =
        ℓ ^ 2 * (2 * (ℰ - V_eff_cubicInv ℓ k B ‖r t‖) *
          hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ a b ‖r t‖ ^ 2) by ring, hEV,
      hLin_cubicInv_apply, gLin_repaired_cubicInv_apply]
    have hsq3 : (‖r t‖ ^ (3 / 2 : ℝ)) ^ 2 = ‖r t‖ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrp.le]; norm_num
    simp only [mul_pow, div_pow, hsq3, Real.sq_sqrt hQp.le]
    field_simp [hrp.ne', hQp.ne']
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ‖r t‖)
  have h1_eq : h1_cubicInv k ℓ B ℰ r₀ r₁ r₂ = hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ 1 0 := by
    ext u; simp [h1_cubicInv_apply, hLin_cubicInv_apply]
  have g1_eq : g1_cubicInv r₀ r₁ r₂ ℓ ℰ = gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ 1 0 := by
    ext u; simp [g1_cubicInv_apply, gLin_repaired_cubicInv_apply]
  have h2_eq : h2_cubicInv k ℓ B ℰ r₀ r₁ r₂ = hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ 0 1 := by
    ext u; simp [h2_cubicInv_apply, hLin_cubicInv_apply]
  have g2_eq : g2_cubicInv r₀ r₁ r₂ ℓ ℰ = gLin_repaired_cubicInv r₀ r₁ r₂ ℓ ℰ 0 1 := by
    ext u; simp [g2_cubicInv_apply, gLin_repaired_cubicInv_apply]
  obtain ⟨hc, hm⟩ := hcons c₁ c₂
  obtain ⟨hc1, hm1⟩ := hcons 1 0; rw [← h1_eq, ← g1_eq] at hc1 hm1
  obtain ⟨hc2, hm2⟩ := hcons 0 1; rw [← h2_eq, ← g2_eq] at hc2 hm2
  exact ⟨hc, hm, hc1, (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp (by linear_combination hm1),
    hc2, (sq_eq_sq₀ (norm_nonneg _) hℓ.le).mp (by linear_combination hm2)⟩

/-- Refutation for boxed `(803)`: `g(r) = (ℓ/r)(c₁ sin Ω + c₂ cos Ω)` fails `(e2)` whenever
`c₁ ≠ 0` and `cos(Ω(r)) ≠ 0`, and such `r ∈ (r₁, r₂)` always exist. -/
theorem erratum_cubicInv_boxed_g_sign {k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ : ℝ} (hE : ℰ ≠ 0) (hℓ : 0 < ℓ)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hc₁ : c₁ ≠ 0)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    (∀ r ∈ Ioo r₁ r₂, Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) ≠ 0 →
      gLin_paper_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂ r +
          r * deriv (gLin_paper_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂) r -
        ℓ ^ 2 / r ^ 2 * hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r ≠ 0) ∧
      (r₁ < r₂ → ∃ r ∈ Ioo r₁ r₂, Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) ≠ 0) := by
  let gp := gLin_paper_cubicInv r₀ r₁ r₂ ℓ ℰ c₁ c₂
  refine ⟨fun r hr hcos ↦ ?_, fun hr₁₂ ↦ ?_⟩
  · have hrp : 0 < r := (hr₀.trans hr₀₁).trans hr.1
    have hQr : 0 < Q_cubicInv k ℓ B ℰ r := Q_pos_Ioo hE hr₀₁ hr hQ
    obtain ⟨hgp_diff, hrg⟩ := hasDerivAt_mul_g_comb hE hr₀ hr₀₁ hr hQ 1 c₁ c₂
    have hgeq : (fun ρ ↦ (ℓ / ρ) * (1 * c₁ * Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ) +
        c₂ * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ ρ))) = gp := by
      ext ρ; simp [gp, gLin_paper_cubicInv_apply]
    rw [hgeq] at hgp_diff
    have hd := ((hasDerivAt_id r).mul hgp_diff.hasDerivAt).unique
      (hrg.congr_of_eventuallyEq (.of_forall fun ρ ↦ by
        simp only [Pi.mul_apply, id_eq]; rw [← hgeq]))
    simp only [id_eq, one_mul] at hd
    have hr32 : r ^ (3 / 2 : ℝ) = r * √r := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hrp, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hdiff_eq : gp r + r * deriv gp r - ℓ ^ 2 / r ^ 2 * hLin_cubicInv k ℓ B ℰ r₀ r₁ r₂ c₁ c₂ r =
        -(2 * c₁ * ℓ ^ 2 * Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r)) /
          √(r * Q_cubicInv k ℓ B ℰ r) := by
      rw [hd, hLin_cubicInv_apply, hr32, Real.sqrt_mul hrp.le]
      field_simp [hrp.ne', (Real.sqrt_pos.mpr hrp).ne', (Real.sqrt_pos.mpr hQr).ne']
      rw [Real.sq_sqrt hrp.le]; ring
    rw [hdiff_eq]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc₁)
      (pow_ne_zero 2 hℓ.ne')) hcos)) (Real.sqrt_pos.mpr (mul_pos hrp hQr)).ne'
  · have hr₂p : 0 < r₂ := (hr₀.trans hr₀₁).trans hr₁₂
    have hs_cont : ContinuousAt (fun u ↦ r₁ * (r₂ - u) / ((r₂ - r₁) * u)) r₂ :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.mul continuousAt_id) (mul_ne_zero (sub_pos.mpr hr₁₂).ne' hr₂p.ne')
    have hcos_cont : ContinuousAt (fun u ↦ Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ u)) r₂ := by
      refine Real.continuous_cos.continuousAt.comp (continuousAt_const.mul ?_)
      exact (TauCeti.Real.continuous_legendreF (kappa_sq_lt_one hr₀ hr₀₁ hr₁₂)).continuousAt.comp
        (Real.continuous_arcsin.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp hs_cont))
    have hcos_val : Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r₂) = 1 := by
      simp [omega_cubicInv_apply, TauCeti.Real.legendreF_zero]
    have hev_pos : ∀ᶠ u in 𝓝[<] r₂, 0 < Real.cos (omega_cubicInv r₀ r₁ r₂ ℓ ℰ u) :=
      hcos_cont.continuousWithinAt.eventually
        (Ioi_mem_nhds (by dsimp only; rw [hcos_val]; norm_num))
    obtain ⟨r, h1, h2⟩ := (hev_pos.and (Ioo_mem_nhdsLT hr₁₂)).exists
    exact ⟨r, h2, h1.ne'⟩

/-! ### Section 4: Jacobi Elliptic Trajectory `(781)`, `(785)` and Figure 4 (`L781-795`) -/

/-- Repaired Jacobi elliptic trajectory `(785)` (with `2 * √2 * ℓ` in the denominator). -/
noncomputable def r_sec43 (r₀ r₁ r₂ ℓ ℰ φ : ℝ) : ℝ :=
  r₁ * r₂ / (r₁ + (r₂ - r₁) *
    TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2)
theorem r_sec43_def : r_sec43 = fun r₀ r₁ r₂ ℓ ℰ φ ↦ r₁ * r₂ / (r₁ + (r₂ - r₁) *
    TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2) := by rfl
@[simp, grind =] theorem r_sec43_apply (r₀ r₁ r₂ ℓ ℰ φ : ℝ) : r_sec43 r₀ r₁ r₂ ℓ ℰ φ =
    r₁ * r₂ / (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2) := by rfl

/-- Printed Jacobi elliptic trajectory `(785)` (omits `√2` in the denominator). -/
noncomputable def r_sec43_paper (r₀ r₁ r₂ ℓ ℰ φ : ℝ) : ℝ :=
  r₁ * r₂ / (r₁ + (r₂ - r₁) *
    TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * ℓ) * (π - 2 * φ)) ^ 2)
theorem r_sec43_paper_def : r_sec43_paper = fun r₀ r₁ r₂ ℓ ℰ φ ↦ r₁ * r₂ / (r₁ + (r₂ - r₁) *
    TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * ℓ) * (π - 2 * φ)) ^ 2) := by rfl
@[simp, grind =] theorem r_sec43_paper_apply (r₀ r₁ r₂ ℓ ℰ φ : ℝ) :
    r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ = r₁ * r₂ / (r₁ + (r₂ - r₁) *
      TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
        (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * ℓ) * (π - 2 * φ)) ^ 2) := by rfl

private lemma traj_mem_Icc_of_sn {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hs : s ^ 2 ≤ 1) :
    r₁ * r₂ / (r₁ + (r₂ - r₁) * s ^ 2) ∈ Icc r₁ r₂ := by
  have hnn : 0 ≤ (r₂ - r₁) * s ^ 2 := mul_nonneg (sub_pos.mpr hr₁₂).le (sq_nonneg s)
  have hd : 0 < r₁ + (r₂ - r₁) * s ^ 2 := add_pos_of_pos_of_nonneg hr₁ hnn
  have hlo : r₁ ≤ r₁ + (r₂ - r₁) * s ^ 2 := le_add_of_nonneg_right hnn
  have hhi : r₁ + (r₂ - r₁) * s ^ 2 ≤ r₂ := by
    linarith [mul_le_mul_of_nonneg_left hs (sub_pos.mpr hr₁₂).le]
  exact ⟨(le_div_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hhi hr₁.le),
    (div_le_iff₀ hd).mpr (by
      rw [mul_comm r₁ r₂]; exact mul_le_mul_of_nonneg_left hlo (hr₁.trans hr₁₂).le)⟩

theorem r_sec43_mem_Icc {r₀ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (ℓ ℰ φ : ℝ) :
    r_sec43 r₀ r₁ r₂ ℓ ℰ φ ∈ Icc r₁ r₂ := by
  rw [r_sec43_apply]
  have hs : TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2 ≤ 1 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)),
      sq_nonneg (TauCeti.Real.jacobiCn (kappa_cubicInv r₀ r₁ r₂)
        (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)))]
  exact traj_mem_Icc_of_sn hr₁ hr₁₂ hs

/-- Orbit equation `(781)`: on `φ ∈ (π/2, π/2 + √2 ℓ K(κ) / √(|ℰ| r₁ (r₂ - r₀)))`,
`r_sec43` gives `Ω(r) = φ - π/2`, `sin Ω(r) = sin(φ + 3π/2)`, and `g₁(r) = ℓ cos φ / r`. -/
theorem cubicInv_orbit_eq_of_r_sec43 {r₀ r₁ r₂ ℓ ℰ φ : ℝ} (hE : ℰ ≠ 0) (hℓ : 0 < ℓ)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hφ : φ ∈ Ioo (π / 2) (π / 2 +
      √2 * ℓ * TauCeti.Real.legendreK (kappa_cubicInv r₀ r₁ r₂) / √(|ℰ| * r₁ * (r₂ - r₀)))) :
    let r := r_sec43 r₀ r₁ r₂ ℓ ℰ φ
    r ∈ Ioo r₁ r₂ ∧ omega_cubicInv r₀ r₁ r₂ ℓ ℰ r = φ - π / 2 ∧
      Real.sin (omega_cubicInv r₀ r₁ r₂ ℓ ℰ r) = Real.sin (φ + 3 * π / 2) ∧
      g1_cubicInv r₀ r₁ r₂ ℓ ℰ r = ℓ * Real.cos φ / r := by
  intro r
  set κ := kappa_cubicInv r₀ r₁ r₂
  have hκ := kappa_sq_lt_one hr₀ hr₀₁ hr₁₂
  have hr₁p : 0 < r₁ := hr₀.trans hr₀₁
  have hr₁₂p : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hrad_c : 0 < |ℰ| * r₁ * (r₂ - r₀) :=
    mul_pos (mul_pos (abs_pos.mpr hE) hr₁p) (by linarith)
  have hc : 0 < √(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) :=
    div_pos (Real.sqrt_pos.mpr hrad_c) (mul_pos (Real.sqrt_pos.mpr two_pos) hℓ)
  set u := √(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) * (φ - π / 2)
  have hu0 : 0 < u := mul_pos hc (sub_pos.mpr hφ.1)
  have huK : u < TauCeti.Real.legendreK κ := by
    have hsub : φ - π / 2 < √2 * ℓ * TauCeti.Real.legendreK κ / √(|ℰ| * r₁ * (r₂ - r₀)) := by
      linarith [hφ.2]
    dsimp [u]
    calc √(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) * (φ - π / 2)
        < √(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) *
            (√2 * ℓ * TauCeti.Real.legendreK κ / √(|ℰ| * r₁ * (r₂ - r₀))) :=
          mul_lt_mul_of_pos_left hsub hc
      _ = TauCeti.Real.legendreK κ := by
          field_simp [(Real.sqrt_pos.mpr hrad_c).ne', (Real.sqrt_pos.mpr two_pos).ne', hℓ.ne']
  have ham : TauCeti.Real.jacobiAm κ u ∈ Ioo 0 (π / 2) := by
    refine ⟨?_, ?_⟩
    · simpa only [TauCeti.Real.jacobiAm_zero] using TauCeti.Real.strictMono_jacobiAm κ hu0
    · rw [← TauCeti.Real.jacobiAm_legendreK hκ]
      exact TauCeti.Real.strictMono_jacobiAm κ huK
  have hsn_pos : 0 < TauCeti.Real.jacobiSn κ u := by
    rw [TauCeti.Real.jacobiSn_def]
    exact Real.sin_pos_of_pos_of_lt_pi ham.1 (by linarith [ham.2, Real.pi_pos])
  have hsn_lt : TauCeti.Real.jacobiSn κ u < 1 := by
    rw [TauCeti.Real.jacobiSn_def, ← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [ham.1, Real.pi_pos], ham.2.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ ham.2
  have hsn_sq_eq : TauCeti.Real.jacobiSn κ
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2 =
      TauCeti.Real.jacobiSn κ u ^ 2 := by
    rw [show √(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ) = -u by dsimp [u]; ring,
      TauCeti.Real.jacobiSn_neg, neg_sq]
  have hr_eq : r = r₁ * r₂ / (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn κ u ^ 2) := by
    dsimp [r]; rw [r_sec43_apply, hsn_sq_eq]
  have hden : 0 < r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn κ u ^ 2 := by positivity
  have hr_mem : r ∈ Ioo r₁ r₂ := by
    rw [hr_eq]
    refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_iff₀ hden).mpr ?_⟩
    · nlinarith [mul_lt_mul_of_pos_left (sq_lt_one_iff₀ hsn_pos.le |>.mpr hsn_lt) hr₁₂p]
    · nlinarith [mul_pos hr₁₂p (sq_pos_of_pos hsn_pos)]
  have hs_eq : r₁ * (r₂ - r) / ((r₂ - r₁) * r) = TauCeti.Real.jacobiSn κ u ^ 2 := by
    rw [hr_eq]; field_simp [hden.ne', hr₁p.ne', (hr₁p.trans hr₁₂).ne', hr₁₂p.ne']; ring
  have hΩ : omega_cubicInv r₀ r₁ r₂ ℓ ℰ r = φ - π / 2 := by
    rw [omega_cubicInv_apply, hs_eq, Real.sqrt_sq hsn_pos.le, TauCeti.Real.jacobiSn_def,
      Real.arcsin_sin (by linarith [ham.1, Real.pi_pos]) ham.2.le,
      TauCeti.Real.legendreF_jacobiAm hκ]
    dsimp [u]
    field_simp [(Real.sqrt_pos.mpr hrad_c).ne', (Real.sqrt_pos.mpr two_pos).ne', hℓ.ne']
  refine ⟨hr_mem, hΩ, ?_, ?_⟩
  · rw [hΩ, show φ + 3 * π / 2 = (φ - π / 2) + 2 * π by ring, Real.sin_add_two_pi]
  · rw [g1_cubicInv_apply, hΩ, Real.sin_sub_pi_div_two]; ring

/-- Converse to `cubicInv_orbit_eq_of_r_sec43`: `Ω(r) = φ - π/2` forces `r = r_sec43 ... φ`. -/
theorem r_sec43_eq_of_omega {r₀ r₁ r₂ ℓ ℰ φ r : ℝ} (hE : ℰ ≠ 0) (hℓ : 0 < ℓ) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr : r ∈ Ioo r₁ r₂) (hΩ : omega_cubicInv r₀ r₁ r₂ ℓ ℰ r = φ - π / 2) :
    r = r_sec43 r₀ r₁ r₂ ℓ ℰ φ := by
  have hr₁₂ : r₁ < r₂ := hr.1.trans hr.2
  have hr₁p : 0 < r₁ := hr₀.trans hr₀₁
  have hrp : 0 < r := hr₁p.trans hr.1
  have hr₂p : 0 < r₂ := hr₁p.trans hr₁₂
  have hκ := kappa_sq_lt_one hr₀ hr₀₁ hr₁₂
  set s := r₁ * (r₂ - r) / ((r₂ - r₁) * r)
  have hs0 : 0 ≤ s := div_nonneg (mul_nonneg hr₁p.le (by linarith [hr.2]))
    (mul_nonneg (by linarith [hr₁₂]) hrp.le)
  have h1s : s ≤ 1 := (div_le_one (mul_pos (sub_pos.mpr hr₁₂) hrp)).mpr (by nlinarith [hr.1])
  set F := TauCeti.Real.legendreF (Real.arcsin √s) (kappa_cubicInv r₀ r₁ r₂)
  have hΩ' : √2 * ℓ / √(|ℰ| * r₁ * (r₂ - r₀)) * F = φ - π / 2 := by
    simpa [omega_cubicInv_apply, s, F] using hΩ
  have hc : 0 < |ℰ| * r₁ * (r₂ - r₀) := mul_pos (mul_pos (abs_pos.mpr hE) hr₁p) (by linarith)
  have hs : √(|ℰ| * r₁ * (r₂ - r₀)) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hF : F = √(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) * (φ - π / 2) := by
    rw [← hΩ', ← mul_assoc, div_mul_div_comm, mul_comm (√(|ℰ| * r₁ * (r₂ - r₀))),
      div_self (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' hℓ.ne') hs), one_mul]
  have hsn : TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂)
      (√(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ)) ^ 2 = s := by
    rw [show √(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ) * (π - 2 * φ) =
        -(√(|ℰ| * r₁ * (r₂ - r₀)) / (√2 * ℓ) * (φ - π / 2)) by ring,
      TauCeti.Real.jacobiSn_neg, neg_sq, ← hF]
    dsimp [F]
    rw [TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiAm_legendreF hκ, Real.sin_arcsin
      (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr h1s), Real.sq_sqrt hs0]
  rw [r_sec43_apply, hsn]; dsimp [s]
  have hden : r₁ + (r₂ - r₁) * (r₁ * (r₂ - r) / ((r₂ - r₁) * r)) ≠ 0 := by
    rw [show r₁ + (r₂ - r₁) * (r₁ * (r₂ - r) / ((r₂ - r₁) * r)) = r₁ * r₂ / r by
      field_simp [(sub_pos.mpr hr₁₂).ne', hrp.ne']; ring]
    exact div_ne_zero (mul_pos hr₁p hr₂p).ne' hrp.ne'
  field_simp [hr₁p.ne', hr₂p.ne', hden, (sub_pos.mpr hr₁₂).ne', hrp.ne']; ring

private lemma deriv_traj_gen_sq {k ℓ B ℰ r₀ r₁ r₂ m φ : ℝ} (hE : ℰ < 0) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    let κ := kappa_cubicInv r₀ r₁ r₂
    let rad : ℝ → ℝ := fun ψ ↦
      r₁ * r₂ / (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn κ (m * (π - 2 * ψ)) ^ 2)
    let rad' : ℝ := 4 * m * r₁ * r₂ * (r₂ - r₁) *
      TauCeti.Real.jacobiSn κ (m * (π - 2 * φ)) *
      TauCeti.Real.jacobiCn κ (m * (π - 2 * φ)) *
      TauCeti.Real.jacobiDn κ (m * (π - 2 * φ)) /
      (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn κ (m * (π - 2 * φ)) ^ 2) ^ 2
    HasDerivAt rad rad' φ ∧
      rad' ^ 2 = 16 * m ^ 2 / (|ℰ| * r₁ * (r₂ - r₀)) *
        (rad φ ^ 4 * (ℰ - V_eff_cubicInv ℓ k B (rad φ))) := by
  intro κ rad rad'
  have hr₁p : 0 < r₁ := hr₀.trans hr₀₁
  have hr₁₂p : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hr₀₂p : 0 < r₂ - r₀ := by linarith
  have hκ := kappa_sq_lt_one hr₀ hr₀₁ hr₁₂
  set u : ℝ → ℝ := fun ψ ↦ m * (π - 2 * ψ)
  have hu : HasDerivAt u (-2 * m) φ :=
    (((hasDerivAt_id φ).const_mul 2).const_sub π |>.const_mul m).congr_deriv (by simp; ring)
  set D : ℝ → ℝ := fun ψ ↦ r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn κ (u ψ) ^ 2
  have hD_pos : 0 < D φ :=
    add_pos_of_pos_of_nonneg hr₁p (mul_nonneg hr₁₂p.le (sq_nonneg _))
  have hsn := (TauCeti.Real.hasDerivAt_jacobiSn hκ (u φ)).comp φ hu
  have hD : HasDerivAt D (-4 * m * (r₂ - r₁) * TauCeti.Real.jacobiSn κ (u φ) *
      TauCeti.Real.jacobiCn κ (u φ) * TauCeti.Real.jacobiDn κ (u φ)) φ := by
    refine (((hsn.pow 2).const_mul (r₂ - r₁)).const_add r₁).congr_deriv ?_
    dsimp [u]; ring
  have hrad : HasDerivAt rad rad' φ := by
    refine ((hD.inv hD_pos.ne').const_mul (r₁ * r₂)).congr_of_eventuallyEq
      (.of_forall fun ψ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
    dsimp [rad', D, u]; ring
  have hcn : TauCeti.Real.jacobiCn κ (u φ) ^ 2 = 1 - TauCeti.Real.jacobiSn κ (u φ) ^ 2 := by
    linarith [TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq κ (u φ)]
  have hdn : TauCeti.Real.jacobiDn κ (u φ) ^ 2 =
      1 - κ ^ 2 * TauCeti.Real.jacobiSn κ (u φ) ^ 2 :=
    TauCeti.Real.jacobiDn_sq hκ.le (u φ)
  have hκ2 : κ ^ 2 = r₀ * (r₂ - r₁) / (r₁ * (r₂ - r₀)) := by
    dsimp [κ]; rw [kappa_cubicInv_apply, Real.sq_sqrt (by positivity)]
  have hrad_pos : 0 < rad φ := div_pos (mul_pos hr₁p (hr₁p.trans hr₁₂)) hD_pos
  have hEV : rad φ ^ 4 * (ℰ - V_eff_cubicInv ℓ k B (rad φ)) =
      |ℰ| * rad φ * (rad φ - r₀) * (rad φ - r₁) * (r₂ - rad φ) := by
    rw [energy_sub_V_eff_cubicInv hE hrad_pos.ne', hQ]; field_simp [hrad_pos.ne']
  refine ⟨hrad, ?_⟩
  rw [hEV]
  have hr0_eq : rad φ - r₀ = r₁ * (r₂ - r₀) * TauCeti.Real.jacobiDn κ (u φ) ^ 2 / D φ := by
    dsimp [rad, D]; rw [hdn, hκ2]
    field_simp [hD_pos.ne', hr₁p.ne', hr₀₂p.ne']; ring
  have hr1_eq : rad φ - r₁ = r₁ * (r₂ - r₁) * TauCeti.Real.jacobiCn κ (u φ) ^ 2 / D φ := by
    dsimp [rad, D]; rw [hcn]; field_simp [hD_pos.ne']; ring
  have hr2_eq : r₂ - rad φ = r₂ * (r₂ - r₁) * TauCeti.Real.jacobiSn κ (u φ) ^ 2 / D φ := by
    dsimp [rad, D]; field_simp [hD_pos.ne']; ring
  rw [hr0_eq, hr1_eq, hr2_eq]
  change rad' ^ 2 = 16 * m ^ 2 / (|ℰ| * r₁ * (r₂ - r₀)) *
    (|ℰ| * (r₁ * r₂ / D φ) * _ * _ * _)
  dsimp [rad', D, u]
  field_simp [hD_pos.ne', (abs_pos.mpr hE.ne).ne', hr₁p.ne', hr₀₂p.ne']; ring

/-- Differential energy identity for the repaired trajectory `(785)`:
`(dr/dφ)² = 2 r⁴ (ℰ - V_eff(r)) / ℓ²`. -/
theorem deriv_r_sec43_sq_eq {k ℓ B ℰ r₀ r₁ r₂ φ : ℝ} (hE : ℰ < 0) (hℓ : 0 < ℓ) (hr₀ : 0 < r₀)
    (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    let m := √(|ℰ| * r₁ * (r₂ - r₀)) / (2 * √2 * ℓ)
    let dr := 4 * m * r₁ * r₂ * (r₂ - r₁) *
      TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂) (m * (π - 2 * φ)) *
      TauCeti.Real.jacobiCn (kappa_cubicInv r₀ r₁ r₂) (m * (π - 2 * φ)) *
      TauCeti.Real.jacobiDn (kappa_cubicInv r₀ r₁ r₂) (m * (π - 2 * φ)) /
      (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn (kappa_cubicInv r₀ r₁ r₂) (m * (π - 2 * φ)) ^ 2) ^ 2
    HasDerivAt (r_sec43 r₀ r₁ r₂ ℓ ℰ) dr φ ∧
      dr ^ 2 = 2 * r_sec43 r₀ r₁ r₂ ℓ ℰ φ ^ 4 *
        (ℰ - V_eff_cubicInv ℓ k B (r_sec43 r₀ r₁ r₂ ℓ ℰ φ)) / ℓ ^ 2 := by
  intro m dr
  obtain ⟨hd, hsq⟩ := deriv_traj_gen_sq (m := m) (φ := φ) hE hr₀ hr₀₁ hr₁₂ hQ
  refine ⟨hd.congr_of_eventuallyEq (.of_forall fun ψ ↦ (r_sec43_apply r₀ r₁ r₂ ℓ ℰ ψ).symm), ?_⟩
  have haE : 0 < |ℰ| := abs_pos.mpr hE.ne
  have hr₁p : 0 < r₁ := hr₀.trans hr₀₁
  have hr₀₂p : 0 < r₂ - r₀ := by linarith
  have hsqc : √(|ℰ| * r₁ * (r₂ - r₀)) ^ 2 = |ℰ| * r₁ * (r₂ - r₀) := Real.sq_sqrt (by positivity)
  have hm2 : 16 * m ^ 2 / (|ℰ| * r₁ * (r₂ - r₀)) = 2 / ℓ ^ 2 := by
    dsimp [m]; rw [div_pow, mul_pow, mul_pow, hsqc, Real.sq_sqrt two_pos.le]
    field_simp [haE.ne', hr₁p.ne', hr₀₂p.ne', hℓ.ne']; ring
  rw [hsq, hm2, r_sec43_apply]; ring

/-- Refutation for `(785)`: omitting `√2` in the `jacobiSn` argument doubles `(dr/dφ)²` to
`4 r⁴ (ℰ - V_eff(r)) / ℓ²`, violating the radial energy ODE at generic `φ`. -/
theorem erratum_cubicInv_traj_missing_sqrt2 {k ℓ B ℰ r₀ r₁ r₂ : ℝ} (hE : ℰ < 0) (hℓ : 0 < ℓ)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂)
    (hQ : ∀ u, Q_cubicInv k ℓ B ℰ u = 2 * |ℰ| * (u - r₀) * (u - r₁) * (r₂ - u)) :
    (∀ φ, let r := r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ
      deriv (r_sec43_paper r₀ r₁ r₂ ℓ ℰ) φ ^ 2 =
        4 * r ^ 4 * (ℰ - V_eff_cubicInv ℓ k B r) / ℓ ^ 2) ∧
    ∃ φ, deriv (r_sec43_paper r₀ r₁ r₂ ℓ ℰ) φ ^ 2 ≠
      2 * r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ ^ 4 *
        (ℰ - V_eff_cubicInv ℓ k B (r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ)) / ℓ ^ 2 := by
  set c := |ℰ| * r₁ * (r₂ - r₀)
  have haE : 0 < |ℰ| := abs_pos.mpr hE.ne
  have hc : 0 < c := mul_pos (mul_pos haE (hr₀.trans hr₀₁)) (by linarith)
  have hode : ∀ φ, deriv (r_sec43_paper r₀ r₁ r₂ ℓ ℰ) φ ^ 2 =
      4 * r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ ^ 4 *
        (ℰ - V_eff_cubicInv ℓ k B (r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ)) / ℓ ^ 2 := fun φ ↦ by
    obtain ⟨hd, hsq⟩ := deriv_traj_gen_sq (m := √c / (2 * ℓ)) (φ := φ) hE hr₀ hr₀₁ hr₁₂ hQ
    have hm2 : 16 * (√c / (2 * ℓ)) ^ 2 / c = 4 / ℓ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hℓ.ne']; ring
    have heq : (fun ψ ↦ r₁ * r₂ / (r₁ + (r₂ - r₁) * TauCeti.Real.jacobiSn
        (kappa_cubicInv r₀ r₁ r₂) (√c / (2 * ℓ) * (π - 2 * ψ)) ^ 2)) =
        r_sec43_paper r₀ r₁ r₂ ℓ ℰ := by
      ext ψ; rw [r_sec43_paper_apply]
    rw [heq] at hd
    rw [hd.deriv, hsq]; dsimp only; rw [hm2, r_sec43_paper_apply]; ring
  refine ⟨hode, ?_⟩
  set κ := kappa_cubicInv r₀ r₁ r₂
  have hκ := kappa_sq_lt_one hr₀ hr₀₁ hr₁₂
  set φ₀ := π / 2 - ℓ * TauCeti.Real.legendreF (π / 4) κ / √c
  have harg : √c / (2 * ℓ) * (π - 2 * φ₀) = TauCeti.Real.legendreF (π / 4) κ := by
    dsimp [φ₀]; field_simp [(Real.sqrt_pos.mpr hc).ne', hℓ.ne']; ring
  have hsn2 : TauCeti.Real.jacobiSn κ (√c / (2 * ℓ) * (π - 2 * φ₀)) ^ 2 = 1 / 2 := by
    rw [harg, TauCeti.Real.jacobiSn_def, TauCeti.Real.jacobiAm_legendreF hκ, Real.sin_pi_div_four,
      div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs : r₁ + (r₂ - r₁) * (1 / 2 : ℝ) = (r₁ + r₂) / 2 := by ring
  have hr_eq : r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀ = 2 * r₁ * r₂ / (r₁ + r₂) := by
    rw [r_sec43_paper_apply]; dsimp only [c] at hsn2; rw [hsn2, hs]
    field_simp [(by linarith [hr₀.trans hr₀₁] : r₁ + r₂ ≠ 0)]
  have hr_mem : r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀ ∈ Ioo r₁ r₂ := by
    rw [hr_eq]; have := hr₀.trans hr₀₁
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by nlinarith),
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩
  have hEV : 0 < ℰ - V_eff_cubicInv ℓ k B (r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀) := by
    have hrp : 0 < r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀ := (hr₀.trans hr₀₁).trans hr_mem.1
    rw [energy_sub_V_eff_cubicInv hE hrp.ne', hQ]
    exact div_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (sub_pos.mpr (hr₀₁.trans hr_mem.1))) (sub_pos.mpr hr_mem.1)) (sub_pos.mpr hr_mem.2))
      (by positivity)
  refine ⟨φ₀, ?_⟩
  rw [hode φ₀]; intro heq
  have hr4 : 0 < r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀ ^ 4 :=
    pow_pos ((hr₀.trans hr₀₁).trans hr_mem.1) 4
  have hzero : 2 * r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀ ^ 4 *
      (ℰ - V_eff_cubicInv ℓ k B (r_sec43_paper r₀ r₁ r₂ ℓ ℰ φ₀)) / ℓ ^ 2 = 0 := by
    linear_combination heq
  linarith [div_pos (mul_pos (mul_pos two_pos hr4) hEV) (sq_pos_of_pos hℓ)]

private lemma V_eff_rMin_le_of_rMax_le {ℓ k B r : ℝ} (hk : 0 < k) (hB : 0 < B)
    (hα1 : 1 < alpha_cubicInv ℓ k B) (hrm : rMax_cubicInv ℓ k B ≤ r) :
    V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) ≤ V_eff_cubicInv ℓ k B r := by
  rcases le_or_gt r (rMin_cubicInv ℓ k B) with h | h
  · exact (strictAntiOn_V_eff_cubicInv_mid hk hB hα1).antitoneOn
      ⟨hrm, h⟩ ⟨(rMax_lt_rMin_cubicInv hk hB hα1).le, le_rfl⟩ h
  · exact (strictMonoOn_V_eff_cubicInv_right hk hB hα1).monotoneOn self_mem_Ici h.le h.le

/-- Refutation for Figure 4 (`L794`): for `ℰ > 0`, `B > 0`, no positive triple `(r₀, r₁, r₂)`
satisfies the positive-energy numerator factorization, whereas for `k = 1/10, ℓ = 2, B = 1`, the
corrected negative energy `ℰ = -1/1000` satisfies `V_eff(r_min) ≤ V_eff(39) < -1/1000` and yields
three positive roots summing to `100` (`0.51 + 26.82 + 72.67 = 100`). -/
theorem erratum_cubicInv_fig4_energy_sign :
    (∀ k ℓ B ℰ r₀ r₁ r₂ : ℝ, 0 < B → 0 < ℰ → 0 < r₀ → 0 < r₁ → 0 < r₂ →
      ¬ ∀ r, 2 * k * r ^ 2 + 2 * ℰ * r ^ 3 - ℓ ^ 2 * r + 2 * B =
          2 * ℰ * (r - r₀) * (r - r₁) * (r - r₂)) ∧
    let (k, ℓ, B, ℰ) := ((1 / 10 : ℝ), (2 : ℝ), (1 : ℝ), (-1 / 1000 : ℝ))
    let P := cubicPoly_cubicInv k ℓ B ℰ
    1 < alpha_cubicInv ℓ k B ∧
      V_eff_cubicInv ℓ k B (rMin_cubicInv ℓ k B) < ℰ ∧
      ℰ < min 0 (V_eff_cubicInv ℓ k B (rMax_cubicInv ℓ k B)) ∧
      0 < P.realRoot1 ∧ P.realRoot1 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 ∧
      P.realRoot1 + P.realRoot2 + P.realRoot3 = 100 ∧
      P.realRoot1 * P.realRoot2 * P.realRoot3 = 1000 := by
  refine ⟨fun k ℓ B ℰ r₀ r₁ r₂ hB hE hr₀ hr₁ hr₂ hfac ↦ ?_, ?_⟩
  · have h0 := hfac 0; norm_num at h0
    linarith [mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hE) hr₀) hr₁) hr₂]
  · have hα : (4 / 3 : ℝ) < alpha_cubicInv 2 (1 / 10) 1 := by rw [alpha_cubicInv_apply]; norm_num
    have hα1 : (1 : ℝ) < alpha_cubicInv 2 (1 / 10) 1 := by linarith
    have hcase3 := cubicInv_case3 (ℓ := 2) (k := 1 / 10) (B := 1) (by norm_num) one_pos two_pos hα
    have hrm39 : rMax_cubicInv 2 (1 / 10) 1 ≤ 39 := by
      rw [rMax_cubicInv_apply]
      have hs := Real.sqrt_nonneg ((2 : ℝ) ^ 4 - 12 * (1 / 10) * 1)
      norm_num at hs ⊢; linarith
    have hmin39 := V_eff_rMin_le_of_rMax_le (by norm_num) one_pos hα1 hrm39
    have hV39 : V_eff_cubicInv 2 (1 / 10) 1 39 < -1 / 1000 := by
      rw [V_eff_cubicInv_apply]; norm_num
    have hmin : V_eff_cubicInv 2 (1 / 10) 1 (rMin_cubicInv 2 (1 / 10) 1) < -1 / 1000 :=
      hmin39.trans_lt hV39
    have hmax :
        (-1 / 1000 : ℝ) < min 0 (V_eff_cubicInv 2 (1 / 10) 1 (rMax_cubicInv 2 (1 / 10) 1)) :=
      lt_min (by norm_num) (by linarith [hcase3.2.1])
    have hroots := cubicInv_roots_of_energy_mem (by norm_num) one_pos hα1 hmin hmax
    obtain ⟨_, _, hr0p, h0m, hm1, h1M, hM2, _, _, _, hsum, _, hprod⟩ := hroots
    refine ⟨hα1, hmin, hmax, hr0p, h0m.trans hm1, h1M.trans hM2, ?_, ?_⟩
    · rw [hsum]; norm_num
    · rw [hprod]; norm_num

end

end Papers.arxiv_2305_04229
