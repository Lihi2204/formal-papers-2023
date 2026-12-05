module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.ExactSolutions
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Soliton Solutions, Nonsingularity, and Bell-Soliton Reduction of the Geng–Xue System

Formalization of Section 4, Example 2 (`\eqref{s11}` and Figures 4–6) of Wu and Li
(`arXiv:2301.02495v1`) under standard Lean axioms:

1. **Parametric 2-soliton formulas (`\eqref{s11}`)**: `gxTwoSolitonA12`, `gxTwoSolitonXOf`,
   `gxTwoSolitonUOf`, `gxTwoSolitonVOf`, and `tanh`–`tanh` / `tanh`–`coth` specializations.
2. **Complex and real derivations from Proposition 3 & Bianchi symmetry**: `bianchiA12C`,
   `gxTwoBtUC`, `gxTwoBtVC`, `prop3_yields_two_soliton_complex`,
   `prop3_yields_two_soliton_tanh_tanh`, `prop3_yields_two_soliton_tanh_coth`,
   `prop3_yields_two_soliton_real`, `prop3_yields_two_soliton_tanh_coth_real`, and
   `gxTwoSoliton_bianchi_symmetry`.
3. **Regularity, nonsingularity, and spatial asymptotics**: `gxTwoSolitonTanhTanh_nondeg`,
   `gxTwoSolitonTanhTanh_x_tendsto`, `gxTwoSolitonTanhCoth_nondeg`, and
   `gxTwoSolitonTanhCoth_x_tendsto`.
4. **Bell-shaped 1-soliton reduction (`ν₂ = -ν₁`, `θ₂₀ = θ₁₀`)**:
   `bell_soliton_cosh_and_asymptotics`.
-/

public section

namespace Papers.arxiv_2301_02495

/-! ### 1. Parametric 2-soliton definitions (`\eqref{s11}`) -/

noncomputable section TwoSolitonDefs

/-- Interaction parameter `a₁₂` of the 2-soliton solution (`\eqref{s11}`). -/
def gxTwoSolitonA12 (μ1 ν1 T1 μ2 ν2 T2 : ℝ) : ℝ :=
  (4 - (ν1 + μ1 * T1) * (ν2 + μ2 * T2)) / (2 * (ν2 - ν1 + μ2 * T2 - μ1 * T1)) -
    (ν2 * (ν2 - μ2 * T2) * (4 - (ν1 + μ1 * T1) ^ 2)) /
      (2 * ν1 * (ν1 - μ1 * T1) * (ν2 - ν1 + μ2 * T2 - μ1 * T1))

theorem gxTwoSolitonA12_def (μ1 ν1 T1 μ2 ν2 T2 : ℝ) :
    gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 =
      (4 - (ν1 + μ1 * T1) * (ν2 + μ2 * T2)) / (2 * (ν2 - ν1 + μ2 * T2 - μ1 * T1)) -
        (ν2 * (ν2 - μ2 * T2) * (4 - (ν1 + μ1 * T1) ^ 2)) /
          (2 * ν1 * (ν1 - μ1 * T1) * (ν2 - ν1 + μ2 * T2 - μ1 * T1)) := by
  unfold gxTwoSolitonA12; rfl

/-- Parametric spatial coordinate `x_{[12]}` of the 2-soliton solution (`\eqref{s11}`). -/
def gxTwoSolitonXOf (μ1 ν1 T1 μ2 ν2 T2 x : ℝ) : ℝ :=
  gxTwoBtX x ((ν1 + μ1 * T1) / 2) (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2)

theorem gxTwoSolitonXOf_def (μ1 ν1 T1 μ2 ν2 T2 x : ℝ) :
    gxTwoSolitonXOf μ1 ν1 T1 μ2 ν2 T2 x =
      gxTwoBtX x ((ν1 + μ1 * T1) / 2) (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) := by
  unfold gxTwoSolitonXOf; rfl

/-- Parametric field `u_{[12]}` of the 2-soliton solution (`\eqref{s11}`). -/
def gxTwoSolitonUOf (u0 μ1 ν1 T1 μ2 ν2 T2 : ℝ) : ℝ :=
  let a1 := (ν1 + μ1 * T1) / 2
  let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
  let c1 := gxDarbouxC a1
  let c12 := gxDarbouxC a12
  (1 / (c1 * c12)) * (u0 * (a1 * a12 + 1) + 2 * u0 * (a1 ^ 2 - 1) / (ν1 * (ν1 - μ1 * T1)))

theorem gxTwoSolitonUOf_def (u0 μ1 ν1 T1 μ2 ν2 T2 : ℝ) :
    gxTwoSolitonUOf u0 μ1 ν1 T1 μ2 ν2 T2 =
      let a1 := (ν1 + μ1 * T1) / 2
      let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
      let c1 := gxDarbouxC a1
      let c12 := gxDarbouxC a12
      (1 / (c1 * c12)) *
        (u0 * (a1 * a12 + 1) + 2 * u0 * (a1 ^ 2 - 1) / (ν1 * (ν1 - μ1 * T1))) := by
  unfold gxTwoSolitonUOf; rfl

/-- Parametric field `v_{[12]}` of the 2-soliton solution (`\eqref{s11}`). -/
def gxTwoSolitonVOf (v0 μ1 ν1 T1 μ2 ν2 T2 : ℝ) : ℝ :=
  let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
  let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
  let c1 := gxDarbouxC a1; let c12 := gxDarbouxC a12
  let q1 := -(v0 * (ν1 - μ1 * T1)) / (2 * (1 - ν1 ^ 2))
  let q2 := -(v0 * (ν2 - μ2 * T2)) / (2 * (1 - ν2 ^ 2))
  (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) * (v0 * (a1 * a12 + 1) - q1 * (a1 + a12)) -
    (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (q1 - q2)

theorem gxTwoSolitonVOf_def (v0 μ1 ν1 T1 μ2 ν2 T2 : ℝ) :
    gxTwoSolitonVOf v0 μ1 ν1 T1 μ2 ν2 T2 =
      let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
      let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
      let c1 := gxDarbouxC a1; let c12 := gxDarbouxC a12
      let q1 := -(v0 * (ν1 - μ1 * T1)) / (2 * (1 - ν1 ^ 2))
      let q2 := -(v0 * (ν2 - μ2 * T2)) / (2 * (1 - ν2 ^ 2))
      (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) * (v0 * (a1 * a12 + 1) - q1 * (a1 + a12)) -
        (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (q1 - q2) := by
  unfold gxTwoSolitonVOf; rfl

/-- Spatial coordinate `x_{[12]}` of the `tanh`–`tanh` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhTanhX (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonXOf μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t)) x

theorem gxTwoSolitonTanhTanhX_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhTanhX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonXOf μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t)) x := by
  unfold gxTwoSolitonTanhTanhX; rfl

/-- Field `u_{[12]}` of the `tanh`–`tanh` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhTanhU (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonUOf u0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t))

theorem gxTwoSolitonTanhTanhU_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonUOf u0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t)) := by
  unfold gxTwoSolitonTanhTanhU; rfl

/-- Field `v_{[12]}` of the `tanh`–`tanh` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhTanhV (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t))

theorem gxTwoSolitonTanhTanhV_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t)) := by
  unfold gxTwoSolitonTanhTanhV; rfl

/-- Spatial coordinate `x_{[12]}` of the `tanh`–`coth` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhCothX (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonXOf μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)) x

theorem gxTwoSolitonTanhCothX_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhCothX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonXOf μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)) x := by
  unfold gxTwoSolitonTanhCothX; rfl

/-- Field `u_{[12]}` of the `tanh`–`coth` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhCothU (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonUOf u0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t))

theorem gxTwoSolitonTanhCothU_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhCothU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonUOf u0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)) := by
  unfold gxTwoSolitonTanhCothU; rfl

/-- Field `v_{[12]}` of the `tanh`–`coth` 2-soliton (`\eqref{s11}`). -/
def gxTwoSolitonTanhCothV (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) : ℝ :=
  gxTwoSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
    μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t))

theorem gxTwoSolitonTanhCothV_def (u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ) :
    gxTwoSolitonTanhCothV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
      gxTwoSolitonVOf v0 μ1 ν1 (Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t))
        μ2 ν2 (Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)) := by
  unfold gxTwoSolitonTanhCothV; rfl

end TwoSolitonDefs

/-! ### 2. Complex and real derivations from Proposition 3 and Bianchi symmetry -/

noncomputable section TwoSolitonDerivation

/-- Complex extension of the Bianchi permutability update `a₁₂` (`\eqref{ab12}`). -/
def bianchiA12C (lam1 lam2 a1 b1 a2 b2 : ℂ) : ℂ :=
  (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1))

theorem bianchiA12C_def (lam1 lam2 a1 b1 a2 b2 : ℂ) :
    bianchiA12C lam1 lam2 a1 b1 a2 b2 =
      (lam2 * b2 * (a1 ^ 2 - 1) + lam1 * b1 * (1 - a1 * a2)) / (lam1 * b1 * (a2 - a1)) := by
  unfold bianchiA12C; rfl

/-- Complex extension of the 2-Bäcklund field `u_{[12]}` (`\eqref{238}`). -/
def gxTwoBtUC (lam1 u ux a1 b1 c1 a12 c12 : ℂ) : ℂ :=
  (1 / (c1 * c12)) * (u * (a1 * a12 + 1) - ux * (a1 + a12) - (a1 ^ 2 - 1) / (lam1 * b1))

theorem gxTwoBtUC_def (lam1 u ux a1 b1 c1 a12 c12 : ℂ) :
    gxTwoBtUC lam1 u ux a1 b1 c1 a12 c12 =
      (1 / (c1 * c12)) * (u * (a1 * a12 + 1) - ux * (a1 + a12) - (a1 ^ 2 - 1) / (lam1 * b1)) := by
  unfold gxTwoBtUC; rfl

/-- Complex extension of the 2-Bäcklund field `v_{[12]}` (`\eqref{239}`–`\eqref{240}`). -/
def gxTwoBtVC (lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 : ℂ) : ℂ :=
  (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) *
      (v * (a1 * a12 + 1) - (vx + b1 / lam1) * (a1 + a12)) -
    (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (b1 / lam1 - b2 / lam2)

theorem gxTwoBtVC_def (lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 : ℂ) :
    gxTwoBtVC lam1 lam2 v vx a1 b1 c1 a2 b2 a12 c12 =
      (c1 * c12 / ((a1 ^ 2 - 1) * (a12 ^ 2 - 1))) *
          (v * (a1 * a12 + 1) - (vx + b1 / lam1) * (a1 + a12)) -
        (c1 * c12 / ((a2 - a1) * (a12 ^ 2 - 1))) * (b1 / lam1 - b2 / lam2) := by
  unfold gxTwoBtVC; rfl

/-- Complex Bäcklund parameter `b_j` on a constant background `(u₀, v₀)`. -/
def gxTwoSolitonBC (lam : ℂ) (u0 μ ν T : ℝ) : ℂ :=
  -((ν * (ν - μ * T) : ℝ) : ℂ) / (2 * lam * (u0 : ℂ))

theorem gxTwoSolitonBC_def (lam : ℂ) (u0 μ ν T : ℝ) :
    gxTwoSolitonBC lam u0 μ ν T = -((ν * (ν - μ * T) : ℝ) : ℂ) / (2 * lam * (u0 : ℂ)) := by
  unfold gxTwoSolitonBC; rfl

private lemma nu_props_of_lam_disp {lam : ℂ} {u0 v0 ν : ℝ}
    (hlam : lam ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (heq : lam ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν * (1 - ν ^ 2) : ℝ) : ℂ)) :
    ν ≠ 0 ∧ 1 - ν ^ 2 ≠ 0 := by
  have hne : ((ν * (1 - ν ^ 2) : ℝ) : ℂ) ≠ 0 := by
    rw [← heq]
    exact mul_ne_zero (pow_ne_zero 2 hlam)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0) (Complex.ofReal_ne_zero.mpr hv0))
  have hneR : ν * (1 - ν ^ 2) ≠ 0 := fun h ↦ hne (by rw [h, Complex.ofReal_zero])
  exact ⟨left_ne_zero_of_mul hneR, right_ne_zero_of_mul hneR⟩

/-- Complex derivation of `\eqref{s11}` from Proposition 3 on `(u₀, v₀)`: valid for all nonzero
`λ₁, λ₂ ∈ ℂ` solving `λ_j² u₀ v₀ = ν_j(1 - ν_j²)`, covering opposite-sign `ν₁ ν₂ < 0`. -/
theorem prop3_yields_two_soliton_complex {lam1 lam2 : ℂ}
    {u0 v0 μ1 ν1 T1 μ2 ν2 T2 x : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (hden1 : ν1 - μ1 * T1 ≠ 0) (hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0)
    (hlam1_eq : lam1 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν1 * (1 - ν1 ^ 2) : ℝ) : ℂ))
    (hlam2_eq : lam2 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν2 * (1 - ν2 ^ 2) : ℝ) : ℂ)) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let b1 : ℂ := -((ν1 * (ν1 - μ1 * T1) : ℝ) : ℂ) / (2 * lam1 * (u0 : ℂ))
    let b2 : ℂ := -((ν2 * (ν2 - μ2 * T2) : ℝ) : ℂ) / (2 * lam2 * (u0 : ℂ))
    let c1 := gxDarbouxC a1; let a12 := bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2
    let c12 := gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2)
    a12 = (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 : ℂ) ∧
      gxTwoBtX x a1 (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) =
        gxTwoSolitonXOf μ1 ν1 T1 μ2 ν2 T2 x ∧
      gxTwoBtUC lam1 (u0 : ℂ) 0 (a1 : ℂ) b1 (c1 : ℂ) a12 (c12 : ℂ) =
        (gxTwoSolitonUOf u0 μ1 ν1 T1 μ2 ν2 T2 : ℂ) ∧
      gxTwoBtVC lam1 lam2 (v0 : ℂ) 0 (a1 : ℂ) b1 (c1 : ℂ) (a2 : ℂ) b2 a12 (c12 : ℂ) =
        (gxTwoSolitonVOf v0 μ1 ν1 T1 μ2 ν2 T2 : ℂ) := by
  obtain ⟨hν10, hν1⟩ := nu_props_of_lam_disp hlam1 hu0 hv0 hlam1_eq
  obtain ⟨hν20, hν2⟩ := nu_props_of_lam_disp hlam2 hu0 hv0 hlam2_eq
  have hu0C : (u0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
  have hv0C : (v0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
  have hν10C : (ν1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν10
  have hν20C : (ν2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν20
  have h1mν1C : (1 - (ν1 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hν1
  have h1mν2C : (1 - (ν2 : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hν2
  have hden1C : ((ν1 - μ1 * T1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden1
  have hdiffC : ((ν2 - ν1 + μ2 * T2 - μ1 * T1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdiff
  intro a1 a2 b1 b2 c1 a12 c12
  have hlb1 : lam1 * b1 = -(((ν1 * (ν1 - μ1 * T1) : ℝ) : ℂ)) / (2 * (u0 : ℂ)) := by
    dsimp only [b1]; field_simp [hlam1, hu0C]
  have hlb2 : lam2 * b2 = -(((ν2 * (ν2 - μ2 * T2) : ℝ) : ℂ)) / (2 * (u0 : ℂ)) := by
    dsimp only [b2]; field_simp [hlam2, hu0C]
  have hq1 : b1 / lam1 = -((v0 : ℂ) * ((ν1 : ℂ) - (μ1 : ℂ) * (T1 : ℂ))) /
      (2 * (1 - (ν1 : ℂ) ^ 2)) := by
    have hlam1_sq : lam1 ^ 2 = ((ν1 * (1 - ν1 ^ 2) : ℝ) : ℂ) / ((u0 : ℂ) * (v0 : ℂ)) := by
      field_simp [hu0C, hv0C]; linear_combination hlam1_eq
    dsimp only [b1]
    rw [show -((ν1 * (ν1 - μ1 * T1) : ℝ) : ℂ) / (2 * lam1 * (u0 : ℂ)) / lam1 =
      -((ν1 * (ν1 - μ1 * T1) : ℝ) : ℂ) / (2 * lam1 ^ 2 * (u0 : ℂ)) by ring, hlam1_sq]
    push_cast; field_simp [hu0C, hv0C, hν10C, h1mν1C]
  have hq2 : b2 / lam2 = -((v0 : ℂ) * ((ν2 : ℂ) - (μ2 : ℂ) * (T2 : ℂ))) /
      (2 * (1 - (ν2 : ℂ) ^ 2)) := by
    have hlam2_sq : lam2 ^ 2 = ((ν2 * (1 - ν2 ^ 2) : ℝ) : ℂ) / ((u0 : ℂ) * (v0 : ℂ)) := by
      field_simp [hu0C, hv0C]; linear_combination hlam2_eq
    dsimp only [b2]
    rw [show -((ν2 * (ν2 - μ2 * T2) : ℝ) : ℂ) / (2 * lam2 * (u0 : ℂ)) / lam2 =
      -((ν2 * (ν2 - μ2 * T2) : ℝ) : ℂ) / (2 * lam2 ^ 2 * (u0 : ℂ)) by ring, hlam2_sq]
    push_cast; field_simp [hu0C, hv0C, hν20C, h1mν2C]
  have ha12_eq : a12 = (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 : ℂ) := by
    dsimp only [a12, a1, a2]
    rw [bianchiA12C_def, hlb1, hlb2, gxTwoSolitonA12_def]; push_cast
    rw [show ((ν2 : ℂ) + (μ2 : ℂ) * (T2 : ℂ)) / 2 -
        ((ν1 : ℂ) + (μ1 : ℂ) * (T1 : ℂ)) / 2 =
      ((ν2 : ℂ) - (ν1 : ℂ) + (μ2 : ℂ) * (T2 : ℂ) - (μ1 : ℂ) * (T1 : ℂ)) / 2 by ring]
    push_cast at hden1C hdiffC
    field_simp [hu0C, hν10C, hden1C, hdiffC]; ring
  refine ⟨ha12_eq, by rw [gxTwoSolitonXOf_def], ?_, ?_⟩
  · rw [gxTwoBtUC_def, gxTwoSolitonUOf_def, ha12_eq, hlb1]
    dsimp only [a1, c1, c12]; push_cast; push_cast at hden1C
    field_simp [hu0C, hν10C, hden1C]; ring
  · rw [gxTwoBtVC_def, gxTwoSolitonVOf_def, ha12_eq, hq1, hq2]
    dsimp only [a1, a2, c1, c12]; push_cast; ring

/-- Existence of nonzero `λ₁, λ₂ ∈ ℂ` solving `λ_j² u₀ v₀ = ν_j(1 - ν_j²)` for any `u₀, v₀ ≠ 0`
and `1 < |ν₁|, |ν₂|`, covering both same-sign and opposite-sign soliton pairs. -/
theorem two_soliton_complex_lam_exists {u0 v0 ν1 ν2 : ℝ}
    (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0) (hlo1 : 1 < |ν1|) (hlo2 : 1 < |ν2|) :
    ∃ lam1 lam2 : ℂ, lam1 ≠ 0 ∧ lam2 ≠ 0 ∧
      lam1 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν1 * (1 - ν1 ^ 2) : ℝ) : ℂ) ∧
      lam2 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν2 * (1 - ν2 ^ 2) : ℝ) : ℂ) := by
  have hex : ∀ ν : ℝ, 1 < |ν| → ∃ lam : ℂ, lam ≠ 0 ∧
      lam ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν * (1 - ν ^ 2) : ℝ) : ℂ) := by
    intro ν hlo
    have hν0 : ν ≠ 0 := fun h ↦ by rw [h, abs_zero] at hlo; linarith
    have hν_sq : 1 < ν ^ 2 := by
      simpa [sq_abs] using sq_lt_sq.mpr (by simpa [abs_one] using hlo : |(1 : ℝ)| < |ν|)
    set r := ν * (1 - ν ^ 2) / (u0 * v0)
    have hr : r ≠ 0 := div_ne_zero (mul_ne_zero hν0 (by linarith)) (mul_ne_zero hu0 hv0)
    have hu0C : (u0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
    have hv0C : (v0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · refine ⟨Complex.I * (Real.sqrt (-r) : ℂ), mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))), ?_⟩
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith), neg_one_mul]
      dsimp [r]; push_cast; field_simp [hu0C, hv0C]
    · refine ⟨(Real.sqrt r : ℂ), Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)),
        ?_⟩
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hpos)]
      dsimp [r]; push_cast; field_simp [hu0C, hv0C]
  obtain ⟨lam1, h1, heq1⟩ := hex ν1 hlo1
  obtain ⟨lam2, h2, heq2⟩ := hex ν2 hlo2
  exact ⟨lam1, lam2, h1, h2, heq1, heq2⟩

/-- Derivation of the `tanh`–`tanh` 2-soliton (`\eqref{s11}`) from Proposition 3 over `ℂ`. -/
theorem prop3_yields_two_soliton_tanh_tanh {lam1 lam2 : ℂ}
    {u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (hden1 : ν1 - μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hdiff : ν2 - ν1 + μ2 * Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t) -
      μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hlam1_eq : lam1 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν1 * (1 - ν1 ^ 2) : ℝ) : ℂ))
    (hlam2_eq : lam2 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν2 * (1 - ν2 ^ 2) : ℝ) : ℂ)) :
    let T1 := Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)
    let T2 := Real.tanh (gxSolitonTheta u0 v0 μ2 θ20 x t)
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let b1 := gxTwoSolitonBC lam1 u0 μ1 ν1 T1; let b2 := gxTwoSolitonBC lam2 u0 μ2 ν2 T2
    bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2 = (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 : ℂ) ∧
      gxTwoBtX x a1 (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) =
        gxTwoSolitonTanhTanhX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t ∧
      gxTwoBtUC lam1 (u0 : ℂ) 0 (a1 : ℂ) b1 (gxDarbouxC a1 : ℂ)
          (bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2)
          (gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) : ℂ) =
        (gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℂ) ∧
      gxTwoBtVC lam1 lam2 (v0 : ℂ) 0 (a1 : ℂ) b1 (gxDarbouxC a1 : ℂ) (a2 : ℂ) b2
          (bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2)
          (gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) : ℂ) =
        (gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℂ) := by
  simp only [gxTwoSolitonBC_def]
  exact prop3_yields_two_soliton_complex hlam1 hlam2 hu0 hv0 hden1 hdiff hlam1_eq hlam2_eq

/-- Derivation of the `tanh`–`coth` 2-soliton (`\eqref{s11}`) from Proposition 3 over `ℂ`. -/
theorem prop3_yields_two_soliton_tanh_coth {lam1 lam2 : ℂ}
    {u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (hden1 : ν1 - μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hdiff : ν2 - ν1 + μ2 * Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t) -
      μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hlam1_eq : lam1 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν1 * (1 - ν1 ^ 2) : ℝ) : ℂ))
    (hlam2_eq : lam2 ^ 2 * ((u0 : ℂ) * (v0 : ℂ)) = ((ν2 * (1 - ν2 ^ 2) : ℝ) : ℂ)) :
    let T1 := Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)
    let T2 := Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let b1 := gxTwoSolitonBC lam1 u0 μ1 ν1 T1; let b2 := gxTwoSolitonBC lam2 u0 μ2 ν2 T2
    bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2 = (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 : ℂ) ∧
      gxTwoBtX x a1 (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) =
        gxTwoSolitonTanhCothX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t ∧
      gxTwoBtUC lam1 (u0 : ℂ) 0 (a1 : ℂ) b1 (gxDarbouxC a1 : ℂ)
          (bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2)
          (gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) : ℂ) =
        (gxTwoSolitonTanhCothU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℂ) ∧
      gxTwoBtVC lam1 lam2 (v0 : ℂ) 0 (a1 : ℂ) b1 (gxDarbouxC a1 : ℂ) (a2 : ℂ) b2
          (bianchiA12C lam1 lam2 (a1 : ℂ) b1 (a2 : ℂ) b2)
          (gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) : ℂ) =
        (gxTwoSolitonTanhCothV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℂ) := by
  simp only [gxTwoSolitonBC_def]
  exact prop3_yields_two_soliton_complex hlam1 hlam2 hu0 hv0 hden1 hdiff hlam1_eq hlam2_eq

/-- Real-parameter derivation of `\eqref{s11}` from Proposition 3 (`gxTwoBtX`, `gxTwoBtU`,
`gxTwoBtV`) when `λ₁, λ₂ ∈ ℝ`. -/
theorem prop3_yields_two_soliton_real {lam1 lam2 u0 v0 μ1 ν1 T1 μ2 ν2 T2 x : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (hden1 : ν1 - μ1 * T1 ≠ 0) (hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0)
    (hlam1_eq : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2))
    (hlam2_eq : lam2 ^ 2 * u0 * v0 = ν2 * (1 - ν2 ^ 2)) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let b1 := -(ν1 * (ν1 - μ1 * T1)) / (2 * lam1 * u0)
    let b2 := -(ν2 * (ν2 - μ2 * T2)) / (2 * lam2 * u0)
    let c1 := gxDarbouxC a1; let a12 := bianchiA12 lam1 lam2 a1 b1 a2 b2
    let c12 := gxDarbouxC a12
    a12 = gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ∧
      gxTwoBtX x a1 a12 = gxTwoSolitonXOf μ1 ν1 T1 μ2 ν2 T2 x ∧
      gxTwoBtU lam1 u0 0 a1 b1 c1 a12 c12 = gxTwoSolitonUOf u0 μ1 ν1 T1 μ2 ν2 T2 ∧
      gxTwoBtV lam1 lam2 v0 0 a1 b1 c1 a2 b2 a12 c12 =
        gxTwoSolitonVOf v0 μ1 ν1 T1 μ2 ν2 T2 := by
  have hc := prop3_yields_two_soliton_complex (lam1 := (lam1 : ℂ)) (lam2 := (lam2 : ℂ))
    (x := x) (Complex.ofReal_ne_zero.mpr hlam1) (Complex.ofReal_ne_zero.mpr hlam2)
    hu0 hv0 hden1 hdiff
    (by exact_mod_cast (by linear_combination hlam1_eq : lam1 ^ 2 * (u0 * v0) = ν1 * (1 - ν1 ^ 2)))
    (by exact_mod_cast (by linear_combination hlam2_eq : lam2 ^ 2 * (u0 * v0) = ν2 * (1 - ν2 ^ 2)))
  obtain ⟨ha12C, hx, huC, hvC⟩ := hc
  have ha12 : bianchiA12 lam1 lam2 ((ν1 + μ1 * T1) / 2)
      (-(ν1 * (ν1 - μ1 * T1)) / (2 * lam1 * u0)) ((ν2 + μ2 * T2) / 2)
      (-(ν2 * (ν2 - μ2 * T2)) / (2 * lam2 * u0)) = gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 := by
    apply Complex.ofReal_injective; rw [← ha12C, bianchiA12C_def, bianchiA12_def]; push_cast; rfl
  refine ⟨ha12, by rw [ha12]; exact hx, ?_, ?_⟩
  · apply Complex.ofReal_injective
    rw [← huC, gxTwoBtUC_def, gxTwoBtU_def, ha12C, ha12]; push_cast; rfl
  · apply Complex.ofReal_injective
    rw [← hvC, gxTwoBtVC_def, gxTwoBtV_def, ha12C, ha12]; push_cast; rfl

/-- Specialization of `prop3_yields_two_soliton_real` to `tanh`–`coth` when `λ₁, λ₂ ∈ ℝ`. -/
theorem prop3_yields_two_soliton_tanh_coth_real
    {lam1 lam2 u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t : ℝ}
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0) (hu0 : u0 ≠ 0) (hv0 : v0 ≠ 0)
    (hden1 : ν1 - μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hdiff : ν2 - ν1 + μ2 * Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t) -
      μ1 * Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) ≠ 0)
    (hlam1_eq : lam1 ^ 2 * u0 * v0 = ν1 * (1 - ν1 ^ 2))
    (hlam2_eq : lam2 ^ 2 * u0 * v0 = ν2 * (1 - ν2 ^ 2)) :
    let T1 := Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t)
    let T2 := Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t)
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let b1 := -(ν1 * (ν1 - μ1 * T1)) / (2 * lam1 * u0)
    let b2 := -(ν2 * (ν2 - μ2 * T2)) / (2 * lam2 * u0)
    let c1 := gxDarbouxC a1; let a12 := bianchiA12 lam1 lam2 a1 b1 a2 b2
    let c12 := gxDarbouxC a12
    a12 = gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ∧
      gxTwoBtX x a1 a12 = gxTwoSolitonTanhCothX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t ∧
      gxTwoBtU lam1 u0 0 a1 b1 c1 a12 c12 =
        gxTwoSolitonTanhCothU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t ∧
      gxTwoBtV lam1 lam2 v0 0 a1 b1 c1 a2 b2 a12 c12 =
        gxTwoSolitonTanhCothV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t :=
  prop3_yields_two_soliton_real hlam1 hlam2 hu0 hv0 hden1 hdiff hlam1_eq hlam2_eq

private lemma two_soliton_a12_eq_bianchi (μ1 ν1 T1 μ2 ν2 T2 : ℝ)
    (hν10 : ν1 ≠ 0) (hden1 : ν1 - μ1 * T1 ≠ 0) (hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0) :
    gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 =
      bianchiA12 1 1 ((ν1 + μ1 * T1) / 2) (-(ν1 * (ν1 - μ1 * T1)) / 2)
        ((ν2 + μ2 * T2) / 2) (-(ν2 * (ν2 - μ2 * T2)) / 2) := by
  rw [gxTwoSolitonA12_def, bianchiA12_def,
    show (ν2 + μ2 * T2) / 2 - (ν1 + μ1 * T1) / 2 = (ν2 - ν1 + μ2 * T2 - μ1 * T1) / 2 by ring]
  field_simp [hν10, hden1, hdiff]; ring

/-- Bianchi `(1 ↔ 2)` symmetry `(x_{[12]}, u_{[12]}, v_{[12]}) = (x_{[21]}, u_{[21]}, v_{[21]})`
via `bianchi_gx_field_symmetry`, whenever the Darboux sign factor `c₂₁ / √|a₂₁² - 1|` is > 0. -/
theorem gxTwoSoliton_bianchi_symmetry {u0 v0 μ1 ν1 T1 μ2 ν2 T2 x : ℝ}
    (hν10 : ν1 ≠ 0) (hν20 : ν2 ≠ 0) (hν1 : 1 - ν1 ^ 2 ≠ 0) (hν2 : 1 - ν2 ^ 2 ≠ 0)
    (hden1 : ν1 - μ1 * T1 ≠ 0) (hden2 : ν2 - μ2 * T2 ≠ 0)
    (hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0)
    (ha1 : ((ν1 + μ1 * T1) / 2) ^ 2 - 1 ≠ 0) (ha2 : ((ν2 + μ2 * T2) / 2) ^ 2 - 1 ≠ 0)
    (ha12 : gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1 ≠ 0)
    (hsgn : 0 < (((ν2 + μ2 * T2) / 2) ^ 2 - 1) * (((ν1 + μ1 * T1) / 2) ^ 2 - 1) *
      (ν1 * (ν1 - μ1 * T1)) * (ν2 * (ν2 - μ2 * T2))) :
    gxTwoSolitonXOf μ1 ν1 T1 μ2 ν2 T2 x = gxTwoSolitonXOf μ2 ν2 T2 μ1 ν1 T1 x ∧
      gxTwoSolitonUOf u0 μ1 ν1 T1 μ2 ν2 T2 = gxTwoSolitonUOf u0 μ2 ν2 T2 μ1 ν1 T1 ∧
      gxTwoSolitonVOf v0 μ1 ν1 T1 μ2 ν2 T2 = gxTwoSolitonVOf v0 μ2 ν2 T2 μ1 ν1 T1 := by
  set a1 := (ν1 + μ1 * T1) / 2; set a2 := (ν2 + μ2 * T2) / 2
  set L1 := -(ν1 * (ν1 - μ1 * T1)) / 2; set L2 := -(ν2 * (ν2 - μ2 * T2)) / 2
  set c1 := gxDarbouxC a1; set c2 := gxDarbouxC a2
  have ha12_eq := two_soliton_a12_eq_bianchi μ1 ν1 T1 μ2 ν2 T2 hν10 hden1 hdiff
  have ha21_eq := two_soliton_a12_eq_bianchi μ2 ν2 T2 μ1 ν1 T1 hν20 hden2
    (fun h ↦ hdiff (by linear_combination -h))
  set a12 := bianchiA12 1 1 a1 L1 a2 L2; set a21 := bianchiA12 1 1 a2 L2 a1 L1
  set c12 := gxDarbouxC a12; set c21 := bianchiC21 1 1 a1 L1 c1 a2 L2 c2 c12
  have hL1 : L1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hν10 hden1)) (by norm_num)
  have hL2 : L2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hν20 hden2)) (by norm_num)
  have hda : a2 - a1 ≠ 0 := fun h ↦ hdiff (by dsimp [a1, a2] at h; linear_combination 2 * h)
  have hc1 := gxDarbouxC_ne_zero ha1; have hc2 := gxDarbouxC_ne_zero ha2
  have hc12 : c12 ≠ 0 := gxDarbouxC_ne_zero (by rwa [← ha12_eq])
  have ha12_sq_fac : a12 ^ 2 - 1 = (a1 ^ 2 - 1) * (1 * L2 * (a1 - 1) - 1 * L1 * (a2 - 1)) *
      (1 * L2 * (a1 + 1) - 1 * L1 * (a2 + 1)) / (1 * L1 * (a2 - a1)) ^ 2 := by
    dsimp only [a12]; rw [bianchiA12_def]; field_simp [hL1, hda]; ring
  have hfac1 : 1 * L2 * (a1 - 1) - 1 * L1 * (a2 - 1) ≠ 0 := fun h ↦ by
    apply ha12; rw [ha12_eq, ha12_sq_fac, h, mul_zero, zero_mul, zero_div]
  have hfac2 : 1 * L2 * (a1 + 1) - 1 * L1 * (a2 + 1) ≠ 0 := fun h ↦ by
    apply ha12; rw [ha12_eq, ha12_sq_fac, h, mul_zero, zero_div]
  obtain ⟨hc21_sq, hx_sym, hu_sym, _⟩ := bianchi_gx_field_symmetry (x := x) (u := 1) (ux := 0)
    (v := 1) (vx := 0) one_ne_zero one_ne_zero ha1 ha2 hL1 hL2 hc1 hc2 hc12 hda hfac1 hfac2
    (gxDarbouxC_sq a1) (gxDarbouxC_sq a2) (gxDarbouxC_sq a12)
  have hc21_pos : 0 < c21 := by
    dsimp only [c21]; rw [bianchiC21_def]
    have hc1p : 0 < c1 := lt_of_le_of_ne (Real.sqrt_nonneg _) hc1.symm
    have hc2p : 0 < c2 := lt_of_le_of_ne (Real.sqrt_nonneg _) hc2.symm
    have hc12p : 0 < c12 := lt_of_le_of_ne (Real.sqrt_nonneg _) hc12.symm
    have hnum : 0 < ((a2 ^ 2 - 1) * L1) * ((a1 ^ 2 - 1) * L2) := by
      have hid : ((a2 ^ 2 - 1) * L1) * ((a1 ^ 2 - 1) * L2) =
          ((a2 ^ 2 - 1) * (a1 ^ 2 - 1) * (ν1 * (ν1 - μ1 * T1)) * (ν2 * (ν2 - μ2 * T2))) / 4 := by
        dsimp [L1, L2]; ring
      linarith
    have hq : 0 < ((a2 ^ 2 - 1) * 1 * L1) / ((a1 ^ 2 - 1) * 1 * L2) := by
      rw [mul_one, mul_one, div_pos_iff]
      rcases lt_or_gt_of_ne (mul_ne_zero ha1 hL2) with h | h
      · exact Or.inr ⟨by nlinarith, h⟩
      · exact Or.inl ⟨by nlinarith, h⟩
    have hfac : (a2 ^ 2 - 1) * 1 * L1 * c1 / ((a1 ^ 2 - 1) * 1 * L2 * c2) * c12 =
        (((a2 ^ 2 - 1) * 1 * L1) / ((a1 ^ 2 - 1) * 1 * L2)) * (c1 / c2) * c12 := by
      field_simp [ha1, hL2, hc2]
    rw [hfac]
    exact mul_pos (mul_pos hq (div_pos hc1p hc2p)) hc12p
  have hc21_eq : c21 = gxDarbouxC a21 := by
    rw [gxDarbouxC_def, ← hc21_sq, Real.sqrt_sq (le_of_lt hc21_pos)]
  have ha21_ne : a21 ^ 2 - 1 ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hc21_sq; linarith [sq_pos_of_pos hc21_pos]
  refine ⟨by rw [gxTwoSolitonXOf_def, gxTwoSolitonXOf_def, ha12_eq, ha21_eq]; exact hx_sym, ?_, ?_⟩
  · have hu12 : gxTwoSolitonUOf u0 μ1 ν1 T1 μ2 ν2 T2 =
        u0 * gxTwoBtU 1 1 0 a1 L1 c1 a12 c12 := by
      rw [gxTwoSolitonUOf_def, gxTwoBtU_def, ha12_eq]; dsimp only [a1, c1, c12, L1]
      field_simp [hν10, hden1]; ring
    have hu21 : gxTwoSolitonUOf u0 μ2 ν2 T2 μ1 ν1 T1 =
        u0 * gxTwoBtU 1 1 0 a2 L2 c2 a21 (gxDarbouxC a21) := by
      rw [gxTwoSolitonUOf_def, gxTwoBtU_def, ha21_eq]; dsimp only [a2, c2, L2]
      field_simp [hν20, hden2]; ring
    rw [hu12, hu21, ← hc21_eq, hu_sym]
  · have h12_f : gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 =
        (L2 * (a1 ^ 2 - 1) + L1 * (1 - a1 * a2)) / (L1 * (a2 - a1)) := by
      rw [ha12_eq]; dsimp only [a12]; rw [bianchiA12_def]; ring
    have h21_f : gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 =
        (L1 * (a2 ^ 2 - 1) + L2 * (1 - a2 * a1)) / (L2 * (a1 - a2)) := by
      rw [ha21_eq]; dsimp only [a21]; rw [bianchiA12_def]; ring
    have ha21_rel : gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 ^ 2 - 1 =
        ((a2 ^ 2 - 1) / (a1 ^ 2 - 1)) * (L1 / L2) ^ 2 *
          (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1) := by
      rw [h12_f, h21_f, show a1 - a2 = -(a2 - a1) by ring]
      field_simp [ha1, ha2, hL1, hL2, hda]; ring
    have hc2' : c2 ≠ 0 := hc2
    have hc21_rel : c2 * gxDarbouxC (gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1) /
        (gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 ^ 2 - 1) =
        c1 * c12 / (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1) * (L2 / L1) := by
      rw [ha21_eq, ← hc21_eq]; dsimp only [c21]
      rw [bianchiC21_def, ← ha21_eq, ha21_rel]
      field_simp [ha1, ha2, hL1, hL2, hc2', ha12]
    have hda' : a1 - a2 ≠ 0 := fun h ↦ hda (by linear_combination -h)
    have ha21_ne' : gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 ^ 2 - 1 ≠ 0 := by
      rw [ha21_eq]; exact ha21_ne
    set q1' := -(ν1 - μ1 * T1) / (2 * (1 - ν1 ^ 2))
    set q2' := -(ν2 - μ2 * T2) / (2 * (1 - ν2 ^ 2))
    have hq1_eq : -(v0 * (ν1 - μ1 * T1)) / (2 * (1 - ν1 ^ 2)) = v0 * q1' := by
      dsimp [q1']; ring
    have hq2_eq : -(v0 * (ν2 - μ2 * T2)) / (2 * (1 - ν2 ^ 2)) = v0 * q2' := by
      dsimp [q2']; ring
    have h12_sum : a1 + gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 =
        (L2 - L1) * (a1 ^ 2 - 1) / (L1 * (a2 - a1)) := by
      rw [h12_f]; field_simp [hL1, hda]; ring
    have h12_prod : a1 * gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 + 1 =
        (a1 * L2 - a2 * L1) * (a1 ^ 2 - 1) / (L1 * (a2 - a1)) := by
      rw [h12_f]; field_simp [hL1, hda]; ring
    have h21_sum : a2 + gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 =
        (L1 - L2) * (a2 ^ 2 - 1) / (L2 * (a1 - a2)) := by
      rw [h21_f]; field_simp [hL2, hda']; ring
    have h21_prod : a2 * gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 + 1 =
        (a2 * L1 - a1 * L2) * (a2 ^ 2 - 1) / (L2 * (a1 - a2)) := by
      rw [h21_f]; field_simp [hL2, hda']; ring
    have ha1_fold : (ν1 + μ1 * T1) / 2 = a1 := rfl
    have ha2_fold : (ν2 + μ2 * T2) / 2 = a2 := rfl
    have hc1_fold : gxDarbouxC a1 = c1 := rfl
    have hc2_fold : gxDarbouxC a2 = c2 := rfl
    have hc12_eq : gxDarbouxC (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2) = c12 := by
      rw [ha12_eq]
    have hv12 : gxTwoSolitonVOf v0 μ1 ν1 T1 μ2 ν2 T2 =
        v0 * (c1 * c12 / (gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1)) *
          ((a1 * L2 - a2 * L1) / (L1 * (a2 - a1)) +
            (q2' - q1' * (L2 / L1)) / (a2 - a1)) := by
      rw [gxTwoSolitonVOf_def]; dsimp only
      rw [hq1_eq, hq2_eq, ha1_fold, ha2_fold, hc1_fold, hc12_eq, h12_prod, h12_sum]
      field_simp [ha1, hL1, hda, ha12]; ring
    have hv21 : gxTwoSolitonVOf v0 μ2 ν2 T2 μ1 ν1 T1 =
        v0 * (c2 * gxDarbouxC (gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1) /
            (gxTwoSolitonA12 μ2 ν2 T2 μ1 ν1 T1 ^ 2 - 1)) *
          ((a2 * L1 - a1 * L2) / (L2 * (a1 - a2)) +
            (q1' - q2' * (L1 / L2)) / (a1 - a2)) := by
      rw [gxTwoSolitonVOf_def]; dsimp only
      rw [hq1_eq, hq2_eq, ha1_fold, ha2_fold, hc2_fold, h21_prod, h21_sum]
      field_simp [ha2, hL2, hda', ha21_ne']; ring
    rw [hv12, hv21, hc21_rel, show a1 - a2 = -(a2 - a1) by ring]
    dsimp only [q1', q2']; field_simp [hL1, hL2, hda, hν1, hν2]; ring

end TwoSolitonDerivation

/-! ### 3. Regularity, nonsingularity, and spatial asymptotics -/

noncomputable section TwoSolitonRegularity

private lemma band_uv_params {ν μ : ℝ}
    (hlo : 1 < |ν|) (hhi : |ν| < 2 / Real.sqrt 3) (hμ : μ = Real.sqrt (4 - 3 * ν ^ 2)) :
    let u := (|ν| + μ) / 2; let v := (|ν| - μ) / 2
    0 < v ∧ v < u ∧ u < 1 ∧ u + v = |ν| ∧ u - v = μ ∧
      u ^ 2 + u * v + v ^ 2 = 1 ∧ u * (u + v) = 1 - v ^ 2 ∧ v * (u + v) = 1 - u ^ 2 := by
  obtain ⟨hμ_sq, hμ_pos, _, hsum⟩ := sqrt_band_bounds hlo hhi hμ
  have hν_sq : 1 < ν ^ 2 := by
    simpa [sq_abs] using sq_lt_sq.mpr (by simpa [abs_one] using hlo : |(1 : ℝ)| < |ν|)
  set u := (|ν| + μ) / 2; set v := (|ν| - μ) / 2
  have huv_eq : u * v = ν ^ 2 - 1 := by
    dsimp [u, v]; rw [show ((|ν| + μ) / 2) * ((|ν| - μ) / 2) = (|ν| ^ 2 - μ ^ 2) / 4 by ring,
      sq_abs, hμ_sq]; ring
  have huv1 : u ^ 2 + u * v + v ^ 2 = 1 := by
    rw [show u ^ 2 + u * v + v ^ 2 = (u - v) ^ 2 + 3 * (u * v) by ring,
      show u - v = μ by dsimp [u, v]; ring, huv_eq, hμ_sq]; ring
  have hv_pos : 0 < v := by nlinarith [show 0 < u by dsimp [u]; linarith]
  exact ⟨hv_pos, by dsimp [u, v]; linarith, by dsimp [u]; linarith,
    by dsimp [u, v]; ring, by dsimp [u, v]; ring, huv1,
    by linear_combination huv1, by linear_combination huv1⟩

private lemma two_soliton_a12_neg (μ1 ν1 T1 μ2 ν2 T2 : ℝ) :
    gxTwoSolitonA12 μ1 (-ν1) (-T1) μ2 (-ν2) (-T2) = -gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 := by
  rw [gxTwoSolitonA12_def, gxTwoSolitonA12_def,
    show 2 * (-ν2 - -ν1 + μ2 * -T2 - μ1 * -T1) = -(2 * (ν2 - ν1 + μ2 * T2 - μ1 * T1)) by ring,
    show 2 * -ν1 * (-ν1 - μ1 * -T1) * (-ν2 - -ν1 + μ2 * -T2 - μ1 * -T1) =
      -(2 * ν1 * (ν1 - μ1 * T1) * (ν2 - ν1 + μ2 * T2 - μ1 * T1)) by ring]
  simp only [div_neg]; ring

private lemma two_soliton_a12_sq_sub_one {μ1 ν1 T1 μ2 ν2 T2 : ℝ}
    (hν10 : ν1 ≠ 0) (hden1 : ν1 - μ1 * T1 ≠ 0) (hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let L1 := -(ν1 * (ν1 - μ1 * T1)); let L2 := -(ν2 * (ν2 - μ2 * T2))
    gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1 =
      (a1 ^ 2 - 1) * (L2 * (a1 - 1) - L1 * (a2 - 1)) * (L2 * (a1 + 1) - L1 * (a2 + 1)) /
        (L1 * (a2 - a1)) ^ 2 := by
  rw [two_soliton_a12_eq_bianchi μ1 ν1 T1 μ2 ν2 T2 hν10 hden1 hdiff, bianchiA12_def]
  set a1 := (ν1 + μ1 * T1) / 2; set a2 := (ν2 + μ2 * T2) / 2
  set L1 := -(ν1 * (ν1 - μ1 * T1)); set L2 := -(ν2 * (ν2 - μ2 * T2))
  have hL1 : L1 ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hν10 hden1)
  have hda : a2 - a1 ≠ 0 := fun h ↦ hdiff (by dsimp [a1, a2] at h; linear_combination 2 * h)
  rw [show -(ν1 * (ν1 - μ1 * T1)) / 2 = L1 / 2 by rfl,
    show -(ν2 * (ν2 - μ2 * T2)) / 2 = L2 / 2 by rfl]
  field_simp [hL1, hda]; ring

private def twoSolitonCornerM (ν1 μ1 ν2 μ2 S1 S2 : ℝ) : ℝ :=
  -(ν2 * (ν2 - μ2 * S2)) * ((ν1 + μ1 * S1) / 2 - 1) -
    -(ν1 * (ν1 - μ1 * S1)) * ((ν2 + μ2 * S2) / 2 - 1)

private def twoSolitonCornerP (ν1 μ1 ν2 μ2 S1 S2 : ℝ) : ℝ :=
  -(ν2 * (ν2 - μ2 * S2)) * ((ν1 + μ1 * S1) / 2 + 1) -
    -(ν1 * (ν1 - μ1 * S1)) * ((ν2 + μ2 * S2) / 2 + 1)

private lemma affine_pos_Icc {T fm fp : ℝ} (hT : |T| ≤ 1) (hm : 0 < fm) (hp : 0 < fp) :
    0 < ((1 - T) / 2) * fm + ((1 + T) / 2) * fp := by
  have ⟨hTl, hTu⟩ := abs_le.mp hT
  have hw1 : 0 ≤ (1 - T) / 2 := by linarith
  have hw2 : 0 ≤ (1 + T) / 2 := by linarith
  have hge : ((1 - T) / 2 + (1 + T) / 2) * min fm fp ≤
      ((1 - T) / 2) * fm + ((1 + T) / 2) * fp := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw1)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hw2)
  rw [show (1 - T) / 2 + (1 + T) / 2 = 1 by ring, one_mul] at hge
  exact lt_of_lt_of_le (lt_min hm hp) hge

private lemma corner_mp_factor (a1 a2 L1 L2 : ℝ)
    (h1 : L1 = 2 * (a1 ^ 2 - 1)) (h2 : L2 = 2 * (a2 ^ 2 - 1)) :
    L2 * (a1 - 1) - L1 * (a2 - 1) = 2 * (1 - a1) * (1 - a2) * (a2 - a1) ∧
      L2 * (a1 + 1) - L1 * (a2 + 1) = 2 * (1 + a1) * (1 + a2) * (a2 - a1) := by
  rw [h1, h2]; exact ⟨by ring, by ring⟩

private lemma corner_sign_tanh_tanh {ν1 μ1 ν2 μ2 : ℝ}
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3)
    (hν1_neg : ν1 < 0) (hν2_pos : 0 < ν2)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    {s1 s2 : ℝ} (hs1 : s1 = -1 ∨ s1 = 1) (hs2 : s2 = -1 ∨ s2 = 1) :
    0 < twoSolitonCornerM ν1 μ1 ν2 μ2 s1 s2 ∧ 0 < twoSolitonCornerP ν1 μ1 ν2 μ2 s1 s2 := by
  obtain ⟨hv1, hv1u, hu1, huv1_sum, huv1_diff, _, hu1_eq, hv1_eq⟩ :=
    band_uv_params hlo1 hhi1 hμ1
  obtain ⟨hv2, hv2u, hu2, huv2_sum, huv2_diff, _, hu2_eq, hv2_eq⟩ :=
    band_uv_params hlo2 hhi2 hμ2
  set u1 := (|ν1| + μ1) / 2; set v1 := (|ν1| - μ1) / 2
  set u2 := (|ν2| + μ2) / 2; set v2 := (|ν2| - μ2) / 2
  have hν1_eq : ν1 = -(u1 + v1) := by rw [huv1_sum, abs_of_neg hν1_neg]; ring
  have hν2_eq : ν2 = u2 + v2 := by rw [huv2_sum, abs_of_pos hν2_pos]
  have hL1 : -(ν1 * (ν1 - μ1 * s1)) = 2 * (((ν1 + μ1 * s1) / 2) ^ 2 - 1) := by
    rw [hν1_eq, ← huv1_diff]; rcases hs1 with rfl | rfl
    · linear_combination -2 * hv1_eq
    · linear_combination -2 * hu1_eq
  have hL2 : -(ν2 * (ν2 - μ2 * s2)) = 2 * (((ν2 + μ2 * s2) / 2) ^ 2 - 1) := by
    rw [hν2_eq, ← huv2_diff]; rcases hs2 with rfl | rfl
    · linear_combination -2 * hv2_eq
    · linear_combination -2 * hu2_eq
  obtain ⟨hm, hp⟩ := corner_mp_factor ((ν1 + μ1 * s1) / 2) ((ν2 + μ2 * s2) / 2)
    (-(ν1 * (ν1 - μ1 * s1))) (-(ν2 * (ν2 - μ2 * s2))) hL1 hL2
  have ha1_bnd : -1 < (ν1 + μ1 * s1) / 2 ∧ (ν1 + μ1 * s1) / 2 < 0 := by
    rw [hν1_eq, ← huv1_diff]; rcases hs1 with rfl | rfl <;> constructor <;> linarith
  have ha2_bnd : 0 < (ν2 + μ2 * s2) / 2 ∧ (ν2 + μ2 * s2) / 2 < 1 := by
    rw [hν2_eq, ← huv2_diff]; rcases hs2 with rfl | rfl <;> constructor <;> linarith
  dsimp only [twoSolitonCornerM, twoSolitonCornerP]; rw [hm, hp]
  exact ⟨mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith),
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)⟩

private lemma tanh_tanh_param_neg_pos {ν1 μ1 ν2 μ2 T1 T2 : ℝ}
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3)
    (hν1_neg : ν1 < 0) (hν2_pos : 0 < ν2)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    (hT1 : |T1| ≤ 1) (hT2 : |T2| ≤ 1) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ a2 ^ 2 - 1 < 0 ∧ a2 - a1 ≠ 0 ∧
      ν1 - μ1 * T1 ≠ 0 ∧ ν2 - μ2 * T2 ≠ 0 ∧ a12 ^ 2 - 1 < 0 := by
  obtain ⟨_, hμ1_pos, _, hsum1⟩ := sqrt_band_bounds hlo1 hhi1 hμ1
  obtain ⟨_, hμ2_pos, _, hsum2⟩ := sqrt_band_bounds hlo2 hhi2 hμ2
  have h1 := abs_le.mp hT1; have h2 := abs_le.mp hT2
  have ha1_abs : |(ν1 + μ1 * T1) / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)]
    calc |ν1 + μ1 * T1| ≤ |ν1| + μ1 * |T1| := by
          simpa [abs_mul, abs_of_pos hμ1_pos] using abs_add_le ν1 (μ1 * T1)
      _ ≤ |ν1| + μ1 := by nlinarith
      _ < 2 := hsum1
  have ha2_abs : |(ν2 + μ2 * T2) / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)]
    calc |ν2 + μ2 * T2| ≤ |ν2| + μ2 * |T2| := by
          simpa [abs_mul, abs_of_pos hμ2_pos] using abs_add_le ν2 (μ2 * T2)
      _ ≤ |ν2| + μ2 := by nlinarith
      _ < 2 := hsum2
  have ha1_sq : ((ν1 + μ1 * T1) / 2) ^ 2 - 1 < 0 := by
    nlinarith [sq_abs ((ν1 + μ1 * T1) / 2), abs_nonneg ((ν1 + μ1 * T1) / 2)]
  have ha2_sq : ((ν2 + μ2 * T2) / 2) ^ 2 - 1 < 0 := by
    nlinarith [sq_abs ((ν2 + μ2 * T2) / 2), abs_nonneg ((ν2 + μ2 * T2) / 2)]
  have hν1_lt : ν1 < -1 := by linarith [abs_of_neg hν1_neg]
  have hν2_gt : 1 < ν2 := by linarith [abs_of_pos hν2_pos]
  have hda : (ν2 + μ2 * T2) / 2 - (ν1 + μ1 * T1) / 2 ≠ 0 := by nlinarith
  have hden1 : ν1 - μ1 * T1 ≠ 0 := by nlinarith
  have hden2 : ν2 - μ2 * T2 ≠ 0 := by nlinarith
  have hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0 := by nlinarith
  have hmm := corner_sign_tanh_tanh hlo1 hhi1 hlo2 hhi2 hν1_neg hν2_pos hμ1 hμ2
    (Or.inl rfl) (Or.inl rfl)
  have hmp := corner_sign_tanh_tanh hlo1 hhi1 hlo2 hhi2 hν1_neg hν2_pos hμ1 hμ2
    (Or.inl rfl) (Or.inr rfl)
  have hpm := corner_sign_tanh_tanh hlo1 hhi1 hlo2 hhi2 hν1_neg hν2_pos hμ1 hμ2
    (Or.inr rfl) (Or.inl rfl)
  have hpp := corner_sign_tanh_tanh hlo1 hhi1 hlo2 hhi2 hν1_neg hν2_pos hμ1 hμ2
    (Or.inr rfl) (Or.inr rfl)
  let fm := twoSolitonCornerM ν1 μ1 ν2 μ2
  let fp := twoSolitonCornerP ν1 μ1 ν2 μ2
  have hm_pos : 0 < fm T1 T2 := by
    rw [show fm T1 T2 = ((1 - T2) / 2) * fm T1 (-1) + ((1 + T2) / 2) * fm T1 1 by
      dsimp [fm, twoSolitonCornerM]; ring]
    refine affine_pos_Icc hT2 ?_ ?_
    · rw [show fm T1 (-1) = ((1 - T1) / 2) * fm (-1) (-1) + ((1 + T1) / 2) * fm 1 (-1) by
        dsimp [fm, twoSolitonCornerM]; ring]
      exact affine_pos_Icc hT1 hmm.1 hpm.1
    · rw [show fm T1 1 = ((1 - T1) / 2) * fm (-1) 1 + ((1 + T1) / 2) * fm 1 1 by
        dsimp [fm, twoSolitonCornerM]; ring]
      exact affine_pos_Icc hT1 hmp.1 hpp.1
  have hp_pos : 0 < fp T1 T2 := by
    rw [show fp T1 T2 = ((1 - T2) / 2) * fp T1 (-1) + ((1 + T2) / 2) * fp T1 1 by
      dsimp [fp, twoSolitonCornerP]; ring]
    refine affine_pos_Icc hT2 ?_ ?_
    · rw [show fp T1 (-1) = ((1 - T1) / 2) * fp (-1) (-1) + ((1 + T1) / 2) * fp 1 (-1) by
        dsimp [fp, twoSolitonCornerP]; ring]
      exact affine_pos_Icc hT1 hmm.2 hpm.2
    · rw [show fp T1 1 = ((1 - T1) / 2) * fp (-1) 1 + ((1 + T1) / 2) * fp 1 1 by
        dsimp [fp, twoSolitonCornerP]; ring]
      exact affine_pos_Icc hT1 hmp.2 hpp.2
  have hL1_ne : -(ν1 * (ν1 - μ1 * T1)) * ((ν2 + μ2 * T2) / 2 - (ν1 + μ1 * T1) / 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (ne_of_lt hν1_neg) hden1)) hda
  have ha12_sq : gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1 < 0 := by
    rw [two_soliton_a12_sq_sub_one (ne_of_lt hν1_neg) hden1 hdiff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha1_sq hm_pos) hp_pos)
      (sq_pos_of_ne_zero hL1_ne)
  exact ⟨ha1_sq, ha2_sq, hda, hden1, hden2, ha12_sq⟩

private lemma tanh_tanh_param_nondeg {ν1 μ1 ν2 μ2 : ℝ} (T1 T2 : ℝ)
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3) (hneg : ν1 * ν2 < 0)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    (hT1 : |T1| ≤ 1) (hT2 : |T2| ≤ 1) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ a2 ^ 2 - 1 < 0 ∧ a2 - a1 ≠ 0 ∧
      ν1 - μ1 * T1 ≠ 0 ∧ ν2 - μ2 * T2 ≠ 0 ∧ a12 ^ 2 - 1 < 0 := by
  have hν10 : ν1 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
  rcases lt_or_gt_of_ne hν10 with h1n | h1p
  · exact tanh_tanh_param_neg_pos hlo1 hhi1 hlo2 hhi2 h1n (by nlinarith) hμ1 hμ2 hT1 hT2
  · have h2n : ν2 < 0 := by nlinarith
    obtain ⟨ha1, ha2, hda, hd1, hd2, ha12⟩ := tanh_tanh_param_neg_pos
      (ν1 := -ν1) (μ1 := μ1) (ν2 := -ν2) (μ2 := μ2) (T1 := -T1) (T2 := -T2)
      (by simpa [abs_neg] using hlo1) (by simpa [abs_neg] using hhi1)
      (by simpa [abs_neg] using hlo2) (by simpa [abs_neg] using hhi2)
      (neg_lt_zero.mpr h1p) (neg_pos.mpr h2n)
      (by simpa [neg_sq] using hμ1) (by simpa [neg_sq] using hμ2)
      (by simpa [abs_neg] using hT1) (by simpa [abs_neg] using hT2)
    rw [show ((-ν1 + μ1 * -T1) / 2) ^ 2 - 1 = ((ν1 + μ1 * T1) / 2) ^ 2 - 1 by ring] at ha1
    rw [show ((-ν2 + μ2 * -T2) / 2) ^ 2 - 1 = ((ν2 + μ2 * T2) / 2) ^ 2 - 1 by ring] at ha2
    rw [two_soliton_a12_neg, neg_sq] at ha12
    exact ⟨ha1, ha2, fun h ↦ hda (by linear_combination -h),
      fun h ↦ hd1 (by linear_combination -h), fun h ↦ hd2 (by linear_combination -h), ha12⟩

/-- Global nondegeneracy of the `tanh`–`tanh` 2-soliton (`\eqref{s11}`) on
`1 < |ν₁|, |ν₂| < 2 / √3` with `ν₁ ν₂ < 0`: all denominators of `x_{[12]}, u_{[12]}, v_{[12]}`
are nonvanishing everywhere on `ℝ × ℝ`. -/
theorem gxTwoSolitonTanhTanh_nondeg (u0 v0 θ10 θ20 : ℝ) {ν1 μ1 ν2 μ2 : ℝ}
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3) (hneg : ν1 * ν2 < 0)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2)) (x t : ℝ) :
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t; let θ2 := gxSolitonTheta u0 v0 μ2 θ20 x t
    let T1 := Real.tanh θ1; let T2 := Real.tanh θ2
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ a2 ^ 2 - 1 < 0 ∧ a2 - a1 ≠ 0 ∧
      ν1 - μ1 * T1 ≠ 0 ∧ ν2 - μ2 * T2 ≠ 0 ∧ a12 ^ 2 - 1 < 0 :=
  tanh_tanh_param_nondeg _ _ hlo1 hhi1 hlo2 hhi2 hneg hμ1 hμ2
    (le_of_lt (abs_tanh_lt_one _)) (le_of_lt (abs_tanh_lt_one _))

/-- Bianchi `(1 ↔ 2)` symmetry holds everywhere on `ℝ × ℝ` for the `tanh`–`tanh` 2-soliton. -/
theorem gxTwoSolitonTanhTanh_bianchi_symmetry (u0 v0 θ10 θ20 : ℝ) {ν1 μ1 ν2 μ2 : ℝ}
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3) (hneg : ν1 * ν2 < 0)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2)) (x t : ℝ) :
    gxTwoSolitonTanhTanhX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
        gxTwoSolitonTanhTanhX u0 v0 μ2 ν2 θ20 μ1 ν1 θ10 x t ∧
      gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
        gxTwoSolitonTanhTanhU u0 v0 μ2 ν2 θ20 μ1 ν1 θ10 x t ∧
      gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t =
        gxTwoSolitonTanhTanhV u0 v0 μ2 ν2 θ20 μ1 ν1 θ10 x t := by
  obtain ⟨_, _, _, hν10, _, h1mν1⟩ := band_nu_props hlo1 hhi1 hμ1
  obtain ⟨_, _, _, hν20, _, h1mν2⟩ := band_nu_props hlo2 hhi2 hμ2
  obtain ⟨ha1, ha2, hda, hd1, hd2, ha12⟩ :=
    gxTwoSolitonTanhTanh_nondeg u0 v0 θ10 θ20 hlo1 hhi1 hlo2 hhi2 hneg hμ1 hμ2 x t
  have hsgn_fn : ∀ {ν μ θ : ℝ}, 1 < |ν| → |ν| < 2 / Real.sqrt 3 →
      μ = Real.sqrt (4 - 3 * ν ^ 2) → 0 < ν * (ν - μ * Real.tanh θ) := by
    intro ν μ θ hlo hhi hμ
    obtain ⟨_, hμ_pos, hμ_lt, _⟩ := sqrt_band_bounds hlo hhi hμ
    have hlt := abs_tanh_lt_one θ
    have hmt : |μ * Real.tanh θ| < 1 := by
      rw [abs_mul, abs_of_pos hμ_pos]; nlinarith [abs_nonneg (Real.tanh θ)]
    have hν0 : ν ≠ 0 := fun h ↦ by rw [h, abs_zero] at hlo; linarith
    rcases lt_or_gt_of_ne hν0 with h | h
    · have : ν < -1 := by linarith [abs_of_neg h]
      exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.mp hmt).1])
    · have : 1 < ν := by linarith [abs_of_pos h]
      exact mul_pos h (by linarith [(abs_lt.mp hmt).2])
  exact gxTwoSoliton_bianchi_symmetry hν10 hν20 h1mν1 h1mν2 hd1 hd2
    (fun h ↦ hda (by linear_combination h / 2)) (ne_of_lt ha1) (ne_of_lt ha2) (ne_of_lt ha12)
    (mul_pos (mul_pos (mul_pos_of_neg_of_neg ha2 ha1) (hsgn_fn hlo1 hhi1 hμ1))
      (hsgn_fn hlo2 hhi2 hμ2))

private lemma two_soliton_shift_tendsto {l : Filter ℝ} {T1 T2 : ℝ → ℝ}
    {μ1 ν1 μ2 ν2 c1 c2 : ℝ}
    (hT1 : Filter.Tendsto T1 l (nhds c1)) (hT2 : Filter.Tendsto T2 l (nhds c2))
    (hν10 : ν1 ≠ 0) (hden1 : ν1 - μ1 * c1 ≠ 0) (hdiff : ν2 - ν1 + μ2 * c2 - μ1 * c1 ≠ 0)
    (ha1 : ((ν1 + μ1 * c1) / 2) ^ 2 - 1 ≠ 0)
    (ha12 : gxTwoSolitonA12 μ1 ν1 c1 μ2 ν2 c2 ^ 2 - 1 ≠ 0) :
    ∃ L : ℝ, Filter.Tendsto (fun x ↦ gxTwoSolitonXOf μ1 ν1 (T1 x) μ2 ν2 (T2 x) x - x) l
      (nhds L) := by
  set A1 := (ν1 + μ1 * c1) / 2; set A12 := gxTwoSolitonA12 μ1 ν1 c1 μ2 ν2 c2
  have ha1_t : Filter.Tendsto (fun x ↦ (ν1 + μ1 * T1 x) / 2) l (nhds A1) :=
    (tendsto_const_nhds.add (hT1.const_mul μ1)).div_const 2
  have hdiff_t : Filter.Tendsto (fun x ↦ ν2 - ν1 + μ2 * T2 x - μ1 * T1 x) l
      (nhds (ν2 - ν1 + μ2 * c2 - μ1 * c1)) :=
    (tendsto_const_nhds.add (hT2.const_mul μ2)).sub (hT1.const_mul μ1)
  have ha12_t : Filter.Tendsto (fun x ↦ gxTwoSolitonA12 μ1 ν1 (T1 x) μ2 ν2 (T2 x)) l
      (nhds A12) := by
    rw [show (fun x ↦ gxTwoSolitonA12 μ1 ν1 (T1 x) μ2 ν2 (T2 x)) = fun x ↦
      (4 - (ν1 + μ1 * T1 x) * (ν2 + μ2 * T2 x)) / (2 * (ν2 - ν1 + μ2 * T2 x - μ1 * T1 x)) -
      (ν2 * (ν2 - μ2 * T2 x) * (4 - (ν1 + μ1 * T1 x) ^ 2)) /
        (2 * ν1 * (ν1 - μ1 * T1 x) * (ν2 - ν1 + μ2 * T2 x - μ1 * T1 x)) by
      ext x; rw [gxTwoSolitonA12_def]]
    dsimp [A12]; rw [gxTwoSolitonA12_def]
    exact Filter.Tendsto.sub
      ((tendsto_const_nhds.sub ((tendsto_const_nhds.add (hT1.const_mul μ1)).mul
        (tendsto_const_nhds.add (hT2.const_mul μ2)))).div (hdiff_t.const_mul 2)
        (mul_ne_zero (by norm_num) hdiff))
      ((((tendsto_const_nhds.sub (hT2.const_mul μ2)).const_mul ν2).mul
        (tendsto_const_nhds.sub ((tendsto_const_nhds.add (hT1.const_mul μ1)).pow 2))).div
        (((tendsto_const_nhds.sub (hT1.const_mul μ1)).const_mul (2 * ν1)).mul hdiff_t)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hν10) hden1) hdiff))
  have ha1p : A1 + 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (A1 - 1) * h)
  have ha1m : A1 - 1 ≠ 0 := fun h ↦ ha1 (by linear_combination (A1 + 1) * h)
  have ha12p : A12 + 1 ≠ 0 := fun h ↦ ha12 (by linear_combination (A12 - 1) * h)
  have ha12m : A12 - 1 ≠ 0 := fun h ↦ ha12 (by linear_combination (A12 + 1) * h)
  have hlog_t : Filter.Tendsto (fun x ↦ -(1 / 2) * Real.log
      |(((ν1 + μ1 * T1 x) / 2 + 1) * (gxTwoSolitonA12 μ1 ν1 (T1 x) μ2 ν2 (T2 x) + 1)) /
        (((ν1 + μ1 * T1 x) / 2 - 1) * (gxTwoSolitonA12 μ1 ν1 (T1 x) μ2 ν2 (T2 x) - 1))|) l
      (nhds (-(1 / 2) * Real.log |((A1 + 1) * (A12 + 1)) / ((A1 - 1) * (A12 - 1))|)) :=
    ((Real.continuousAt_log (abs_ne_zero.mpr (div_ne_zero (mul_ne_zero ha1p ha12p)
      (mul_ne_zero ha1m ha12m)))).tendsto.comp
      ((((ha1_t.add_const 1).mul (ha12_t.add_const 1)).div
        ((ha1_t.sub_const 1).mul (ha12_t.sub_const 1)) (mul_ne_zero ha1m ha12m)).abs)).const_mul
      (-(1 / 2))
  refine ⟨_, hlog_t.congr fun x ↦ ?_⟩
  rw [gxTwoSolitonXOf_def, gxTwoBtX_def]; ring

/-- Spatial asymptotics `x_{[12]}(x, t) → ±∞` as `x → ±∞` for the `tanh`–`tanh` 2-soliton. -/
theorem gxTwoSolitonTanhTanh_x_tendsto (u0 v0 θ10 θ20 t : ℝ) {ν1 μ1 ν2 μ2 : ℝ}
    (hlo1 : 1 < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hlo2 : 1 < |ν2|) (hhi2 : |ν2| < 2 / Real.sqrt 3) (hneg : ν1 * ν2 < 0)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2)) :
    Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t)
        Filter.atBot Filter.atBot := by
  obtain ⟨_, hμ1_pos, _, hν10, _, _⟩ := band_nu_props hlo1 hhi1 hμ1
  obtain ⟨_, hμ2_pos, _, _, _, _⟩ := band_nu_props hlo2 hhi2 hμ2
  obtain ⟨hθ1_top, hθ1_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ10 t hμ1_pos
  obtain ⟨hθ2_top, hθ2_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ20 t hμ2_pos
  obtain ⟨ha1p, _, hdap, hd1p, _, ha12p⟩ :=
    tanh_tanh_param_nondeg 1 1 hlo1 hhi1 hlo2 hhi2 hneg hμ1 hμ2 (by norm_num) (by norm_num)
  obtain ⟨ha1m, _, hdam, hd1m, _, ha12m⟩ :=
    tanh_tanh_param_nondeg (-1) (-1) hlo1 hhi1 hlo2 hhi2 hneg hμ1 hμ2 (by norm_num) (by norm_num)
  obtain ⟨L_top, hL_top⟩ := two_soliton_shift_tendsto
    (Real.tendsto_tanh_atTop.comp hθ1_top) (Real.tendsto_tanh_atTop.comp hθ2_top)
    hν10 hd1p (fun h ↦ hdap (by linear_combination h / 2)) (ne_of_lt ha1p) (ne_of_lt ha12p)
  obtain ⟨L_bot, hL_bot⟩ := two_soliton_shift_tendsto
    (Real.tendsto_tanh_atBot.comp hθ1_bot) (Real.tendsto_tanh_atBot.comp hθ2_bot)
    hν10 hd1m (fun h ↦ hdam (by linear_combination h / 2)) (ne_of_lt ha1m) (ne_of_lt ha12m)
  exact ⟨(Filter.tendsto_id.atTop_add hL_top).congr fun x ↦ by
      rw [gxTwoSolitonTanhTanhX_def]; dsimp only [id, Function.comp_apply]; ring,
    (Filter.tendsto_id.atBot_add hL_bot).congr fun x ↦ by
      rw [gxTwoSolitonTanhTanhX_def]; dsimp only [id, Function.comp_apply]; ring⟩

private lemma band_uv_order {ν1 μ1 ν2 μ2 : ℝ}
    (hlo2 : 1 < ν2) (h12 : ν2 < ν1) (hhi1 : ν1 < 2 / Real.sqrt 3)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2)) :
    let u1 := (ν1 + μ1) / 2; let v1 := (ν1 - μ1) / 2
    let u2 := (ν2 + μ2) / 2; let v2 := (ν2 - μ2) / 2
    0 < μ1 ∧ μ1 < μ2 ∧ μ2 < 1 ∧ 0 < v2 ∧ v2 < v1 ∧ v1 < u1 ∧ u1 < u2 ∧ u2 < 1 := by
  have hlo1' : 1 < |ν1| := by rw [abs_of_pos (by linarith)]; linarith
  have hhi1' : |ν1| < 2 / Real.sqrt 3 := by rw [abs_of_pos (by linarith)]; exact hhi1
  have hlo2' : 1 < |ν2| := by rw [abs_of_pos (by linarith)]; exact hlo2
  have hhi2' : |ν2| < 2 / Real.sqrt 3 := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨hv1, hv1u, hu1, _, _, huv1_eq, _, _⟩ := band_uv_params hlo1' hhi1' hμ1
  obtain ⟨hv2, hv2u, hu2, _, _, huv2_eq, _, _⟩ := band_uv_params hlo2' hhi2' hμ2
  obtain ⟨hμ1_sq, hμ1_pos, _, _⟩ := sqrt_band_bounds hlo1' hhi1' hμ1
  obtain ⟨hμ2_sq, hμ2_pos, hμ2_lt, _⟩ := sqrt_band_bounds hlo2' hhi2' hμ2
  rw [abs_of_pos (by linarith)] at hv1 hv1u hu1 huv1_eq
  rw [abs_of_pos (by linarith)] at hv2 hv2u hu2 huv2_eq
  have hμ12 : μ1 < μ2 := by
    have hmul : (μ2 - μ1) * (μ2 + μ1) = 3 * (ν1 - ν2) * (ν1 + ν2) := by
      linear_combination hμ2_sq - hμ1_sq
    have hpos_rhs : 0 < (μ2 - μ1) * (μ2 + μ1) := by
      rw [hmul]; exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    linarith [pos_of_mul_pos_left hpos_rhs (by linarith)]
  have hv21 : (ν2 - μ2) / 2 < (ν1 - μ1) / 2 := by linarith
  have hu12 : (ν1 + μ1) / 2 < (ν2 + μ2) / 2 := by
    set u1 := (ν1 + μ1) / 2; set v1 := (ν1 - μ1) / 2
    set u2 := (ν2 + μ2) / 2; set v2 := (ν2 - μ2) / 2
    have hdiff : (u2 - u1) * (u2 + u1 + v2) = (v1 - v2) * (u1 + v1 + v2) := by
      linear_combination huv2_eq - huv1_eq
    have hpos_rhs : 0 < (u2 - u1) * (u2 + u1 + v2) := by
      rw [hdiff]; exact mul_pos (by linarith) (by linarith)
    linarith [pos_of_mul_pos_left hpos_rhs (by linarith)]
  exact ⟨hμ1_pos, hμ12, hμ2_lt, hv2, hv21, hv1u, hu12, hu2⟩

private lemma corner_sign_tanh_coth {ν1 μ1 ν2 μ2 : ℝ}
    (hlo2 : 1 < ν2) (h12 : ν2 < ν1) (hhi1 : ν1 < 2 / Real.sqrt 3)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    {s1 s2 : ℝ} (hs1 : s1 = -1 ∨ s1 = 1) (hs2 : s2 = -1 ∨ s2 = 1) :
    (s2 = 1 → 0 < twoSolitonCornerM ν1 μ1 ν2 μ2 s1 s2 ∧
        0 < twoSolitonCornerP ν1 μ1 ν2 μ2 s1 s2) ∧
      (s2 = -1 → twoSolitonCornerM ν1 μ1 ν2 μ2 s1 s2 < 0 ∧
        twoSolitonCornerP ν1 μ1 ν2 μ2 s1 s2 < 0) := by
  have hlo1' : 1 < |ν1| := by rw [abs_of_pos (by linarith)]; linarith
  have hhi1' : |ν1| < 2 / Real.sqrt 3 := by rw [abs_of_pos (by linarith)]; exact hhi1
  have hlo2' : 1 < |ν2| := by rw [abs_of_pos (by linarith)]; exact hlo2
  have hhi2' : |ν2| < 2 / Real.sqrt 3 := by rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨_, _, _, _, huv1_diff, _, hu1_eq, hv1_eq⟩ := band_uv_params hlo1' hhi1' hμ1
  obtain ⟨_, _, _, _, huv2_diff, _, hu2_eq, hv2_eq⟩ := band_uv_params hlo2' hhi2' hμ2
  obtain ⟨_, _, _, hv2, hv21, hv1u, hu12, hu2⟩ := band_uv_order hlo2 h12 hhi1 hμ1 hμ2
  rw [abs_of_pos (by linarith)] at hu1_eq hv1_eq
  rw [abs_of_pos (by linarith)] at hu2_eq hv2_eq
  set u1 := (ν1 + μ1) / 2; set v1 := (ν1 - μ1) / 2
  set u2 := (ν2 + μ2) / 2; set v2 := (ν2 - μ2) / 2
  have hL1 : -(ν1 * (ν1 - μ1 * s1)) = 2 * (((ν1 + μ1 * s1) / 2) ^ 2 - 1) := by
    rw [show ν1 = u1 + v1 by ring, ← huv1_diff]; rcases hs1 with rfl | rfl
    · linear_combination -2 * hv1_eq
    · linear_combination -2 * hu1_eq
  have hL2 : -(ν2 * (ν2 - μ2 * s2)) = 2 * (((ν2 + μ2 * s2) / 2) ^ 2 - 1) := by
    rw [show ν2 = u2 + v2 by ring, ← huv2_diff]; rcases hs2 with rfl | rfl
    · linear_combination -2 * hv2_eq
    · linear_combination -2 * hu2_eq
  obtain ⟨hm, hp⟩ := corner_mp_factor ((ν1 + μ1 * s1) / 2) ((ν2 + μ2 * s2) / 2)
    (-(ν1 * (ν1 - μ1 * s1))) (-(ν2 * (ν2 - μ2 * s2))) hL1 hL2
  dsimp only [u1, v1, u2, v2] at hv2 hv21 hv1u hu12 hu2
  have ha1_bnd : (ν1 - μ1) / 2 ≤ (ν1 + μ1 * s1) / 2 ∧ (ν1 + μ1 * s1) / 2 ≤ (ν1 + μ1) / 2 := by
    rcases hs1 with rfl | rfl <;> constructor <;> linarith
  dsimp only [twoSolitonCornerM, twoSolitonCornerP]; rw [hm, hp]
  refine ⟨fun hs2p ↦ ?_, fun hs2n ↦ ?_⟩
  · subst hs2p; rw [show (ν2 + μ2 * 1) / 2 = (ν2 + μ2) / 2 by ring]
    exact ⟨mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith),
      mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)⟩
  · subst hs2n; rw [show (ν2 + μ2 * -1) / 2 = (ν2 - μ2) / 2 by ring]
    exact ⟨mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
        (by linarith),
      mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
        (by linarith)⟩

private lemma tanh_coth_param_pos (ν1 μ1 ν2 μ2 T1 T2 : ℝ)
    (hlo2 : 1 < ν2) (h12 : ν2 < ν1) (hhi1 : ν1 < 2 / Real.sqrt 3)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    (hT1 : |T1| ≤ 1) (hT2 : 1 ≤ T2 ∨ T2 ≤ -1) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ ((ν2 - μ2) / 2 < a1 ∧ a1 < (ν2 + μ2) / 2) ∧
      (a2 ≤ (ν2 - μ2) / 2 ∨ (ν2 + μ2) / 2 ≤ a2) ∧
      a2 - a1 ≠ 0 ∧ ν1 - μ1 * T1 ≠ 0 ∧ a12 ^ 2 - 1 < 0 := by
  have hlo1' : 1 < |ν1| := by rw [abs_of_pos (by linarith)]; linarith
  have hhi1' : |ν1| < 2 / Real.sqrt 3 := by rw [abs_of_pos (by linarith)]; exact hhi1
  obtain ⟨_, hμ1_pos, _, hsum1⟩ := sqrt_band_bounds hlo1' hhi1' hμ1
  obtain ⟨_, _, _, hv2, hv21, hv1u, hu12, hu2⟩ := band_uv_order hlo2 h12 hhi1 hμ1 hμ2
  have hμ2_pos : 0 < μ2 := by linarith
  have h1 := abs_le.mp hT1
  have ha1_abs : |(ν1 + μ1 * T1) / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_one (by norm_num)]
    calc |ν1 + μ1 * T1| ≤ |ν1| + μ1 * |T1| := by
          simpa [abs_mul, abs_of_pos hμ1_pos] using abs_add_le ν1 (μ1 * T1)
      _ ≤ |ν1| + μ1 := by nlinarith
      _ < 2 := hsum1
  have ha1_sq : ((ν1 + μ1 * T1) / 2) ^ 2 - 1 < 0 := by
    nlinarith [sq_abs ((ν1 + μ1 * T1) / 2), abs_nonneg ((ν1 + μ1 * T1) / 2)]
  have ha1_in : (ν2 - μ2) / 2 < (ν1 + μ1 * T1) / 2 ∧ (ν1 + μ1 * T1) / 2 < (ν2 + μ2) / 2 :=
    ⟨by nlinarith, by nlinarith⟩
  have ha2_out : (ν2 + μ2 * T2) / 2 ≤ (ν2 - μ2) / 2 ∨
      (ν2 + μ2) / 2 ≤ (ν2 + μ2 * T2) / 2 := by
    rcases hT2 with hge | hle
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  have hda : (ν2 + μ2 * T2) / 2 - (ν1 + μ1 * T1) / 2 ≠ 0 := by
    rcases ha2_out with h | h <;> linarith
  have hden1 : ν1 - μ1 * T1 ≠ 0 := by nlinarith [show μ1 < 1 by linarith]
  have hdiff : ν2 - ν1 + μ2 * T2 - μ1 * T1 ≠ 0 := fun h ↦ hda (by linear_combination h / 2)
  have hmm := corner_sign_tanh_coth hlo2 h12 hhi1 hμ1 hμ2 (Or.inl rfl) (Or.inl rfl)
  have hmp := corner_sign_tanh_coth hlo2 h12 hhi1 hμ1 hμ2 (Or.inl rfl) (Or.inr rfl)
  have hpm := corner_sign_tanh_coth hlo2 h12 hhi1 hμ1 hμ2 (Or.inr rfl) (Or.inl rfl)
  have hpp := corner_sign_tanh_coth hlo2 h12 hhi1 hμ1 hμ2 (Or.inr rfl) (Or.inr rfl)
  let fm := twoSolitonCornerM ν1 μ1 ν2 μ2
  let fp := twoSolitonCornerP ν1 μ1 ν2 μ2
  have hm_p1 : 0 < fm T1 1 := by
    rw [show fm T1 1 = ((1 - T1) / 2) * fm (-1) 1 + ((1 + T1) / 2) * fm 1 1 by
      dsimp [fm, twoSolitonCornerM]; ring]
    exact affine_pos_Icc hT1 (hmp.1 rfl).1 (hpp.1 rfl).1
  have hp_p1 : 0 < fp T1 1 := by
    rw [show fp T1 1 = ((1 - T1) / 2) * fp (-1) 1 + ((1 + T1) / 2) * fp 1 1 by
      dsimp [fp, twoSolitonCornerP]; ring]
    exact affine_pos_Icc hT1 (hmp.1 rfl).2 (hpp.1 rfl).2
  have hm_m1 : fm T1 (-1) < 0 := by
    have hneg : 0 < -fm T1 (-1) := by
      rw [show -fm T1 (-1) = ((1 - T1) / 2) * (-fm (-1) (-1)) +
          ((1 + T1) / 2) * (-fm 1 (-1)) by dsimp [fm, twoSolitonCornerM]; ring]
      exact affine_pos_Icc hT1 (neg_pos.mpr (hmm.2 rfl).1) (neg_pos.mpr (hpm.2 rfl).1)
    linarith
  have hp_m1 : fp T1 (-1) < 0 := by
    have hneg : 0 < -fp T1 (-1) := by
      rw [show -fp T1 (-1) = ((1 - T1) / 2) * (-fp (-1) (-1)) +
          ((1 + T1) / 2) * (-fp 1 (-1)) by dsimp [fp, twoSolitonCornerP]; ring]
      exact affine_pos_Icc hT1 (neg_pos.mpr (hmm.2 rfl).2) (neg_pos.mpr (hpm.2 rfl).2)
    linarith
  have hmp_prod : 0 < fm T1 T2 * fp T1 T2 := by
    have hm_ext : fm T1 T2 = fm T1 1 + ((T2 - 1) / 2) * (fm T1 1 - fm T1 (-1)) ∧
        fm T1 T2 = fm T1 (-1) - ((-1 - T2) / 2) * (fm T1 1 - fm T1 (-1)) :=
      ⟨by dsimp [fm, twoSolitonCornerM]; ring, by dsimp [fm, twoSolitonCornerM]; ring⟩
    have hp_ext : fp T1 T2 = fp T1 1 + ((T2 - 1) / 2) * (fp T1 1 - fp T1 (-1)) ∧
        fp T1 T2 = fp T1 (-1) - ((-1 - T2) / 2) * (fp T1 1 - fp T1 (-1)) :=
      ⟨by dsimp [fp, twoSolitonCornerP]; ring, by dsimp [fp, twoSolitonCornerP]; ring⟩
    rcases hT2 with hge | hle
    · have hm_pos : 0 < fm T1 T2 := by
        rw [hm_ext.1]; exact add_pos_of_pos_of_nonneg hm_p1 (mul_nonneg (by linarith) (by linarith))
      have hp_pos : 0 < fp T1 T2 := by
        rw [hp_ext.1]; exact add_pos_of_pos_of_nonneg hp_p1 (mul_nonneg (by linarith) (by linarith))
      exact mul_pos hm_pos hp_pos
    · have hm_neg : fm T1 T2 < 0 := by
        have hw : 0 ≤ ((-1 - T2) / 2) * (fm T1 1 - fm T1 (-1)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hm_ext.2]
      have hp_neg : fp T1 T2 < 0 := by
        have hw : 0 ≤ ((-1 - T2) / 2) * (fp T1 1 - fp T1 (-1)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith [hp_ext.2]
      exact mul_pos_of_neg_of_neg hm_neg hp_neg
  have hL1_ne : -(ν1 * (ν1 - μ1 * T1)) * ((ν2 + μ2 * T2) / 2 - (ν1 + μ1 * T1) / 2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by linarith) hden1)) hda
  have ha12_sq : gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2 ^ 2 - 1 < 0 := by
    rw [two_soliton_a12_sq_sub_one (by linarith) hden1 hdiff]
    exact div_neg_of_neg_of_pos
      (by rw [mul_assoc]; exact mul_neg_of_neg_of_pos ha1_sq hmp_prod)
      (sq_pos_of_ne_zero hL1_ne)
  exact ⟨ha1_sq, ha1_in, ha2_out, hda, hden1, ha12_sq⟩

private lemma tanh_coth_param_nondeg {ν1 μ1 ν2 μ2 : ℝ} (T1 T2 : ℝ)
    (hlo2 : 1 < |ν2|) (h12 : |ν2| < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hpos : 0 < ν1 * ν2)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    (hT1 : |T1| ≤ 1) (hT2 : 1 ≤ T2 ∨ T2 ≤ -1) :
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ ((ν2 - μ2) / 2 < a1 ∧ a1 < (ν2 + μ2) / 2) ∧
      (a2 ≤ (ν2 - μ2) / 2 ∨ (ν2 + μ2) / 2 ≤ a2) ∧
      a2 - a1 ≠ 0 ∧ ν1 - μ1 * T1 ≠ 0 ∧ a12 ^ 2 - 1 < 0 := by
  have hν10 : ν1 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  rcases lt_or_gt_of_ne hν10 with h1n | h1p
  · have h2n : ν2 < 0 := by nlinarith
    rw [abs_of_neg h2n] at hlo2 h12
    rw [abs_of_neg h1n] at h12 hhi1
    obtain ⟨ha1, ha1_in, ha2_out, hda, hd1, ha12⟩ :=
      tanh_coth_param_pos (-ν1) μ1 (-ν2) μ2 (-T1) (-T2) (by linarith) (by linarith)
        (by linarith) (by simpa [neg_sq] using hμ1) (by simpa [neg_sq] using hμ2)
        (by simpa [abs_neg] using hT1) (by
          rcases hT2 with h | h
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith))
    rw [show ((-ν1 + μ1 * -T1) / 2) ^ 2 - 1 = ((ν1 + μ1 * T1) / 2) ^ 2 - 1 by ring] at ha1
    rw [two_soliton_a12_neg, neg_sq] at ha12
    refine ⟨ha1, ⟨by linarith, by linarith⟩, ?_, fun h ↦ hda (by linear_combination -h),
      fun h ↦ hd1 (by linear_combination -h), ha12⟩
    rcases ha2_out with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · have h2p : 0 < ν2 := by nlinarith
    rw [abs_of_pos h2p] at hlo2 h12
    rw [abs_of_pos h1p] at h12 hhi1
    exact tanh_coth_param_pos ν1 μ1 ν2 μ2 T1 T2 hlo2 h12 hhi1 hμ1 hμ2 hT1 hT2

/-- Global nondegeneracy and nonsingularity of the `tanh`–`coth` 2-soliton (`\eqref{s11}`) on
`1 < |ν₂| < |ν₁| < 2 / √3`, `ν₁ ν₂ > 0`: for every `(x, t)` with `θ₂(x, t) ≠ 0`, `a₁² - 1 < 0`,
`a₁₂² - 1 < 0`, `a₂ - a₁ ≠ 0`, `ν₁ - μ₁ tanh θ₁ ≠ 0`, `a₁ ∈ ((ν₂ - μ₂)/2, (ν₂ + μ₂)/2)`,
and `a₂ ∉ [(ν₂ - μ₂)/2, (ν₂ + μ₂)/2]` (every denominator in `\eqref{s11}` is nonzero). -/
theorem gxTwoSolitonTanhCoth_nondeg (u0 v0 θ10 θ20 : ℝ) {ν1 μ1 ν2 μ2 : ℝ}
    (hlo2 : 1 < |ν2|) (h12 : |ν2| < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hpos : 0 < ν1 * ν2)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2))
    {x t : ℝ} (hθ2 : gxSolitonTheta u0 v0 μ2 θ20 x t ≠ 0) :
    let θ1 := gxSolitonTheta u0 v0 μ1 θ10 x t; let θ2 := gxSolitonTheta u0 v0 μ2 θ20 x t
    let T1 := Real.tanh θ1; let T2 := Real.coth θ2
    let a1 := (ν1 + μ1 * T1) / 2; let a2 := (ν2 + μ2 * T2) / 2
    let a12 := gxTwoSolitonA12 μ1 ν1 T1 μ2 ν2 T2
    a1 ^ 2 - 1 < 0 ∧ ((ν2 - μ2) / 2 < a1 ∧ a1 < (ν2 + μ2) / 2) ∧
      (a2 < (ν2 - μ2) / 2 ∨ (ν2 + μ2) / 2 < a2) ∧
      a2 - a1 ≠ 0 ∧ ν1 - μ1 * T1 ≠ 0 ∧ a12 ^ 2 - 1 < 0 := by
  have hT2_gt : 1 < Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t) ∨
      Real.coth (gxSolitonTheta u0 v0 μ2 θ20 x t) < -1 := by
    rcases lt_or_gt_of_ne hθ2 with h | h
    · exact Or.inr (Real.coth_lt_neg_one_of_neg h)
    · exact Or.inl (Real.one_lt_coth_of_pos h)
  obtain ⟨ha1, ha1_in, _, hda, hd1, ha12⟩ := tanh_coth_param_nondeg _ _ hlo2 h12 hhi1 hpos hμ1 hμ2
    (le_of_lt (abs_tanh_lt_one _))
    (by
      rcases hT2_gt with h | h
      · exact Or.inl (le_of_lt h)
      · exact Or.inr (le_of_lt h))
  have hμ2_pos : 0 < μ2 := (sqrt_band_bounds hlo2 (lt_trans h12 hhi1) hμ2).2.1
  refine ⟨ha1, ha1_in, ?_, hda, hd1, ha12⟩
  rcases hT2_gt with h | h
  · exact Or.inr (by nlinarith)
  · exact Or.inl (by nlinarith)

/-- Spatial asymptotics `x_{[12]}(x, t) → ±∞` as `x → ±∞` for the `tanh`–`coth` 2-soliton. -/
theorem gxTwoSolitonTanhCoth_x_tendsto (u0 v0 θ10 θ20 t : ℝ) {ν1 μ1 ν2 μ2 : ℝ}
    (hlo2 : 1 < |ν2|) (h12 : |ν2| < |ν1|) (hhi1 : |ν1| < 2 / Real.sqrt 3)
    (hpos : 0 < ν1 * ν2)
    (hμ1 : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) (hμ2 : μ2 = Real.sqrt (4 - 3 * ν2 ^ 2)) :
    Filter.Tendsto (fun x ↦ gxTwoSolitonTanhCothX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhCothX u0 v0 μ1 ν1 θ10 μ2 ν2 θ20 x t)
        Filter.atBot Filter.atBot := by
  obtain ⟨_, hμ1_pos, _, hν10, _, _⟩ := band_nu_props (lt_trans hlo2 h12) hhi1 hμ1
  obtain ⟨_, hμ2_pos, _, _, _, _⟩ := band_nu_props hlo2 (lt_trans h12 hhi1) hμ2
  obtain ⟨hθ1_top, hθ1_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ10 t hμ1_pos
  obtain ⟨hθ2_top, hθ2_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ20 t hμ2_pos
  obtain ⟨ha1p, _, _, hdap, hd1p, ha12p⟩ :=
    tanh_coth_param_nondeg 1 1 hlo2 h12 hhi1 hpos hμ1 hμ2 (by norm_num) (Or.inl (le_refl 1))
  obtain ⟨ha1m, _, _, hdam, hd1m, ha12m⟩ :=
    tanh_coth_param_nondeg (-1) (-1) hlo2 h12 hhi1 hpos hμ1 hμ2 (by norm_num)
      (Or.inr (le_refl (-1)))
  obtain ⟨L_top, hL_top⟩ := two_soliton_shift_tendsto
    (Real.tendsto_tanh_atTop.comp hθ1_top) (Real.tendsto_coth_atTop.comp hθ2_top)
    hν10 hd1p (fun h ↦ hdap (by linear_combination h / 2)) (ne_of_lt ha1p) (ne_of_lt ha12p)
  obtain ⟨L_bot, hL_bot⟩ := two_soliton_shift_tendsto
    (Real.tendsto_tanh_atBot.comp hθ1_bot) (Real.tendsto_coth_atBot.comp hθ2_bot)
    hν10 hd1m (fun h ↦ hdam (by linear_combination h / 2)) (ne_of_lt ha1m) (ne_of_lt ha12m)
  exact ⟨(Filter.tendsto_id.atTop_add hL_top).congr fun x ↦ by
      rw [gxTwoSolitonTanhCothX_def]; dsimp only [id, Function.comp_apply]; ring,
    (Filter.tendsto_id.atBot_add hL_bot).congr fun x ↦ by
      rw [gxTwoSolitonTanhCothX_def]; dsimp only [id, Function.comp_apply]; ring⟩

end TwoSolitonRegularity

/-! ### 4. Bell-shaped 1-soliton reduction (`ν₂ = -ν₁`, `θ₂₀ = θ₁₀`, Fig. 4) -/

noncomputable section BellSoliton

/-- **Bell-shaped 1-soliton reduction (`ν₂ = -ν₁`, `θ₂₀ = θ₁₀`, line 769 & Fig. 4)**:
under `1 < |ν₁| < 2 / √3` and `μ₁ = √(4 - 3 ν₁²)`, the `tanh`–`tanh` 2-soliton
`(u_{[12]}, v_{[12]})` reduces to an even `tanh² θ₁` (equivalently `cosh θ₁`) bell profile with
equal finite limits at `x → ±∞` and a strictly taller peak at the crest `θ₁ = 0`. -/
theorem bell_soliton_cosh_and_asymptotics (u0 v0 μ1 ν1 θ10 : ℝ)
    (hlo : 1 < |ν1|) (hhi : |ν1| < 2 / Real.sqrt 3) (hμ : μ1 = Real.sqrt (4 - 3 * ν1 ^ 2)) :
    let θ1 : ℝ → ℝ → ℝ := fun x t ↦ gxSolitonTheta u0 v0 μ1 θ10 x t
    let T : ℝ → ℝ → ℝ := fun x t ↦ Real.tanh (θ1 x t)
    let D : ℝ → ℝ := fun s ↦ Real.sqrt ((s * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * s * μ1 ^ 2)
    let uLim := -u0 * Real.sqrt (ν1 ^ 2 - 1) / |ν1|
    let vLim := -v0 * |ν1| / Real.sqrt (ν1 ^ 2 - 1)
    (∀ x t : ℝ,
      0 < (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 ∧
      T x t ^ 2 = 1 - (Real.cosh (θ1 x t) ^ 2)⁻¹ ∧
      gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t =
        u0 * (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) / D (T x t ^ 2) ∧
      gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t =
        ν1 ^ 2 * v0 * (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) / ((ν1 ^ 2 - 1) * D (T x t ^ 2))) ∧
    (∀ x1 x2 t : ℝ, θ1 x2 t = -θ1 x1 t →
      gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x2 t =
        gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x1 t ∧
      gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x2 t =
        gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x1 t) ∧
    (∀ t : ℝ,
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t)
        Filter.atTop (nhds uLim) ∧
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t)
        Filter.atBot (nhds uLim) ∧
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t)
        Filter.atTop (nhds vLim) ∧
      Filter.Tendsto (fun x ↦ gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t)
        Filter.atBot (nhds vLim)) ∧
    (∀ x0 t : ℝ, θ1 x0 t = 0 →
      (u0 ≠ 0 → |gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t| ≠ |uLim| ∧
        |uLim| < |gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t|) ∧
      (v0 ≠ 0 → |gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t| ≠ |vLim| ∧
        |vLim| < |gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t|)) := by
  obtain ⟨hμ_sq, hμ_pos, hμ_lt, hν0, hν_sq, h1mν⟩ := band_nu_props hlo hhi hμ
  have hsum := (sqrt_band_bounds hlo hhi hμ).2.2.2
  intro θ1 T D uLim vLim
  have hclosed : ∀ x t : ℝ,
      0 < (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 ∧
      T x t ^ 2 = 1 - (Real.cosh (θ1 x t) ^ 2)⁻¹ ∧
      gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t =
        u0 * (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) / D (T x t ^ 2) ∧
      gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x t =
        ν1 ^ 2 * v0 * (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) / ((ν1 ^ 2 - 1) * D (T x t ^ 2)) := by
    intro x t
    set S := μ1 * T x t
    have hT_lt := abs_tanh_lt_one (θ1 x t)
    have hS_lt : |S| < 1 := by
      rw [show S = μ1 * T x t by rfl, abs_mul, abs_of_pos hμ_pos]
      nlinarith [abs_nonneg (T x t)]
    have hνS_pos : 0 < ν1 * (ν1 - S) := by
      rcases lt_or_gt_of_ne hν0 with h | h
      · have : ν1 < -1 := by linarith [abs_of_neg h]
        exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.mp hS_lt).1])
      · have : 1 < ν1 := by linarith [abs_of_pos h]
        exact mul_pos h (by linarith [(abs_lt.mp hS_lt).2])
    have hden1 : ν1 - S ≠ 0 := fun h ↦ by rw [h, mul_zero] at hνS_pos; exact lt_irrefl 0 hνS_pos
    have hX_lt : |ν1 + S| < 2 := by
      calc |ν1 + S| ≤ |ν1| + μ1 * |T x t| := by
            simpa [S, abs_mul, abs_of_pos hμ_pos] using abs_add_le ν1 (μ1 * T x t)
        _ < 2 := by nlinarith
    have h4X_pos : 0 < 4 - (ν1 + S) ^ 2 := by
      nlinarith [sq_abs (ν1 + S), abs_nonneg (ν1 + S)]
    have hD_pos : 0 < (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 := by
      have hid : (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 =
          ((S - 1) ^ 2 + (ν1 ^ 2 - 1)) * ((S + 1) ^ 2 + (ν1 ^ 2 - 1)) := by dsimp [S]; ring
      rw [hid]; exact mul_pos (by nlinarith [sq_nonneg (S - 1)]) (by nlinarith [sq_nonneg (S + 1)])
    have ha12_id : gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) =
        (4 * S - (S + ν1) * (S ^ 2 + ν1 ^ 2)) / (2 * ν1 * (ν1 - S)) := by
      rw [gxTwoSolitonA12_def, show -ν1 - ν1 + μ1 * T x t - μ1 * T x t = -(2 * ν1) by ring]
      dsimp only [S] at hden1 ⊢
      field_simp [hν0, hden1]; ring
    have hc_prod : gxDarbouxC ((ν1 + S) / 2) *
        gxDarbouxC (gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t)) =
        ((4 - (ν1 + S) ^ 2) / (4 * (ν1 * (ν1 - S)))) * D (T x t ^ 2) := by
      have ha1_sq : 0 < 1 - ((ν1 + S) / 2) ^ 2 := by linear_combination h4X_pos / 4
      have h12_sq : 1 - gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 =
          (4 - (ν1 + S) ^ 2) * ((S ^ 2 + ν1 ^ 2) ^ 2 - 4 * S ^ 2) /
            (4 * ν1 ^ 2 * (ν1 - S) ^ 2) := by
        rw [ha12_id]
        dsimp only [S] at hden1 ⊢
        field_simp [hν0, hden1]; ring
      have ha12_sq_pos : 0 < 1 - gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 := by
        rw [h12_sq]
        have hD_S : (S ^ 2 + ν1 ^ 2) ^ 2 - 4 * S ^ 2 =
            (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 := by dsimp [S]; ring
        rw [hD_S]
        exact div_pos (mul_pos h4X_pos hD_pos)
          (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hν0)) (sq_pos_of_ne_zero hden1))
      rw [gxDarbouxC_def, gxDarbouxC_def, abs_of_neg (by linarith), abs_of_neg (by linarith),
        show -(((ν1 + S) / 2) ^ 2 - 1) = 1 - ((ν1 + S) / 2) ^ 2 by ring,
        show -(gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 - 1) =
          1 - gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 by ring,
        ← Real.sqrt_mul (le_of_lt ha1_sq)]
      have hmul : (1 - ((ν1 + S) / 2) ^ 2) *
          (1 - gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2) =
          ((4 - (ν1 + S) ^ 2) / (4 * (ν1 * (ν1 - S)))) ^ 2 *
            ((T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2) := by
        rw [h12_sq, show 1 - ((ν1 + S) / 2) ^ 2 = (4 - (ν1 + S) ^ 2) / 4 by ring]
        dsimp [S]; field_simp [ne_of_gt hνS_pos]
      rw [hmul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (le_of_lt (div_pos h4X_pos (by linarith)))]
    have hD_ne : D (T x t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
    have ha1_a12_add : (ν1 + S) / 2 + gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) =
        S * (4 - (ν1 + S) ^ 2) / (2 * ν1 * (ν1 - S)) := by
      rw [ha12_id]; dsimp only [S] at hden1 ⊢; field_simp [hν0, hden1]; ring
    have ha1_a12_mul : ((ν1 + S) / 2) * gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) + 1 =
        (4 - (ν1 + S) ^ 2) * (S ^ 2 + ν1 ^ 2) / (4 * ν1 * (ν1 - S)) := by
      rw [ha12_id]; dsimp only [S] at hden1 ⊢; field_simp [hν0, hden1]; ring
    have hu_num : u0 * (((ν1 + S) / 2) * gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) + 1) +
        2 * u0 * (((ν1 + S) / 2) ^ 2 - 1) / (ν1 * (ν1 - S)) =
        u0 * (4 - (ν1 + S) ^ 2) * (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) /
          (4 * (ν1 * (ν1 - S))) := by
      rw [ha1_a12_mul]; dsimp only [S] at hden1 ⊢; field_simp [hν0, hden1]; ring
    have hD_sq : D (T x t ^ 2) ^ 2 =
        (T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * T x t ^ 2 * μ1 ^ 2 := by
      dsimp [D]; exact Real.sq_sqrt hD_pos.le
    have hc_div_a12 : gxDarbouxC ((ν1 + S) / 2) *
        gxDarbouxC (gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t)) /
        (gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 - 1) =
        -(ν1 * (ν1 - S)) / D (T x t ^ 2) := by
      have ha12_sq : gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 - 1 =
          -((4 - (ν1 + S) ^ 2) * D (T x t ^ 2) ^ 2 / (4 * ν1 ^ 2 * (ν1 - S) ^ 2)) := by
        rw [ha12_id, hD_sq]; dsimp only [S] at hden1 ⊢; field_simp [hν0, hden1]; ring
      rw [hc_prod, ha12_sq]
      dsimp only [S] at hden1 h4X_pos ⊢
      field_simp [hν0, hden1, h4X_pos.ne', hD_ne]
    refine ⟨hD_pos, ?_, ?_, ?_⟩
    · rw [show T x t = Real.tanh (θ1 x t) by rfl, Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [(Real.cosh_pos (θ1 x t)).ne']
      linarith [Real.cosh_sq_sub_sinh_sq (θ1 x t)]
    · rw [gxTwoSolitonTanhTanhU_def, gxTwoSolitonUOf_def]; dsimp only
      rw [show Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) = T x t from rfl,
        show μ1 * T x t = S from rfl, hu_num, hc_prod]
      dsimp only [S] at hden1 h4X_pos ⊢
      field_simp [hν0, hden1, h4X_pos.ne', hD_ne]
    · rw [gxTwoSolitonTanhTanhV_def, gxTwoSolitonVOf_def]; dsimp only
      rw [show Real.tanh (gxSolitonTheta u0 v0 μ1 θ10 x t) = T x t from rfl,
        show (-ν1 + μ1 * T x t) / 2 - (ν1 + μ1 * T x t) / 2 = -ν1 by ring,
        neg_sq, show μ1 * T x t = S from rfl]
      have hv_fac : ∀ X Z W : ℝ, X / (Z * W) = (X / W) / Z := fun _ _ _ ↦ by ring
      simp_rw [hv_fac _ _ (gxTwoSolitonA12 μ1 ν1 (T x t) μ1 (-ν1) (T x t) ^ 2 - 1)]
      rw [hc_div_a12, ha1_a12_mul, ha1_a12_add,
        show ((ν1 + S) / 2) ^ 2 - 1 = -((4 - (ν1 + S) ^ 2) / 4) by ring]
      dsimp only [S] at hden1 h4X_pos ⊢
      field_simp [hν0, hden1, h1mν, h4X_pos.ne', hD_ne]; ring
  refine ⟨hclosed, ?_, ?_, ?_⟩
  · intro x1 x2 t hsym
    have hT2 : T x2 t ^ 2 = T x1 t ^ 2 := by
      change Real.tanh (θ1 x2 t) ^ 2 = Real.tanh (θ1 x1 t) ^ 2
      rw [hsym, Real.tanh_neg, neg_sq]
    obtain ⟨_, _, hu1, hv1⟩ := hclosed x1 t
    obtain ⟨_, _, hu2, hv2⟩ := hclosed x2 t
    exact ⟨by rw [hu2, hu1, hT2], by rw [hv2, hv1, hT2]⟩
  · intro t
    obtain ⟨hθ_top, hθ_bot⟩ := gxSolitonTheta_tendsto u0 v0 θ10 t hμ_pos
    have hT2_top : Filter.Tendsto (fun x ↦ T x t ^ 2) Filter.atTop (nhds 1) := by
      simpa using (Real.tendsto_tanh_atTop.comp hθ_top).pow 2
    have hT2_bot : Filter.Tendsto (fun x ↦ T x t ^ 2) Filter.atBot (nhds 1) := by
      simpa using (Real.tendsto_tanh_atBot.comp hθ_bot).pow 2
    have hD_lim : D 1 = 2 * |ν1| * Real.sqrt (ν1 ^ 2 - 1) := by
      dsimp [D]
      have hid : (1 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * 1 * μ1 ^ 2 = 4 * ν1 ^ 2 * (ν1 ^ 2 - 1) := by
        rw [hμ_sq]; ring
      rw [hid, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq_eq_abs]
    have hD_tend : ∀ {l : Filter ℝ}, Filter.Tendsto (fun x ↦ T x t ^ 2) l (nhds 1) →
        Filter.Tendsto (fun x ↦ D (T x t ^ 2)) l (nhds (2 * |ν1| * Real.sqrt (ν1 ^ 2 - 1))) := by
      intro l hT2
      rw [← hD_lim]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp
        (((hT2.mul_const _).add_const _).pow 2 |>.sub ((hT2.const_mul 4).mul_const _))
    have hnum_tend : ∀ {l : Filter ℝ}, Filter.Tendsto (fun x ↦ T x t ^ 2) l (nhds 1) →
        Filter.Tendsto (fun x ↦ T x t ^ 2 * μ1 ^ 2 + ν1 ^ 2 - 2) l (nhds (-2 * (ν1 ^ 2 - 1))) := by
      intro l hT2
      convert ((hT2.mul_const (μ1 ^ 2)).add_const (ν1 ^ 2)).sub_const 2 using 2
      rw [one_mul, hμ_sq]; ring
    have hD_ne1 : 2 * |ν1| * Real.sqrt (ν1 ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (abs_ne_zero.mpr hν0))
        (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
    have hsq_pos : Real.sqrt (ν1 ^ 2 - 1) ^ 2 = ν1 ^ 2 - 1 := Real.sq_sqrt (by linarith)
    have hu_lim_eq : u0 * (-2 * (ν1 ^ 2 - 1)) / (2 * |ν1| * Real.sqrt (ν1 ^ 2 - 1)) = uLim := by
      dsimp [uLim]
      rw [div_eq_div_iff hD_ne1 (abs_ne_zero.mpr hν0)]
      linear_combination 2 * u0 * |ν1| * hsq_pos
    have hv_lim_eq : ν1 ^ 2 * v0 * (-2 * (ν1 ^ 2 - 1)) /
        ((ν1 ^ 2 - 1) * (2 * |ν1| * Real.sqrt (ν1 ^ 2 - 1))) = vLim := by
      dsimp [vLim]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) hD_ne1)
        (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))]
      linear_combination 2 * v0 * (ν1 ^ 2 - 1) * Real.sqrt (ν1 ^ 2 - 1) * sq_abs ν1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hu_lim_eq]
      exact (((hnum_tend hT2_top).const_mul u0).div (hD_tend hT2_top) hD_ne1).congr fun x ↦
        (hclosed x t).2.2.1.symm
    · rw [← hu_lim_eq]
      exact (((hnum_tend hT2_bot).const_mul u0).div (hD_tend hT2_bot) hD_ne1).congr fun x ↦
        (hclosed x t).2.2.1.symm
    · rw [← hv_lim_eq]
      exact (((hnum_tend hT2_top).const_mul (ν1 ^ 2 * v0)).div
        ((hD_tend hT2_top).const_mul (ν1 ^ 2 - 1))
        (mul_ne_zero (by linarith) hD_ne1)).congr fun x ↦ (hclosed x t).2.2.2.symm
    · rw [← hv_lim_eq]
      exact (((hnum_tend hT2_bot).const_mul (ν1 ^ 2 * v0)).div
        ((hD_tend hT2_bot).const_mul (ν1 ^ 2 - 1))
        (mul_ne_zero (by linarith) hD_ne1)).congr fun x ↦ (hclosed x t).2.2.2.symm
  · intro x0 t hθ0
    obtain ⟨_, _, hu0_eq, hv0_eq⟩ := hclosed x0 t
    have hT0 : T x0 t = 0 := by change Real.tanh (θ1 x0 t) = 0; rw [hθ0, Real.tanh_zero]
    have hD0 : D (T x0 t ^ 2) = ν1 ^ 2 := by
      dsimp [D]
      rw [hT0, show ((0 : ℝ) ^ 2 * μ1 ^ 2 + ν1 ^ 2) ^ 2 - 4 * (0 : ℝ) ^ 2 * μ1 ^ 2 =
          (ν1 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ν1)]
    have hu_crest : gxTwoSolitonTanhTanhU u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t =
        u0 * (ν1 ^ 2 - 2) / ν1 ^ 2 := by
      rw [hu0_eq, hD0, hT0]; ring
    have hv_crest : gxTwoSolitonTanhTanhV u0 v0 μ1 ν1 θ10 μ1 (-ν1) θ10 x0 t =
        v0 * (ν1 ^ 2 - 2) / (ν1 ^ 2 - 1) := by
      rw [hv0_eq, hD0, hT0]; field_simp [hν0, show ν1 ^ 2 - 1 ≠ 0 by linarith]; ring
    have hsq_u : (uLim ^ 2 < (u0 * (ν1 ^ 2 - 2) / ν1 ^ 2) ^ 2) ↔ u0 ≠ 0 := by
      dsimp [uLim]
      rw [div_pow, div_pow, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by linarith), sq_abs]
      have hdiff : u0 ^ 2 * (ν1 ^ 2 - 2) ^ 2 / (ν1 ^ 2) ^ 2 -
          u0 ^ 2 * (ν1 ^ 2 - 1) / ν1 ^ 2 = u0 ^ 2 * μ1 ^ 2 / ν1 ^ 4 := by
        rw [hμ_sq]; field_simp [hν0]; ring
      constructor <;> intro h
      · intro hu; subst hu; simp at h
      · have : 0 < u0 ^ 2 * μ1 ^ 2 / ν1 ^ 4 :=
          div_pos (mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_ne_zero hμ_pos.ne')) (by positivity)
        linarith
    have hsq_v : (vLim ^ 2 < (v0 * (ν1 ^ 2 - 2) / (ν1 ^ 2 - 1)) ^ 2) ↔ v0 ≠ 0 := by
      dsimp [vLim]
      rw [div_pow, div_pow, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by linarith), sq_abs]
      have hdiff : v0 ^ 2 * (ν1 ^ 2 - 2) ^ 2 / (ν1 ^ 2 - 1) ^ 2 -
          v0 ^ 2 * ν1 ^ 2 / (ν1 ^ 2 - 1) = v0 ^ 2 * μ1 ^ 2 / (ν1 ^ 2 - 1) ^ 2 := by
        rw [hμ_sq]; field_simp [show ν1 ^ 2 - 1 ≠ 0 by linarith]; ring
      constructor <;> intro h
      · intro hv; subst hv; simp at h
      · have : 0 < v0 ^ 2 * μ1 ^ 2 / (ν1 ^ 2 - 1) ^ 2 :=
          div_pos (mul_pos (sq_pos_of_ne_zero h) (sq_pos_of_ne_zero hμ_pos.ne')) (by positivity)
        linarith
    refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
    · have hlt := sq_lt_sq.mp (hsq_u.mpr hu)
      rw [hu_crest]; exact ⟨ne_of_gt hlt, hlt⟩
    · have hlt := sq_lt_sq.mp (hsq_v.mpr hv)
      rw [hv_crest]; exact ⟨ne_of_gt hlt, hlt⟩

end BellSoliton

end Papers.arxiv_2301_02495
