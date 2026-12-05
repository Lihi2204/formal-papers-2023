module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_08210.Equilibria
public import Papers.arxiv_2305_08210.GlobalWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Exponential Stability of the Disease-Free Equilibrium (`arXiv:2305.08210`)

Sufficient contracting conditions, sharp AM-GM subthreshold threshold, absorbing-slab and
weighted linear Lyapunov decay, and unconditional global exponential stability and attractivity
of the disease-free equilibrium for the autonomous HBV model in Abdallah Alsammani,
*Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus Transmission Models*
(`arXiv:2305.08210v1`, `Main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.DfeGlobalCond`, `EquilibriumGlobalCond`,
  `CorrectedContractingCond`, `PaperEndemicCond`: the paper's sufficient condition predicates
  and the sharpened contracting condition with the restored factor `2`.
- `Papers.arxiv_2305_08210.HBV.am_gm_reprod_star`, `exp_neg_decay_from_two_regimes`,
  `autoSol_coord_zero_le_add_of_tail`: reusable AM-GM threshold, two-regime decay, and
  absorbing-slab bounds.
- `Papers.arxiv_2305_08210.HBV.reprod_lt_one_of_dfeGlobalCond`,
  `exists_dfeGlobalCond_witness`: sharp AM-GM implication from `DfeGlobalCond` to `R₀ < 1`
  and joint parameter satisfiability witness.
- `Papers.arxiv_2305_08210.HBV.globalExpStability_dfe_of_subthreshold_star`,
  `globalExpAttractivity_dfe_of_subthreshold_star`,
  `globalExpStability_dfe_of_dfeGlobalCond`,
  `globalExpAttractivity_dfe_of_dfeGlobalCond`: global exponential stability and attractivity
  of the disease-free equilibrium on `ODE.nonnegOrthant (Fin 3)`.
- `Papers.arxiv_2305_08210.HBV.equilibriumGlobalCond_implies_reprod_lt_one`,
  `globalExpStability_of_equilibriumGlobalCond`: proof that `EquilibriumGlobalCond` forces
  `R₀ < 1` and global exponential stability at `u_bar = dfe P`.

## Source correspondence

- `\label{lem1}`, `\label{cond}` (`Main.tex`, lines 280–290): `HBV.EquilibriumGlobalCond`,
  `HBV.equilibriumGlobalCond_implies_reprod_lt_one`,
  `HBV.globalExpStability_of_equilibriumGlobalCond`, `HBV.CorrectedContractingCond`.
- `\label{cond-2}` (`Main.tex`, Section 3.4 Theorem): `HBV.DfeGlobalCond`,
  `HBV.dfeGlobalCond_iff_equilibriumGlobalCond_dfe`, `HBV.reprod_lt_one_of_dfeGlobalCond`,
  `HBV.globalExpStability_dfe_of_dfeGlobalCond`,
  `HBV.globalExpAttractivity_dfe_of_dfeGlobalCond`.
- `\label{condend}` (`Main.tex`, lines 420–422): `HBV.PaperEndemicCond`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped RealInnerProductSpace Topology

namespace HBV

/-! ## 1. Sufficient Condition Predicates -/

/-- The paper's sufficient condition (`cond-2`) for exponential stability at the disease-free
equilibrium. -/
def DfeGlobalCond (P : AutoParams) : Prop :=
  P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ ∧
  P.effBeta * (P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
  P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃

/-- Defining equality for `HBV.DfeGlobalCond`. -/
theorem dfeGlobalCond_def (P : AutoParams) :
    DfeGlobalCond P =
      (P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ ∧
      P.effBeta * (P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃) := by rfl

/-- Characterization of `HBV.DfeGlobalCond`. -/
@[grind =]
theorem dfeGlobalCond_iff {P : AutoParams} :
    DfeGlobalCond P ↔
      P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ ∧
      P.effBeta * (P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃ := by rfl

/-- The paper's equilibrium contracting condition (`cond`) relative to a reference state
`u_bar`. -/
def EquilibriumGlobalCond (P : AutoParams) (u_bar : State) : Prop :=
  P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
  P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
  P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃

/-- Defining equality for `HBV.EquilibriumGlobalCond`. -/
theorem equilibriumGlobalCond_def (P : AutoParams) (u_bar : State) :
    EquilibriumGlobalCond P u_bar =
      (P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
      P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃) := by rfl

/-- Characterization of `HBV.EquilibriumGlobalCond`. -/
@[grind =]
theorem equilibriumGlobalCond_iff {P : AutoParams} {u_bar : State} :
    EquilibriumGlobalCond P u_bar ↔
      P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
      P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃ := by rfl

/-- At the disease-free equilibrium `mkState (P.Λ / P.μ₁) 0 0`, `HBV.DfeGlobalCond P` is
equivalent to `HBV.EquilibriumGlobalCond P (mkState (P.Λ / P.μ₁) 0 0)`. -/
theorem dfeGlobalCond_iff_equilibriumGlobalCond_dfe (P : AutoParams) :
    DfeGlobalCond P ↔ EquilibriumGlobalCond P (mkState (P.Λ / P.μ₁) 0 0) := by
  rw [dfeGlobalCond_iff, equilibriumGlobalCond_iff, mkState_two]
  simp only [mul_zero, add_zero, zero_add]

/-- The sharpened quadratic-Lyapunov contracting condition restoring the factor `2` in the third
inequality (`2 * (P.effBeta * (P.Λ / P.muStar))`) needed for direct `1/2 * ‖u - u_bar‖^2`
dissipation. -/
def CorrectedContractingCond (P : AutoParams) (u_bar : State) : Prop :=
  P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
  P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
  P.effProd + 2 * (P.effBeta * (P.Λ / P.muStar)) < 2 * P.μ₃

/-- Defining equality for `HBV.CorrectedContractingCond`. -/
theorem correctedContractingCond_def (P : AutoParams) (u_bar : State) :
    CorrectedContractingCond P u_bar =
      (P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
      P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + 2 * (P.effBeta * (P.Λ / P.muStar)) < 2 * P.μ₃) := by rfl

/-- Characterization of `HBV.CorrectedContractingCond`. -/
@[grind =]
theorem correctedContractingCond_iff {P : AutoParams} {u_bar : State} :
    CorrectedContractingCond P u_bar ↔
      P.effBeta * (P.Λ / P.muStar) + P.q < 2 * P.μ₁ + P.effBeta * u_bar 2 ∧
      P.effBeta * (u_bar 2 + P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q ∧
      P.effProd + 2 * (P.effBeta * (P.Λ / P.muStar)) < 2 * P.μ₃ := by rfl

/-- `HBV.CorrectedContractingCond P u_bar` is strictly stronger than
`HBV.EquilibriumGlobalCond P u_bar`. -/
theorem correctedContractingCond_implies_equilibriumGlobalCond {P : AutoParams} {u_bar : State}
    (h : CorrectedContractingCond P u_bar) : EquilibriumGlobalCond P u_bar := by
  rw [correctedContractingCond_iff] at h
  rw [equilibriumGlobalCond_iff]
  have hpos : 0 < P.effBeta * (P.Λ / P.muStar) :=
    mul_pos P.effBeta_pos (div_pos P.hΛ P.muStar_pos)
  exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩

/-- The paper's printed endemic-equilibrium global stability condition (`condend`), using
`(1 - P.ε)` without `P.p` in the first two inequalities and `P.effProd` in the third. -/
def PaperEndemicCond (P : AutoParams) : Prop :=
  (P.effBeta * P.Λ * P.μ₂ * P.μ₃ / P.muStar + P.q * P.μ₂ * P.μ₃ + P.p * P.μ₁ * P.μ₃ <
    P.μ₁ * P.μ₂ * P.μ₃ + (1 - P.ε) * P.effBeta * P.Λ * P.q) ∧
  (P.effBeta * (1 - P.ε) * P.Λ * P.q / P.μ₃ + P.effBeta * P.Λ / P.muStar <
    2 * P.μ₂ ^ 2 + P.μ₁ * P.μ₂ + P.p * P.μ₁ + P.q) ∧
  (P.effProd + P.effBeta * P.Λ / P.muStar < 2 * P.μ₃)

/-- Defining equality for `HBV.PaperEndemicCond`. -/
theorem paperEndemicCond_def (P : AutoParams) :
    PaperEndemicCond P =
      ((P.effBeta * P.Λ * P.μ₂ * P.μ₃ / P.muStar + P.q * P.μ₂ * P.μ₃ + P.p * P.μ₁ * P.μ₃ <
        P.μ₁ * P.μ₂ * P.μ₃ + (1 - P.ε) * P.effBeta * P.Λ * P.q) ∧
      (P.effBeta * (1 - P.ε) * P.Λ * P.q / P.μ₃ + P.effBeta * P.Λ / P.muStar <
        2 * P.μ₂ ^ 2 + P.μ₁ * P.μ₂ + P.p * P.μ₁ + P.q) ∧
      (P.effProd + P.effBeta * P.Λ / P.muStar < 2 * P.μ₃)) := by rfl

/-- Characterization of `HBV.PaperEndemicCond`. -/
@[grind =]
theorem paperEndemicCond_iff {P : AutoParams} :
    PaperEndemicCond P ↔
      (P.effBeta * P.Λ * P.μ₂ * P.μ₃ / P.muStar + P.q * P.μ₂ * P.μ₃ + P.p * P.μ₁ * P.μ₃ <
        P.μ₁ * P.μ₂ * P.μ₃ + (1 - P.ε) * P.effBeta * P.Λ * P.q) ∧
      (P.effBeta * (1 - P.ε) * P.Λ * P.q / P.μ₃ + P.effBeta * P.Λ / P.muStar <
        2 * P.μ₂ ^ 2 + P.μ₁ * P.μ₂ + P.p * P.μ₁ + P.q) ∧
      (P.effProd + P.effBeta * P.Λ / P.muStar < 2 * P.μ₃) := by rfl

/-! ## 2. Sharp Threshold, Two-Regime Decay, and Absorbing-Slab Bounds -/

/-- AM-GM threshold implication: the infected and viral contracting bounds imply both
`P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃` and `R₀ < 1`. -/
theorem am_gm_reprod_star {P : AutoParams}
    (h2 : P.effBeta * (P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q)
    (h3 : P.effProd + P.effBeta * (P.Λ / P.muStar) < 2 * P.μ₃) :
    P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ ∧
      P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) < 1 := by
  let A : ℝ := P.effBeta * (P.Λ / P.muStar)
  let c : ℝ := P.effProd
  have hA : 0 < A := mul_pos P.effBeta_pos (div_pos P.hΛ P.muStar_pos)
  have hc : 0 < c := P.effProd_pos
  have hq : 0 < P.q := P.hq
  have hsum2 : A + c < 2 * (P.μ₂ + P.q) := by dsimp [A, c]; linarith
  have hsum3 : A + c < 2 * P.μ₃ := by dsimp [A, c]; linarith
  have hsq : (A + c) ^ 2 < 4 * ((P.μ₂ + P.q) * P.μ₃) := by
    have hmul : (A + c) * (A + c) < (2 * (P.μ₂ + P.q)) * (2 * P.μ₃) :=
      mul_lt_mul'' hsum2 hsum3 (by positivity) (by positivity)
    linarith [show (A + c) ^ 2 = (A + c) * (A + c) by ring]
  have ham : 4 * (A * c) ≤ (A + c) ^ 2 := by nlinarith [sq_nonneg (A - c)]
  have hstar : P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ := by
    change A * c < (P.μ₂ + P.q) * P.μ₃; linarith
  have hle_mu : P.Λ / P.μ₁ ≤ P.Λ / P.muStar :=
    div_le_div_of_nonneg_left P.hΛ.le P.muStar_pos P.muStar_le_mu₁
  have hnum_le :
      P.effBeta * (P.Λ / P.μ₁) * P.effProd ≤ P.effBeta * (P.Λ / P.muStar) * P.effProd :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_mu P.effBeta_pos.le) P.effProd_pos.le
  have hden : 0 < (P.μ₂ + P.q) * P.μ₃ := mul_pos (add_pos P.hμ₂ P.hq) P.hμ₃
  exact ⟨hstar, (div_lt_one hden).mpr (hnum_le.trans_lt hstar)⟩

/-- Two-regime right-derivative exponential decay comparison: a nonnegative continuous function
growing at rate at most `κ_R` on `[t₀, ∞)` and decaying at rate `γ > 0` on `[t₀ + T_R, ∞)`
satisfies `V t ≤ exp ((κ_R + γ) * T_R) * V t₀ * exp (-γ * (t - t₀))` for all `t ≥ t₀`. -/
theorem exp_neg_decay_from_two_regimes {V V' : ℝ → ℝ} {t₀ T_R γ κ_R : ℝ}
    (hT : 0 ≤ T_R) (hγ : 0 < γ) (hκ : 0 ≤ κ_R) (hV_nn : ∀ t ≥ t₀, 0 ≤ V t)
    (hV_cont : ContinuousOn V (Ici t₀))
    (hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s)
    (h_trans : ∀ s ∈ Ici t₀, V' s ≤ κ_R * V s)
    (h_tail : ∀ s ∈ Ici (t₀ + T_R), V' s ≤ -γ * V s) {t : ℝ} (ht : t₀ ≤ t) :
    V t ≤ Real.exp ((κ_R + γ) * T_R) * V t₀ * Real.exp (-γ * (t - t₀)) := by
  have hV_trans : ∀ s ≥ t₀, V s ≤ V t₀ * Real.exp (κ_R * (s - t₀)) := fun s hs ↦ by
    have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -κ_R) hV_cont hVd
      (fun r hr ↦ by linarith [h_trans r hr]) hs
    simpa only [neg_neg] using h
  rcases le_or_gt t (t₀ + T_R) with hle | hgt
  · have h1 : V t ≤ V t₀ * Real.exp (κ_R * T_R) := (hV_trans t ht).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hκ)) (hV_nn t₀ le_rfl)
    have hexp : 1 ≤ Real.exp (γ * T_R) * Real.exp (-γ * (t - t₀)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    calc V t ≤ V t₀ * Real.exp (κ_R * T_R) := h1
      _ = (V t₀ * Real.exp (κ_R * T_R)) * 1 := (mul_one _).symm
      _ ≤ (V t₀ * Real.exp (κ_R * T_R)) * (Real.exp (γ * T_R) * Real.exp (-γ * (t - t₀))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (hV_nn t₀ le_rfl) (Real.exp_pos _).le)
      _ = Real.exp ((κ_R + γ) * T_R) * V t₀ * Real.exp (-γ * (t - t₀)) := by
          calc (V t₀ * Real.exp (κ_R * T_R)) * (Real.exp (γ * T_R) * Real.exp (-γ * (t - t₀)))
              = (Real.exp (κ_R * T_R) * Real.exp (γ * T_R)) * V t₀ *
                  Real.exp (-γ * (t - t₀)) := by ring
            _ = Real.exp ((κ_R + γ) * T_R) * V t₀ * Real.exp (-γ * (t - t₀)) := by
                  rw [← Real.exp_add, show κ_R * T_R + γ * T_R = (κ_R + γ) * T_R by ring]
  · have htail_sol := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := t₀ + T_R) (lam := γ)
      (hV_cont.mono (fun _ hs ↦ (le_add_of_nonneg_right hT).trans hs))
      (fun r hr ↦ hVd r ((le_add_of_nonneg_right hT).trans hr)) h_tail hgt.le
    have hTR := hV_trans (t₀ + T_R) (le_add_of_nonneg_right hT)
    rw [add_sub_cancel_left] at hTR
    calc V t ≤ V (t₀ + T_R) * Real.exp (-γ * (t - (t₀ + T_R))) := htail_sol
      _ ≤ (V t₀ * Real.exp (κ_R * T_R)) * Real.exp (-γ * (t - (t₀ + T_R))) :=
          mul_le_mul_of_nonneg_right hTR (Real.exp_pos _).le
      _ = Real.exp ((κ_R + γ) * T_R) * V t₀ * Real.exp (-γ * (t - t₀)) := by
          rw [show Real.exp ((κ_R + γ) * T_R) * V t₀ * Real.exp (-γ * (t - t₀)) =
              V t₀ * (Real.exp ((κ_R + γ) * T_R) * Real.exp (-γ * (t - t₀))) by ring,
            mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring

/-- Absorbing-slab bound on the uninfected-cell coordinate `x(s)` after the logarithmic
transient time `(1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))`. -/
theorem autoSol_coord_zero_le_add_of_tail {P : AutoParams} {R δ t₀ s : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hnorm : ‖u₀‖ ≤ R)
    (hs : t₀ + (1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ))) ≤ s) :
    autoSol P t₀ u₀ s 0 ≤ P.Λ / P.muStar + δ := by
  let T_R : ℝ := (1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))
  have hT_nn : 0 ≤ T_R := mul_nonneg (div_nonneg zero_le_one P.muStar_pos.le) (le_max_left _ _)
  have hs_ge : t₀ ≤ s := (le_add_of_nonneg_right hT_nn).trans hs
  have hsum := autoSol_sum_exp_le P hu₀ hs_ge
  have h1 : 0 ≤ autoSol P t₀ u₀ s 1 :=
    (mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hs_ge).1).2.1
  have hu0_sum : u₀ 0 + u₀ 1 ≤ 2 * R := by
    have h0 : u₀ 0 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 0).trans hnorm)
    have h1' : u₀ 1 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 1).trans hnorm)
    linarith
  have h_exp : Real.exp (-P.muStar * (s - t₀)) ≤ δ / (2 * R) := by
    have hlog : Real.log (max 1 (2 * R / δ)) ≤ P.muStar * (s - t₀) := by
      have hmuT : P.muStar * T_R = max 0 (Real.log (max 1 (2 * R / δ))) := by
        dsimp only [T_R]; field_simp [P.muStar_pos.ne']
      have hle1 : Real.log (max 1 (2 * R / δ)) ≤ P.muStar * T_R := by
        rw [hmuT]; exact le_max_right _ _
      have hle2 : P.muStar * T_R ≤ P.muStar * (s - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith) P.muStar_pos.le
      exact hle1.trans hle2
    have hmax_pos : 0 < max 1 (2 * R / δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h_inv : Real.exp (-P.muStar * (s - t₀)) ≤ (max 1 (2 * R / δ))⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hmax_pos]
      exact (Real.exp_log hmax_pos).symm.trans_le (Real.exp_le_exp.mpr hlog)
    have h2 : (max 1 (2 * R / δ))⁻¹ ≤ (2 * R / δ)⁻¹ :=
      inv_anti₀ (by positivity) (le_max_right _ _)
    simpa only [inv_div] using h_inv.trans h2
  have hsub1 : (u₀ 0 + u₀ 1) * Real.exp (-P.muStar * (s - t₀)) ≤ 2 * R * (δ / (2 * R)) :=
    (mul_le_mul_of_nonneg_right hu0_sum (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h_exp (by positivity))
  have hsub2 : 2 * R * (δ / (2 * R)) = δ := by field_simp [hR.ne']
  have hlam : (P.Λ / P.muStar) * (1 - Real.exp (-P.muStar * (s - t₀))) ≤ P.Λ / P.muStar :=
    mul_le_of_le_one_right (div_nonneg P.hΛ.le P.muStar_pos.le)
      (sub_le_self _ (Real.exp_pos _).le)
  linarith

/-- **Sharp AM-GM threshold implication**: `HBV.DfeGlobalCond P` implies both the absorbing-rate
subthreshold condition `P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃` and
`R₀ < 1` (`P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) < 1`). -/
theorem reprod_lt_one_of_dfeGlobalCond {P : AutoParams} (h : DfeGlobalCond P) :
    P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ ∧
      P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) < 1 := by
  rw [dfeGlobalCond_iff] at h
  exact am_gm_reprod_star h.2.1 h.2.2

/-- Non-vacuity witness: `HBV.DfeGlobalCond` is jointly satisfiable on concrete positive
parameters (`Λ = 1`, `μ₁ = μ₂ = μ₃ = 2`, `β = p = q = 1`, `η = ε = 1 / 2`). -/
theorem exists_dfeGlobalCond_witness : ∃ P : AutoParams, DfeGlobalCond P := by
  let P : AutoParams := {
    μ₁ := 2, μ₂ := 2, μ₃ := 2, β := 1, η := 1 / 2, ε := 1 / 2, p := 1, q := 1, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  refine ⟨P, ?_⟩
  have hmu : P.muStar = 2 := by rw [Params.muStar_def]; norm_num [P]
  rw [dfeGlobalCond_iff, Params.effBeta_def, Params.effProd_def, hmu]
  norm_num [P]

/-! ## 3. Global Exponential Stability and Attractivity of the DFE -/

private lemma abs_bound_from_damped_forcing {X X' g : ℝ → ℝ} {t₀ μ α C : ℝ}
    (hαμ : α < μ) (hC : 0 ≤ C)
    (hX_cont : ContinuousOn X (Ici t₀))
    (hXd : ∀ s ∈ Ici t₀, HasDerivWithinAt X (X' s) (Ici s) s)
    (hX_eq : ∀ s ∈ Ici t₀, X' s = -μ * X s + g s)
    (hg_le : ∀ s ∈ Ici t₀, |g s| ≤ C * Real.exp (-α * (s - t₀)))
    {t : ℝ} (ht : t₀ ≤ t) :
    |X t| ≤ (|X t₀| + C / (μ - α)) * Real.exp (-α * (t - t₀)) := by
  let B : ℝ := C / (μ - α)
  have hB : 0 ≤ B := div_nonneg hC (sub_pos.mpr hαμ).le
  have hexp_d : ∀ s : ℝ, HasDerivAt (fun r ↦ B * Real.exp (-α * (r - t₀)))
      (-α * (B * Real.exp (-α * (s - t₀)))) s := fun s ↦ by
    have hlin : HasDerivAt (fun r ↦ -α * (r - t₀)) (-α) s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).const_mul (-α)
    simpa only [mul_comm (Real.exp _) (-α), mul_left_comm] using hlin.exp.const_mul B
  have hexp_le : Real.exp (-μ * (t - t₀)) ≤ Real.exp (-α * (t - t₀)) :=
    Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr ht])
  have h_pos : X t ≤ (|X t₀| + B) * Real.exp (-α * (t - t₀)) := by
    let f : ℝ → ℝ := fun s ↦ X s - B * Real.exp (-α * (s - t₀))
    let f' : ℝ → ℝ := fun s ↦ X' s + α * (B * Real.exp (-α * (s - t₀)))
    have hf_cont : ContinuousOn f (Ici t₀) :=
      hX_cont.sub (Continuous.continuousOn (by fun_prop))
    have hfd : ∀ s ∈ Ici t₀, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs ↦ by
      have h := (hXd s hs).fun_sub (hexp_d s).hasDerivWithinAt
      simpa only [f, f', sub_neg_eq_add, neg_mul] using h
    have hfle : ∀ s ∈ Ici t₀, f' s ≤ -μ * f s := fun s hs ↦ by
      have hg1 : g s ≤ (μ - α) * B * Real.exp (-α * (s - t₀)) := by
        have hBm : (μ - α) * B = C := by dsimp [B]; field_simp [(sub_pos.mpr hαμ).ne']
        rw [hBm]; exact (le_abs_self _).trans (hg_le s hs)
      have hEq : f' s + μ * f s = g s - (μ - α) * B * Real.exp (-α * (s - t₀)) := by
        dsimp only [f, f']; rw [hX_eq s hs]; ring
      linarith
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hf_cont hfd hfle ht
    have hf0 : f t₀ ≤ |X t₀| := by
      dsimp only [f]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [le_abs_self (X t₀)]
    have h1 : f t ≤ |X t₀| * Real.exp (-α * (t - t₀)) :=
      hgr.trans ((mul_le_mul_of_nonneg_right hf0 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)))
    dsimp only [f] at h1; linarith
  have h_neg : -X t ≤ (|X t₀| + B) * Real.exp (-α * (t - t₀)) := by
    let f : ℝ → ℝ := fun s ↦ -X s - B * Real.exp (-α * (s - t₀))
    let f' : ℝ → ℝ := fun s ↦ -X' s + α * (B * Real.exp (-α * (s - t₀)))
    have hf_cont : ContinuousOn f (Ici t₀) :=
      hX_cont.neg.sub (Continuous.continuousOn (by fun_prop))
    have hfd : ∀ s ∈ Ici t₀, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs ↦ by
      have h := (hXd s hs).fun_neg.fun_sub (hexp_d s).hasDerivWithinAt
      simpa only [f, f', sub_neg_eq_add, neg_mul] using h
    have hfle : ∀ s ∈ Ici t₀, f' s ≤ -μ * f s := fun s hs ↦ by
      have hg1 : -g s ≤ (μ - α) * B * Real.exp (-α * (s - t₀)) := by
        have hBm : (μ - α) * B = C := by dsimp [B]; field_simp [(sub_pos.mpr hαμ).ne']
        rw [hBm]; exact (neg_le_abs _).trans (hg_le s hs)
      have hEq : f' s + μ * f s = -g s - (μ - α) * B * Real.exp (-α * (s - t₀)) := by
        dsimp only [f, f']; rw [hX_eq s hs]; ring
      linarith
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hf_cont hfd hfle ht
    have hf0 : f t₀ ≤ |X t₀| := by
      dsimp only [f]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith [neg_le_abs (X t₀)]
    have h1 : f t ≤ |X t₀| * Real.exp (-α * (t - t₀)) :=
      hgr.trans ((mul_le_mul_of_nonneg_right hf0 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)))
    dsimp only [f] at h1; linarith
  exact abs_le.mpr ⟨by linarith, h_pos⟩

private lemma dfe_infected_decay {P : AutoParams} {δ w γ R t₀ : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hγ : 0 < γ) (hR : 0 < R)
    (hc1 : w * P.effProd - (P.μ₂ + P.q) ≤ -γ)
    (hc2 : P.effBeta * (P.Λ / P.muStar + δ) - w * P.μ₃ ≤ -γ * w)
    {u₀ : State} (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hnorm : ‖u₀‖ ≤ R)
    {s : ℝ} (hs : t₀ ≤ s) :
    autoSol P t₀ u₀ s 1 + w * autoSol P t₀ u₀ s 2 ≤
      ((1 + w) * Real.exp ((P.effBeta * max (2 * R) (P.Λ / P.muStar) / w + γ) *
          ((1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))))) *
        ‖u₀ - mkState (P.Λ / P.μ₁) 0 0‖ * Real.exp (-γ * (s - t₀)) := by
  let T_R : ℝ := (1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))
  let M_R : ℝ := max (2 * R) (P.Λ / P.muStar)
  let κ_R : ℝ := P.effBeta * M_R / w
  have hT_nn : 0 ≤ T_R := mul_nonneg (div_nonneg zero_le_one P.muStar_pos.le) (le_max_left _ _)
  have hM_nn : 0 ≤ M_R := le_trans (by positivity) (le_max_left _ _)
  have hκ_nn : 0 ≤ κ_R := div_nonneg (mul_nonneg P.effBeta_pos.le hM_nn) hw.le
  let dfe := mkState (P.Λ / P.μ₁) 0 0
  let u := autoSol P t₀ u₀
  have hsol := autoSol_spec P t₀ hu₀
  have hunn : ∀ r ≥ t₀, 0 ≤ u r 0 ∧ 0 ≤ u r 1 ∧ 0 ≤ u r 2 := fun r hr ↦
    mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hr).1
  have hu0_sum : u₀ 0 + u₀ 1 ≤ 2 * R := by
    have h0 : u₀ 0 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 0).trans hnorm)
    have h1 : u₀ 1 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 1).trans hnorm)
    linarith
  have hu_le_MR : ∀ r ≥ t₀, u r 0 ≤ M_R := fun r hr ↦ by
    have hsum := (autoSol_sum_le P hu₀ hr).2
    have h1 : 0 ≤ u r 1 := (hunn r hr).2.1
    have hmax : max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) ≤ M_R := max_le_max hu0_sum le_rfl
    linarith
  let V : ℝ → ℝ := fun r ↦ u r 1 + w * u r 2
  let V' : ℝ → ℝ := fun r ↦ autoField P (u r) 1 + w * autoField P (u r) 2
  have hV_cont : ContinuousOn V (Ici t₀) :=
    ((EuclideanSpace.proj 1).continuous.comp_continuousOn hsol.continuousOn).add
      (continuousOn_const.mul
        ((EuclideanSpace.proj 2).continuous.comp_continuousOn hsol.continuousOn))
  have hVd : ∀ r ∈ Ici t₀, HasDerivWithinAt V (V' r) (Ici r) r := fun r hr ↦
    (hsol.hasDerivWithinAt_coord_one hr).add ((hsol.hasDerivWithinAt_coord_two hr).const_mul w)
  have hV_eq : ∀ r, V' r =
      (w * P.effProd - (P.μ₂ + P.q)) * u r 1 + (P.effBeta * u r 0 - w * P.μ₃) * u r 2 :=
    fun r ↦ by dsimp only [V']; rw [autoField_apply_one, autoField_apply_two]; ring
  have hV_trans : ∀ r ∈ Ici t₀, V' r ≤ κ_R * V r := fun r hr ↦ by
    have hr_nn := hunn r hr
    have h1 : w * P.effProd - (P.μ₂ + P.q) ≤ 0 := by linarith
    have h2 : P.effBeta * u r 0 - w * P.μ₃ ≤ P.effBeta * M_R := by
      have hbx : P.effBeta * u r 0 ≤ P.effBeta * M_R :=
        mul_le_mul_of_nonneg_left (hu_le_MR r hr) P.effBeta_pos.le
      have hwm : 0 ≤ w * P.μ₃ := mul_nonneg hw.le P.hμ₃.le
      linarith
    rw [hV_eq r]
    have hterm1 : (w * P.effProd - (P.μ₂ + P.q)) * u r 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1 hr_nn.2.1
    have hterm2 : (P.effBeta * u r 0 - w * P.μ₃) * u r 2 ≤ κ_R * (w * u r 2) := by
      have hκw : κ_R * w = P.effBeta * M_R := by dsimp only [κ_R]; field_simp [hw.ne']
      rw [← mul_assoc, hκw]
      exact mul_le_mul_of_nonneg_right h2 hr_nn.2.2
    have hterm3 : 0 ≤ κ_R * u r 1 := mul_nonneg hκ_nn hr_nn.2.1
    dsimp only [V]; linarith
  have hV_tail : ∀ r ∈ Ici (t₀ + T_R), V' r ≤ -γ * V r := fun r hr ↦ by
    have hr_ge : t₀ ≤ r := (le_add_of_nonneg_right hT_nn).trans hr
    have hr_nn := hunn r hr_ge
    have h_ux : u r 0 ≤ P.Λ / P.muStar + δ :=
      autoSol_coord_zero_le_add_of_tail hR hδ hu₀ hnorm hr
    have h_bx : P.effBeta * u r 0 - w * P.μ₃ ≤ -γ * w := by
      have hmul := mul_le_mul_of_nonneg_left h_ux P.effBeta_pos.le
      linarith
    rw [hV_eq r]
    have h1 : (w * P.effProd - (P.μ₂ + P.q)) * u r 1 ≤ -γ * u r 1 :=
      mul_le_mul_of_nonneg_right hc1 hr_nn.2.1
    have h2 : (P.effBeta * u r 0 - w * P.μ₃) * u r 2 ≤ -γ * (w * u r 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_bx hr_nn.2.2
    dsimp only [V]; linarith
  have hdec := exp_neg_decay_from_two_regimes hT_nn hγ hκ_nn
    (fun r hr ↦ add_nonneg (hunn r hr).2.1 (mul_nonneg hw.le (hunn r hr).2.2))
    hV_cont hVd hV_trans hV_tail hs
  have hV0 : V t₀ ≤ (1 + w) * ‖u₀ - dfe‖ := by
    have hu1 : u t₀ 1 ≤ ‖u₀ - dfe‖ := by
      change autoSol P t₀ u₀ t₀ 1 ≤ ‖u₀ - dfe‖
      rw [autoSol_init]
      have hdfe1 : dfe 1 = 0 := mkState_one _ _ _
      have hsub1 : |(u₀ - dfe) 1| ≤ ‖u₀ - dfe‖ := abs_coord_le_norm (u₀ - dfe) 1
      rw [PiLp.sub_apply, hdfe1, sub_zero] at hsub1
      exact (le_abs_self _).trans hsub1
    have hu2 : u t₀ 2 ≤ ‖u₀ - dfe‖ := by
      change autoSol P t₀ u₀ t₀ 2 ≤ ‖u₀ - dfe‖
      rw [autoSol_init]
      have hdfe2 : dfe 2 = 0 := mkState_two _ _ _
      have hsub2 : |(u₀ - dfe) 2| ≤ ‖u₀ - dfe‖ := abs_coord_le_norm (u₀ - dfe) 2
      rw [PiLp.sub_apply, hdfe2, sub_zero] at hsub2
      exact (le_abs_self _).trans hsub2
    dsimp only [V]
    have hw2 : w * u t₀ 2 ≤ w * ‖u₀ - dfe‖ := mul_le_mul_of_nonneg_left hu2 hw.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left hV0 (Real.exp_pos ((κ_R + γ) * T_R)).le
  have h2 := hdec.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
  exact h2.trans_eq (by dsimp only [V, κ_R, M_R, T_R, dfe]; ring)

/-- **Global exponential stability of the disease-free equilibrium under the sharp
absorbing-rate subthreshold condition**: whenever
`P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃`, there exists an explicit
uniform decay rate `α > 0` such that for every norm bound `R > 0`, there is `K > 0` giving
`‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤`
`  K * Real.exp (-α * (t - t₀)) * ‖u₀ - mkState (P.Λ / P.μ₁) 0 0‖`
for all `t₀ : ℝ`, all `u₀ ∈ ODE.nonnegOrthant (Fin 3)` with `‖u₀‖ ≤ R`, and all `t ≥ t₀`. -/
theorem globalExpStability_dfe_of_subthreshold_star {P : AutoParams}
    (hsub : P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃) :
    ∃ α > (0 : ℝ), ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State),
      u₀ ∈ ODE.nonnegOrthant (Fin 3) → ‖u₀‖ ≤ R → ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤
          K * Real.exp (-α * (t - t₀)) * ‖u₀ - mkState (P.Λ / P.μ₁) 0 0‖ := by
  let b := P.effBeta
  let c := P.effProd
  let A_star := b * (P.Λ / P.muStar)
  have hb : 0 < b := P.effBeta_pos
  have hc : 0 < c := P.effProd_pos
  have hgap : 0 < (P.μ₂ + P.q) * P.μ₃ - A_star * c := sub_pos.mpr hsub
  let δ : ℝ := ((P.μ₂ + P.q) * P.μ₃ - A_star * c) / (2 * b * c)
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have hδ_sub : (A_star + b * δ) * c < (P.μ₂ + P.q) * P.μ₃ := by
    have hbd : b * δ * c = ((P.μ₂ + P.q) * P.μ₃ - A_star * c) / 2 := by
      dsimp only [δ]; field_simp [hb.ne', hc.ne']
    linarith [show (A_star + b * δ) * c = A_star * c + b * δ * c by ring]
  have hw_lt : (A_star + b * δ) / P.μ₃ < (P.μ₂ + P.q) / c :=
    (div_lt_div_iff₀ P.hμ₃ hc).mpr hδ_sub
  let w : ℝ := ((A_star + b * δ) / P.μ₃ + (P.μ₂ + P.q) / c) / 2
  have hw_pos : 0 < w := by
    have hA : 0 < A_star := mul_pos hb (div_pos P.hΛ P.muStar_pos)
    have h1 : 0 < (A_star + b * δ) / P.μ₃ := div_pos (by positivity) P.hμ₃
    have h2 : 0 < (P.μ₂ + P.q) / c := div_pos (add_pos P.hμ₂ P.hq) hc
    dsimp only [w]; linarith
  have hw_left : A_star + b * δ < w * P.μ₃ := (div_lt_iff₀ P.hμ₃).mp (by dsimp [w]; linarith)
  have hw_right : w * c < P.μ₂ + P.q := (lt_div_iff₀ hc).mp (by dsimp [w]; linarith)
  let γ : ℝ := min (P.μ₂ + P.q - w * c) ((w * P.μ₃ - (A_star + b * δ)) / w)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hw_right) (div_pos (sub_pos.mpr hw_left) hw_pos)
  let α : ℝ := (1 / 2 : ℝ) * min P.μ₁ γ
  have hα : 0 < α := mul_pos (by norm_num) (lt_min P.hμ₁ hγ)
  have hα_lt_μ₁ : α < P.μ₁ := by
    have hmin : min P.μ₁ γ ≤ P.μ₁ := min_le_left _ _
    dsimp only [α]; linarith [lt_min P.hμ₁ hγ]
  have hα_lt_γ : α < γ := by
    have hmin : min P.μ₁ γ ≤ γ := min_le_right _ _
    dsimp only [α]; linarith [lt_min P.hμ₁ hγ]
  have hc1 : w * P.effProd - (P.μ₂ + P.q) ≤ -γ := by
    dsimp only [γ]
    linarith [min_le_left (P.μ₂ + P.q - w * c) ((w * P.μ₃ - (A_star + b * δ)) / w)]
  have hc2 : P.effBeta * (P.Λ / P.muStar + δ) - w * P.μ₃ ≤ -γ * w := by
    have hmin : γ ≤ (w * P.μ₃ - (A_star + b * δ)) / w := min_le_right _ _
    have hgw : γ * w ≤ w * P.μ₃ - (A_star + b * δ) := (le_div_iff₀ hw_pos).mp hmin
    have h_eq : P.effBeta * (P.Λ / P.muStar + δ) = A_star + b * δ := by
      dsimp only [A_star, b]; ring
    linarith
  refine ⟨α, hα, fun R hR ↦ ?_⟩
  let T_R : ℝ := (1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))
  let M_R : ℝ := max (2 * R) (P.Λ / P.muStar)
  have hM_nn : 0 ≤ M_R := le_trans (by positivity) (le_max_left _ _)
  let K_V : ℝ := (1 + w) * Real.exp ((b * M_R / w + γ) * T_R)
  have hKV_pos : 0 < K_V := mul_pos (by linarith) (Real.exp_pos _)
  let C_g : ℝ := (b * M_R / w + P.q) * K_V
  have hCg_nn : 0 ≤ C_g :=
    mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hb.le hM_nn) hw_pos.le) P.hq.le) hKV_pos.le
  let K : ℝ := 1 + C_g / (P.μ₁ - α) + K_V + K_V / w
  have hK_pos : 0 < K := by
    have h1 : 0 ≤ C_g / (P.μ₁ - α) := div_nonneg hCg_nn (sub_pos.mpr hα_lt_μ₁).le
    have h2 : 0 ≤ K_V / w := div_nonneg hKV_pos.le hw_pos.le
    linarith
  refine ⟨K, hK_pos, fun t₀ u₀ hu₀ hnorm t ht ↦ ?_⟩
  let dfe := mkState (P.Λ / P.μ₁) 0 0
  let u := autoSol P t₀ u₀
  have hsol := autoSol_spec P t₀ hu₀
  have hunn : ∀ s ≥ t₀, 0 ≤ u s 0 ∧ 0 ≤ u s 1 ∧ 0 ≤ u s 2 := fun s hs ↦
    mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hs).1
  have hu0_sum : u₀ 0 + u₀ 1 ≤ 2 * R := by
    have h0 : u₀ 0 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 0).trans hnorm)
    have h1 : u₀ 1 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 1).trans hnorm)
    linarith
  have hu_le_MR : ∀ s ≥ t₀, u s 0 ≤ M_R := fun s hs ↦ by
    have hsum := (autoSol_sum_le P hu₀ hs).2
    have h1 : 0 ≤ u s 1 := (hunn s hs).2.1
    have hmax : max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) ≤ M_R := max_le_max hu0_sum le_rfl
    linarith
  have hV_bd : ∀ s ≥ t₀, u s 1 + w * u s 2 ≤ K_V * ‖u₀ - dfe‖ * Real.exp (-γ * (s - t₀)) :=
    fun s hs ↦ dfe_infected_decay hδ hw_pos hγ hR hc1 hc2 hu₀ hnorm hs
  have hy_bd : |u t 1 - dfe 1| ≤ K_V * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by
    have hdfe1 : dfe 1 = 0 := mkState_one _ _ _
    rw [hdfe1, sub_zero, abs_of_nonneg (hunn t ht).2.1]
    have h_u1 : u t 1 ≤ u t 1 + w * u t 2 :=
      le_add_of_nonneg_right (mul_nonneg hw_pos.le (hunn t ht).2.2)
    have h_exp : Real.exp (-γ * (t - t₀)) ≤ Real.exp (-α * (t - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht))
    calc u t 1 ≤ u t 1 + w * u t 2 := h_u1
      _ ≤ K_V * ‖u₀ - dfe‖ * Real.exp (-γ * (t - t₀)) := hV_bd t ht
      _ ≤ K_V * ‖u₀ - dfe‖ * Real.exp (-α * (t - t₀)) :=
          mul_le_mul_of_nonneg_left h_exp (mul_nonneg hKV_pos.le (norm_nonneg _))
      _ = K_V * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by ring
  have hz_bd : |u t 2 - dfe 2| ≤ (K_V / w) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by
    have hdfe2 : dfe 2 = 0 := mkState_two _ _ _
    rw [hdfe2, sub_zero, abs_of_nonneg (hunn t ht).2.2]
    have h_u2 : u t 2 ≤ (u t 1 + w * u t 2) / w := (le_div_iff₀ hw_pos).mpr (by
      rw [mul_comm]; exact le_add_of_nonneg_left (hunn t ht).2.1)
    have h_exp : Real.exp (-γ * (t - t₀)) ≤ Real.exp (-α * (t - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht))
    calc u t 2 ≤ (u t 1 + w * u t 2) / w := h_u2
      _ ≤ (K_V * ‖u₀ - dfe‖ * Real.exp (-γ * (t - t₀))) / w :=
          div_le_div_of_nonneg_right (hV_bd t ht) hw_pos.le
      _ ≤ (K_V * ‖u₀ - dfe‖ * Real.exp (-α * (t - t₀))) / w :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_exp (mul_nonneg hKV_pos.le (norm_nonneg _))) hw_pos.le
      _ = (K_V / w) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by ring
  let X : ℝ → ℝ := fun s ↦ u s 0 - P.Λ / P.μ₁
  let X' : ℝ → ℝ := fun s ↦ autoField P (u s) 0
  let g : ℝ → ℝ := fun s ↦ -b * u s 0 * u s 2 + P.q * u s 1
  have hX_cont : ContinuousOn X (Ici t₀) :=
    ((EuclideanSpace.proj 0).continuous.comp_continuousOn hsol.continuousOn).sub
      continuousOn_const
  have hXd : ∀ s ∈ Ici t₀, HasDerivWithinAt X (X' s) (Ici s) s := fun s hs ↦
    (hsol.hasDerivWithinAt_coord_zero hs).sub_const _
  have hX_eq : ∀ s ∈ Ici t₀, X' s = -P.μ₁ * X s + g s := fun s _ ↦ by
    dsimp only [X', X, g, b]; rw [autoField_apply_zero]; field_simp [P.hμ₁.ne']; ring
  have hg_le : ∀ s ∈ Ici t₀, |g s| ≤ (C_g * ‖u₀ - dfe‖) * Real.exp (-α * (s - t₀)) :=
      fun s hs ↦ by
    have hsnn := hunn s hs
    have h_abs : |g s| ≤ b * M_R * u s 2 + P.q * u s 1 := by
      dsimp only [g]
      have h1 := abs_add_le (-b * u s 0 * u s 2) (P.q * u s 1)
      have h2 : |-b * u s 0 * u s 2| = b * u s 0 * u s 2 := by
        rw [abs_of_nonpos]
        · ring
        · exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hsnn.1) hsnn.2.2
      have h3 : |P.q * u s 1| = P.q * u s 1 := abs_of_nonneg (mul_nonneg P.hq.le hsnn.2.1)
      rw [h2, h3] at h1
      have h4 : b * u s 0 * u s 2 ≤ b * M_R * u s 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu_le_MR s hs) hb.le) hsnn.2.2
      linarith
    have hV_s := hV_bd s hs
    have h_u1 : u s 1 ≤ u s 1 + w * u s 2 :=
      le_add_of_nonneg_right (mul_nonneg hw_pos.le hsnn.2.2)
    have h_u2 : u s 2 ≤ (u s 1 + w * u s 2) / w := (le_div_iff₀ hw_pos).mpr (by
      rw [mul_comm]; exact le_add_of_nonneg_left hsnn.2.1)
    have h_exp : Real.exp (-γ * (s - t₀)) ≤ Real.exp (-α * (s - t₀)) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (Set.mem_Ici.mp hs)))
    have h_coeff : 0 ≤ b * M_R / w + P.q :=
      add_nonneg (div_nonneg (mul_nonneg hb.le hM_nn) hw_pos.le) P.hq.le
    calc |g s| ≤ b * M_R * ((u s 1 + w * u s 2) / w) + P.q * (u s 1 + w * u s 2) :=
          h_abs.trans (add_le_add
            (mul_le_mul_of_nonneg_left h_u2 (mul_nonneg hb.le hM_nn))
            (mul_le_mul_of_nonneg_left h_u1 P.hq.le))
      _ = (b * M_R / w + P.q) * (u s 1 + w * u s 2) := by ring
      _ ≤ (b * M_R / w + P.q) * (K_V * ‖u₀ - dfe‖ * Real.exp (-γ * (s - t₀))) :=
          mul_le_mul_of_nonneg_left hV_s h_coeff
      _ ≤ (b * M_R / w + P.q) * (K_V * ‖u₀ - dfe‖ * Real.exp (-α * (s - t₀))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_exp (mul_nonneg hKV_pos.le (norm_nonneg _))) h_coeff
      _ = (C_g * ‖u₀ - dfe‖) * Real.exp (-α * (s - t₀)) := by dsimp only [C_g]; ring
  have hX_bd := abs_bound_from_damped_forcing hα_lt_μ₁
    (mul_nonneg hCg_nn (norm_nonneg _)) hX_cont hXd hX_eq hg_le ht
  have hx0 : |X t₀| ≤ ‖u₀ - dfe‖ := by
    have hdfe0 : dfe 0 = P.Λ / P.μ₁ := mkState_zero _ _ _
    change |autoSol P t₀ u₀ t₀ 0 - P.Λ / P.μ₁| ≤ ‖u₀ - dfe‖
    rw [autoSol_init, ← hdfe0]
    simpa only [PiLp.sub_apply] using abs_coord_le_norm (u₀ - dfe) 0
  have hx_bd : |u t 0 - dfe 0| ≤
      (1 + C_g / (P.μ₁ - α)) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by
    have hdfe0 : dfe 0 = P.Λ / P.μ₁ := mkState_zero _ _ _
    rw [hdfe0]
    calc |X t| ≤ (|X t₀| + C_g * ‖u₀ - dfe‖ / (P.μ₁ - α)) * Real.exp (-α * (t - t₀)) := hX_bd
      _ ≤ (‖u₀ - dfe‖ + C_g * ‖u₀ - dfe‖ / (P.μ₁ - α)) * Real.exp (-α * (t - t₀)) :=
          mul_le_mul_of_nonneg_right (add_le_add hx0 le_rfl) (Real.exp_pos _).le
      _ = (1 + C_g / (P.μ₁ - α)) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by ring
  have hsum_norm : ‖u t - dfe‖ ≤ |u t 0 - dfe 0| + |u t 1 - dfe 1| + |u t 2 - dfe 2| := by
    simpa only [PiLp.sub_apply] using norm_le_sum_abs (u t - dfe)
  refine hsum_norm.trans ?_
  calc |u t 0 - dfe 0| + |u t 1 - dfe 1| + |u t 2 - dfe 2|
    _ ≤ (1 + C_g / (P.μ₁ - α)) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ +
          K_V * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ +
          (K_V / w) * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ :=
        add_le_add (add_le_add hx_bd hy_bd) hz_bd
    _ = K * Real.exp (-α * (t - t₀)) * ‖u₀ - dfe‖ := by dsimp only [K]; ring

/-- **Global exponential attractivity of the disease-free equilibrium** under the sharp
absorbing-rate subthreshold condition, yielding both exponential bounds for any initial state in
`ODE.nonnegOrthant (Fin 3)` and convergence to `mkState (P.Λ / P.μ₁) 0 0`. -/
theorem globalExpAttractivity_dfe_of_subthreshold_star {P : AutoParams}
    (hsub : P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃) :
    ∃ α > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State), u₀ ∈ ODE.nonnegOrthant (Fin 3) →
      (∃ C ≥ (0 : ℝ), ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤ C * Real.exp (-α * (t - t₀))) ∧
      Tendsto (fun t ↦ autoSol P t₀ u₀ t) atTop (𝓝 (mkState (P.Λ / P.μ₁) 0 0)) := by
  obtain ⟨α, hα, hstab⟩ := globalExpStability_dfe_of_subthreshold_star hsub
  refine ⟨α, hα, fun t₀ u₀ hu₀ ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hstab (max 1 ‖u₀‖) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C : ℝ := K * ‖u₀ - mkState (P.Λ / P.μ₁) 0 0‖
  have hC_nn : 0 ≤ C := mul_nonneg hK.le (norm_nonneg _)
  have hC_bd : ∀ t ≥ t₀,
      ‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤ C * Real.exp (-α * (t - t₀)) :=
    fun t ht ↦ by
      have h1 := hbd t₀ u₀ hu₀ (le_max_right 1 ‖u₀‖) t ht
      exact h1.trans_eq (by dsimp only [C]; ring)
  refine ⟨⟨C, hC_nn, hC_bd⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_zero : Tendsto (fun t ↦ C * Real.exp (-α * (t - t₀))) atTop (𝓝 0) := by
    have h_lin : Tendsto (fun t ↦ -α * (t - t₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hα)
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h_lin)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ hC_bd t ht) h_zero

/-- **Global exponential stability of the disease-free equilibrium** under the paper's exact
condition `HBV.DfeGlobalCond P`, without requiring any extra factor `2` or separate `R₀ < 1`
assumption. -/
theorem globalExpStability_dfe_of_dfeGlobalCond {P : AutoParams} (h : DfeGlobalCond P) :
    ∃ α > (0 : ℝ), ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State),
      u₀ ∈ ODE.nonnegOrthant (Fin 3) → ‖u₀‖ ≤ R → ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤
          K * Real.exp (-α * (t - t₀)) * ‖u₀ - mkState (P.Λ / P.μ₁) 0 0‖ :=
  globalExpStability_dfe_of_subthreshold_star (reprod_lt_one_of_dfeGlobalCond h).1

/-- **Global exponential attractivity of the disease-free equilibrium** under
`HBV.DfeGlobalCond P`. -/
theorem globalExpAttractivity_dfe_of_dfeGlobalCond {P : AutoParams} (h : DfeGlobalCond P) :
    ∃ α > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State), u₀ ∈ ODE.nonnegOrthant (Fin 3) →
      (∃ C ≥ (0 : ℝ), ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - mkState (P.Λ / P.μ₁) 0 0‖ ≤ C * Real.exp (-α * (t - t₀))) ∧
      Tendsto (fun t ↦ autoSol P t₀ u₀ t) atTop (𝓝 (mkState (P.Λ / P.μ₁) 0 0)) :=
  globalExpAttractivity_dfe_of_subthreshold_star (reprod_lt_one_of_dfeGlobalCond h).1

/-! ## 4. Compatibility and Global Exponential Stability for `EquilibriumGlobalCond` -/

/-- **Equilibrium contracting condition compatibility**: for any nonnegative reference state
`u_bar ∈ ODE.nonnegOrthant (Fin 3)`, `HBV.EquilibriumGlobalCond P u_bar` already forces
`R₀ < 1` (`P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) < 1`). -/
theorem equilibriumGlobalCond_implies_reprod_lt_one {P : AutoParams} {u_bar : State}
    (hu : u_bar ∈ ODE.nonnegOrthant (Fin 3)) (hcond : EquilibriumGlobalCond P u_bar) :
    P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃) < 1 := by
  rw [equilibriumGlobalCond_iff] at hcond
  have hu2 : 0 ≤ u_bar 2 := (mem_nonnegOrthant_iff_coords.mp hu).2.2
  have h2 : P.effBeta * (P.Λ / P.muStar) + P.effProd < 2 * P.μ₂ + P.q := by
    nlinarith [P.effBeta_pos]
  exact (am_gm_reprod_star h2 hcond.2.2).2

/-- **Global exponential stability under `HBV.EquilibriumGlobalCond`**: any nonnegative
equilibrium `u_bar` satisfying `HBV.EquilibriumGlobalCond P u_bar` necessarily equals
`HBV.dfe P` and is globally exponentially stable on `ODE.nonnegOrthant (Fin 3)`. -/
theorem globalExpStability_of_equilibriumGlobalCond {P : AutoParams} {u_bar : State}
    (hu_bar : u_bar ∈ ODE.nonnegOrthant (Fin 3)) (heq : autoField P u_bar = 0)
    (hcond : EquilibriumGlobalCond P u_bar) :
    u_bar = dfe P ∧
      ∃ α > (0 : ℝ), ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State),
        u₀ ∈ ODE.nonnegOrthant (Fin 3) → ‖u₀‖ ≤ R → ∀ t ≥ t₀,
          ‖autoSol P t₀ u₀ t - u_bar‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖u₀ - u_bar‖ := by
  have hR_lt : basicReprodNum P < 1 := by
    rw [basicReprodNum_def]
    exact equilibriumGlobalCond_implies_reprod_lt_one hu_bar hcond
  have hu_eq : u_bar = dfe P :=
    (eq_dfe_of_autoField_eq_zero_of_reprod_le_one P hR_lt.le hu_bar).mp heq
  have hdfe_cond : DfeGlobalCond P := by
    refine (dfeGlobalCond_iff_equilibriumGlobalCond_dfe P).mpr ?_
    rwa [← dfe_def P, ← hu_eq]
  have hstab := globalExpStability_dfe_of_dfeGlobalCond hdfe_cond
  rw [← dfe_def P, ← hu_eq] at hstab
  exact ⟨hu_eq, hstab⟩

end HBV

end Papers.arxiv_2305_08210

end
