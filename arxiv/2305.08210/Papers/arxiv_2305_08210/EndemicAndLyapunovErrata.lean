module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_08210.GlobalDfeStability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quadratic Lyapunov Analysis, Endemic Obstructions, and Parameter Checks (`arXiv:2305.08210`)

Direct Euclidean quadratic energy estimates under the sharpened contracting condition,
counterexamples demonstrating the missing factor `2` in the printed quadratic dissipation
inequality, compatibility and diagonal-Lyapunov obstructions at the endemic equilibrium, and
exact verification of the numerical parameter tables for the autonomous HBV model in Abdallah
Alsammani, *Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus Transmission
Models* (`arXiv:2305.08210v1`, `Main.tex`). All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.quadraticEnergy_deriv_le_of_bound`,
  `quadraticExpDecay_on_absorbingSlab`, `quadraticExpStability_of_correctedContractingCond`:
  direct Euclidean quadratic-energy dissipation and global exponential stability under
  `HBV.CorrectedContractingCond`.
- `Papers.arxiv_2305_08210.HBV.counterexample_dfeGlobalCond_quadraticEnergy_pos`: explicit
  absorbing-slab state where `HBV.DfeGlobalCond` holds yet the unweighted Euclidean norm squared
  has strictly positive orbital derivative.
- `Papers.arxiv_2305_08210.HBV.not_equilibriumGlobalCond_of_one_le_reprod`,
  `existsUnique_pos_endemic_of_one_lt_reprod`, `fderiv_autoField_apply`,
  `no_diagonal_quadratic_lyapunov_at_endemicEq`,
  `endemicEq_not_globally_stable_on_nonnegOrthant`: incompatibility of
  `HBV.EquilibriumGlobalCond` with `1 ≤ R₀`, diagonal quadratic Lyapunov obstruction at the
  endemic equilibrium, and disease-free boundary invariance on `ODE.nonnegOrthant (Fin 3)`.
- `Papers.arxiv_2305_08210.HBV.table2_not_dfeGlobalCond_yet_reprod_lt_one`,
  `table3_not_paperEndemicCond`, `counterexample_paperEndemicCond_false_and_DFE_convergent`:
  exact parameter checks for the numerical tables and disproof of global endemic convergence under
  `HBV.PaperEndemicCond`.

## Source correspondence

- `\label{lem1}`, `\label{cond-1}` (`Main.tex`, Section 3.3):
  `HBV.quadraticEnergy_deriv_le_of_bound`, `HBV.quadraticExpDecay_on_absorbingSlab`,
  `HBV.quadraticExpStability_of_correctedContractingCond`,
  `HBV.counterexample_dfeGlobalCond_quadraticEnergy_pos`,
  `HBV.not_equilibriumGlobalCond_of_one_le_reprod`.
- `\label{endeqi}`, `\label{condend}` (`Main.tex`, Section 3.5):
  `HBV.existsUnique_pos_endemic_of_one_lt_reprod`,
  `HBV.no_diagonal_quadratic_lyapunov_at_endemicEq`,
  `HBV.endemicEq_not_globally_stable_on_nonnegOrthant`,
  `HBV.counterexample_paperEndemicCond_false_and_DFE_convergent`.
- Table 2 (`\label{T2}`, `Main.tex`, line 621) and Table 3 (`Main.tex`, line 640, Section 5):
  `HBV.table2_not_dfeGlobalCond_yet_reprod_lt_one`, `HBV.table3_not_paperEndemicCond`.

## Formalization Notes

- Multiplying `\label{xyzineq}` by `2` in `\label{cond-1}` omits the factor `2` on
  `(1 - η) β x` (`HBV.counterexample_dfeGlobalCond_quadraticEnergy_pos`); restoring it yields
  direct quadratic decay (`HBV.quadraticExpStability_of_correctedContractingCond`).
- For every `u_bar ∈ ℝ₊³`, `\label{cond}` forces `R₀ < 1`, so no nonnegative state satisfies
  `\label{cond}` when `R₀ ≥ 1` (`HBV.not_equilibriumGlobalCond_of_one_le_reprod`); moreover, at
  the true endemic equilibrium, every diagonal quadratic form has a zero-derivative perturbation
  direction (`HBV.no_diagonal_quadratic_lyapunov_at_endemicEq`) and the disease-free equilibrium
  stays invariant on `ℝ₊³` (`HBV.endemicEq_not_globally_stable_on_nonnegOrthant`).
- Table 2 violates the first inequality of `HBV.DfeGlobalCond` (`q = 5 > 4 = 2 μ₁`)
  even though `R₀ < 1` and `HBV.dfe P` is globally exponentially attractive
  (`HBV.table2_not_dfeGlobalCond_yet_reprod_lt_one`); Table 3 violates the third inequality of
  `HBV.PaperEndemicCond` (`HBV.table3_not_paperEndemicCond`); and `HBV.PaperEndemicCond` admits
  parameters with `p ≠ 1` and `R₀ < 1` whose positive trajectories converge to `HBV.dfe P`
  (`HBV.counterexample_paperEndemicCond_false_and_DFE_convergent`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped RealInnerProductSpace Topology

namespace HBV

/-! ## 1. Direct Quadratic Energy Estimate and Sharpened Contracting Condition -/

private lemma autoField_sub_eq_of_equilibrium {P : AutoParams} {u_bar u : State}
    (heq : autoField P u_bar = 0) :
    autoField P u 0 =
      -(P.μ₁ + P.effBeta * u_bar 2) * (u 0 - u_bar 0) + P.q * (u 1 - u_bar 1) -
        P.effBeta * u 0 * (u 2 - u_bar 2) ∧
    autoField P u 1 =
      P.effBeta * u_bar 2 * (u 0 - u_bar 0) - (P.μ₂ + P.q) * (u 1 - u_bar 1) +
        P.effBeta * u 0 * (u 2 - u_bar 2) ∧
    autoField P u 2 =
      P.effProd * (u 1 - u_bar 1) - P.μ₃ * (u 2 - u_bar 2) := by
  have h0 : autoField P u_bar 0 = 0 := congrArg (fun w : State ↦ w 0) heq
  have h1 : autoField P u_bar 1 = 0 := congrArg (fun w : State ↦ w 1) heq
  have h2 : autoField P u_bar 2 = 0 := congrArg (fun w : State ↦ w 2) heq
  rw [autoField_apply_zero] at h0 ⊢
  rw [autoField_apply_one] at h1 ⊢
  rw [autoField_apply_two] at h2 ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Direct quadratic-energy dissipation inequality**: at any equilibrium `u_bar` with
`0 ≤ u_bar 2` and any state `u` satisfying `0 ≤ u 0` and `u 0 ≤ B`, the inner product
`⟪u - u_bar, autoField P u⟫` satisfies Young's bound with the factor `2` in front of
`P.effBeta * B` in the third coefficient. -/
theorem quadraticEnergy_deriv_le_of_bound {P : AutoParams} {u_bar u : State} {B : ℝ}
    (heq : autoField P u_bar = 0) (hzbar : 0 ≤ u_bar 2) (hx0 : 0 ≤ u 0) (hxB : u 0 ≤ B) :
    ⟪u - u_bar, autoField P u⟫ ≤
      -(1 / 2 : ℝ) *
        ((2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * B - P.q) * (u 0 - u_bar 0) ^ 2 +
         (2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + B) - P.effProd) * (u 1 - u_bar 1) ^ 2 +
         (2 * P.μ₃ - P.effProd - 2 * (P.effBeta * B)) * (u 2 - u_bar 2) ^ 2) := by
  obtain ⟨hf0, hf1, hf2⟩ := autoField_sub_eq_of_equilibrium heq
  let X := u 0 - u_bar 0
  let Y := u 1 - u_bar 1
  let Z := u 2 - u_bar 2
  have hinner : ⟪u - u_bar, autoField P u⟫ =
      X * autoField P u 0 + Y * autoField P u 1 + Z * autoField P u 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    dsimp only [X, Y, Z]; ring
  rw [hinner, hf0, hf1, hf2]
  have hb : 0 ≤ P.effBeta := P.effBeta_pos.le
  have hc : 0 ≤ P.effProd := P.effProd_pos.le
  have hq : 0 ≤ P.q := P.hq.le
  have hXY1 : P.q * X * Y ≤ (P.q / 2) * (X ^ 2 + Y ^ 2) := by nlinarith [sq_nonneg (X - Y)]
  have hXY2 : P.effBeta * u_bar 2 * X * Y ≤ (P.effBeta * u_bar 2 / 2) * (X ^ 2 + Y ^ 2) := by
    nlinarith [mul_nonneg hb hzbar, sq_nonneg (X - Y)]
  have hXZ : -(P.effBeta * u 0 * X * Z) ≤ (P.effBeta * B / 2) * (X ^ 2 + Z ^ 2) := by
    have hbx : 0 ≤ P.effBeta * u 0 := mul_nonneg hb hx0
    have h1 : -(P.effBeta * u 0 * X * Z) ≤ (P.effBeta * u 0 / 2) * (X ^ 2 + Z ^ 2) := by
      nlinarith [sq_nonneg (X + Z)]
    have h2 :
        (P.effBeta * u 0 / 2) * (X ^ 2 + Z ^ 2) ≤ (P.effBeta * B / 2) * (X ^ 2 + Z ^ 2) := by
      gcongr
    exact h1.trans h2
  have hYZ1 : P.effBeta * u 0 * Y * Z ≤ (P.effBeta * B / 2) * (Y ^ 2 + Z ^ 2) := by
    have hbx : 0 ≤ P.effBeta * u 0 := mul_nonneg hb hx0
    have h1 : P.effBeta * u 0 * Y * Z ≤ (P.effBeta * u 0 / 2) * (Y ^ 2 + Z ^ 2) := by
      nlinarith [sq_nonneg (Y - Z)]
    have h2 :
        (P.effBeta * u 0 / 2) * (Y ^ 2 + Z ^ 2) ≤ (P.effBeta * B / 2) * (Y ^ 2 + Z ^ 2) := by
      gcongr
    exact h1.trans h2
  have hYZ2 : P.effProd * Y * Z ≤ (P.effProd / 2) * (Y ^ 2 + Z ^ 2) := by
    nlinarith [sq_nonneg (Y - Z)]
  linarith

/-- **Direct quadratic exponential decay on the absorbing slab**: under
`HBV.CorrectedContractingCond P u_bar` at an equilibrium `u_bar` with `0 ≤ u_bar 2`, every
trajectory starting in `{u₀ ∈ ODE.nonnegOrthant (Fin 3) | u₀ 0 + u₀ 1 ≤ P.Λ / P.muStar}` decays
monotonically in Euclidean norm with prefactor `1`. -/
theorem quadraticExpDecay_on_absorbingSlab {P : AutoParams} {u_bar : State}
    (heq : autoField P u_bar = 0) (hzbar : 0 ≤ u_bar 2)
    (hcond : CorrectedContractingCond P u_bar) :
    ∃ α > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State),
      u₀ ∈ ODE.nonnegOrthant (Fin 3) → u₀ 0 + u₀ 1 ≤ P.Λ / P.muStar → ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - u_bar‖ ≤ Real.exp (-α * (t - t₀)) * ‖u₀ - u_bar‖ := by
  rw [correctedContractingCond_iff] at hcond
  let ν₁ : ℝ := 2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * (P.Λ / P.muStar) - P.q
  let ν₂ : ℝ := 2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + P.Λ / P.muStar) - P.effProd
  let ν₃ : ℝ := 2 * P.μ₃ - P.effProd - 2 * (P.effBeta * (P.Λ / P.muStar))
  let k : ℝ := min ν₁ (min ν₂ ν₃)
  have hk : 0 < k := lt_min (by linarith [hcond.1])
    (lt_min (by linarith [hcond.2.1]) (by linarith [hcond.2.2]))
  refine ⟨k / 2, half_pos hk, fun t₀ u₀ hu₀ hslab t ht ↦ ?_⟩
  let p : ℝ → State := fun s ↦ autoSol P t₀ u₀ s - u_bar
  have hp_d : ∀ s ∈ Ici t₀, HasDerivWithinAt p (autoField P (autoSol P t₀ u₀ s)) (Ici s) s :=
    fun s hs ↦ ((autoSol_spec P t₀ hu₀).hasDerivWithinAt_Ici hs).sub_const u_bar
  have hnorm_cont : ContinuousOn (fun s ↦ ‖p s‖ ^ 2) (Ici t₀) :=
    (((autoSol_spec P t₀ hu₀).continuousOn.sub continuousOn_const).norm).pow 2
  have hnorm_d : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun r ↦ ‖p r‖ ^ 2) (2 * ⟪p s, autoField P (autoSol P t₀ u₀ s)⟫)
        (Ici s) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hp_d s hs)
  have hdec :
      ∀ s ∈ Ici t₀, 2 * ⟪p s, autoField P (autoSol P t₀ u₀ s)⟫ ≤ -k * ‖p s‖ ^ 2 := by
    intro s hs
    have hsnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hs).1
    have hx0 : 0 ≤ autoSol P t₀ u₀ s 0 := hsnn.1
    have hx1 : 0 ≤ autoSol P t₀ u₀ s 1 := hsnn.2.1
    have hxB : autoSol P t₀ u₀ s 0 ≤ P.Λ / P.muStar := by
      have hmax : max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) = P.Λ / P.muStar := max_eq_right hslab
      linarith [(autoSol_sum_le P hu₀ hs).2]
    have hq := quadraticEnergy_deriv_le_of_bound heq hzbar hx0 hxB
    have hsq : ‖p s‖ ^ 2 = (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 + (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 := by
      simpa only [p, PiLp.sub_apply] using norm_sq_state (p s)
    have hmin1 : k ≤ ν₁ := min_le_left _ _
    have hmin2 : k ≤ ν₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hmin3 : k ≤ ν₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hquad : k * ‖p s‖ ^ 2 ≤
        ν₁ * (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        ν₂ * (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 +
        ν₃ * (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (autoSol P t₀ u₀ s 0 - u_bar 0),
        sq_nonneg (autoSol P t₀ u₀ s 1 - u_bar 1), sq_nonneg (autoSol P t₀ u₀ s 2 - u_bar 2)]
    change 2 * ⟪autoSol P t₀ u₀ s - u_bar, autoField P (autoSol P t₀ u₀ s)⟫ ≤ -k * ‖p s‖ ^ 2
    linarith
  have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hnorm_cont hnorm_d hdec ht
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq_exp : (Real.exp (-(k / 2) * (t - t₀)) * ‖u₀ - u_bar‖) ^ 2 =
      ‖p t₀‖ ^ 2 * Real.exp (-k * (t - t₀)) := by
    have hp0 : p t₀ = u₀ - u_bar := by simp only [p, autoSol_init]
    rw [hp0, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  exact hgr.trans_eq hsq_exp.symm

/-- **Global exponential stability via the direct quadratic Lyapunov function**: under
`HBV.CorrectedContractingCond P u_bar` at an equilibrium `u_bar` with `0 ≤ u_bar 2`, all
trajectories on `ODE.nonnegOrthant (Fin 3)` decay exponentially to `u_bar`. -/
theorem quadraticExpStability_of_correctedContractingCond {P : AutoParams} {u_bar : State}
    (heq : autoField P u_bar = 0) (hzbar : 0 ≤ u_bar 2)
    (hcond : CorrectedContractingCond P u_bar) :
    ∃ α > (0 : ℝ), ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State),
      u₀ ∈ ODE.nonnegOrthant (Fin 3) → ‖u₀‖ ≤ R → ∀ t ≥ t₀,
        ‖autoSol P t₀ u₀ t - u_bar‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖u₀ - u_bar‖ := by
  rw [correctedContractingCond_iff] at hcond
  let ν₁₀ := 2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * (P.Λ / P.muStar) - P.q
  let ν₂₀ := 2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + P.Λ / P.muStar) - P.effProd
  let ν₃₀ := 2 * P.μ₃ - P.effProd - 2 * (P.effBeta * (P.Λ / P.muStar))
  have hν₁₀ : 0 < ν₁₀ := by linarith [hcond.1]
  have hν₂₀ : 0 < ν₂₀ := by linarith [hcond.2.1]
  have hν₃₀ : 0 < ν₃₀ := by linarith [hcond.2.2]
  let δ : ℝ := min ν₁₀ (min ν₂₀ ν₃₀) / (4 * P.effBeta)
  have hδ : 0 < δ :=
    div_pos (lt_min hν₁₀ (lt_min hν₂₀ hν₃₀)) (mul_pos (by norm_num) P.effBeta_pos)
  let B_δ : ℝ := P.Λ / P.muStar + δ
  let ν₁ : ℝ := 2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * B_δ - P.q
  let ν₂ : ℝ := 2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + B_δ) - P.effProd
  let ν₃ : ℝ := 2 * P.μ₃ - P.effProd - 2 * (P.effBeta * B_δ)
  have hbδ : 2 * (P.effBeta * δ) ≤ min ν₁₀ (min ν₂₀ ν₃₀) / 2 := by
    dsimp only [δ]; field_simp [P.effBeta_pos.ne']; linarith
  have hν₁ : 0 < ν₁ := by
    have : ν₁ = ν₁₀ - P.effBeta * δ := by dsimp only [ν₁, ν₁₀, B_δ]; ring
    linarith [min_le_left ν₁₀ (min ν₂₀ ν₃₀), mul_pos P.effBeta_pos hδ]
  have hν₂ : 0 < ν₂ := by
    have : ν₂ = ν₂₀ - P.effBeta * δ := by dsimp only [ν₂, ν₂₀, B_δ]; ring
    linarith [(min_le_right ν₁₀ (min ν₂₀ ν₃₀)).trans (min_le_left ν₂₀ ν₃₀),
      mul_pos P.effBeta_pos hδ]
  have hν₃ : 0 < ν₃ := by
    have : ν₃ = ν₃₀ - 2 * (P.effBeta * δ) := by dsimp only [ν₃, ν₃₀, B_δ]; ring
    linarith [(min_le_right ν₁₀ (min ν₂₀ ν₃₀)).trans (min_le_right ν₂₀ ν₃₀)]
  let k : ℝ := min ν₁ (min ν₂ ν₃)
  have hk : 0 < k := lt_min hν₁ (lt_min hν₂ hν₃)
  refine ⟨k / 2, half_pos hk, fun R hR ↦ ?_⟩
  let T_R : ℝ := (1 / P.muStar) * max 0 (Real.log (max 1 (2 * R / δ)))
  have hT_nn : 0 ≤ T_R := mul_nonneg (div_nonneg zero_le_one P.muStar_pos.le) (le_max_left _ _)
  let M_R : ℝ := max (2 * R) (P.Λ / P.muStar)
  let C_R : ℝ := max 0 (max (-(2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * M_R - P.q))
    (max (-(2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + M_R) - P.effProd))
      (-(2 * P.μ₃ - P.effProd - 2 * (P.effBeta * M_R)))))
  have hC_nn : 0 ≤ C_R := le_max_left _ _
  let K : ℝ := Real.exp ((C_R + k) * T_R / 2)
  refine ⟨K, Real.exp_pos _, fun t₀ u₀ hu₀ hnorm t ht ↦ ?_⟩
  let p : ℝ → State := fun s ↦ autoSol P t₀ u₀ s - u_bar
  have hnorm_cont : ContinuousOn (fun s ↦ ‖p s‖ ^ 2) (Ici t₀) :=
    (((autoSol_spec P t₀ hu₀).continuousOn.sub continuousOn_const).norm).pow 2
  have hnorm_d : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun r ↦ ‖p r‖ ^ 2) (2 * ⟪p s, autoField P (autoSol P t₀ u₀ s)⟫)
        (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq
      (((autoSol_spec P t₀ hu₀).hasDerivWithinAt_Ici hs).sub_const u_bar)
  have hu0_sum : u₀ 0 + u₀ 1 ≤ 2 * R := by
    have h0 : u₀ 0 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 0).trans hnorm)
    have h1 : u₀ 1 ≤ R := (le_abs_self _).trans ((abs_coord_le_norm u₀ 1).trans hnorm)
    linarith
  have htrans :
      ∀ s ∈ Ici t₀, 2 * ⟪p s, autoField P (autoSol P t₀ u₀ s)⟫ ≤ C_R * ‖p s‖ ^ 2 := by
    intro s hs
    have hsnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hs).1
    have hu_le : autoSol P t₀ u₀ s 0 ≤ M_R := by
      have hmax : max (u₀ 0 + u₀ 1) (P.Λ / P.muStar) ≤ M_R := max_le_max hu0_sum le_rfl
      linarith [(autoSol_sum_le P hu₀ hs).2]
    have hq := quadraticEnergy_deriv_le_of_bound heq hzbar hsnn.1 hu_le
    have hsq : ‖p s‖ ^ 2 = (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 + (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 := by
      simpa only [p, PiLp.sub_apply] using norm_sq_state (p s)
    have h1 : -(2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * M_R - P.q) ≤ C_R :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h2 : -(2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + M_R) - P.effProd) ≤ C_R :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h3 : -(2 * P.μ₃ - P.effProd - 2 * (P.effBeta * M_R)) ≤ C_R :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hcomb : -(2 * P.μ₁ + P.effBeta * u_bar 2 - P.effBeta * M_R - P.q) *
          (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        -(2 * P.μ₂ + P.q - P.effBeta * (u_bar 2 + M_R) - P.effProd) *
          (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 +
        -(2 * P.μ₃ - P.effProd - 2 * (P.effBeta * M_R)) *
          (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 ≤ C_R * ‖p s‖ ^ 2 := by
      rw [hsq]
      nlinarith only [h1, h2, h3, sq_nonneg (autoSol P t₀ u₀ s 0 - u_bar 0),
        sq_nonneg (autoSol P t₀ u₀ s 1 - u_bar 1), sq_nonneg (autoSol P t₀ u₀ s 2 - u_bar 2)]
    change 2 * ⟪autoSol P t₀ u₀ s - u_bar, autoField P (autoSol P t₀ u₀ s)⟫ ≤ C_R * ‖p s‖ ^ 2
    linarith
  have htail : ∀ s ∈ Ici (t₀ + T_R),
      2 * ⟪p s, autoField P (autoSol P t₀ u₀ s)⟫ ≤ -k * ‖p s‖ ^ 2 := by
    intro s hs
    have hs_ge : t₀ ≤ s := (le_add_of_nonneg_right hT_nn).trans hs
    have hsnn := mem_nonnegOrthant_iff_coords.mp (autoSol_mem_nonnegOrthant P hu₀ hs_ge).1
    have hx_le : autoSol P t₀ u₀ s 0 ≤ B_δ :=
      autoSol_coord_zero_le_add_of_tail hR hδ hu₀ hnorm hs
    have hq := quadraticEnergy_deriv_le_of_bound heq hzbar hsnn.1 hx_le
    have hsq : ‖p s‖ ^ 2 = (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 + (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 := by
      simpa only [p, PiLp.sub_apply] using norm_sq_state (p s)
    have hmin1 : k ≤ ν₁ := min_le_left _ _
    have hmin2 : k ≤ ν₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hmin3 : k ≤ ν₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hquad : k * ‖p s‖ ^ 2 ≤
        ν₁ * (autoSol P t₀ u₀ s 0 - u_bar 0) ^ 2 +
        ν₂ * (autoSol P t₀ u₀ s 1 - u_bar 1) ^ 2 +
        ν₃ * (autoSol P t₀ u₀ s 2 - u_bar 2) ^ 2 := by
      rw [hsq]
      nlinarith only [hmin1, hmin2, hmin3, sq_nonneg (autoSol P t₀ u₀ s 0 - u_bar 0),
        sq_nonneg (autoSol P t₀ u₀ s 1 - u_bar 1), sq_nonneg (autoSol P t₀ u₀ s 2 - u_bar 2)]
    change 2 * ⟪autoSol P t₀ u₀ s - u_bar, autoField P (autoSol P t₀ u₀ s)⟫ ≤ -k * ‖p s‖ ^ 2
    linarith
  have hdec := exp_neg_decay_from_two_regimes hT_nn hk hC_nn (fun _ _ ↦ sq_nonneg _)
    hnorm_cont hnorm_d htrans htail ht
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq_rhs : (K * Real.exp (-(k / 2) * (t - t₀)) * ‖u₀ - u_bar‖) ^ 2 =
      Real.exp ((C_R + k) * T_R) * ‖p t₀‖ ^ 2 * Real.exp (-k * (t - t₀)) := by
    have hp0 : p t₀ = u₀ - u_bar := by simp only [p, autoSol_init]
    rw [hp0, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring_nf
  exact hdec.trans_eq hsq_rhs.symm

/-- **Counterexample showing the necessity of the factor `2` in `HBV.CorrectedContractingCond`**:
there exist `P : AutoParams` satisfying `HBV.DfeGlobalCond P` and a state
`u₀ ∈ ODE.nonnegOrthant (Fin 3)` inside the invariant absorbing slab
`u₀ 0 + u₀ 1 ≤ P.Λ / P.muStar` such that
`HBV.CorrectedContractingCond P (mkState (P.Λ / P.μ₁) 0 0)` fails and the Euclidean quadratic
energy derivative `⟪u₀ - mkState (P.Λ / P.μ₁) 0 0, autoField P u₀⟫` is strictly positive. -/
theorem counterexample_dfeGlobalCond_quadraticEnergy_pos :
    ∃ (P : AutoParams) (u₀ : State),
      DfeGlobalCond P ∧ ¬ CorrectedContractingCond P (mkState (P.Λ / P.μ₁) 0 0) ∧
      u₀ ∈ ODE.nonnegOrthant (Fin 3) ∧ u₀ 0 + u₀ 1 ≤ P.Λ / P.muStar ∧
      0 < ⟪u₀ - mkState (P.Λ / P.μ₁) 0 0, autoField P u₀⟫ := by
  let P : AutoParams := {
    μ₁ := 1, μ₂ := 1, μ₃ := 1, β := 19 / 5, η := 1 / 2, ε := 1 / 2
    p := 1 / 50, q := 1 / 100, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  let u₀ : State := mkState (9 / 10) (1 / 10) (1 / 10)
  have hmu : P.muStar = 1 := by rw [Params.muStar_def]; norm_num [P]
  have hdgc : DfeGlobalCond P := by
    rw [dfeGlobalCond_iff, Params.effBeta_def, Params.effProd_def, hmu]
    norm_num [P]
  have hnot : ¬ CorrectedContractingCond P (mkState (P.Λ / P.μ₁) 0 0) := by
    rw [correctedContractingCond_iff, Params.effBeta_def, Params.effProd_def, hmu]
    norm_num [P]
  have hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords]
    simp only [u₀, mkState_zero, mkState_one, mkState_two]; norm_num
  have hslab : u₀ 0 + u₀ 1 ≤ P.Λ / P.muStar := by
    rw [hmu]; simp only [u₀, mkState_zero, mkState_one]; norm_num [P]
  have hpos : 0 < ⟪u₀ - mkState (P.Λ / P.μ₁) 0 0, autoField P u₀⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
      autoField_apply_zero, autoField_apply_one, autoField_apply_two,
      Params.effBeta_def, Params.effProd_def, u₀, mkState_zero, mkState_one, mkState_two]
    norm_num [P]
  exact ⟨P, u₀, hdgc, hnot, hu₀, hslab, hpos⟩

/-! ## 2. Endemic Compatibility and Diagonal Lyapunov Obstructions -/

/-- Whenever `1 ≤ P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)`, no nonnegative
state `u_bar ∈ ODE.nonnegOrthant (Fin 3)` can satisfy `HBV.EquilibriumGlobalCond P u_bar`. -/
theorem not_equilibriumGlobalCond_of_one_le_reprod {P : AutoParams}
    (hR0 : 1 ≤ P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃))
    {u_bar : State} (hu : u_bar ∈ ODE.nonnegOrthant (Fin 3)) :
    ¬ EquilibriumGlobalCond P u_bar := fun hcond ↦
  not_lt_of_ge hR0 (equilibriumGlobalCond_implies_reprod_lt_one hu hcond)

/-- **Existence and uniqueness of a nontrivial nonnegative equilibrium above threshold**: when
`1 < P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)`, there exists a unique
`u_bar ∈ ODE.nonnegOrthant (Fin 3)` satisfying `autoField P u_bar = 0` and
`u_bar ≠ mkState (P.Λ / P.μ₁) 0 0`. -/
theorem existsUnique_pos_endemic_of_one_lt_reprod {P : AutoParams}
    (hR0 : 1 < P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)) :
    ∃! u_bar : State, u_bar ∈ ODE.nonnegOrthant (Fin 3) ∧ autoField P u_bar = 0 ∧
      u_bar ≠ mkState (P.Λ / P.μ₁) 0 0 := by
  have hb : 0 < P.effBeta := P.effBeta_pos
  have hc : 0 < P.effProd := P.effProd_pos
  have hden : 0 < (P.μ₂ + P.q) * P.μ₃ := mul_pos (add_pos P.hμ₂ P.hq) P.hμ₃
  have hR_mul : (P.μ₂ + P.q) * P.μ₃ < P.effBeta * (P.Λ / P.μ₁) * P.effProd :=
    (one_lt_div hden).mp hR0
  let x_bar : ℝ := (P.μ₂ + P.q) * P.μ₃ / (P.effBeta * P.effProd)
  let y_bar : ℝ := (P.Λ - P.μ₁ * x_bar) / P.μ₂
  let z_bar : ℝ := P.effProd * y_bar / P.μ₃
  let u_bar : State := mkState x_bar y_bar z_bar
  have hx_pos : 0 < x_bar := div_pos hden (mul_pos hb hc)
  have hx_lt : P.μ₁ * x_bar < P.Λ := by
    have hmul : P.μ₁ * x_bar * (P.effBeta * P.effProd) = P.μ₁ * ((P.μ₂ + P.q) * P.μ₃) := by
      dsimp only [x_bar]; field_simp [hb.ne', hc.ne']
    have h2 : P.μ₁ * ((P.μ₂ + P.q) * P.μ₃) < P.Λ * (P.effBeta * P.effProd) := by
      have h3 := mul_lt_mul_of_pos_left hR_mul P.hμ₁
      have heq : P.μ₁ * (P.effBeta * (P.Λ / P.μ₁) * P.effProd) =
          P.Λ * (P.effBeta * P.effProd) := by
        field_simp [P.hμ₁.ne']
      linarith
    exact lt_of_mul_lt_mul_right (hmul.symm ▸ h2) (mul_pos hb hc).le
  have hy_pos : 0 < y_bar := div_pos (sub_pos.mpr hx_lt) P.hμ₂
  have hz_pos : 0 < z_bar := div_pos (mul_pos hc hy_pos) P.hμ₃
  have hu_nn : u_bar ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords, mkState_zero, mkState_one, mkState_two]
    exact ⟨hx_pos.le, hy_pos.le, hz_pos.le⟩
  have hu_eq : autoField P u_bar = 0 := by
    ext i; fin_cases i
    · change autoField P u_bar 0 = 0
      rw [autoField_apply_zero, mkState_zero, mkState_one, mkState_two]
      dsimp only [x_bar, y_bar, z_bar]
      field_simp [hb.ne', hc.ne', P.hμ₂.ne', P.hμ₃.ne']
      ring
    · change autoField P u_bar 1 = 0
      rw [autoField_apply_one, mkState_zero, mkState_one, mkState_two]
      dsimp only [x_bar, y_bar, z_bar]
      field_simp [hb.ne', hc.ne', P.hμ₂.ne', P.hμ₃.ne']
      ring
    · change autoField P u_bar 2 = 0
      rw [autoField_apply_two, mkState_one, mkState_two]
      dsimp only [z_bar]
      field_simp [P.hμ₃.ne']
      ring
  have hu_ne : u_bar ≠ mkState (P.Λ / P.μ₁) 0 0 := fun h ↦ by
    have h1 : u_bar 1 = mkState (P.Λ / P.μ₁) 0 0 1 := congrArg (fun v : State ↦ v 1) h
    rw [mkState_one, mkState_one] at h1; linarith
  refine ⟨u_bar, ⟨hu_nn, hu_eq, hu_ne⟩, fun v ⟨_, hv_eq, hv_ne⟩ ↦ ?_⟩
  have h0 : autoField P v 0 = 0 := congrArg (fun w : State ↦ w 0) hv_eq
  have h1 : autoField P v 1 = 0 := congrArg (fun w : State ↦ w 1) hv_eq
  have h2 : autoField P v 2 = 0 := congrArg (fun w : State ↦ w 2) hv_eq
  rw [autoField_apply_zero] at h0
  rw [autoField_apply_one] at h1
  rw [autoField_apply_two] at h2
  have hv1_ne : v 1 ≠ 0 := by
    intro hv1
    have hv2 : v 2 = 0 := by rw [hv1] at h2; nlinarith [P.hμ₃]
    have hv0 : v 0 = P.Λ / P.μ₁ := by
      rw [hv1, hv2] at h0; field_simp [P.hμ₁.ne']; linarith
    apply hv_ne; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  have hmul : P.effBeta * v 0 * P.effProd * v 1 = (P.μ₂ + P.q) * P.μ₃ * v 1 := by
    linear_combination P.μ₃ * h1 + (P.effBeta * v 0) * h2
  have hv0 : v 0 = x_bar := by
    have hcan := mul_right_cancel₀ hv1_ne hmul
    dsimp only [x_bar]; field_simp [hb.ne', hc.ne']; linarith
  have hv1 : v 1 = y_bar := by
    dsimp only [y_bar]; rw [hv0] at h0 h1; field_simp [P.hμ₂.ne']; linarith
  have hv2 : v 2 = z_bar := by
    dsimp only [z_bar]; rw [hv1] at h2; field_simp [P.hμ₃.ne']; linarith
  ext i; fin_cases i <;> simp [u_bar, hv0, hv1, hv2]

private noncomputable def autoJacobianCLM (P : AutoParams) (u : State) : State →L[ℝ] State :=
  let p0 : State →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : State →L[ℝ] ℝ := EuclideanSpace.proj 2
  let df0 : State →L[ℝ] ℝ :=
    (-(P.μ₁ + P.effBeta * u 2)) • p0 + P.q • p1 - (P.effBeta * u 0) • p2
  let df1 : State →L[ℝ] ℝ :=
    (P.effBeta * u 2) • p0 - (P.μ₂ + P.q) • p1 + (P.effBeta * u 0) • p2
  let df2 : State →L[ℝ] ℝ := P.effProd • p1 - P.μ₃ • p2
  (df0.smulRight (mkState 1 0 0)) + (df1.smulRight (mkState 0 1 0)) +
    (df2.smulRight (mkState 0 0 1))

private lemma hasFDerivAt_autoField_aux (P : AutoParams) (u : State) :
    HasFDerivAt (autoField P) (autoJacobianCLM P u) u := by
  let p0 : State →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : State →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : State →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : HasFDerivAt (fun x : State ↦ x 0) p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : State ↦ x 1) p1 u := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : State ↦ x 2) p2 u := p2.hasFDerivAt
  have hd0 : HasFDerivAt (fun x : State ↦ autoField P x 0)
      ((-(P.μ₁ + P.effBeta * u 2)) • p0 + P.q • p1 - (P.effBeta * u 0) • p2) u := by
    have hmul : HasFDerivAt (fun x : State ↦ (P.effBeta * x 0) * x 2)
        ((P.effBeta * u 0) • p2 + u 2 • (P.effBeta • p0)) u :=
      (hp0.const_mul P.effBeta).mul hp2
    have h_raw := (((hasFDerivAt_const P.Λ u).sub (hp0.const_mul P.μ₁)).sub hmul).add
      (hp1.const_mul P.q)
    refine h_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_fderiv ?_
    · rw [autoField_apply_zero]; simp only [Pi.add_apply, Pi.sub_apply]
    · ext v; simp [p0, p1, p2]; ring
  have hd1 : HasFDerivAt (fun x : State ↦ autoField P x 1)
      ((P.effBeta * u 2) • p0 - (P.μ₂ + P.q) • p1 + (P.effBeta * u 0) • p2) u := by
    have hmul : HasFDerivAt (fun x : State ↦ (P.effBeta * x 0) * x 2)
        ((P.effBeta * u 0) • p2 + u 2 • (P.effBeta • p0)) u :=
      (hp0.const_mul P.effBeta).mul hp2
    have h_raw := (hmul.sub (hp1.const_mul P.μ₂)).sub (hp1.const_mul P.q)
    refine h_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_) |>.congr_fderiv ?_
    · rw [autoField_apply_one]; simp only [Pi.sub_apply]
    · ext v; simp [p0, p1, p2]; ring
  have hd2 : HasFDerivAt (fun x : State ↦ autoField P x 2)
      (P.effProd • p1 - P.μ₃ • p2) u := by
    have h_raw := (hp1.const_mul P.effProd).sub (hp2.const_mul P.μ₃)
    refine h_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [autoField_apply_two]; simp only [Pi.sub_apply]
  have hcomp : autoField P = fun x : State ↦
      (autoField P x 0) • mkState 1 0 0 +
        (autoField P x 1) • mkState 0 1 0 +
        (autoField P x 2) • mkState 0 0 1 := by
    funext x; exact state_eq_basis_sum (autoField P x)
  rw [hcomp]
  exact ((hd0.smul_const (mkState 1 0 0)).fun_add (hd1.smul_const (mkState 0 1 0))).fun_add
    (hd2.smul_const (mkState 0 0 1))

/-- Coordinatewise evaluation of the Fréchet derivative `fderiv ℝ (autoField P) u v` at any
states `u, v : HBV.State`. -/
theorem fderiv_autoField_apply (P : AutoParams) (u v : State) :
    fderiv ℝ (autoField P) u v 0 =
      -(P.μ₁ + P.effBeta * u 2) * v 0 + P.q * v 1 - P.effBeta * u 0 * v 2 ∧
    fderiv ℝ (autoField P) u v 1 =
      P.effBeta * u 2 * v 0 - (P.μ₂ + P.q) * v 1 + P.effBeta * u 0 * v 2 ∧
    fderiv ℝ (autoField P) u v 2 = P.effProd * v 1 - P.μ₃ * v 2 := by
  rw [(hasFDerivAt_autoField_aux P u).fderiv]
  simp only [autoJacobianCLM, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, mkState_zero, mkState_one, mkState_two]
  exact ⟨by ring, by ring, by ring⟩

/-- **Obstruction to diagonal quadratic Lyapunov functions at a nontrivial nonnegative
equilibrium**: at any `u_bar ∈ ODE.nonnegOrthant (Fin 3)` satisfying `autoField P u_bar = 0` and
`u_bar ≠ mkState (P.Λ / P.μ₁) 0 0`, and for any real weights `w₁, w₂, w₃ : ℝ`, there exists a
nonzero perturbation `v ≠ 0` with `u_bar + v ∈ ODE.nonnegOrthant (Fin 3)` along which both the
linearized Fréchet orbital derivative and the exact nonlinear orbital derivative of the diagonal
quadratic form `w₁ X² + w₂ Y² + w₃ Z²` are nonnegative. -/
theorem no_diagonal_quadratic_lyapunov_at_endemicEq {P : AutoParams}
    {u_bar : State} (hu_nn : u_bar ∈ ODE.nonnegOrthant (Fin 3))
    (hu_eq : autoField P u_bar = 0) (hu_ne : u_bar ≠ mkState (P.Λ / P.μ₁) 0 0)
    (w₁ w₂ w₃ : ℝ) :
    ∃ v : State, v ≠ 0 ∧ u_bar + v ∈ ODE.nonnegOrthant (Fin 3) ∧
      0 ≤ w₁ * v 0 * fderiv ℝ (autoField P) u_bar v 0 +
          w₂ * v 1 * fderiv ℝ (autoField P) u_bar v 1 +
          w₃ * v 2 * fderiv ℝ (autoField P) u_bar v 2 ∧
      0 ≤ w₁ * v 0 * autoField P (u_bar + v) 0 +
          w₂ * v 1 * autoField P (u_bar + v) 1 +
          w₃ * v 2 * autoField P (u_bar + v) 2 := by
  have h0 : autoField P u_bar 0 = 0 := congrArg (fun w : State ↦ w 0) hu_eq
  have h1 : autoField P u_bar 1 = 0 := congrArg (fun w : State ↦ w 1) hu_eq
  have h2 : autoField P u_bar 2 = 0 := congrArg (fun w : State ↦ w 2) hu_eq
  rw [autoField_apply_zero] at h0
  rw [autoField_apply_one] at h1
  rw [autoField_apply_two] at h2
  have hu1_ne : u_bar 1 ≠ 0 := by
    intro hu1
    have hu2 : u_bar 2 = 0 := by rw [hu1] at h2; nlinarith [P.hμ₃]
    have hu0 : u_bar 0 = P.Λ / P.μ₁ := by
      rw [hu1, hu2] at h0; field_simp [P.hμ₁.ne']; linarith
    apply hu_ne; ext i; fin_cases i <;> simp [hu0, hu1, hu2]
  have h_id : P.effBeta * u_bar 0 * P.effProd = (P.μ₂ + P.q) * P.μ₃ :=
    mul_right_cancel₀ hu1_ne (by linear_combination P.μ₃ * h1 + (P.effBeta * u_bar 0) * h2)
  let v : State := mkState 0 P.μ₃ P.effProd
  have hv0 : v 0 = 0 := mkState_zero 0 P.μ₃ P.effProd
  have hv1 : v 1 = P.μ₃ := mkState_one 0 P.μ₃ P.effProd
  have hv2 : v 2 = P.effProd := mkState_two 0 P.μ₃ P.effProd
  have hv_ne : v ≠ 0 := fun h ↦ by
    have hv1_z : v 1 = 0 := congrArg (fun w : State ↦ w 1) h
    linarith [hv1, hv1_z, P.hμ₃]
  have huv_nn : u_bar + v ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords] at hu_nn ⊢
    simp only [PiLp.add_apply, hv0, hv1, hv2]
    exact ⟨by linarith [hu_nn.1], by linarith [hu_nn.2.1, P.hμ₃],
      by linarith [hu_nn.2.2, P.effProd_pos]⟩
  obtain ⟨_, hdf1, hdf2⟩ := fderiv_autoField_apply P u_bar v
  have hlin_zero : w₁ * v 0 * fderiv ℝ (autoField P) u_bar v 0 +
      w₂ * v 1 * fderiv ℝ (autoField P) u_bar v 1 +
      w₃ * v 2 * fderiv ℝ (autoField P) u_bar v 2 = 0 := by
    rw [hdf1, hdf2, hv0, hv1, hv2]
    linear_combination (w₂ * P.μ₃) * h_id
  have hnl_zero : w₁ * v 0 * autoField P (u_bar + v) 0 +
      w₂ * v 1 * autoField P (u_bar + v) 1 +
      w₃ * v 2 * autoField P (u_bar + v) 2 = 0 := by
    have haf1 : autoField P (u_bar + v) 1 = 0 := by
      rw [autoField_apply_one, PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, hv0, hv1, hv2,
        add_zero]
      linear_combination h1 + h_id
    have haf2 : autoField P (u_bar + v) 2 = 0 := by
      rw [autoField_apply_two, PiLp.add_apply, PiLp.add_apply, hv1, hv2]
      linear_combination h2
    rw [hv0, haf1, haf2]
    ring
  exact ⟨v, hv_ne, huv_nn, hlin_zero.ge, hnl_zero.ge⟩

/-- **Non-global-attractivity of the nontrivial equilibrium on `ODE.nonnegOrthant (Fin 3)`**:
whenever `1 < P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)`, the disease-free
equilibrium `u₀ = mkState (P.Λ / P.μ₁) 0 0` lies in `ODE.nonnegOrthant (Fin 3)`, remains
constant along `HBV.autoSol P 0 u₀`, and does not converge to the unique nontrivial nonnegative
equilibrium `u_bar`. -/
theorem endemicEq_not_globally_stable_on_nonnegOrthant {P : AutoParams}
    (hR0 : 1 < P.effBeta * (P.Λ / P.μ₁) * P.effProd / ((P.μ₂ + P.q) * P.μ₃)) :
    ∃ u₀ u_bar : State, u₀ ∈ ODE.nonnegOrthant (Fin 3) ∧ u_bar ∈ ODE.nonnegOrthant (Fin 3) ∧
      autoField P u_bar = 0 ∧ u_bar ≠ mkState (P.Λ / P.μ₁) 0 0 ∧
      (∀ t ≥ (0 : ℝ), autoSol P 0 u₀ t = u₀) ∧
      ¬ Tendsto (fun t ↦ autoSol P 0 u₀ t) atTop (𝓝 u_bar) := by
  obtain ⟨u_bar, ⟨hu_nn, hu_eq, hu_ne⟩, _⟩ := existsUnique_pos_endemic_of_one_lt_reprod hR0
  let u₀ : State := mkState (P.Λ / P.μ₁) 0 0
  have hu₀_nn : u₀ ∈ ODE.nonnegOrthant (Fin 3) := by
    dsimp only [u₀]; rw [← dfe_def P]; exact dfe_mem_nonnegOrthant P
  have hconst : ∀ t ≥ (0 : ℝ), autoSol P 0 u₀ t = u₀ := fun t ht ↦ autoSol_dfe P 0 ht
  refine ⟨u₀, u_bar, hu₀_nn, hu_nn, hu_eq, hu_ne, hconst, fun hlim ↦ ?_⟩
  have hcon : Tendsto (fun _ : ℝ ↦ u₀) atTop (𝓝 u_bar) :=
    hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hconst t ht)
  exact hu_ne (tendsto_nhds_unique tendsto_const_nhds hcon).symm

/-! ## 3. Parameter Table Verifications and Printed Endemic Condition Disproof -/

/-- For the concrete positive parameter tuple `Λ = 98135 / 10000`, `μ₁ = 2`, `μ₂ = 3`,
`μ₃ = 7`, `β = 1 / 5`, `η = 1 / 5`, `ε = 1 / 2`, `p = 1 / 100`, `q = 5`, the sufficient
condition `HBV.DfeGlobalCond P` fails, yet `HBV.basicReprodNum P < 1`, the absorbing-rate
subthreshold inequality `P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃` holds,
and `HBV.dfe P` is globally exponentially attractive on `ODE.nonnegOrthant (Fin 3)`. -/
theorem table2_not_dfeGlobalCond_yet_reprod_lt_one :
    ∃ P : AutoParams,
      P.Λ = 98135 / 10000 ∧ P.μ₁ = 2 ∧ P.μ₂ = 3 ∧ P.μ₃ = 7 ∧ P.β = 1 / 5 ∧
      P.η = 1 / 5 ∧ P.ε = 1 / 2 ∧ P.p = 1 / 100 ∧ P.q = 5 ∧
      ¬ DfeGlobalCond P ∧ basicReprodNum P < 1 ∧
      P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ ∧
      ∃ α > (0 : ℝ), ∀ (t₀ : ℝ) (u₀ : State), u₀ ∈ ODE.nonnegOrthant (Fin 3) →
        (∃ C ≥ (0 : ℝ), ∀ t ≥ t₀,
          ‖autoSol P t₀ u₀ t - dfe P‖ ≤ C * Real.exp (-α * (t - t₀))) ∧
        Tendsto (fun t ↦ autoSol P t₀ u₀ t) atTop (𝓝 (dfe P)) := by
  let P : AutoParams := {
    μ₁ := 2, μ₂ := 3, μ₃ := 7, β := 1 / 5, η := 1 / 5, ε := 1 / 2
    p := 1 / 100, q := 5, Λ := 98135 / 10000
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  have hmu : P.muStar = 2 := by rw [Params.muStar_def]; norm_num [P]
  have hnot : ¬ DfeGlobalCond P := fun h ↦ by
    have h1 := (dfeGlobalCond_iff.mp h).1
    rw [Params.effBeta_def, hmu] at h1
    norm_num [P] at h1
  have hR0 : basicReprodNum P < 1 := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]
    norm_num [P]
  have hstar : P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ := by
    rw [Params.effBeta_def, Params.effProd_def, hmu]
    norm_num [P]
  have hattr := globalExpAttractivity_dfe_of_subthreshold_star hstar
  rw [← dfe_def P] at hattr
  exact ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnot, hR0, hstar, hattr⟩

/-- The concrete positive parameter tuple `Λ = 100`, `μ₁ = 5`, `μ₂ = 7`, `μ₃ = 2`,
`β = 7 / 10`, `η = 1 / 5`, `ε = 1 / 5`, `p = 2`, `q = 6` violates `HBV.PaperEndemicCond P`. -/
theorem table3_not_paperEndemicCond :
    ∃ P : AutoParams,
      P.Λ = 100 ∧ P.μ₁ = 5 ∧ P.μ₂ = 7 ∧ P.μ₃ = 2 ∧ P.β = 7 / 10 ∧
      P.η = 1 / 5 ∧ P.ε = 1 / 5 ∧ P.p = 2 ∧ P.q = 6 ∧ ¬ PaperEndemicCond P := by
  let P : AutoParams := {
    μ₁ := 5, μ₂ := 7, μ₃ := 2, β := 7 / 10, η := 1 / 5, ε := 1 / 5, p := 2, q := 6, Λ := 100
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  refine ⟨P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h ↦ ?_⟩
  rw [paperEndemicCond_iff] at h
  have hmu : P.muStar = 5 := by rw [Params.muStar_def]; norm_num [P]
  have h3 := h.2.2
  rw [Params.effProd_def, Params.effBeta_def, hmu] at h3
  norm_num [P] at h3

/-- **Counterexample to `HBV.PaperEndemicCond`**: there exists a positive parameter tuple
`P : AutoParams` with `P.p ≠ 1` satisfying `HBV.PaperEndemicCond P` for which
`HBV.basicReprodNum P < 1`, `HBV.paperEndemicEq P` lies outside `ODE.nonnegOrthant (Fin 3)` and
satisfies `autoField P (paperEndemicEq P) ≠ 0`, and the forward trajectory from `mkState 1 1 1`
converges to `HBV.dfe P` rather than `HBV.paperEndemicEq P`. -/
theorem counterexample_paperEndemicCond_false_and_DFE_convergent :
    ∃ P : AutoParams, P.p ≠ 1 ∧ PaperEndemicCond P ∧ basicReprodNum P < 1 ∧
      paperEndemicEq P ∉ ODE.nonnegOrthant (Fin 3) ∧
      autoField P (paperEndemicEq P) ≠ 0 ∧
      Tendsto (fun t ↦ autoSol P 0 (mkState 1 1 1) t) atTop (𝓝 (dfe P)) ∧
      ¬ Tendsto (fun t ↦ autoSol P 0 (mkState 1 1 1) t) atTop (𝓝 (paperEndemicEq P)) := by
  let P : AutoParams := {
    μ₁ := 5, μ₂ := 3, μ₃ := 10, β := 1, η := 1 / 2, ε := 1 / 2, p := 2, q := 1, Λ := 1
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num, hΛ := by norm_num
  }
  have hp_ne : P.p ≠ 1 := by norm_num [P]
  have hmu : P.muStar = 3 := by rw [Params.muStar_def]; norm_num [P]
  have hcond : PaperEndemicCond P := by
    rw [paperEndemicCond_iff, Params.effBeta_def, Params.effProd_def, hmu]
    norm_num [P]
  have hstar : P.effBeta * (P.Λ / P.muStar) * P.effProd < (P.μ₂ + P.q) * P.μ₃ := by
    rw [Params.effBeta_def, Params.effProd_def, hmu]
    norm_num [P]
  have hR0 : basicReprodNum P < 1 := by
    rw [basicReprodNum_def, Params.effBeta_def, Params.effProd_def]
    norm_num [P]
  have hnot_nn : paperEndemicEq P ∉ ODE.nonnegOrthant (Fin 3) := fun h ↦ by
    have h1 := (mem_nonnegOrthant_iff_coords.mp h).2.1
    rw [paperEndemicEq_one] at h1
    norm_num [P] at h1
  have hnot_eq : autoField P (paperEndemicEq P) ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : State ↦ v 2) h
    rw [autoField_apply_two, paperEndemicEq_one, paperEndemicEq_two, Params.effProd_def] at h2
    norm_num [P] at h2
  have hu₀_nn : mkState 1 1 1 ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [mem_nonnegOrthant_iff_coords, mkState_zero, mkState_one, mkState_two]; norm_num
  have hconv : Tendsto (fun t ↦ autoSol P 0 (mkState 1 1 1) t) atTop (𝓝 (dfe P)) := by
    rw [dfe_def P]
    exact ((globalExpAttractivity_dfe_of_subthreshold_star hstar).choose_spec.2 0
      (mkState 1 1 1) hu₀_nn).2
  have hne : dfe P ≠ paperEndemicEq P := fun h ↦ by
    have h0 := congrArg (fun v : State ↦ v 0) h
    rw [dfe_zero, paperEndemicEq_zero] at h0
    norm_num [P] at h0
  exact ⟨P, hp_ne, hcond, hR0, hnot_nn, hnot_eq, hconv,
    fun hlim ↦ hne (tendsto_nhds_unique hconv hlim)⟩

end HBV

end Papers.arxiv_2305_08210

end
