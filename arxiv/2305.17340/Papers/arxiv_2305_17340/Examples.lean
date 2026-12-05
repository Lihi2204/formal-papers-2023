module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Convex-Concave Saddle-Point Problems", arXiv:2305.17340,
   https://arxiv.org/abs/2305.17340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2305_17340.Algorithm
public import Papers.arxiv_2305_17340.BilinearAlgorithm
public import Papers.arxiv_2305_17340.Defs

import PaperLib.Optimization.FirstOrder.OperatorSaddlePoint
import PaperLib.Optimization.GameTheory.VariationalInequality
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Papers.arxiv_2305_17340.MainTheorems
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Numerical Experiment Models, Step-Size Erratum, and Joint Witnesses (`arXiv:2305.17340`, §5)

This module formalizes the mathematical optimization models and parameter schedules in Section 5 of
Hui Ouyang's *Alternating Proximity Mapping Method for Convex-Concave Saddle-Point Problems*
(`arXiv:2305.17340`), together with a counterexample and index-shifted repair for the Section 5
step-size formulas and non-degenerate joint non-vacuity witnesses for the main convergence
theorems.

## Main declarations

* `Papers.arxiv_2305_17340.section5StepSizeLiteral`,
  `Papers.arxiv_2305_17340.section5BetaLiteral`,
  `Papers.arxiv_2305_17340.section5AlphaPartial`,
  `Papers.arxiv_2305_17340.not_section5_stepsize_literal`,
  `Papers.arxiv_2305_17340.section5Step`, `Papers.arxiv_2305_17340.section5Beta`,
  `Papers.arxiv_2305_17340.section5Alpha`,
  `Papers.arxiv_2305_17340.section5_stepsize_admissible`: Section 5 parameter counterexample
  at `k = 0` (`\tau_0 = 0`, `\alpha_{-1} < 0` on single-shift) and shifted `(k + 3)` repair.
* `Papers.arxiv_2305_17340.matrixGameCLM`, `Papers.arxiv_2305_17340.matrixGame2x2`,
  `Papers.arxiv_2305_17340.example_matrix_game_proximal_updates`,
  `Papers.arxiv_2305_17340.example_matrix_game_2x2_saddle`,
  `Papers.arxiv_2305_17340.matrix_game_2x2_convergence_witness`: Section 5.1 matrix game,
  simplex-projection APMM updates, exact `2 × 2` saddle value `5/3`, and full convergence witness.
* `Papers.arxiv_2305_17340.example_lp_section5_witness`: Section 5.2 inequality-form LP
  Lagrangian saddle-point and convergence witness.
* `Papers.arxiv_2305_17340.l1LsCoupling`, `Papers.arxiv_2305_17340.l1LsPrimalG`,
  `Papers.arxiv_2305_17340.l1LsDualH`, `Papers.arxiv_2305_17340.l1LsDualSet`,
  `Papers.arxiv_2305_17340.l1Ls_regularity`,
  `Papers.arxiv_2305_17340.example_l1Ls_section5_witness`: Section 5.3 `\ell_1`-regularized
  least-squares Lagrangian decomposition, regularity, and concrete convergence witness.

## Source correspondence

* `ccspp_proximity.tex` (Section 5, lines 2215–2667): Section 5 parameter formula
  (`lines 2247–2255`), Section 5.1 matrix game (`\label{subsection:matrixgame}`, lines
  2283–2329), Section 5.2 inequality LP (lines 2442–2450), and Section 5.3 `\ell_1`-regularized
  least squares (`\label{subsubsection:example:lsl1}`, lines 2569–2588).

## Formalization Notes

* Section 5 (`ccspp_proximity.tex:2247-2255`, repeated at lines 2320–2321, 2350–2352,
  2468–2469, 2497–2498, 2594–2595, 2621–2622): the literal formula
  `\tau_k = \sigma_k = (1 / (4 ‖K‖))(1 - 1/(k + 1))`, `1 - \alpha_k = \beta_k = 2 √(1/(k(k+1)))`
  yields `\tau_0 = \sigma_0 = 0` and divides by `0` at `k = 0`; moreover, shifting by only `k + 1`
  makes `\alpha_{-1} = 1 - √2 < 0`, violating `\alpha_{-1} ≥ 0`. Shifting by `k + 3` fixes all
  hypotheses of `theorem_convergencef` and `theorem_pointsconvergence_finite_dim`.
-/

public section

open Filter Finset Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2305_17340

/-! ### Section 5 step-size counterexample and shifted `(k + 3)` repair -/

section Section5StepSizes

/-- Literal step-size formula from Section 5 (`ccspp_proximity.tex:2248`):
`\tau_k = (1 / (4 normK)) * (1 - 1 / (k + 1))`, which vanishes at `k = 0`. -/
noncomputable def section5StepSizeLiteral (normK : ℝ) (k : ℕ) : ℝ :=
  1 / (4 * normK) * (1 - 1 / ((k : ℝ) + 1))

/-- Definitional unfolding of `section5StepSizeLiteral`. -/
theorem section5StepSizeLiteral_def (normK : ℝ) (k : ℕ) :
    section5StepSizeLiteral normK k = 1 / (4 * normK) * (1 - 1 / ((k : ℝ) + 1)) :=
  (rfl)

/-- At `k = 0`, `section5StepSizeLiteral normK 0 = 0`. -/
@[simp, grind =]
theorem section5StepSizeLiteral_zero (normK : ℝ) :
    section5StepSizeLiteral normK 0 = 0 := by
  simp [section5StepSizeLiteral_def]

/-- Literal extrapolation formula `2 √(1 / (k (k + 1)))` from Section 5. -/
noncomputable def section5BetaLiteral (k : ℕ) : ℝ :=
  2 * Real.sqrt (1 / ((k : ℝ) * ((k : ℝ) + 1)))

/-- Single-shifted formula `1 - 2 √(1 / ((m + 2)(m + 3)))`, negative at `m = -1`. -/
noncomputable def section5AlphaPartial (m : ℤ) : ℝ :=
  1 - 2 * Real.sqrt (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)))

/-- **Counterexample (Section 5 step sizes, `ccspp_proximity.tex:2248-2255`)**:
for any nonzero operator `K`, the literal Section 5 formula gives `\tau_0 = 0` (not positive,
whereas `\tau_1 > 0`), `\beta_0 = 0`, and a single index shift gives
`\alpha_{-1} = 1 - √2 < 0`. -/
theorem not_section5_stepsize_literal {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (hK : K ≠ 0) :
    ¬ (0 < section5StepSizeLiteral ‖K‖ 0) ∧
      0 < section5StepSizeLiteral ‖K‖ 1 ∧
      section5BetaLiteral 0 = 0 ∧
      section5AlphaPartial (-1) < 0 := by
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  refine ⟨by simp, ?_, by simp [section5BetaLiteral], ?_⟩
  · rw [section5StepSizeLiteral_def]
    have hpos : (0 : ℝ) < 1 - 1 / ((1 : ℝ) + 1) := by norm_num
    exact mul_pos (by positivity) (by simpa using hpos)
  · simp only [section5AlphaPartial, Int.cast_neg, Int.cast_one]
    norm_num
    have hsq : 1 < 2 * (Real.sqrt 2)⁻¹ := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      rw [← div_eq_mul_inv, one_lt_div hpos]
      nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), hpos]
    linarith

/-- Index-shifted Section 5 step size `\tau_k = (1 / (4 normK)) * (1 - 1 / (k + 3))` in `ℝ≥0`. -/
noncomputable def section5Step (normK : ℝ) (k : ℕ) : ℝ≥0 :=
  Real.toNNReal (1 / (4 * normK) * (1 - 1 / ((k : ℝ) + 3)))

/-- Index-shifted Section 5 extrapolation `\beta_k = 2 √(1 / ((k + 2)(k + 3)))`. -/
noncomputable def section5Beta (k : ℕ) : ℝ :=
  2 * Real.sqrt (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)))

/-- Index-shifted Section 5 extrapolation `\alpha_m = 1 - 2 √(1 / ((m + 3)(m + 4)))` for
`m ≥ -1` (and `0` otherwise). -/
noncomputable def section5Alpha (m : ℤ) : ℝ :=
  if -1 ≤ m then 1 - 2 * Real.sqrt (1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) else 0

/-- Coercion of `section5Step` to `ℝ` for positive `normK`. -/
theorem section5Step_coe {normK : ℝ} (hK : 0 < normK) (k : ℕ) :
    (section5Step normK k : ℝ) = 1 / (4 * normK) * (1 - 1 / ((k : ℝ) + 3)) := by
  refine Real.coe_toNNReal _ (mul_nonneg (by positivity) ?_)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 3 := by linarith
  have hinv : 1 / ((k : ℝ) + 3) ≤ 1 := div_le_one_of_le₀ hk (by positivity)
  linarith

/-- Positivity of `section5Step` for `0 < normK`. -/
theorem section5Step_pos {normK : ℝ} (hK : 0 < normK) (k : ℕ) :
    0 < section5Step normK k := by
  rw [← NNReal.coe_pos, section5Step_coe hK]
  have h1 : 1 / ((k : ℝ) + 3) < 1 := div_lt_one (by positivity) |>.mpr (by linarith)
  exact mul_pos (by positivity) (sub_pos.mpr h1)

/-- Monotone lower bound `(section5Step normK 0 : ℝ) ≤ section5Step normK k`. -/
theorem section5Step_ge_zero {normK : ℝ} (hK : 0 < normK) (k : ℕ) :
    1 / (6 * normK) ≤ (section5Step normK k : ℝ) := by
  rw [section5Step_coe hK]
  have h3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith
  have hinv : 1 / ((k : ℝ) + 3) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) h3
  have hsub : (2 : ℝ) / 3 ≤ 1 - 1 / ((k : ℝ) + 3) := by linarith
  have hmul : 1 / (4 * normK) * (2 / 3) ≤ 1 / (4 * normK) * (1 - 1 / ((k : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_left hsub (by positivity)
  refine le_trans (le_of_eq ?_) hmul
  field_simp [hK.ne']
  norm_num

/-- Nonnegativity and upper bound of `section5Beta`. -/
theorem section5Beta_bounds (k : ℕ) :
    0 ≤ section5Beta k ∧ section5Beta k ≤ 1 := by
  refine ⟨mul_nonneg zero_le_two (Real.sqrt_nonneg _), ?_⟩
  have hden : (6 : ℝ) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hinv : 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ 1 / 4 :=
    (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)
  have hsq : Real.sqrt (1 / (((k : ℝ) + 2) * ((k : ℝ) + 3))) ≤ Real.sqrt (1 / 4) :=
    Real.sqrt_le_sqrt hinv
  have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only [section5Beta]
  linarith

/-- Nonnegativity and upper bound of `section5Alpha` at `m ≥ -1` (and all `m : ℤ`). -/
theorem section5Alpha_bounds (m : ℤ) :
    0 ≤ section5Alpha m ∧ section5Alpha m ≤ 1 := by
  dsimp only [section5Alpha]
  split_ifs with hm
  · have hm' : (-1 : ℝ) ≤ m := by exact_mod_cast hm
    have hden : (6 : ℝ) ≤ ((m : ℝ) + 3) * ((m : ℝ) + 4) := by nlinarith
    have hinv : 1 / (((m : ℝ) + 3) * ((m : ℝ) + 4)) ≤ 1 / 4 :=
      (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num)
    have hsq : Real.sqrt (1 / (((m : ℝ) + 3) * ((m : ℝ) + 4))) ≤ Real.sqrt (1 / 4) :=
      Real.sqrt_le_sqrt hinv
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 / (((m : ℝ) + 3) * ((m : ℝ) + 4)))]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Admissibility theorem: for any nonzero bounded linear operator `K`, the shifted Section 5
schedule `(section5Step ‖K‖, section5Step ‖K‖, section5Alpha, section5Beta)` satisfies every
step-size, recurrence, boundedness, infimum, and limsup assumption of `theorem_convergencef`
and `theorem_pointsconvergence_finite_dim`. -/
theorem section5_stepsize_admissible {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (K : H₁ →L[ℝ] H₂) (hK : K ≠ 0) :
    let τ := section5Step ‖K‖
    let α := section5Alpha
    let β := section5Beta
    (∀ k, 0 < τ k) ∧
      (∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ)) ∧
      (∀ i : ℕ, ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ)) ∧
      atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)) ∧
      ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2 ∧
      (∀ k : ℕ, 0 ≤ α (k : ℤ)) ∧
      (∀ k : ℕ, 0 ≤ β k) ∧
      BddAbove (Set.range fun k : ℕ ↦ α (k : ℤ)) ∧
      BddAbove (Set.range β) ∧
      0 < ⨅ k, (τ k : ℝ) := by
  intro τ α β
  have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK
  have hτ_pos : ∀ k, 0 < τ k := fun k ↦ section5Step_pos hKpos k
  have hinv_tau : ∀ j : ℕ, 1 / (τ j : ℝ) = 4 * ‖K‖ * ((j : ℝ) + 3) / ((j : ℝ) + 2) :=
    fun j ↦ by
      rw [section5Step_coe hKpos j]
      have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hj3 : (0 : ℝ) < (j : ℝ) + 3 := by positivity
      have hsub : 1 - 1 / ((j : ℝ) + 3) = ((j : ℝ) + 2) / ((j : ℝ) + 3) := by
        field_simp
        ring
      rw [hsub]
      field_simp
  have hbeta : ∀ i : ℕ, ‖K‖ * β i ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ) := by
    intro i
    rw [hinv_tau i, hinv_tau (i + 1)]
    have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    have hi3 : (0 : ℝ) < (i : ℝ) + 3 := by positivity
    have hβ_sq : β i ^ 2 = 4 / (((i : ℝ) + 2) * ((i : ℝ) + 3)) := by
      dsimp only [β, section5Beta]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hβ_sq]
    push_cast
    rw [show ((i : ℝ) + 1) + 2 = (i : ℝ) + 3 by ring,
      show ((i : ℝ) + 1) + 3 = (i : ℝ) + 4 by ring]
    field_simp [hi2.ne', hi3.ne']
    ring
  have halpha_eq : ∀ i : ℕ, 1 - α ((i : ℤ) - 1) = β i := fun i ↦ by
    have hi : (-1 : ℤ) ≤ (i : ℤ) - 1 := by omega
    dsimp only [α, section5Alpha, β, section5Beta]
    rw [ite_eq_left hi]
    push_cast
    ring_nf
  have halpha : ∀ i : ℕ,
      ‖K‖ * (1 - α ((i : ℤ) - 1)) ^ 2 = 1 / (τ i : ℝ) - 1 / (τ (i + 1) : ℝ) :=
    fun i ↦ by rw [halpha_eq i]; exact hbeta i
  have hlim : Tendsto (fun i : ℕ ↦ (τ i : ℝ)) atTop (𝓝 (1 / (4 * ‖K‖))) := by
    have heq : (fun i : ℕ ↦ (τ i : ℝ)) =
        fun i : ℕ ↦ 1 / (4 * ‖K‖) * (1 - 1 / ((i : ℝ) + 3)) :=
      funext fun i ↦ section5Step_coe hKpos i
    rw [heq]
    have hinv : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := 1 / (4 * ‖K‖))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun i ↦ (τ i : ℝ)) := by
    refine ⟨1 / (4 * ‖K‖), eventually_atTop.mpr ⟨0, fun i _ ↦ ?_⟩⟩
    dsimp only [τ]
    rw [section5Step_coe hKpos i]
    have hinv : (0 : ℝ) ≤ 1 / ((i : ℝ) + 3) := by positivity
    have hle : 1 - 1 / ((i : ℝ) + 3) ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_one _)
  have hlimsup : Filter.limsup (fun i ↦ (τ i : ℝ)) atTop = 1 / (4 * ‖K‖) :=
    hlim.limsup_eq
  have hKτ : ‖K‖ * Filter.limsup (fun i ↦ (τ i : ℝ)) atTop < 1 / 2 := by
    rw [hlimsup]
    have hmul : ‖K‖ * (1 / (4 * ‖K‖)) = 1 / 4 := by
      field_simp [hKpos.ne']
    linarith
  have hα_nn : ∀ k : ℕ, 0 ≤ α (k : ℤ) := fun k ↦ (section5Alpha_bounds (k : ℤ)).1
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun k ↦ (section5Beta_bounds k).1
  have hα_bdd : BddAbove (Set.range fun k : ℕ ↦ α (k : ℤ)) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (section5Alpha_bounds (k : ℤ)).2⟩
  have hβ_bdd : BddAbove (Set.range β) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (section5Beta_bounds k).2⟩
  have hinf : 0 < ⨅ k, (τ k : ℝ) := by
    refine lt_of_lt_of_le (by positivity) (le_ciInf fun k ↦ section5Step_ge_zero hKpos k)
  exact ⟨hτ_pos, hbeta, halpha, hbdd, hKτ, hα_nn, hβ_nn, hα_bdd, hβ_bdd, hinf⟩

private theorem exists_apmmSeq_section5_convergent {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [FiniteDimensional ℝ H₂]
    {K : H₁ →L[ℝ] H₂} (hK : K ≠ 0) {g : H₁ → EReal} {h : H₂ → EReal}
    {X : Set H₁} {Y : Set H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hh_bot : ∀ z, h z ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hh_lsc : LowerSemicontinuous h)
    {x₀ : H₁} {y₀ : H₂} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y)
    {xStar : H₁} {yStar : H₂} (hsad : IsBilinearSaddlePoint K g h X Y xStar yStar) :
    let τ := section5Step ‖K‖
    let α := section5Alpha
    let β := section5Beta
    ∃ xSeq ySeq, xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧
      IsBilinearApmmSeq K g h X Y τ τ α β xSeq ySeq ∧
      Tendsto (fun k ↦ fBilinear K g h (apmmAvg xSeq k) (apmmAvg ySeq k))
        atTop (𝓝 (fBilinear K g h xStar yStar)) ∧
      ∃ xBar yBar, IsBilinearSaddlePoint K g h X Y xBar yBar ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 yBar) := by
  intro τ α β
  obtain ⟨xSeq, ySeq, hx0, hy0, hseq⟩ :=
    exists_isBilinearApmmSeq K g h X Y τ τ α β hx₀ hy₀
  obtain ⟨hτ_pos, hbeta, halpha, hbdd, hKτ, hα_nn, hβ_nn, hα_bdd, hβ_bdd, hinf⟩ :=
    section5_stepsize_admissible K hK
  have hcf := theorem_convergencef hX_closed hX_conv hY_closed hY_conv hg_bot hg_conv hg_lsc
    hh_bot hh_conv hh_lsc hτ_pos hτ_pos hseq hsad hbeta halpha hbdd hbdd hKτ hKτ
  have hpc := theorem_pointsconvergence_finite_dim hX_closed hX_conv hY_closed hY_conv
    hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc hτ_pos hτ_pos hseq hsad hbeta halpha
    hbdd hbdd hKτ hKτ hα_nn hβ_nn hα_bdd hβ_bdd hinf hinf
  exact ⟨xSeq, ySeq, hx0, hy0, hseq, hcf.2.2.2, hpc⟩

end Section5StepSizes

/-! ### Section 5.1: Matrix game -/

section MatrixGame

/-- Continuous linear map induced by a finite matrix `C : Matrix ι κ ℝ` on Euclidean spaces. -/
noncomputable def matrixGameCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i ↦ ∑ j : κ, C i j * y j)
      map_add' := fun y₁ y₂ ↦ by
        ext i; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }

/-- Evaluation formula for `matrixGameCLM`. -/
theorem matrixGameCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) (y : EuclideanSpace ℝ κ) (i : ι) :
    matrixGameCLM C y i = ∑ j : κ, C i j * y j := by
  dsimp only [matrixGameCLM]
  rfl

/-- **Section 5.1 Matrix-game proximal updates**:
for `K = (matrixGameCLM C).adjoint`, `g = 0`, `h = 0`, and probability simplices
`X = Optimization.stdSimplex ι`, `Y = Optimization.stdSimplex κ`, the bilinear APMM steps reduce
explicitly to Euclidean projections onto the probability simplex via `Optimization.projSimplex`. -/
theorem example_matrix_game_proximal_updates {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    {τ σ : ℕ → ℝ≥0} (hτ : ∀ k, 0 < τ k) (hσ : ∀ k, 0 < σ k)
    (α : ℤ → ℝ) (β : ℕ → ℝ) (xSeq : ℕ → EuclideanSpace ℝ ι) (ySeq : ℕ → EuclideanSpace ℝ κ) :
    let K := (matrixGameCLM C).adjoint
    IsBilinearApmmSeq K 0 0 (Optimization.stdSimplex ι) (Optimization.stdSimplex κ)
        τ σ α β xSeq ySeq ↔
      xSeq 0 ∈ Optimization.stdSimplex ι ∧ ySeq 0 ∈ Optimization.stdSimplex κ ∧ ∀ k : ℕ,
        ySeq (k + 1) = Optimization.projSimplex (ySeq k + (σ k : ℝ) • K (apmmXBar xSeq α k)) ∧
        xSeq (k + 1) =
          Optimization.projSimplex (xSeq k - (τ k : ℝ) • K.adjoint (apmmYBar ySeq β (k + 1))) := by
  intro K
  rw [isBilinearApmmSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hy_eq : ((0 : EuclideanSpace ℝ κ → EReal) +
      TauCeti.erealIndicator (Optimization.stdSimplex κ)) =
      PrimalDualSplitting.tiltedIndicator (Optimization.stdSimplex κ) 0 := by
    ext y; simp [PrimalDualSplitting.tiltedIndicator_def]
  have hx_eq : ((0 : EuclideanSpace ℝ ι → EReal) +
      TauCeti.erealIndicator (Optimization.stdSimplex ι)) =
      PrimalDualSplitting.tiltedIndicator (Optimization.stdSimplex ι) 0 := by
    ext x; simp [PrimalDualSplitting.tiltedIndicator_def]
  rw [hy_eq, hx_eq,
    PrimalDualSplitting.proximalOp_tiltedIndicator Optimization.stdSimplex_nonempty
      Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex 0 _ (hσ k),
    PrimalDualSplitting.proximalOp_tiltedIndicator Optimization.stdSimplex_nonempty
      Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex 0 _ (hτ k)]
  simp only [smul_zero, sub_zero]
  have hproj_y : ∀ v : EuclideanSpace ℝ κ,
      GameTheory.hilbertProjection (Optimization.stdSimplex κ) Optimization.stdSimplex_nonempty
        Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex v =
        Optimization.projSimplex v := fun v ↦ by
    rw [Optimization.eq_projSimplex_iff]
    exact (GameTheory.eq_hilbertProjection_iff Optimization.stdSimplex_nonempty
      Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex).mp rfl
  have hproj_x : ∀ v : EuclideanSpace ℝ ι,
      GameTheory.hilbertProjection (Optimization.stdSimplex ι) Optimization.stdSimplex_nonempty
        Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex v =
        Optimization.projSimplex v := fun v ↦ by
    rw [Optimization.eq_projSimplex_iff]
    exact (GameTheory.eq_hilbertProjection_iff Optimization.stdSimplex_nonempty
      Optimization.isComplete_stdSimplex Optimization.convex_stdSimplex).mp rfl
  rw [hproj_y, hproj_x]

/-- Concrete `2 × 2` payoff matrix `C = [[1, 2], [3, 1]]` from Section 5.1
(`ccspp_proximity.tex:2298-2301`). -/
def matrixGame2x2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![3, 1]]

/-- **Section 5.1 concrete `2 × 2` saddle point**: for `C = [[1, 2], [3, 1]]` on
`Δ₂ × Δ₂`, `x* = (2/3, 1/3)` and `y* = (1/3, 2/3)` form a nonzero bilinear saddle point with exact
optimal saddle value `5/3` (`1.6667` to 4 decimals). -/
theorem example_matrix_game_2x2_saddle :
    let K := (matrixGameCLM matrixGame2x2).adjoint
    let X := Optimization.stdSimplex (Fin 2)
    let Y := Optimization.stdSimplex (Fin 2)
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[2 / 3, 1 / 3]
    let yStar : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 2 / 3]
    K ≠ 0 ∧
      IsBilinearSaddlePoint K 0 0 X Y xStar yStar ∧
      IsSaddlePoint (fun x y ↦ ⟪x, matrixGameCLM matrixGame2x2 y⟫_ℝ) X Y xStar yStar ∧
      fBilinear K 0 0 xStar yStar = 5 / 3 := by
  intro K X Y xStar yStar
  have hK : K ≠ 0 := by
    intro h0
    have hval : K !₂[1, 0] = 0 := by simp [h0]
    have hinner : ⟪K !₂[1, 0], !₂[1, 0]⟫_ℝ = 1 := by
      dsimp only [K]
      rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue]
      rw [matrixGameCLM_apply, matrixGameCLM_apply]
      norm_num [matrixGame2x2]
    rw [hval, inner_zero_left] at hinner
    norm_num at hinner
  have hxStar : xStar ∈ X := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xStar], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [xStar]
  have hyStar : yStar ∈ Y := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [yStar], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [yStar]
  have hval_eq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      fBilinear K 0 0 x y = x 0 * y 0 + 2 * (x 0 * y 1) + 3 * (x 1 * y 0) + x 1 * y 1 := by
    intro x y
    simp only [fBilinear_apply, Pi.zero_apply, EReal.toReal_zero, add_zero, sub_zero]
    dsimp only [K]
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue]
    rw [matrixGameCLM_apply, matrixGameCLM_apply]
    simp only [matrixGame2x2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.sum_univ_two]
    ring
  have hf_star : fBilinear K 0 0 xStar yStar = 5 / 3 := by
    rw [hval_eq]; norm_num [xStar, yStar]
  have hx_eq : ∀ y ∈ Y, fBilinear K 0 0 xStar y = 5 / 3 := fun y hy ↦ by
    rw [hval_eq]
    have hsum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    have hx0 : xStar 0 = 2 / 3 := by norm_num [xStar]
    have hx1 : xStar 1 = 1 / 3 := by norm_num [xStar]
    rw [hx0, hx1]
    linarith
  have hy_eq : ∀ x ∈ X, fBilinear K 0 0 x yStar = 5 / 3 := fun x hx ↦ by
    rw [hval_eq]
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hy0 : yStar 0 = 1 / 3 := by norm_num [yStar]
    have hy1 : yStar 1 = 2 / 3 := by norm_num [yStar]
    rw [hy0, hy1]
    linarith
  refine ⟨hK, isBilinearSaddlePoint_iff.mpr ⟨hxStar, hyStar, by simp, by simp, by simp, by simp,
      fun x hx _ y hy _ ↦ ⟨by linarith [hx_eq y hy], by linarith [hy_eq x hx]⟩⟩,
    isSaddlePoint_iff.mpr ⟨hxStar, hyStar, fun x hx y hy ↦ ?_⟩, hf_star⟩
  have heq_f : ∀ u v : EuclideanSpace ℝ (Fin 2),
      ⟪u, matrixGameCLM matrixGame2x2 v⟫_ℝ = fBilinear K 0 0 u v := fun u v ↦ by
    simp only [fBilinear_apply, Pi.zero_apply, EReal.toReal_zero, add_zero, sub_zero, K,
      ContinuousLinearMap.adjoint_inner_left]
  rw [heq_f, heq_f, heq_f, hx_eq y hy, hy_eq x hx, hf_star]
  exact ⟨le_rfl, le_rfl⟩

private lemma zero_ereal_regularity (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (∀ z : H, (0 : H → EReal) z ≠ ⊥) ∧
      Convex ℝ {q : H × ℝ | (0 : H → EReal) q.1 ≤ q.2} ∧
      LowerSemicontinuous (0 : H → EReal) := by
  refine ⟨fun _ ↦ by simp, ?_, lowerSemicontinuous_const⟩
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  simp only [mem_ofPred_eq, Pi.zero_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hq₁ hq₂ ⊢
  nlinarith

/-- **Joint convergence witness on the Section 5.1 matrix game**: under the repaired `(k + 3)`
Section 5 step sizes starting at `(e₀, e₀) ∈ Δ₂ × Δ₂`, the bilinear APMM iterates satisfy
`f(x̂_k, ŷ_k) → 5/3` (`theorem_convergencef`) and converge in norm to a saddle point of `f`
(`theorem_pointsconvergence_finite_dim`). -/
theorem matrix_game_2x2_convergence_witness :
    let K := (matrixGameCLM matrixGame2x2).adjoint
    let X := Optimization.stdSimplex (Fin 2)
    let Y := Optimization.stdSimplex (Fin 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ∃ xSeq ySeq, xSeq 0 = x₀ ∧ ySeq 0 = y₀ ∧
      IsBilinearApmmSeq K 0 0 X Y (section5Step ‖K‖) (section5Step ‖K‖)
        section5Alpha section5Beta xSeq ySeq ∧
      Tendsto (fun k ↦ fBilinear K 0 0 (apmmAvg xSeq k) (apmmAvg ySeq k)) atTop (𝓝 (5 / 3)) ∧
      ∃ xBar yBar, IsBilinearSaddlePoint K 0 0 X Y xBar yBar ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 yBar) := by
  intro K X Y x₀ y₀
  obtain ⟨hK, hsad, _, hf_val⟩ := example_matrix_game_2x2_saddle
  have hx₀ : x₀ ∈ X := ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], by
    rw [Fin.sum_univ_two]; norm_num [x₀]⟩
  have hy₀ : y₀ ∈ Y := ⟨fun i ↦ by fin_cases i <;> norm_num [y₀], by
    rw [Fin.sum_univ_two]; norm_num [y₀]⟩
  obtain ⟨h0_bot, h0_conv, h0_lsc⟩ := zero_ereal_regularity (EuclideanSpace ℝ (Fin 2))
  obtain ⟨xSeq, ySeq, hx0, hy0, hseq, hval_lim, xBar, yBar, hsad_bar, hxlim, hylim⟩ :=
    exists_apmmSeq_section5_convergent hK
      Optimization.isClosed_stdSimplex Optimization.convex_stdSimplex
      Optimization.isClosed_stdSimplex Optimization.convex_stdSimplex
      h0_bot h0_conv h0_lsc h0_bot h0_conv h0_lsc hx₀ hy₀ hsad
  rw [hf_val] at hval_lim
  exact ⟨xSeq, ySeq, hx0, hy0, hseq, hval_lim, xBar, yBar, hsad_bar, hxlim, hylim⟩

end MatrixGame

/-! ### Section 5.2: Inequality-form linear program witness -/

section InequalityLP

private lemma continuousLinear_ereal_regularity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (c : H) :
    (∀ z : H, ((⟪c, z⟫_ℝ : ℝ) : EReal) ≠ ⊥) ∧
      Convex ℝ {q : H × ℝ | ((⟪c, q.1⟫_ℝ : ℝ) : EReal) ≤ q.2} ∧
      LowerSemicontinuous (fun z : H ↦ ((⟪c, z⟫_ℝ : ℝ) : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, ?_,
    (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)).lowerSemicontinuous⟩
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul, inner_add_right, real_inner_smul_right] at hq₁ hq₂ ⊢
  nlinarith

/-- **Section 5.2 Inequality-form LP Lagrangian witness**: for `A = id : ℝ¹ →L ℝ¹`, `b = !₂[1]`,
`c = !₂[-1]`, `X = univ`, and `Y = ℝ¹_+ = extendedBox 0 ⊤`, `(x*, y*) = (!₂[1], !₂[1])` is a
non-trivial saddle point with saddle value `-1`, and APMM with the repaired Section 5 step sizes
satisfies both `theorem_convergencef` and `theorem_pointsconvergence_finite_dim`. -/
theorem example_lp_section5_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let b : E := !₂[1]
    let c : E := !₂[-1]
    let g : E → EReal := fun x ↦ ((⟪c, x⟫_ℝ : ℝ) : EReal)
    let h : E → EReal := fun y ↦ ((⟪b, y⟫_ℝ : ℝ) : EReal)
    let X : Set E := Set.univ
    let Y : Set E := BoxProjection.extendedBox (fun _ ↦ 0) (fun _ ↦ ⊤)
    let xStar : E := !₂[1]
    let yStar : E := !₂[1]
    IsBilinearSaddlePoint A g h X Y xStar yStar ∧
      fBilinear A g h xStar yStar = -1 ∧
      ∃ xSeq ySeq, xSeq 0 = 0 ∧ ySeq 0 = 0 ∧
        IsBilinearApmmSeq A g h X Y (section5Step ‖A‖) (section5Step ‖A‖)
          section5Alpha section5Beta xSeq ySeq ∧
        Tendsto (fun k ↦ fBilinear A g h (apmmAvg xSeq k) (apmmAvg ySeq k)) atTop (𝓝 (-1)) ∧
        ∃ xBar yBar, IsBilinearSaddlePoint A g h X Y xBar yBar ∧
          Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 yBar) := by
  intro E A b c g h X Y xStar yStar
  have hA : A ≠ 0 := by
    intro h0
    have hev : A (!₂[1] : E) = 0 := by simp [h0]
    have hzero : (!₂[1] : E) 0 = (0 : E) 0 := congrArg (fun v : E ↦ v 0) hev
    norm_num at hzero
  have hyStar : yStar ∈ Y := fun i ↦ by
    fin_cases i
    simp [BoxProjection.mem_extendedScalarInterval_iff, yStar]
  have hy0 : (0 : E) ∈ Y := fun i ↦ by
    simp [BoxProjection.mem_extendedScalarInterval_iff]
  have hf_eq : ∀ x y : E, fBilinear A g h x y = x 0 * y 0 - x 0 - y 0 := fun x y ↦ by
    simp only [fBilinear_apply, g, h, EReal.toReal_coe, A, ContinuousLinearMap.id_apply]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [b, c]
    ring
  have hf_star : fBilinear A g h xStar yStar = -1 := by
    rw [hf_eq]; norm_num [xStar, yStar]
  have hsad : IsBilinearSaddlePoint A g h X Y xStar yStar := by
    refine isBilinearSaddlePoint_iff.mpr
      ⟨mem_univ _, hyStar, EReal.coe_ne_top _, EReal.coe_ne_bot _,
        EReal.coe_ne_top _, EReal.coe_ne_bot _, fun x _ _ y _ _ ↦ ?_⟩
    rw [hf_eq xStar y, hf_eq x yStar, hf_star]
    exact ⟨by norm_num [xStar], by norm_num [yStar]⟩
  obtain ⟨hg_bot, hg_conv, hg_lsc⟩ := continuousLinear_ereal_regularity c
  obtain ⟨hh_bot, hh_conv, hh_lsc⟩ := continuousLinear_ereal_regularity b
  obtain ⟨xSeq, ySeq, hx0_eq, hy0_eq, hseq, hval_lim, xBar, yBar, hsad_bar, hxlim, hylim⟩ :=
    exists_apmmSeq_section5_convergent hA isClosed_univ convex_univ
      (BoxProjection.isClosed_extendedBox _ _) (BoxProjection.convex_extendedBox _ _)
      hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc (mem_univ (0 : E)) hy0 hsad
  rw [hf_star] at hval_lim
  exact ⟨hsad, hf_star, xSeq, ySeq, hx0_eq, hy0_eq, hseq, hval_lim, xBar, yBar, hsad_bar,
    hxlim, hylim⟩

end InequalityLP

/-! ### Section 5.3: $\ell_1$-regularized least squares -/

section L1LeastSquares

/-- First coordinate continuous linear projection `WithLp 2 (E₁ × E₂) →L[ℝ] E₁`. -/
noncomputable def prodL2FstCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

/-- Second coordinate continuous linear projection `WithLp 2 (E₁ × E₂) →L[ℝ] E₂`. -/
noncomputable def prodL2SndCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₂ :=
  (ContinuousLinearMap.snd ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

/-- Bilinear coupling operator `K(x, u) = A x - u` for the `\ell_1`-regularized least-squares
Lagrangian. -/
noncomputable def l1LsCoupling {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) →L[ℝ] EuclideanSpace ℝ κ :=
  A.comp (prodL2FstCLM _ _) - prodL2SndCLM _ _

/-- Evaluation formula `l1LsCoupling A z = A z.fst - z.snd`. -/
@[simp, grind =]
theorem l1LsCoupling_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    l1LsCoupling A z = A z.fst - z.snd := by
  dsimp only [l1LsCoupling, prodL2FstCLM, prodL2SndCLM]
  rfl

/-- Primal convex term `g(x, u) = (1/2) ‖u‖₂² + γ ‖x‖₁` on
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
noncomputable def l1LsPrimalG {ι κ : Type*} [Fintype ι] [Fintype κ] (γ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) : EReal :=
  ((1 / 2 * ‖z.snd‖ ^ 2 + γ * EuclideanSpace.l1Norm z.fst : ℝ) : EReal)

/-- Dual linear term `h(y) = ⟪b, y⟫` for `\ell_1`-regularized least squares. -/
noncomputable def l1LsDualH {κ : Type*} [Fintype κ] (b y : EuclideanSpace ℝ κ) : EReal :=
  ((⟪b, y⟫_ℝ : ℝ) : EReal)

/-- Dual constraint set `Y = {y | ‖A^* y‖_∞ ≤ γ}` written via `BoxProjection.extendedBox`. -/
def l1LsDualSet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (γ : ℝ) : Set (EuclideanSpace ℝ κ) :=
  {y | A.adjoint y ∈ BoxProjection.extendedBox (fun _ ↦ (-γ : EReal)) (fun _ ↦ (γ : EReal))}

/-- Membership characterization for `l1LsDualSet`. -/
theorem mem_l1LsDualSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ} {γ : ℝ} {y : EuclideanSpace ℝ κ} :
    y ∈ l1LsDualSet A γ ↔ ∀ i : ι, |A.adjoint y i| ≤ γ := by
  refine forall_congr' fun i ↦ ?_
  rw [BoxProjection.mem_extendedScalarInterval_iff, ← EReal.coe_neg,
    EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, abs_le]

/-- Equivalence between `fBilinear (l1LsCoupling A) (l1LsPrimalG γ) (l1LsDualH b)` and the
Section 5.3 Lagrangian `(1/2) ‖u‖² + γ ‖x‖₁ + ⟪y, A x - b - u⟫`. -/
theorem fBilinear_l1Ls_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ) (γ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) (y : EuclideanSpace ℝ κ) :
    fBilinear (l1LsCoupling A) (l1LsPrimalG γ) (l1LsDualH b) z y =
      1 / 2 * ‖z.snd‖ ^ 2 + γ * EuclideanSpace.l1Norm z.fst +
        ⟪y, A z.fst - b - z.snd⟫_ℝ := by
  simp only [fBilinear_apply, l1LsCoupling_apply, l1LsPrimalG, l1LsDualH, EReal.toReal_coe]
  rw [real_inner_comm y (A z.fst - z.snd), inner_sub_right, inner_sub_right,
    inner_sub_right, real_inner_comm b y]
  ring

/-- Regularity of the Section 5.3 `\ell_1`-regularized least-squares decomposition for `0 ≤ γ`. -/
theorem l1Ls_regularity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ) (b : EuclideanSpace ℝ κ)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (0 ∈ l1LsDualSet A γ ∧ IsClosed (l1LsDualSet A γ) ∧ Convex ℝ (l1LsDualSet A γ)) ∧
      ((∀ z, l1LsPrimalG (ι := ι) (κ := κ) γ z ≠ ⊥) ∧
        Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × ℝ |
          l1LsPrimalG γ q.1 ≤ q.2} ∧
        LowerSemicontinuous (l1LsPrimalG (ι := ι) (κ := κ) γ)) ∧
      ((∀ y, l1LsDualH b y ≠ ⊥) ∧
        Convex ℝ {q : EuclideanSpace ℝ κ × ℝ | l1LsDualH b q.1 ≤ q.2} ∧
        LowerSemicontinuous (l1LsDualH b)) := by
  have hY0 : (0 : EuclideanSpace ℝ κ) ∈ l1LsDualSet A γ :=
    mem_l1LsDualSet_iff.mpr fun i ↦ by simp [hγ]
  have hY_closed : IsClosed (l1LsDualSet A γ) :=
    (BoxProjection.isClosed_extendedBox _ _).preimage A.adjoint.continuous
  have hY_conv : Convex ℝ (l1LsDualSet A γ) :=
    (BoxProjection.convex_extendedBox _ _).linear_preimage A.adjoint.toLinearMap
  have hg_conv : Convex ℝ {q : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) × ℝ |
      l1LsPrimalG γ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b' ha hb' hab
    simp only [mem_ofPred_eq, l1LsPrimalG, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul] at hq₁ hq₂ ⊢
    have hnorm_u : ‖a • q₁.1.snd + b' • q₂.1.snd‖ ^ 2 ≤
        a * ‖q₁.1.snd‖ ^ 2 + b' * ‖q₂.1.snd‖ ^ 2 := by
      have htri : ‖a • q₁.1.snd + b' • q₂.1.snd‖ ≤ a * ‖q₁.1.snd‖ + b' * ‖q₂.1.snd‖ :=
        (norm_add_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb']
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hdiff : a * ‖q₁.1.snd‖ ^ 2 + b' * ‖q₂.1.snd‖ ^ 2 -
          (a * ‖q₁.1.snd‖ + b' * ‖q₂.1.snd‖) ^ 2 =
          a * b' * (‖q₁.1.snd‖ - ‖q₂.1.snd‖) ^ 2 := by
        linear_combination (a * ‖q₁.1.snd‖ ^ 2 + b' * ‖q₂.1.snd‖ ^ 2) * hab.symm
      nlinarith [sq_nonneg (‖q₁.1.snd‖ - ‖q₂.1.snd‖), mul_nonneg ha hb']
    have hl1_x : EuclideanSpace.l1Norm (a • q₁.1.fst + b' • q₂.1.fst) ≤
        a * EuclideanSpace.l1Norm q₁.1.fst + b' * EuclideanSpace.l1Norm q₂.1.fst := by
      refine (EuclideanSpace.l1Norm_add_le _ _).trans_eq ?_
      rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul,
        abs_of_nonneg ha, abs_of_nonneg hb']
    have hl1_mul := mul_le_mul_of_nonneg_left hl1_x hγ
    have hfst_eq : (a • q₁.1 + b' • q₂.1).fst = a • q₁.1.fst + b' • q₂.1.fst := rfl
    have hsnd_eq : (a • q₁.1 + b' • q₂.1).snd = a • q₁.1.snd + b' • q₂.1.snd := rfl
    rw [hfst_eq, hsnd_eq]
    nlinarith
  have hg_cont : Continuous (l1LsPrimalG (ι := ι) (κ := κ) γ) := by
    refine continuous_coe_real_ereal.comp ?_
    have hfst : Continuous (prodL2FstCLM (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) :=
      (prodL2FstCLM _ _).continuous
    have hsnd : Continuous (prodL2SndCLM (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ)) :=
      (prodL2SndCLM _ _).continuous
    exact (continuous_const.mul ((hsnd.norm).pow 2)).add
      (continuous_const.mul (EuclideanSpace.continuous_l1Norm.comp hfst))
  exact ⟨⟨hY0, hY_closed, hY_conv⟩,
    ⟨fun _ ↦ EReal.coe_ne_bot _, hg_conv, hg_cont.lowerSemicontinuous⟩,
    continuousLinear_ereal_regularity b⟩

/-- **Section 5.3 concrete `\ell_1`-regularized least-squares witness**: on `Fin 1 × Fin 1`, with
`A = id`, `b = !₂[2]`, and `γ = 1`, `((!₂[1], !₂[-1]), !₂[-1])` is a bilinear saddle point with
exact value `3/2`, and APMM with the repaired Section 5 step sizes converges to a saddle point
and to objective value `3/2`. -/
theorem example_l1Ls_section5_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E
    let b : E := !₂[2]
    let γ : ℝ := 1
    let K := l1LsCoupling A
    let g := l1LsPrimalG (κ := Fin 1) γ
    let h := l1LsDualH b
    let X : Set (WithLp 2 (E × E)) := Set.univ
    let Y := l1LsDualSet A γ
    let zStar : WithLp 2 (E × E) := WithLp.toLp 2 (!₂[1], !₂[-1])
    let yStar : E := !₂[-1]
    IsBilinearSaddlePoint K g h X Y zStar yStar ∧
      fBilinear K g h zStar yStar = 3 / 2 ∧
      ∃ zSeq ySeq, zSeq 0 = 0 ∧ ySeq 0 = 0 ∧
        IsBilinearApmmSeq K g h X Y (section5Step ‖K‖) (section5Step ‖K‖)
          section5Alpha section5Beta zSeq ySeq ∧
        Tendsto (fun k ↦ fBilinear K g h (apmmAvg zSeq k) (apmmAvg ySeq k)) atTop (𝓝 (3 / 2)) ∧
        ∃ zBar yBar, IsBilinearSaddlePoint K g h X Y zBar yBar ∧
          Tendsto zSeq atTop (𝓝 zBar) ∧ Tendsto ySeq atTop (𝓝 yBar) := by
  intro E A b γ K g h X Y zStar yStar
  have hK : K ≠ 0 := by
    intro h0
    have hev : K (WithLp.toLp 2 (!₂[1], 0)) = 0 := by simp [h0]
    have hfst : (A (!₂[1] : E) - 0) 0 = (0 : E) 0 := congrArg (fun v : E ↦ v 0) hev
    norm_num [A] at hfst
  have hyStar : yStar ∈ Y := mem_l1LsDualSet_iff.mpr fun i ↦ by
    fin_cases i
    dsimp only [E, A, yStar, γ]
    rw [ContinuousLinearMap.adjoint_id]
    simp
  have hf_eq : ∀ z : WithLp 2 (E × E), ∀ y : E,
      fBilinear K g h z y =
        1 / 2 * (z.snd 0) ^ 2 + |z.fst 0| + y 0 * (z.fst 0 - 2 - z.snd 0) := fun z y ↦ by
    rw [fBilinear_l1Ls_eq]
    have hnorm : ‖z.snd‖ ^ 2 = (z.snd 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    have hl1 : EuclideanSpace.l1Norm z.fst = |z.fst 0| := by
      rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_one]
    have hinner : ⟪y, A z.fst - b - z.snd⟫_ℝ = y 0 * (z.fst 0 - 2 - z.snd 0) := by
      dsimp only [E, A, b]
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp
      ring
    rw [hnorm, hl1, hinner, show γ = 1 from rfl, one_mul]
  have hf_star : fBilinear K g h zStar yStar = 3 / 2 := by
    rw [hf_eq]
    norm_num [zStar, yStar]
  have hsad : IsBilinearSaddlePoint K g h X Y zStar yStar := by
    refine isBilinearSaddlePoint_iff.mpr
      ⟨mem_univ _, hyStar, EReal.coe_ne_top _, EReal.coe_ne_bot _,
        EReal.coe_ne_top _, EReal.coe_ne_bot _, fun z _ _ y _ _ ↦ ?_⟩
    rw [hf_eq zStar y, hf_eq z yStar, hf_star]
    have hzf : zStar.fst 0 = 1 := rfl
    have hzs : zStar.snd 0 = -1 := rfl
    have hys : yStar 0 = -1 := rfl
    rw [hzf, hzs, hys]
    refine ⟨by norm_num, ?_⟩
    have hsq : 0 ≤ (z.snd 0 + 1) ^ 2 := sq_nonneg _
    have habs : z.fst 0 ≤ |z.fst 0| := le_abs_self _
    linarith
  obtain ⟨⟨hY0, hY_closed, hY_conv⟩, ⟨hg_bot, hg_conv, hg_lsc⟩, ⟨hh_bot, hh_conv, hh_lsc⟩⟩ :=
    l1Ls_regularity A b zero_le_one
  obtain ⟨zSeq, ySeq, hz0, hy0, hseq, hval_lim, zBar, yBar, hsad_bar, hzlim, hylim⟩ :=
    exists_apmmSeq_section5_convergent hK isClosed_univ convex_univ hY_closed hY_conv
      hg_bot hg_conv hg_lsc hh_bot hh_conv hh_lsc (mem_univ (0 : WithLp 2 (E × E))) hY0 hsad
  rw [hf_star] at hval_lim
  exact ⟨hsad, hf_star, zSeq, ySeq, hz0, hy0, hseq, hval_lim, zBar, yBar, hsad_bar,
    hzlim, hylim⟩

end L1LeastSquares

end Papers.arxiv_2305_17340
