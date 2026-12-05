module

/- Source paper attribution (adapted work):
   Adapted from: David J. Santana and Luis Rincón, "Ruin probabilities as recurrence sequences
   in a discrete-time risk process", arXiv:2302.05568 (v1), https://arxiv.org/abs/2302.05568v1.
   Copyright (c) 2023 David J. Santana and Luis Rincón, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Probability.Distributions.PanjerRecursion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2302_05568.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Worked Examples, Distribution Families, and Numerical Cases

This module formalizes all analytical and numerical examples of `arXiv:2302.05568v1`
(Sections 2, 4, and 5) on concrete Mathlib and TauCeti probability measures, together with Lean
counterexamples for the compiled-TeX discrepancies documented in `README.md#formalization-notes`:

1. **Gambler's ruin example (Section 2, `\label{Player-example}`)**:
   Both part (a) via the order-`2` recurrence (`gerberDickson_simple_roots`) and part (b) via
   generating functions (`HasSum` and the series equation `\label{Eqn-for-players-ruin-problem}`).
2. **Geometric claims example (Section 4, `\label{psi(u)-geo-dist}`)**:
   Exact formula `ψ(u) = ((1 - p) / p)^{u + 1}` for all `u ≥ 0` on `geometricMeasure p`, and
   exact agreement with `ruinApproxTwo` for all `u ≥ 1`.
3. **Sundt–Jewell `(a, b, 0)`-class example (Section 4, `\label{Approximation-2-for-(a,b,0)}`)**:
   Using `PaperLib.Probability.Distributions.PanjerRecursion`, closed-form `f(0), f(1), μ_Y`
   and `ruinApproxTwo` for `a ≠ 0` (binomial and negative binomial), the `a = 0` (`poissonMeasure`)
   formula, the `a → 0` limit `(1 - a)^{(a + b) / a} → exp(-b)`, and a counterexample showing
   why `a = 0` must be excluded from `(1 - a)^{(a + b) / a}`.
4. **Numerical Examples 1–5 (Section 5, `\label{Numerical-example-1}`..`5`)**:
   - Example 1 (`m = 2`): exact factorization and `ψ(u) = (1 / 2)^u`.
   - Example 2 (`m = 5`, `binomial 5 (99/500)`): exact moments/bounds and IVT root brackets.
   - Example 3 (`m = 7`, `f(0) = 7/8, f(7) = 1/8`): exact `ψ(1), ψ(2)` and IVT root brackets.
   - Example 4 (`m = 7`, root `-1/14` of multiplicity `5`): exact polynomial factorization.
   - Example 5 (`m = 8`, complex roots `(1/28 ± i/8)` of multiplicity `2`): counterexample for
     the printed `f(5) = 4462 / 3813049` (weights sum to `1 - 9 / 149997660553216`, `p(1) ≠ 0`)
     and exact factorization for the repaired `f(5) = 46033 / 39337984`.

## Main declarations

* `Papers.arxiv_2302_05568.finiteNatMeasure`
* `Papers.arxiv_2302_05568.gamblerMeasure`,
  `Papers.arxiv_2302_05568.gamblerRuin_eq_pow_via_recurrence`,
  `Papers.arxiv_2302_05568.gamblerRuin_rec_of_two_le`, `Papers.arxiv_2302_05568.gamblerRuin_gf_eq`,
  `Papers.arxiv_2302_05568.erratum_gamblerRuin_rec_one_counterexample`
* `Papers.arxiv_2302_05568.gerberDicksonRuinProb_geometric`,
  `Papers.arxiv_2302_05568.ruinApproxTwo_geometric`
* `Papers.arxiv_2302_05568.claimMean_of_isPanjerABZero`,
  `Papers.arxiv_2302_05568.ruinApproxTwo_panjerABZero`,
  `Papers.arxiv_2302_05568.ruinApproxTwo_poisson`, `Papers.arxiv_2302_05568.tendsto_panjer_f0_zero`,
  `Papers.arxiv_2302_05568.erratum_panjer_zero_counterexample`
* `Papers.arxiv_2302_05568.erratum_ruinReducedPoly_typo_counterexample`,
  `Papers.arxiv_2302_05568.ex1Measure`, `Papers.arxiv_2302_05568.ex1_ruinProb_eq`,
  `Papers.arxiv_2302_05568.ex2_main`, `Papers.arxiv_2302_05568.ex3Measure`,
  `Papers.arxiv_2302_05568.ex3_main`,
  `Papers.arxiv_2302_05568.ex4Measure`, `Papers.arxiv_2302_05568.ex4_charPoly_factor`,
  `Papers.arxiv_2302_05568.erratum_example5_printed_sum_ne_one`,
  `Papers.arxiv_2302_05568.erratum_example5_printed_eval_one_ne_zero`,
  `Papers.arxiv_2302_05568.ex5Measure`, `Papers.arxiv_2302_05568.ex5_charPoly_factor`,
  `Papers.arxiv_2302_05568.ex5_charPoly_factor_complex`

## Source correspondence

* `Articulo-6.tex` (`arXiv:2302.05568v1`):
  - Section 2 (`\label{Player-example}`): `gamblerMeasure`,
    `gamblerRuin_eq_pow_via_recurrence`, `gamblerRuin_rec_of_two_le`, `gamblerRuin_gf_eq`.
  - Section 4 (`\label{psi(u)-geo-dist}`, `\label{Approximation-2-for-(a,b,0)}`):
    `gerberDicksonRuinProb_geometric`, `ruinApproxTwo_geometric`,
    `claimMean_of_isPanjerABZero`, `ruinApproxTwo_panjerABZero`, `ruinApproxTwo_poisson`,
    `tendsto_panjer_f0_zero`.
  - Section 5 (`\label{Numerical-example-1}`..`5`): `ex1Measure`, `ex1_ruinProb_eq`, `ex2_main`,
    `ex3Measure`, `ex3_main`, `ex4Measure`, `ex4_charPoly_factor`, `ex5Measure`,
    `ex5_charPoly_factor`, `ex5_charPoly_factor_complex`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_05568

/-! ### 1. Finite-Support Probability Measures on `ℕ` -/

section FiniteSupportBuilder

/-- Probability measure on `ℕ` supported on `{0, ..., m}` with weights `w : Fin (m + 1) → ℝ`. -/
noncomputable def finiteNatMeasure {m : ℕ} (w : Fin (m + 1) → ℝ) : Measure ℕ :=
  ∑ k : Fin (m + 1), ENNReal.ofReal (w k) • Measure.dirac k.1

theorem finiteNatMeasure_def {m : ℕ} (w : Fin (m + 1) → ℝ) :
    finiteNatMeasure w = ∑ k : Fin (m + 1), ENNReal.ofReal (w k) • Measure.dirac k.1 :=
  rfl

lemma isProbabilityMeasure_finiteNatMeasure {m : ℕ} {w : Fin (m + 1) → ℝ}
    (hw_nn : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : Fin (m + 1), w k = 1) :
    IsProbabilityMeasure (finiteNatMeasure w) := by
  refine ⟨?_⟩
  rw [finiteNatMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hw_nn k), hw_sum, ENNReal.ofReal_one]

lemma finiteNatMeasure_Ioi {m : ℕ} (w : Fin (m + 1) → ℝ) :
    finiteNatMeasure w (Set.Ioi m) = 0 := by
  rw [finiteNatMeasure_def, sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [Measure.dirac_apply' _ measurableSet_Ioi, Nat.not_lt.mpr (Nat.lt_succ_iff.mp k.2)]

lemma claimPmf_finiteNatMeasure {m : ℕ} {w : Fin (m + 1) → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    (j : ℕ) :
    claimPmf (finiteNatMeasure w) j =
      if h : j ≤ m then w ⟨j, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [claimPmf_def, measureReal_def, finiteNatMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton j),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ m
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, Nat.lt_succ_of_le hj⟩]
    · simp [ENNReal.toReal_ofReal (hw_nn _)]
    · intro k _ hne
      have hne' : k.1 ≠ j := fun h ↦ hne (Fin.ext h)
      rw [ite_eq_right hne']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hj, Finset.sum_eq_zero]
    · simp
    · intro k _
      have hne' : k.1 ≠ j := by omega
      rw [ite_eq_right hne']

lemma integrable_natCast_finiteNatMeasure {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (finiteNatMeasure w) := by
  rw [finiteNatMeasure_def]
  refine integrable_finsetSum_measure.mpr fun k _ ↦ ?_
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

lemma claimMean_finiteNatMeasure {m : ℕ} {w : Fin (m + 1) → ℝ} (hw_nn : ∀ k, 0 ≤ w k) :
    claimMean (finiteNatMeasure w) = ∑ k : Fin (m + 1), (k.1 : ℝ) * w k := by
  rw [claimMean_def, finiteNatMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw_nn k), smul_eq_mul,
      mul_comm]
  · intro k _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

end FiniteSupportBuilder

/-! ### 2. Gambler's Ruin Example (Section 2, `\label{Player-example}`) -/

section GamblerExample

/-- Claim weights `[p, 0, 1 - p]` on `{0, 1, 2}` for Example `\label{Player-example}`. -/
def gamblerWeights (p : ℝ) : Fin 3 → ℝ := ![p, 0, 1 - p]

lemma gamblerWeights_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin 3) :
    0 ≤ gamblerWeights p k := by
  fin_cases k <;> simp [gamblerWeights] <;> linarith

lemma gamblerWeights_sum (p : ℝ) : ∑ k : Fin 3, gamblerWeights p k = 1 := by
  simp [Fin.sum_univ_three, gamblerWeights]

/-- Claim distribution on `ℕ` with `f(0) = p` and `f(2) = 1 - p`. -/
noncomputable def gamblerMeasure (p : ℝ) : Measure ℕ :=
  finiteNatMeasure (gamblerWeights p)

lemma gamblerMeasure_def (p : ℝ) : gamblerMeasure p = finiteNatMeasure (gamblerWeights p) :=
  rfl

lemma isProbabilityMeasure_gamblerMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (gamblerMeasure p) :=
  isProbabilityMeasure_finiteNatMeasure (gamblerWeights_nonneg hp0 hp1) (gamblerWeights_sum p)

lemma claimMean_gamblerMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    claimMean (gamblerMeasure p) = 2 * (1 - p) := by
  rw [gamblerMeasure_def, claimMean_finiteNatMeasure (gamblerWeights_nonneg hp0 hp1),
    Fin.sum_univ_three]
  simp [gamblerWeights]

/-- Section 2, Example `\label{Player-example}` (a):
For `1 / 2 < p < 1`, the characteristic polynomial factors as `(y - 1)(y - q / p)`, the
Vandermonde system yields `b₁ = 0, b₂ = 1`, and `ψ(u) = ((1 - p) / p)^u` for all `u ≥ 1`. -/
theorem gamblerRuin_eq_pow_via_recurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) (gamblerMeasure p) P) :
    let μ := gamblerMeasure p
    let q := 1 - p
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gamblerMeasure (by linarith) hp1.le
    ((ruinLinearRecurrence μ 2).map Complex.ofRealHom).charPoly =
      ∏ j : Fin 2, (X - C (![(1 : ℂ), ((q / p : ℝ) : ℂ)] j)) ∧
    ∀ u : ℕ, 1 ≤ u → gerberDicksonRuinProb P u Y = (q / p) ^ u := by
  let μ := gamblerMeasure p
  let q := 1 - p
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gamblerMeasure hp0.le hp1.le
  have hsupp : μ (Set.Ioi 2) = 0 := finiteNatMeasure_Ioi _
  have hmean : claimMean μ < 1 := by
    rw [claimMean_gamblerMeasure hp0.le hp1.le]; linarith
  have hf0 : claimPmf μ 0 = p := by
    rw [show μ = finiteNatMeasure (gamblerWeights p) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg hp0.le hp1.le)]
    simp [gamblerWeights]
  have hf1 : claimPmf μ 1 = 0 := by
    rw [show μ = finiteNatMeasure (gamblerWeights p) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg hp0.le hp1.le)]
    simp [gamblerWeights]
  have hf2 : claimPmf μ 2 = q := by
    rw [show μ = finiteNatMeasure (gamblerWeights p) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg hp0.le hp1.le)]
    simp [gamblerWeights, q]
  have hα0 : ruinRecCoeff μ 0 = 1 / p := by rw [ruinRecCoeff_zero, hf0, hf1, sub_zero]
  have hα1 : ruinRecCoeff μ 1 = -q / p := by rw [ruinRecCoeff_succ, hf0, hf2, neg_div]
  have hcharR : (ruinLinearRecurrence μ 2).charPoly =
      (X - 1) * (X - C (q / p)) := by
    apply Polynomial.funext
    intro y
    rw [ruinLinearRecurrence_charPoly_eq, ruinCharPoly_eval, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, hα0, hα1, eval_mul, eval_sub, eval_X,
      eval_one, eval_C]
    dsimp [q]
    field_simp [hp0.ne']
    ring
  have hcharC : ((ruinLinearRecurrence μ 2).map Complex.ofRealHom).charPoly =
      ∏ j : Fin 2, (X - C (![(1 : ℂ), ((q / p : ℝ) : ℂ)] j)) := by
    rw [LinearRecurrence.charPoly_map, hcharR, Fin.prod_univ_two]
    simp [Polynomial.map_mul, Polynomial.map_sub]
  refine ⟨hcharC, ?_⟩
  let z : Fin 2 → ℂ := ![(1 : ℂ), ((q / p : ℝ) : ℂ)]
  have hz_inj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp [z] at hij
      have : (1 : ℝ) = q / p := by exact_mod_cast hij
      rw [eq_div_iff hp0.ne'] at this; dsimp [q] at this; linarith
    · dsimp [z] at hij
      have : q / p = (1 : ℝ) := by exact_mod_cast hij
      rw [div_eq_iff hp0.ne'] at this; dsimp [q] at this; linarith
    · rfl
  have hz_ne0 : ∀ j : Fin 2, z j ≠ 0 := fun j ↦ by
    fin_cases j
    · simp [z]
    · exact Complex.ofReal_ne_zero.mpr (div_pos hq0 hp0).ne'
  obtain ⟨b, ⟨hb_mul, hb_val⟩, _⟩ :=
    gerberDickson_simple_roots hY_meas hY_indep hY_law (le_refl 2) hsupp hmean hz_inj hz_ne0 hcharC
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
    integrable_natCast_finiteNatMeasure (gamblerWeights p)
  have hψ1 : gerberDicksonRuinProb P 1 Y = q / p := by
    rw [gerberDicksonRuinProb_one_eq hY_meas hY_indep hY_law hint hmean, hf0,
      claimMean_gamblerMeasure hp0.le hp1.le]
    dsimp [q]; field_simp; ring
  have hψ2 : gerberDicksonRuinProb P 2 Y = (q / p) ^ 2 := by
    rw [gerberDicksonRuinProb_two_eq hY_meas hY_indep hY_law hint hmean, hf0, hf1,
      claimMean_gamblerMeasure hp0.le hp1.le]
    dsimp [q]; field_simp; ring
  let b_sol : Fin 2 → ℂ := ![0, 1]
  have hb_sol_mul : (shiftedVandermonde z).mulVec b_sol =
      fun i : Fin 2 ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ) := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shiftedVandermonde_def, z, b_sol, hψ1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shiftedVandermonde_def, z, b_sol, hψ2]
  have hunit : IsUnit (shiftedVandermonde z).det :=
    (isUnit_det_shiftedVandermonde_iff z).mpr ⟨hz_inj, hz_ne0⟩
  have hb_eq : b = b_sol := by
    have heq := hb_mul.trans hb_sol_mul.symm
    have hinv := congrArg (shiftedVandermonde z)⁻¹.mulVec heq
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  intro u hu
  have hC := hb_val u hu
  rw [hb_eq, Fin.sum_univ_two] at hC
  simp only [b_sol, z, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
    zero_add] at hC
  dsimp only [q] at hC
  exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_pow] using hC)

/-- Repaired Eq. `\label{Recurrence-eqn-for-players-ruin-problem}` (Section 2, Example
`\label{Player-example}` (b)): for `1 / 2 < p < 1` and `u ≥ 2`, the gambler's ruin probability
satisfies `ψ(u) = ψ(u + 1) f(0) + ψ(u - 1) f(2)`. -/
theorem gamblerRuin_rec_of_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) (gamblerMeasure p) P)
    {u : ℕ} (hu : 2 ≤ u) :
    let ψ := fun k ↦ gerberDicksonRuinProb P k Y
    ψ u = ψ (u + 1) * claimPmf (gamblerMeasure p) 0 +
      ψ (u - 1) * claimPmf (gamblerMeasure p) 2 := by
  intro ψ
  let μ := gamblerMeasure p
  have hp0 : 0 < p := by linarith
  have hψ : ∀ k : ℕ, 1 ≤ k → gerberDicksonRuinProb P k Y = ((1 - p) / p) ^ k :=
    (gamblerRuin_eq_pow_via_recurrence hp hp1 hY_meas hY_indep hY_law).2
  have hf0 : claimPmf μ 0 = p := by
    rw [show μ = finiteNatMeasure (gamblerWeights p) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg hp0.le hp1.le)]
    simp [gamblerWeights]
  have hf2 : claimPmf μ 2 = 1 - p := by
    rw [show μ = finiteNatMeasure (gamblerWeights p) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg hp0.le hp1.le)]
    simp [gamblerWeights]
  dsimp [ψ]
  rw [hψ u (by omega), hψ (u + 1) (by omega), hψ (u - 1) (by omega), hf0, hf2,
    show u + 1 = (u - 1) + 2 by omega, show u = (u - 1) + 1 by omega,
    show (u - 1) + 1 - 1 = u - 1 by omega, pow_succ, pow_add]
  field_simp [hp0.ne']
  ring

/-- Counterexample for Eq. `\label{Recurrence-eqn-for-players-ruin-problem}` at `u = 1`
(Section 2, Example `\label{Player-example}` (b)): with `p = 3 / 4` and `ψ(0) = μ_Y = 1 / 2`,
`ψ(1) = 1 / 3 ≠ 5 / 24 = ψ(2) f(0) + ψ(0) f(2)`. -/
theorem erratum_gamblerRuin_rec_one_counterexample :
    let p : ℝ := 3 / 4
    let μ := gamblerMeasure p
    have : IsProbabilityMeasure μ := isProbabilityMeasure_gamblerMeasure (by norm_num) (by norm_num)
    canonRuinProb μ 1 = 1 / 3 ∧
    canonRuinProb μ 2 * claimPmf μ 0 + canonRuinProb μ 0 * claimPmf μ 2 = 5 / 24 ∧
    canonRuinProb μ 1 ≠ canonRuinProb μ 2 * claimPmf μ 0 + canonRuinProb μ 0 * claimPmf μ 2 := by
  let μ := gamblerMeasure (3 / 4)
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_gamblerMeasure (by norm_num) (by norm_num)
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ :=
    integrable_natCast_finiteNatMeasure (gamblerWeights (3 / 4))
  have hmean : claimMean μ = 1 / 2 := by
    rw [claimMean_gamblerMeasure (by norm_num) (by norm_num)]; norm_num
  have hmean_lt : claimMean μ < 1 := by rw [hmean]; norm_num
  have hf0 : claimPmf μ 0 = 3 / 4 := by
    rw [show μ = finiteNatMeasure (gamblerWeights (3 / 4)) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg (by norm_num) (by norm_num))]
    simp [gamblerWeights]
  have hf1 : claimPmf μ 1 = 0 := by
    rw [show μ = finiteNatMeasure (gamblerWeights (3 / 4)) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg (by norm_num) (by norm_num))]
    simp [gamblerWeights]
  have hf2 : claimPmf μ 2 = 1 / 4 := by
    rw [show μ = finiteNatMeasure (gamblerWeights (3 / 4)) from rfl,
      claimPmf_finiteNatMeasure (gamblerWeights_nonneg (by norm_num) (by norm_num))]
    simp [gamblerWeights]; norm_num
  have hψ0 : canonRuinProb μ 0 = 1 / 2 := by
    rw [canonRuinProb_zero_eq_claimMean hint hmean_lt, hmean]
  have hψ1 : canonRuinProb μ 1 = 1 / 3 := by
    rw [canonRuinProb_one_eq hint hmean_lt, hmean, hf0]; norm_num
  have hψ2 : canonRuinProb μ 2 = 1 / 9 := by
    rw [canonRuinProb_two_eq hint hmean_lt, hmean, hf0, hf1]; norm_num
  have hrhs : canonRuinProb μ 2 * claimPmf μ 0 + canonRuinProb μ 0 * claimPmf μ 2 = 5 / 24 := by
    rw [hψ2, hψ0, hf0, hf2]; norm_num
  refine ⟨hψ1, hrhs, ?_⟩
  rw [hψ1, hrhs]; norm_num

/-- Section 2, Example `\label{Player-example}` (b):
Generating function `G(s) = ∑'_{u=1}^∞ ψ(u) s^u = ((q / p) s) / (1 - (q / p) s)` and the
shifted series equation `\label{Eqn-for-players-ruin-problem}` for `|s| * (q / p) < 1`. -/
theorem gamblerRuin_gf_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) (gamblerMeasure p) P)
    {s : ℝ} (hs : |s| * ((1 - p) / p) < 1) :
    let q := 1 - p
    let r := q / p
    let ψ := fun u ↦ gerberDicksonRuinProb P u Y
    HasSum (fun u : ℕ ↦ ψ (u + 1) * s ^ (u + 1)) (r * s / (1 - r * s)) ∧
    ∑' u : ℕ, ψ (u + 2) * s ^ (u + 2) =
      p * ∑' u : ℕ, ψ (u + 3) * s ^ (u + 2) +
        q * ∑' u : ℕ, ψ (u + 1) * s ^ (u + 2) := by
  let q := 1 - p
  let r := q / p
  let ψ := fun u ↦ gerberDicksonRuinProb P u Y
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hr0 : 0 < r := div_pos hq0 hp0
  have hψ : ∀ u : ℕ, 1 ≤ u → ψ u = r ^ u :=
    (gamblerRuin_eq_pow_via_recurrence hp hp1 hY_meas hY_indep hY_law).2
  have hnorm : ‖r * s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr0, mul_comm]
    exact hs
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have hG : HasSum (fun u : ℕ ↦ ψ (u + 1) * s ^ (u + 1)) (r * s / (1 - r * s)) := by
    have hmul := hgeom.mul_left (r * s)
    rw [div_eq_mul_inv]
    refine hmul.congr_fun fun u ↦ ?_
    rw [hψ (u + 1) (Nat.succ_le_succ (Nat.zero_le u)), pow_succ', mul_pow]
    ring
  refine ⟨hG, ?_⟩
  have hS1 : Summable (fun u : ℕ ↦ ψ (u + 2) * s ^ (u + 2)) := by
    refine ⟨r ^ 2 * s ^ 2 / (1 - r * s), ?_⟩
    have hmul := hgeom.mul_left (r ^ 2 * s ^ 2)
    rw [div_eq_mul_inv]
    refine hmul.congr_fun fun u ↦ ?_
    rw [hψ (u + 2) (by omega), show u + 2 = (u + 1) + 1 by omega, pow_succ', pow_succ',
      mul_pow]
    ring
  have hS2 : Summable (fun u : ℕ ↦ ψ (u + 3) * s ^ (u + 2)) := by
    refine ⟨r ^ 3 * s ^ 2 / (1 - r * s), ?_⟩
    have hmul := hgeom.mul_left (r ^ 3 * s ^ 2)
    rw [div_eq_mul_inv]
    refine hmul.congr_fun fun u ↦ ?_
    rw [hψ (u + 3) (by omega), pow_add r u 3, mul_pow]
    ring
  have hS3 : Summable (fun u : ℕ ↦ ψ (u + 1) * s ^ (u + 2)) := by
    refine ⟨r * s ^ 2 / (1 - r * s), ?_⟩
    have hmul := hgeom.mul_left (r * s ^ 2)
    rw [div_eq_mul_inv]
    refine hmul.congr_fun fun u ↦ ?_
    rw [hψ (u + 1) (by omega), pow_succ', show u + 2 = u + 1 + 1 by omega, pow_succ', mul_pow]
    ring
  have hrec : ∀ u : ℕ, ψ (u + 2) * s ^ (u + 2) =
      p * (ψ (u + 3) * s ^ (u + 2)) + q * (ψ (u + 1) * s ^ (u + 2)) := fun u ↦ by
    rw [hψ (u + 2) (by omega), hψ (u + 3) (by omega), hψ (u + 1) (by omega)]
    have hp_id : p * r ^ 2 + q = r := by dsimp [r, q]; field_simp; ring
    calc r ^ (u + 2) * s ^ (u + 2)
        = r * r ^ (u + 1) * s ^ (u + 2) := by rw [pow_succ']
      _ = (p * r ^ 2 + q) * r ^ (u + 1) * s ^ (u + 2) := by rw [hp_id]
      _ = p * (r ^ (u + 3) * s ^ (u + 2)) + q * (r ^ (u + 1) * s ^ (u + 2)) := by
          rw [show u + 3 = (u + 1) + 2 by omega, pow_add r (u + 1) 2]; ring
  rw [tsum_congr hrec, Summable.tsum_add (hS2.mul_left p) (hS3.mul_left q), tsum_mul_left,
    tsum_mul_left]

end GamblerExample

/-! ### 3. Geometric Claims Example (Section 4, `\label{psi(u)-geo-dist}`) -/

section GeometricExample

lemma claimPmf_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    claimPmf (geometricMeasure p) k = (1 - (p : ℝ)) ^ k * (p : ℝ) := by
  rw [claimPmf_def, geometricMeasure_real_singleton hp]

lemma claimMean_geometricMeasure (p : unitInterval) :
    claimMean (geometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) := by
  rw [claimMean_def, show (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ id (k : ℝ) from rfl,
    ← integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable]
  simpa only [id_eq] using TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)

/-- Section 4, Example (`\label{psi(u)-geo-dist}`):
When claims follow `geometricMeasure p` with `1 / 2 < p < 1`, `ψ(u) = ((1 - p) / p)^{u + 1}`
for ALL `u ≥ 0`, and `ruinApproxTwo (geometricMeasure p) u` is exact for all `u ≥ 1`. -/
theorem gerberDicksonRuinProb_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} {p : unitInterval}
    (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) (geometricMeasure p) P) :
    (∀ u : ℕ, gerberDicksonRuinProb P u Y = ((1 - (p : ℝ)) / (p : ℝ)) ^ (u + 1)) ∧
    (∀ u : ℕ, 1 ≤ u →
      ruinApproxTwo (geometricMeasure p) u = ((1 - (p : ℝ)) / (p : ℝ)) ^ (u + 1)) := by
  have hp0 : p ≠ 0 := fun h ↦ by subst h; norm_num at hp
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hint := TauCeti.Probability.integrable_cast_geometricMeasure (p := p)
  have hmean : claimMean (geometricMeasure p) < 1 := by
    rw [claimMean_geometricMeasure, div_lt_one hp_pos]; linarith
  let r : ℝ := (1 - (p : ℝ)) / (p : ℝ)
  have hr_ne : r ≠ 0 := (div_pos (sub_pos.mpr hp1) hp_pos).ne'
  have hψ_canon : ∀ u : ℕ, canonRuinProb (geometricMeasure p) u = r ^ (u + 1) := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      cases u with
      | zero =>
        rw [canonRuinProb_zero_eq_claimMean hint hmean, claimMean_geometricMeasure, zero_add,
          pow_one]
      | succ u =>
        have hrec := canonRuinProb_firstStep (geometricMeasure p) u
        have hF : claimTail (geometricMeasure p) u = (1 - (p : ℝ)) ^ (u + 1) := by
          rw [claimTail_def, show Set.Ioi u = {k : ℕ | u + 1 ≤ k} by ext k; simp,
            TauCeti.Probability.geometricMeasure_real_Ici hp0 (u + 1)]
        have hsplit : ∑ k ∈ Finset.range (u + 1),
            canonRuinProb (geometricMeasure p) (u + 1 - k) * claimPmf (geometricMeasure p) k =
            canonRuinProb (geometricMeasure p) (u + 1) * (p : ℝ) +
              ∑ k ∈ Finset.Icc 1 u, r ^ (u + 2 - k) * ((1 - (p : ℝ)) ^ k * (p : ℝ)) := by
          rw [Finset.sum_range_succ', Nat.sub_zero, claimPmf_geometricMeasure hp0 0, pow_zero,
            one_mul, add_comm]
          congr 1
          refine Finset.sum_nbij' (fun k ↦ k + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
          · intro k _; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk; omega
          · intro k hk
            rw [Finset.mem_range] at hk
            rw [Nat.succ_sub_succ_eq_sub, ih (u - k) (by omega),
              claimPmf_geometricMeasure hp0 (k + 1), show u - k + 1 = u + 2 - (k + 1) by omega]
        rw [hsplit, hF, ih u (by omega)] at hrec
        have hgeom_id : ∑ k ∈ Finset.Icc 1 u, r ^ (u + 2 - k) * ((1 - (p : ℝ)) ^ k * (p : ℝ)) +
            (1 - (p : ℝ)) ^ (u + 1) = r ^ (u + 1) - (p : ℝ) * r ^ (u + 2) := by
          have hterm : ∀ k ∈ Finset.Icc 1 u,
              r ^ (u + 2 - k) * ((1 - (p : ℝ)) ^ k * (p : ℝ)) =
                r ^ (u + 2) * ((p : ℝ) ^ k * (p : ℝ)) := fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk
            have hpow : r ^ (u + 2) = r ^ (u + 2 - k) * r ^ k := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hpk : r ^ k * (p : ℝ) ^ k = (1 - (p : ℝ)) ^ k := by
              rw [← mul_pow]; dsimp [r]; rw [div_mul_cancel₀ _ hp_pos.ne']
            rw [hpow, mul_assoc (r ^ (u + 2 - k)), mul_comm (r ^ k), ← hpk]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have hsum_p : ∑ k ∈ Finset.Icc 1 u, (p : ℝ) ^ k * (p : ℝ) =
              (p : ℝ) * ((1 - (p : ℝ) ^ u) * (p : ℝ) / (1 - (p : ℝ))) := by
            have hIcc : ∑ k ∈ Finset.Icc 1 u, (p : ℝ) ^ k * (p : ℝ) =
                (p : ℝ) ^ 2 * ∑ k ∈ Finset.range u, (p : ℝ) ^ k := by
              rw [Finset.mul_sum]
              refine Finset.sum_nbij' (fun k ↦ k - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
              · intro k hk; rw [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
              · intro k hk; simp only [Finset.mem_Icc] at hk; omega
              · intro k _; omega
              · intro k hk
                simp only [Finset.mem_Icc] at hk
                have hk_eq : k = (k - 1) + 1 := by omega
                rw [hk_eq, pow_succ', pow_two, Nat.add_sub_cancel]
                ring
            rw [hIcc, geom_sum_eq hp1.ne]
            have h1p : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
            have hp1_neg : (p : ℝ) - 1 = -(1 - (p : ℝ)) := by ring
            calc (p : ℝ) ^ 2 * (((p : ℝ) ^ u - 1) / ((p : ℝ) - 1))
              _ = (p : ℝ) * ((1 - (p : ℝ) ^ u) * (p : ℝ) / (1 - (p : ℝ))) := by
                    rw [hp1_neg]; field_simp; ring
          rw [hsum_p]
          have h1p : (1 - (p : ℝ)) ^ (u + 1) = r ^ (u + 1) * (p : ℝ) ^ (u + 1) := by
            rw [← mul_pow]; dsimp [r]; rw [div_mul_cancel₀ _ hp_pos.ne']
          rw [h1p, show r ^ (u + 2) = r ^ (u + 1) * ((1 - (p : ℝ)) / (p : ℝ)) by rw [pow_succ]]
          have h1p_ne : 1 - (p : ℝ) ≠ 0 := (sub_pos.mpr hp1).ne'
          field_simp [hp_pos.ne', h1p_ne]
          rw [pow_succ]
          ring
        have hmul_p : canonRuinProb (geometricMeasure p) (u + 1) * (p : ℝ) =
            (p : ℝ) * r ^ (u + 2) := by
          linarith
        exact mul_right_cancel₀ hp_pos.ne' (by linarith)
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · rw [gerberDicksonRuinProb_eq_canonRuinProb hY_meas hY_indep hY_law]
    exact hψ_canon u
  · rw [ruinApproxTwo_def, hψ_canon 1, hψ_canon 2]
    have hdiv : r ^ (2 + 1) / r ^ (1 + 1) = r := by
      rw [show (2 + 1 : ℕ) = (1 + 1) + 1 by omega, pow_succ]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ hr_ne)
    rw [hdiv, ← pow_add, show (1 + 1) + (u - 1) = u + 1 by omega]

/-- Section 4, Example (`\label{psi(u)-geo-dist}`):
Direct computation of `ruinApproxTwo (geometricMeasure p) u` from Eq. `\label{Approximation-2}`
for all `1 ≤ u` (`1 / 2 < p < 1`). -/
theorem ruinApproxTwo_geometric {p : unitInterval} (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {u : ℕ} (hu : 1 ≤ u) :
    ruinApproxTwo (geometricMeasure p) u = ((1 - (p : ℝ)) / (p : ℝ)) ^ (u + 1) := by
  have hp0 : p ≠ 0 := fun h ↦ by subst h; norm_num at hp
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hint := TauCeti.Probability.integrable_cast_geometricMeasure (p := p)
  have hmean : claimMean (geometricMeasure p) < 1 := by
    rw [claimMean_geometricMeasure, div_lt_one hp_pos]; linarith
  have hf0 : claimPmf (geometricMeasure p) 0 = (p : ℝ) := by
    rw [claimPmf_geometricMeasure hp0 0, pow_zero, one_mul]
  have hf1 : claimPmf (geometricMeasure p) 1 = (1 - (p : ℝ)) * (p : ℝ) := by
    rw [claimPmf_geometricMeasure hp0 1, pow_one]
  rw [ruinApproxTwo_eq_formula hint hmean, claimMean_geometricMeasure, hf0, hf1]
  have h1 : 1 - (1 - (1 - (p : ℝ)) / (p : ℝ)) / (p : ℝ) = ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 := by
    field_simp [hp_pos.ne']; ring
  have h2 : 1 - (1 - (1 - (p : ℝ)) / (p : ℝ)) / (p : ℝ) *
      ((1 - (1 - (p : ℝ)) * (p : ℝ)) / (p : ℝ)) = ((1 - (p : ℝ)) / (p : ℝ)) ^ 3 := by
    field_simp [hp_pos.ne']; ring
  rw [h1, h2]
  have hr_ne : ((1 - (p : ℝ)) / (p : ℝ)) ≠ 0 := (div_pos (sub_pos.mpr hp1) hp_pos).ne'
  rw [show (((1 - (p : ℝ)) / (p : ℝ)) ^ 3 / ((1 - (p : ℝ)) / (p : ℝ)) ^ 2) =
      (1 - (p : ℝ)) / (p : ℝ) by rw [pow_succ]; exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hr_ne)]
  rw [← pow_add, show 2 + (u - 1) = u + 1 by omega]

end GeometricExample

/-! ### 4. `(a, b, 0)`-Class Example (Section 4, `\label{Approximation-2-for-(a,b,0)}`) -/

section PanjerABZeroExample

private lemma rpow_neg_natCast {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Closed-form `f(0), f(1), μ_Y` for any `(a, b, 0)` probability law with `a ≠ 0`, `a < 1`,
`0 < a + b`. -/
theorem claimMean_of_isPanjerABZero {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) (ha0 : a ≠ 0) (ha1 : a < 1) (hab : 0 < a + b) :
    claimPmf μ 0 = (1 - a) ^ ((a + b) / a) ∧
    claimPmf μ 1 = (a + b) * (1 - a) ^ ((a + b) / a) ∧
    Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
    claimMean μ = (a + b) / (1 - a) := by
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · obtain ⟨n, p, _, hp_pos, hp_lt1, hb_eq, hp_eq, rfl⟩ := h.eq_binomial_of_neg ha_neg hab
    have hrpow : (1 - a) ^ ((a + b) / a) = (1 - (p : ℝ)) ^ n := by
      have hexp : (a + b) / a = -(n : ℝ) := by
        rw [hb_eq]; field_simp [ha_neg.ne]; push_cast; ring
      have h1p : 1 - (p : ℝ) = (1 - a)⁻¹ := by
        rw [hp_eq]; field_simp [h1a_pos.ne']; ring
      rw [hexp, rpow_neg_natCast h1a_pos, h1p, inv_pow]
    have hf0 : claimPmf (binomial n p) 0 = (1 - a) ^ ((a + b) / a) := by
      rw [claimPmf_def, binomial_real_zero, hrpow]
    have hf1 : claimPmf (binomial n p) 1 = (a + b) * (1 - a) ^ ((a + b) / a) := by
      have hrec := h 0
      simp only [zero_add, Nat.cast_one, one_mul, mul_one] at hrec
      rw [claimPmf_def, hrec, ← claimPmf_def, hf0]
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (binomial n p) := integrable_binomial _
    have hmean : claimMean (binomial n p) = (a + b) / (1 - a) := by
      rw [claimMean_def, show (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ id (k : ℝ) from rfl,
        ← integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable]
      have hid := integral_of_hasLaw_binomial
        (P := (binomial n p).map (Nat.cast : ℕ → ℝ)) (X := id) (n := n) (p := p)
        ⟨measurable_id.aemeasurable, Measure.map_id⟩
      have hid' : ∫ y : ℝ, id y ∂Bin(ℝ, n, p) = (p : ℝ) * (n : ℝ) := by
        simpa only [id_eq] using hid
      rw [hid', hp_eq, hb_eq]
      field_simp [ha_neg.ne, h1a_pos.ne']; push_cast; ring
    exact ⟨hf0, hf1, hint, hmean⟩
  · have hμ := h.eq_negativeBinomialMeasure_of_pos ha_pos hab
    subst hμ
    set r : ℝ := (a + b) / a
    set p : ℝ := 1 - a
    have hr_pos : 0 < r := div_pos hab ha_pos
    have hp_pos : 0 < p := h1a_pos
    have hp_le1 : p ≤ 1 := by dsimp [p]; linarith
    have hf0 : claimPmf (TauCeti.Probability.negativeBinomialMeasure r p) 0 =
        (1 - a) ^ ((a + b) / a) := by
      rw [claimPmf_def, TauCeti.Probability.negativeBinomialMeasure_real_singleton hr_pos.le hp_pos
        hp_le1, TauCeti.Probability.negativeBinomialWeightReal_eq_gamma hr_pos.ne']
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero,
        mul_one, div_self (Real.Gamma_pos_of_pos hr_pos).ne']
      simp [r, p]
    have hf1 : claimPmf (TauCeti.Probability.negativeBinomialMeasure r p) 1 =
        (a + b) * (1 - a) ^ ((a + b) / a) := by
      have hrec := h 0
      simp only [zero_add, Nat.cast_one, one_mul, mul_one] at hrec
      rw [claimPmf_def, hrec, ← claimPmf_def, hf0]
    have hint : Integrable (fun k : ℕ ↦ (k : ℝ))
        (TauCeti.Probability.negativeBinomialMeasure r p) := by
      have hid : Integrable id
          (Measure.map (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure r p)) :=
        (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1).integrable le_rfl
      exact (integrable_map_measure aestronglyMeasurable_id
        Measurable.of_discrete.aemeasurable).mp hid
    have hmean : claimMean (TauCeti.Probability.negativeBinomialMeasure r p) =
        (a + b) / (1 - a) := by
      rw [claimMean_def, show (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ id (k : ℝ) from rfl,
        ← integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable]
      have hid : ∫ y : ℝ, id y ∂((TauCeti.Probability.negativeBinomialMeasure r p).map
          (Nat.cast : ℕ → ℝ)) = r * (1 - p) / p := by
        simpa only [id_eq] using
          TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr_pos.le hp_pos hp_le1
      rw [hid]
      dsimp [r, p]; field_simp [ha_pos.ne', h1a_pos.ne']; ring
    exact ⟨hf0, hf1, hint, hmean⟩

/-- Section 4, Eq. `\label{Approximation-2-for-(a,b,0)}`: for any `(a, b, 0)`-class claim law `μ`
with `a ≠ 0`, `a < 1`, `0 < a + b`, and `(a + b) / (1 - a) < 1`, `ruinApproxTwo μ u` matches
Eq. `\label{Approximation-2-for-(a,b,0)}` for all `u : ℕ` (applied on `u ≥ 1` in the source). -/
theorem ruinApproxTwo_panjerABZero {μ : Measure ℕ} [IsProbabilityMeasure μ] {a b : ℝ}
    (h : IsPanjerABZero μ a b) (ha0 : a ≠ 0) (ha1 : a < 1) (hab : 0 < a + b)
    (hmean_lt : (a + b) / (1 - a) < 1) (u : ℕ) :
    let f0 := (1 - a) ^ ((a + b) / a)
    let f1 := (a + b) * (1 - a) ^ ((a + b) / a)
    let μY := (a + b) / (1 - a)
    ruinApproxTwo μ u =
      (1 - (1 - μY) / f0) * ((1 - ((1 - μY) / f0) * ((1 - f1) / f0)) / (1 - (1 - μY) / f0)) ^
        (u - 1) := by
  obtain ⟨hf0, hf1, hint, hmean⟩ := claimMean_of_isPanjerABZero h ha0 ha1 hab
  have hmean' : claimMean μ < 1 := by rwa [hmean]
  rw [ruinApproxTwo_eq_formula hint hmean' u, hf0, hf1, hmean]

/-- Section 4, Poisson specialization (`a = 0`, `b = λ > 0`) of `(a, b, 0)`:
`f(0) = exp (-λ)`, `f(1) = λ exp (-λ)`, `μ_Y = λ`, and the exact `ruinApproxTwo` formula for
`λ < 1`. -/
theorem ruinApproxTwo_poisson {r : ℝ≥0} (hr : (r : ℝ) < 1) (u : ℕ) :
    claimPmf (poissonMeasure r) 0 = Real.exp (-(r : ℝ)) ∧
    claimPmf (poissonMeasure r) 1 = (r : ℝ) * Real.exp (-(r : ℝ)) ∧
    claimMean (poissonMeasure r) = (r : ℝ) ∧
    ruinApproxTwo (poissonMeasure r) u =
      (1 - (1 - (r : ℝ)) / Real.exp (-(r : ℝ))) *
        ((1 - ((1 - (r : ℝ)) / Real.exp (-(r : ℝ))) *
            ((1 - (r : ℝ) * Real.exp (-(r : ℝ))) / Real.exp (-(r : ℝ)))) /
          (1 - (1 - (r : ℝ)) / Real.exp (-(r : ℝ)))) ^ (u - 1) := by
  have hf0 : claimPmf (poissonMeasure r) 0 = Real.exp (-(r : ℝ)) := by
    rw [claimPmf_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]
  have hf1 : claimPmf (poissonMeasure r) 1 = (r : ℝ) * Real.exp (-(r : ℝ)) := by
    rw [claimPmf_def, poissonMeasure_real_singleton]; simp [mul_comm]
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_one
  have hmean : claimMean (poissonMeasure r) = (r : ℝ) := by
    rw [claimMean_def, TauCeti.Probability.integral_natCast_poissonMeasure]
  have hmean_lt : claimMean (poissonMeasure r) < 1 := by rwa [hmean]
  refine ⟨hf0, hf1, hmean, ?_⟩
  rw [ruinApproxTwo_eq_formula hint hmean_lt u, hf0, hf1, hmean]

/-- Section 4, `a → 0` limit connecting `(1 - a)^{(a + b) / a}` to the Poisson value `exp (-b)`. -/
theorem tendsto_panjer_f0_zero (b : ℝ) :
    Tendsto (fun a : ℝ ↦ (1 - a) ^ ((a + b) / a)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Real.exp (-b))) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hlog := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp (0 : ℝ) h1
    simpa [Function.comp_def] using hlog
  have hslope : Tendsto (fun a : ℝ ↦ Real.log (1 - a) / a) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (-1)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    refine hs.congr' (Eventually.of_forall fun a ↦ ?_)
    simp [slope_def_field]
  have hexp_arg : Tendsto (fun a : ℝ ↦ (a + b) * (Real.log (1 - a) / a))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-b)) := by
    have hlin : Tendsto (fun a : ℝ ↦ a + b) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (0 + b)) :=
      (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_add] at hlin
    simpa [mul_neg_one] using hlin.mul hslope
  have hlim_exp := Real.continuous_exp.continuousAt.tendsto.comp hexp_arg
  refine hlim_exp.congr' ?_
  have hIio : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds (by norm_num)
  filter_upwards [nhdsWithin_le_nhds hIio, self_mem_nhdsWithin] with a ha1 _
  have ha_pos : 0 < 1 - a := sub_pos.mpr ha1
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos ha_pos]
  congr 1
  ring

/-- Counterexample for Erratum 3 (Section 4, Example `\label{Approximation-2-for-(a,b,0)}`):
`poissonMeasure (1 / 2)` satisfies `IsPanjerABZero (poissonMeasure (1 / 2)) 0 (1 / 2)` with
`a = 0 ≠ 1`, where `(a + b) / a` divides by zero in standard arithmetic (and under totalized
division `(1 - 0)^((0 + 1 / 2) / 0) = 1 ≠ exp (-1 / 2) = claimPmf (poissonMeasure (1 / 2)) 0`). -/
theorem erratum_panjer_zero_counterexample :
    let a : ℝ := 0
    let b : ℝ := 1 / 2
    let μ := poissonMeasure (1 / 2 : ℝ≥0)
    IsPanjerABZero μ a b ∧ a ≠ 1 ∧
      (1 - a) ^ ((a + b) / a) ≠ claimPmf μ 0 := by
  refine ⟨?_, by norm_num, ?_⟩
  · simpa using isPanjerABZero_poissonMeasure (1 / 2 : ℝ≥0)
  · rw [claimPmf_def, TauCeti.Probability.poissonMeasure_real_singleton_zero]
    norm_num
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

end PanjerABZeroExample

/-! ### 5. Numerical Examples 1–5 (Section 5) -/

section NumericalExamples

/-- Numerical Example 1 (`\label{Numerical-example-1}`): `m = 2`, `f = [1/2, 1/4, 1/4]`. -/
noncomputable def ex1Weights : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

private lemma ex1Weights_nonneg (k : Fin 3) : 0 ≤ ex1Weights k := by
  fin_cases k <;> norm_num [ex1Weights]

private lemma ex1Weights_sum : ∑ k : Fin 3, ex1Weights k = 1 := by
  simp [Fin.sum_univ_three, ex1Weights]; norm_num

/-- Claim measure on `ℕ` for Numerical Example 1. -/
noncomputable def ex1Measure : Measure ℕ := finiteNatMeasure ex1Weights

lemma ex1Measure_def : ex1Measure = finiteNatMeasure ex1Weights := rfl

/-- `ex1Measure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_ex1Measure : IsProbabilityMeasure ex1Measure :=
  isProbabilityMeasure_finiteNatMeasure ex1Weights_nonneg ex1Weights_sum

/-- Counterexample for Erratum 2 (Section 3.1, Eqs. `\label{Polynomial-q}` and
`\label{Upper-bound-1-for roots}`): on `ex1Measure` (`m = 2`, `f = [1/2, 1/4, 1/4]`), replacing
`β_k = F̄(k) / f(0)` by the printed `F̄(y) / f(0)` evaluated at `y = 2` fails both
`(y - 1) q_printed(y) = p(y)` (`2 ≠ 3 / 2`) and the upper-limit sum bound
`∑_{k=1}^m F̄(k) / f(0) = ∑_{k=1}^1 F̄(k) / f(0) = 1 / 2 < 1` (since `F̄(0) / f(0) = 1` when
evaluated at `y = 0`). -/
theorem erratum_ruinReducedPoly_typo_counterexample :
    let qPrinted : ℝ → ℝ := fun y ↦
      y ^ (2 - 1) - ∑ _k ∈ Finset.Icc 1 (2 - 1),
        (claimTail ex1Measure 2 / claimPmf ex1Measure 0) * y ^ (2 - 1 - 1)
    let p := ruinCharPoly 2 (ruinRecCoeff ex1Measure)
    (2 - 1) * qPrinted 2 = 2 ∧ p.eval 2 = 3 / 2 ∧ (2 - 1) * qPrinted 2 ≠ p.eval 2 ∧
    (∑ _k ∈ Finset.Icc 1 2, claimTail ex1Measure 0 / claimPmf ex1Measure 0) = 2 ∧
    ¬ (∑ _k ∈ Finset.Icc 1 2, claimTail ex1Measure 0 / claimPmf ex1Measure 0 < 1) := by
  have hf0 : claimPmf ex1Measure 0 = 1 / 2 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hf1 : claimPmf ex1Measure 1 = 1 / 4 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hf2 : claimPmf ex1Measure 2 = 1 / 4 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hsupp : ex1Measure (Set.Ioi 2) = 0 := finiteNatMeasure_Ioi _
  have hF0 : claimTail ex1Measure 0 = 1 / 2 := by
    rw [claimTail_zero, hf0]; norm_num
  have hF2 : claimTail ex1Measure 2 = 0 := claimTail_eq_zero_of_ge hsupp le_rfl
  have hp2 : (ruinCharPoly 2 (ruinRecCoeff ex1Measure)).eval 2 = 3 / 2 := by
    rw [ruinCharPoly_eval, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, ruinRecCoeff_zero, ruinRecCoeff_succ,
      hf0, hf1, hf2]
    norm_num
  have hq2 : (2 - 1 : ℝ) * (2 ^ (2 - 1) - ∑ _k ∈ Finset.Icc 1 (2 - 1),
      (claimTail ex1Measure 2 / claimPmf ex1Measure 0) * (2 : ℝ) ^ (2 - 1 - 1)) = 2 := by
    simp [hF2]
    norm_num
  have hsum : ∑ _k ∈ Finset.Icc 1 2, claimTail ex1Measure 0 / claimPmf ex1Measure 0 = 2 := by
    simp [hF0, hf0]
  refine ⟨hq2, hp2, ?_, hsum, ?_⟩
  · rw [hq2, hp2]; norm_num
  · rw [hsum]; norm_num

/-- Section 5, Numerical Example 1 (`\label{Numerical-example-1}`):
exact mean `3 / 4`, factored characteristic polynomial `(X - 1)(X - 1 / 2)`, and closed-form
ruin probability `ψ(u) = \hat{ψ}_1(u) = \hat{ψ}_2(u) = (1 / 2)^u` for all `u ≥ 1`. -/
theorem ex1_ruinProb_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℕ} (hY_meas : ∀ j, Measurable (Y j)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ j, HasLaw (Y j) ex1Measure P) :
    claimMean ex1Measure = 3 / 4 ∧
    (ruinCharPoly 2 (ruinRecCoeff ex1Measure) = (X - 1) * (X - C (1 / 2))) ∧
    gerberDicksonRuinProb P 0 Y = 3 / 4 ∧
    (∀ u : ℕ, 1 ≤ u → gerberDicksonRuinProb P u Y = (1 / 2 : ℝ) ^ u) ∧
    (∀ u : ℕ, 1 ≤ u → ruinApproxOne 1 (1 / 2) u = (1 / 2 : ℝ) ^ u) ∧
    (∀ u : ℕ, 1 ≤ u → ruinApproxTwo ex1Measure u = (1 / 2 : ℝ) ^ u) := by
  have hf0 : claimPmf ex1Measure 0 = 1 / 2 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hf1 : claimPmf ex1Measure 1 = 1 / 4 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hf2 : claimPmf ex1Measure 2 = 1 / 4 := by
    rw [ex1Measure_def, claimPmf_finiteNatMeasure ex1Weights_nonneg]; simp [ex1Weights]
  have hmean_eq : claimMean ex1Measure = 3 / 4 := by
    rw [ex1Measure_def, claimMean_finiteNatMeasure ex1Weights_nonneg, Fin.sum_univ_three]
    simp [ex1Weights]; norm_num
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ex1Measure :=
    integrable_natCast_finiteNatMeasure ex1Weights
  have hmean : claimMean ex1Measure < 1 := by rw [hmean_eq]; norm_num
  have hsupp : ex1Measure (Set.Ioi 2) = 0 := finiteNatMeasure_Ioi _
  have hcharR : ruinCharPoly 2 (ruinRecCoeff ex1Measure) = (X - 1) * (X - C (1 / 2)) := by
    apply Polynomial.funext
    intro y
    rw [ruinCharPoly_eval, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.reduceSub, pow_one, pow_zero, mul_one, ruinRecCoeff_zero, ruinRecCoeff_succ,
      hf0, hf1, hf2, eval_mul, eval_sub, eval_X, eval_one, eval_C]
    ring
  have hcharC : ((ruinLinearRecurrence ex1Measure 2).map Complex.ofRealHom).charPoly =
      ∏ j : Fin 2, (X - C (![(1 : ℂ), ((1 / 2 : ℝ) : ℂ)] j)) := by
    rw [LinearRecurrence.charPoly_map, ruinLinearRecurrence_charPoly_eq, hcharR, Fin.prod_univ_two]
    simp [Polynomial.map_mul, Polynomial.map_sub]
  let z : Fin 2 → ℂ := ![(1 : ℂ), ((1 / 2 : ℝ) : ℂ)]
  have hz_inj : Function.Injective z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hz_ne0 : ∀ j : Fin 2, z j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [z]
  obtain ⟨b, ⟨hb_mul, hb_val⟩, _⟩ :=
    gerberDickson_simple_roots hY_meas hY_indep hY_law (le_refl 2) hsupp hmean hz_inj hz_ne0 hcharC
  have hψ0 : gerberDicksonRuinProb P 0 Y = 3 / 4 := by
    rw [gerberDicksonRuinProb_zero_eq_claimMean hY_meas hY_indep hY_law hint hmean, hmean_eq]
  have hψ1 : gerberDicksonRuinProb P 1 Y = 1 / 2 := by
    rw [gerberDicksonRuinProb_one_eq hY_meas hY_indep hY_law hint hmean, hf0, hmean_eq]; norm_num
  have hψ2 : gerberDicksonRuinProb P 2 Y = 1 / 4 := by
    rw [gerberDicksonRuinProb_two_eq hY_meas hY_indep hY_law hint hmean, hf0, hf1, hmean_eq]
    norm_num
  let b_sol : Fin 2 → ℂ := ![0, 1]
  have hb_sol_mul : (shiftedVandermonde z).mulVec b_sol =
      fun i : Fin 2 ↦ (gerberDicksonRuinProb P (i.1 + 1) Y : ℂ) := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shiftedVandermonde_def, z, b_sol, hψ1]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shiftedVandermonde_def, z, b_sol, hψ2]
      norm_num
  have hunit : IsUnit (shiftedVandermonde z).det :=
    (isUnit_det_shiftedVandermonde_iff z).mpr ⟨hz_inj, hz_ne0⟩
  have hb_eq : b = b_sol := by
    have hinv := congrArg (shiftedVandermonde z)⁻¹.mulVec (hb_mul.trans hb_sol_mul.symm)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  refine ⟨hmean_eq, hcharR, hψ0, fun u hu ↦ ?_, fun u _ ↦ ?_, fun u hu ↦ ?_⟩
  · have hC := hb_val u hu
    rw [hb_eq, Fin.sum_univ_two] at hC
    simp only [b_sol, z, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
      zero_add] at hC
    exact Complex.ofReal_inj.mp (by simpa [Complex.ofReal_pow] using hC)
  · simp [ruinApproxOne_def]
  · rw [ruinApproxTwo_eq_formula hint hmean, hf0, hf1, hmean_eq]
    norm_num [show (1 / 2 : ℝ) = 1 / 2 by rfl]
    rw [← pow_succ', show u - 1 + 1 = u by omega]

/-- Numerical Example 2 (`\label{Numerical-example-2}`): `Binomial(5, 99/500)`. -/
noncomputable def ex2Prob : unitInterval := ⟨99 / 500, by norm_num, by norm_num⟩

/-- Section 5, Numerical Example 2 (`\label{Numerical-example-2}`):
mean `99 / 100`, support bounded by `5`, intervals for `ψ(1)` and `ψ(2)`, unique positive reduced
root `z_2 ∈ (0.974, 0.976)`, and negative real root `z_3 ∈ (-0.081, -0.079)`. -/
theorem ex2_main :
    let μ := binomial 5 ex2Prob
    claimMean μ = 99 / 100 ∧
    μ (Set.Ioi 5) = 0 ∧
    0 < claimPmf μ 5 ∧
    (0.9698 < canonRuinProb μ 1 ∧ canonRuinProb μ 1 < 0.9699) ∧
    (0.9463 < canonRuinProb μ 2 ∧ canonRuinProb μ 2 < 0.9464) ∧
    (∃! z₂ : ℝ, 0 < z₂ ∧
      (ruinReducedPoly 5 (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₂ ∧
      z₂ ∈ Set.Ioo 0.974 0.976) ∧
    (∃ z₃ ∈ Set.Ioo (-0.081 : ℝ) (-0.079),
      (ruinReducedPoly 5 (fun k ↦ claimTail μ k / claimPmf μ 0)).IsRoot z₃) := by
  let μ := binomial 5 ex2Prob
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := integrable_binomial _
  have hmean_eq : claimMean μ = 99 / 100 := by
    rw [claimMean_def, show (fun k : ℕ ↦ (k : ℝ)) = fun k : ℕ ↦ id (k : ℝ) from rfl,
      ← integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable]
    have hid := integral_of_hasLaw_binomial
      (P := μ.map (Nat.cast : ℕ → ℝ)) (X := id) (n := 5) (p := ex2Prob)
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have hid' : ∫ y : ℝ, id y ∂μ.map (Nat.cast : ℕ → ℝ) = (ex2Prob : ℝ) * 5 := by
      simpa only [id_eq, Nat.cast_ofNat] using hid
    rw [hid']
    norm_num [ex2Prob]
  have hmean : claimMean μ < 1 := by rw [hmean_eq]; norm_num
  have hsupp : μ (Set.Ioi 5) = 0 := by
    have h0 : ∀ k ∈ Set.Ioi 5, μ {k} = 0 := fun k hk ↦ by
      rw [binomial_singleton, Nat.choose_eq_zero_of_lt (Set.mem_Ioi.mp hk)]
      simp
    rw [← Measure.sum_smul_dirac μ, Measure.sum_apply _ measurableSet_Ioi, tsum_eq_zero_iff]
    intro k
    by_cases hk : 5 < k
    · simp [h0 k hk]
    · simp [Measure.dirac_apply' _ measurableSet_Ioi, hk]
  have hf5 : 0 < claimPmf μ 5 := by
    rw [claimPmf_def, binomial_real_self]; norm_num [ex2Prob]
  have hf0 : claimPmf μ 0 = (401 / 500 : ℝ) ^ 5 := by
    rw [claimPmf_def, binomial_real_zero]; norm_num [ex2Prob]
  have hf1 : claimPmf μ 1 = 5 * (99 / 500) * (401 / 500 : ℝ) ^ 4 := by
    rw [claimPmf_def, binomial_real_singleton]; norm_num [ex2Prob]
  have hψ1 : 0.9698 < canonRuinProb μ 1 ∧ canonRuinProb μ 1 < 0.9699 := by
    rw [canonRuinProb_one_eq hint hmean, hf0, hmean_eq]; constructor <;> norm_num
  have hψ2 : 0.9463 < canonRuinProb μ 2 ∧ canonRuinProb μ 2 < 0.9464 := by
    rw [canonRuinProb_two_eq hint hmean, hf0, hf1, hmean_eq]; constructor <;> norm_num
  let β := fun k ↦ claimTail μ k / claimPmf μ 0
  let q := ruinReducedPoly 5 β
  have hF : ∀ k : ℕ, claimTail μ k = 1 - ∑ j ∈ Finset.range (k + 1), claimPmf μ j := fun k ↦ by
    rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf]
  have hq_eval : ∀ y : ℝ, q.eval y =
      y ^ 4 - (β 1 * y ^ 3 + β 2 * y ^ 2 + β 3 * y + β 4) := fun y ↦ by
    rw [ruinReducedPoly_eval, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton]
    ring
  have hc2 : Nat.choose 5 2 = 10 := by decide
  have hc3 : Nat.choose 5 3 = 10 := by decide
  have hc4 : Nat.choose 5 4 = 5 := by decide
  have hf2 : claimPmf μ 2 = 10 * (99 / 500 : ℝ) ^ 2 * (401 / 500 : ℝ) ^ 3 := by
    rw [claimPmf_def, binomial_real_singleton, hc2]; norm_num [ex2Prob]
  have hf3 : claimPmf μ 3 = 10 * (99 / 500 : ℝ) ^ 3 * (401 / 500 : ℝ) ^ 2 := by
    rw [claimPmf_def, binomial_real_singleton, hc3]; norm_num [ex2Prob]
  have hf4 : claimPmf μ 4 = 5 * (99 / 500 : ℝ) ^ 4 * (401 / 500 : ℝ) := by
    rw [claimPmf_def, binomial_real_singleton, hc4]; norm_num [ex2Prob]
  have hq_974 : q.eval 0.974 < 0 := by
    rw [hq_eval]
    simp only [β, hF, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hf0, hf1, hf2, hf3, hf4]
    norm_num
  have hq_976 : 0 < q.eval 0.976 := by
    rw [hq_eval]
    simp only [β, hF, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hf0, hf1, hf2, hf3, hf4]
    norm_num
  have hq_neg81 : 0 < q.eval (-0.081) := by
    rw [hq_eval]
    simp only [β, hF, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hf0, hf1, hf2, hf3, hf4]
    norm_num
  have hq_neg79 : q.eval (-0.079) < 0 := by
    rw [hq_eval]
    simp only [β, hF, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hf0, hf1, hf2, hf3, hf4]
    norm_num
  obtain ⟨z₂_ex, hz₂_mem, hz₂_root⟩ := intermediate_value_Ioo (by norm_num : (0.974 : ℝ) ≤ 0.976)
    q.continuous.continuousOn ⟨hq_974, hq_976⟩
  obtain ⟨z₂_u, ⟨hz₂_upos, hz₂_uroot⟩, hz₂_uniq⟩ :=
    existsUnique_pos_root_ruinReducedPoly_claim (by omega : 2 ≤ 5) hsupp hf5 hmean
  have hz₂_eq : z₂_ex = z₂_u := hz₂_uniq z₂_ex ⟨by linarith [hz₂_mem.1], hz₂_root⟩
  obtain ⟨z₃, hz₃_mem, hz₃_root⟩ :=
    intermediate_value_Ioo' (by norm_num : (-0.081 : ℝ) ≤ -0.079)
      q.continuous.continuousOn ⟨hq_neg79, hq_neg81⟩
  refine ⟨hmean_eq, hsupp, hf5, hψ1, hψ2, ⟨z₂_u, ⟨hz₂_upos, hz₂_uroot, hz₂_eq ▸ hz₂_mem⟩,
    fun z ⟨hzp, hzr, _⟩ ↦ hz₂_uniq z ⟨hzp, hzr⟩⟩, ⟨z₃, hz₃_mem, hz₃_root⟩⟩

/-- Numerical Example 3 (`\label{Numerical-example-3}`): `m = 7`, `f(0) = 7/8`, `f(7) = 1/8`. -/
noncomputable def ex3Weights : Fin 8 → ℝ := ![7 / 8, 0, 0, 0, 0, 0, 0, 1 / 8]

private lemma ex3Weights_nonneg (k : Fin 8) : 0 ≤ ex3Weights k := by
  fin_cases k <;> norm_num [ex3Weights]

private lemma ex3Weights_sum : ∑ k : Fin 8, ex3Weights k = 1 := by
  simp [Fin.sum_univ_eight, ex3Weights]; norm_num

/-- Claim measure on `ℕ` for Numerical Example 3. -/
noncomputable def ex3Measure : Measure ℕ := finiteNatMeasure ex3Weights

lemma ex3Measure_def : ex3Measure = finiteNatMeasure ex3Weights := rfl

/-- `ex3Measure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_ex3Measure : IsProbabilityMeasure ex3Measure :=
  isProbabilityMeasure_finiteNatMeasure ex3Weights_nonneg ex3Weights_sum

/-- Section 5, Numerical Example 3 (`\label{Numerical-example-3}`):
mean `7 / 8`, support bounded by `7`, exact `ψ(1) = 6 / 7` and `ψ(2) = 41 / 49`, unique positive
reduced root `z_2 ∈ (0.957, 0.958)`, and negative real root `z_3 ∈ (-0.656, -0.655)`. -/
theorem ex3_main :
    claimMean ex3Measure = 7 / 8 ∧
    ex3Measure (Set.Ioi 7) = 0 ∧
    0 < claimPmf ex3Measure 7 ∧
    canonRuinProb ex3Measure 1 = 6 / 7 ∧
    canonRuinProb ex3Measure 2 = 41 / 49 ∧
    (∃! z₂ : ℝ, 0 < z₂ ∧
      (ruinReducedPoly 7 (fun k ↦ claimTail ex3Measure k / claimPmf ex3Measure 0)).IsRoot z₂ ∧
      z₂ ∈ Set.Ioo 0.957 0.958) ∧
    (∃ z₃ ∈ Set.Ioo (-0.656 : ℝ) (-0.655),
      (ruinReducedPoly 7 (fun k ↦ claimTail ex3Measure k / claimPmf ex3Measure 0)).IsRoot z₃) := by
  have hmean_eq : claimMean ex3Measure = 7 / 8 := by
    rw [ex3Measure_def, claimMean_finiteNatMeasure ex3Weights_nonneg, Fin.sum_univ_eight]
    simp [ex3Weights]; norm_num
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ex3Measure :=
    integrable_natCast_finiteNatMeasure ex3Weights
  have hmean : claimMean ex3Measure < 1 := by rw [hmean_eq]; norm_num
  have hsupp : ex3Measure (Set.Ioi 7) = 0 := finiteNatMeasure_Ioi _
  have hf : ∀ k : Fin 8, claimPmf ex3Measure k.1 = ex3Weights k := fun k ↦ by
    rw [ex3Measure_def, claimPmf_finiteNatMeasure ex3Weights_nonneg,
      dite_eq_left (Nat.lt_succ_iff.mp k.2)]
  have hf0 : claimPmf ex3Measure 0 = 7 / 8 := by simpa [ex3Weights] using hf 0
  have hf1 : claimPmf ex3Measure 1 = 0 := by simpa [ex3Weights] using hf 1
  have hf7 : 0 < claimPmf ex3Measure 7 := by
    have h := hf 7; norm_num [ex3Weights] at h; linarith
  have hψ1 : canonRuinProb ex3Measure 1 = 6 / 7 := by
    rw [canonRuinProb_one_eq hint hmean, hf0, hmean_eq]; norm_num
  have hψ2 : canonRuinProb ex3Measure 2 = 41 / 49 := by
    rw [canonRuinProb_two_eq hint hmean, hf0, hf1, hmean_eq]; norm_num
  let β := fun k ↦ claimTail ex3Measure k / claimPmf ex3Measure 0
  let q := ruinReducedPoly 7 β
  have htail : ∀ k ∈ Finset.Icc 1 6, claimTail ex3Measure k = 1 / 8 := fun k hk ↦ by
    rw [claimTail_eq_one_sub_claimCdf, claimCdf_eq_sum_claimPmf]
    simp only [Finset.mem_Icc] at hk
    have hsum : ∑ j ∈ Finset.range (k + 1), claimPmf ex3Measure j = 7 / 8 := by
      rw [Finset.sum_range_succ']
      simp only [hf0]
      have h0 : ∑ j ∈ Finset.range k, claimPmf ex3Measure (j + 1) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj_lt : j + 1 < 7 := by rw [Finset.mem_range] at hj; omega
          have hmem := hf ⟨j + 1, by omega⟩
          have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
          rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simpa [ex3Weights] using hmem
      rw [h0, zero_add]
    rw [hsum]; norm_num
  have hβ_eq : ∀ k ∈ Finset.Icc 1 6, β k = 1 / 7 := fun k hk ↦ by
    dsimp [β]; rw [htail k hk, hf0]; norm_num
  have hq_eval : ∀ y : ℝ, q.eval y =
      y ^ 6 - (1 / 7 : ℝ) * (y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1) := fun y ↦ by
    rw [ruinReducedPoly_eval, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton]
    have h1 := hβ_eq 1 (by decide)
    have h2 := hβ_eq 2 (by decide)
    have h3 := hβ_eq 3 (by decide)
    have h4 := hβ_eq 4 (by decide)
    have h5 := hβ_eq 5 (by decide)
    have h6 := hβ_eq 6 (by decide)
    norm_num [h1, h2, h3, h4, h5, h6]
    ring
  have hq_957 : q.eval 0.957 < 0 := by rw [hq_eval]; norm_num
  have hq_958 : 0 < q.eval 0.958 := by rw [hq_eval]; norm_num
  have hq_neg656 : 0 < q.eval (-0.656) := by rw [hq_eval]; norm_num
  have hq_neg655 : q.eval (-0.655) < 0 := by rw [hq_eval]; norm_num
  obtain ⟨z₂_ex, hz₂_mem, hz₂_root⟩ := intermediate_value_Ioo (by norm_num : (0.957 : ℝ) ≤ 0.958)
    q.continuous.continuousOn ⟨hq_957, hq_958⟩
  obtain ⟨z₂_u, ⟨hz₂_upos, hz₂_uroot⟩, hz₂_uniq⟩ :=
    existsUnique_pos_root_ruinReducedPoly_claim (by omega : 2 ≤ 7) hsupp hf7 hmean
  have hz₂_eq : z₂_ex = z₂_u := hz₂_uniq z₂_ex ⟨by linarith [hz₂_mem.1], hz₂_root⟩
  obtain ⟨z₃, hz₃_mem, hz₃_root⟩ :=
    intermediate_value_Ioo' (by norm_num : (-0.656 : ℝ) ≤ -0.655)
      q.continuous.continuousOn ⟨hq_neg655, hq_neg656⟩
  refine ⟨hmean_eq, hsupp, hf7, hψ1, hψ2, ⟨z₂_u, ⟨hz₂_upos, hz₂_uroot, hz₂_eq ▸ hz₂_mem⟩,
    fun z ⟨hzp, hzr, _⟩ ↦ hz₂_uniq z ⟨hzp, hzr⟩⟩, ⟨z₃, hz₃_mem, hz₃_root⟩⟩

/-- Numerical Example 4 (`\label{Numerical-example-4}`): `m = 7`, exact roots `1, 1/2, -1/14`
(with `-1/14` of multiplicity `5`). -/
noncomputable def ex4Weights : Fin 8 → ℝ :=
  ![1 / 2, 3 / 7, 3 / 392, 145 / 2744, 775 / 76832, 219 / 268912, 67 / 2151296, 1 / 2151296]

private lemma ex4Weights_nonneg (k : Fin 8) : 0 ≤ ex4Weights k := by
  fin_cases k <;> norm_num [ex4Weights]

private lemma ex4Weights_sum : ∑ k : Fin 8, ex4Weights k = 1 := by
  simp [Fin.sum_univ_eight, ex4Weights]; norm_num

/-- Claim measure on `ℕ` for Numerical Example 4. -/
noncomputable def ex4Measure : Measure ℕ := finiteNatMeasure ex4Weights

lemma ex4Measure_def : ex4Measure = finiteNatMeasure ex4Weights := rfl

/-- `ex4Measure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_ex4Measure : IsProbabilityMeasure ex4Measure :=
  isProbabilityMeasure_finiteNatMeasure ex4Weights_nonneg ex4Weights_sum

/-- Section 5, Numerical Example 4 (`\label{Numerical-example-4}`):
exact mean `1391921 / 2151296`, support bounded by `7`, intervals for `ψ(1)` and `ψ(2)`, and
exact characteristic polynomial factorization `(X - 1)(X - 1 / 2)(X + 1 / 14)^5`. -/
theorem ex4_charPoly_factor :
    claimMean ex4Measure = 1391921 / 2151296 ∧
    ex4Measure (Set.Ioi 7) = 0 ∧
    0 < claimPmf ex4Measure 7 ∧
    (0.2940 < canonRuinProb ex4Measure 1 ∧ canonRuinProb ex4Measure 1 < 0.2941) ∧
    (0.1931 < canonRuinProb ex4Measure 2 ∧ canonRuinProb ex4Measure 2 < 0.1932) ∧
    ruinCharPoly 7 (ruinRecCoeff ex4Measure) =
      (X - 1) * (X - C (1 / 2)) * (X + C (1 / 14)) ^ 5 := by
  have hmean_eq : claimMean ex4Measure = 1391921 / 2151296 := by
    rw [ex4Measure_def, claimMean_finiteNatMeasure ex4Weights_nonneg, Fin.sum_univ_eight]
    simp [ex4Weights]; norm_num
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ex4Measure :=
    integrable_natCast_finiteNatMeasure ex4Weights
  have hmean : claimMean ex4Measure < 1 := by rw [hmean_eq]; norm_num
  have hsupp : ex4Measure (Set.Ioi 7) = 0 := finiteNatMeasure_Ioi _
  have hf : ∀ k : Fin 8, claimPmf ex4Measure k.1 = ex4Weights k := fun k ↦ by
    rw [ex4Measure_def, claimPmf_finiteNatMeasure ex4Weights_nonneg,
      dite_eq_left (Nat.lt_succ_iff.mp k.2)]
  have hf0 : claimPmf ex4Measure 0 = 1 / 2 := by simpa [ex4Weights] using hf 0
  have hf1 : claimPmf ex4Measure 1 = 3 / 7 := by simpa [ex4Weights] using hf 1
  have hf2 : claimPmf ex4Measure 2 = 3 / 392 := by simpa [ex4Weights] using hf 2
  have hf3 : claimPmf ex4Measure 3 = 145 / 2744 := by simpa [ex4Weights] using hf 3
  have hf4 : claimPmf ex4Measure 4 = 775 / 76832 := by simpa [ex4Weights] using hf 4
  have hf5 : claimPmf ex4Measure 5 = 219 / 268912 := by simpa [ex4Weights] using hf 5
  have hf6 : claimPmf ex4Measure 6 = 67 / 2151296 := by simpa [ex4Weights] using hf 6
  have hf7 : claimPmf ex4Measure 7 = 1 / 2151296 := by simpa [ex4Weights] using hf 7
  have hf7_pos : 0 < claimPmf ex4Measure 7 := by rw [hf7]; norm_num
  have hψ1 : 0.2940 < canonRuinProb ex4Measure 1 ∧ canonRuinProb ex4Measure 1 < 0.2941 := by
    rw [canonRuinProb_one_eq hint hmean, hf0, hmean_eq]; constructor <;> norm_num
  have hψ2 : 0.1931 < canonRuinProb ex4Measure 2 ∧ canonRuinProb ex4Measure 2 < 0.1932 := by
    rw [canonRuinProb_two_eq hint hmean, hf0, hf1, hmean_eq]; constructor <;> norm_num
  refine ⟨hmean_eq, hsupp, hf7_pos, hψ1, hψ2, ?_⟩
  apply Polynomial.funext
  intro y
  rw [ruinCharPoly_eval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ruinRecCoeff_zero, ruinRecCoeff_succ, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7,
    eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C]
  ring

/-- Printed weights for Numerical Example 5 (`\label{Numerical-example-5}`) containing the
rounded value `f(5) = 4462 / 3813049`. -/
noncomputable def ex5PrintedWeights : Fin 9 → ℝ :=
  ![1 / 2, 9 / 28, 477 / 3136, 543 / 21952, 9433 / 19668992, 4462 / 3813049,
    146689 / 1927561216, 7155 / 1927561216, 2809 / 1927561216]

/-- Counterexample for Erratum 4 (Section 5, Example 5, `\label{Numerical-example-5}`):
the printed weights with `f(5) = 4462 / 3813049` sum to `149997660553207 / 149997660553216 ≠ 1`. -/
theorem erratum_example5_printed_sum_ne_one :
    ∑ k : Fin 9, ex5PrintedWeights k = 149997660553207 / 149997660553216 ∧
    ∑ k : Fin 9, ex5PrintedWeights k ≠ 1 := by
  have hsum : ∑ k : Fin 9, ex5PrintedWeights k = 149997660553207 / 149997660553216 := by
    simp [Fin.sum_univ_succ, ex5PrintedWeights]; norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- Counterexample for Erratum 4 (Section 5, Example 5, `\label{Numerical-example-5}`):
with the printed `f(5) = 4462 / 3813049`, `ruinCharPoly 8 α` does not have `1` as a root. -/
theorem erratum_example5_printed_eval_one_ne_zero :
    let α : ℕ → ℝ := fun k ↦
      if k = 0 then (1 - ex5PrintedWeights 1) / ex5PrintedWeights 0
      else if h : k + 1 < 9 then -ex5PrintedWeights ⟨k + 1, h⟩ / ex5PrintedWeights 0
      else 0
    (ruinCharPoly 8 α).eval 1 = -9 / 74998830276608 ∧ (ruinCharPoly 8 α).eval 1 ≠ 0 := by
  intro α
  have heval : (ruinCharPoly 8 α).eval 1 = -9 / 74998830276608 := by
    rw [ruinCharPoly_eval_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [α, ex5PrintedWeights]
    norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- Repaired Numerical Example 5 (`\label{Numerical-example-5}`): `m = 8`, replacing printed
`f(5) = 4462 / 3813049` with exact `f(5) = 46033 / 39337984`. -/
noncomputable def ex5Weights : Fin 9 → ℝ :=
  ![1 / 2, 9 / 28, 477 / 3136, 543 / 21952, 9433 / 19668992, 46033 / 39337984,
    146689 / 1927561216, 7155 / 1927561216, 2809 / 1927561216]

private lemma ex5Weights_nonneg (k : Fin 9) : 0 ≤ ex5Weights k := by
  fin_cases k <;> norm_num [ex5Weights]

private lemma ex5Weights_sum : ∑ k : Fin 9, ex5Weights k = 1 := by
  simp [Fin.sum_univ_succ, ex5Weights]; norm_num

/-- Claim measure on `ℕ` for Numerical Example 5. -/
noncomputable def ex5Measure : Measure ℕ := finiteNatMeasure ex5Weights

lemma ex5Measure_def : ex5Measure = finiteNatMeasure ex5Weights := rfl

/-- `ex5Measure` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_ex5Measure : IsProbabilityMeasure ex5Measure :=
  isProbabilityMeasure_finiteNatMeasure ex5Weights_nonneg ex5Weights_sum

/-- Section 5, Repaired Numerical Example 5 (`\label{Numerical-example-5}`):
exact mean `21326919 / 30118144`, support bounded by `8`, intervals for `ψ(1)` and `ψ(2)`, and
exact real factorization `(X - 1)(X - 1 / 2)(X + 1 / 7)^2((X - 1 / 28)^2 + 1 / 64)^2`. -/
theorem ex5_charPoly_factor :
    claimMean ex5Measure = 21326919 / 30118144 ∧
    ex5Measure (Set.Ioi 8) = 0 ∧
    0 < claimPmf ex5Measure 8 ∧
    (0.4162 < canonRuinProb ex5Measure 1 ∧ canonRuinProb ex5Measure 1 < 0.4163) ∧
    (0.2077 < canonRuinProb ex5Measure 2 ∧ canonRuinProb ex5Measure 2 < 0.2078) ∧
    ruinCharPoly 8 (ruinRecCoeff ex5Measure) =
      (X - 1) * (X - C (1 / 2)) * (X + C (1 / 7)) ^ 2 *
        ((X - C (1 / 28)) ^ 2 + C (1 / 64)) ^ 2 := by
  have hmean_eq : claimMean ex5Measure = 21326919 / 30118144 := by
    rw [ex5Measure_def, claimMean_finiteNatMeasure ex5Weights_nonneg, Fin.sum_univ_succ,
      Fin.sum_univ_eight]
    simp [ex5Weights]; norm_num
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ex5Measure :=
    integrable_natCast_finiteNatMeasure ex5Weights
  have hmean : claimMean ex5Measure < 1 := by rw [hmean_eq]; norm_num
  have hsupp : ex5Measure (Set.Ioi 8) = 0 := finiteNatMeasure_Ioi _
  have hf : ∀ k : Fin 9, claimPmf ex5Measure k.1 = ex5Weights k := fun k ↦ by
    rw [ex5Measure_def, claimPmf_finiteNatMeasure ex5Weights_nonneg,
      dite_eq_left (Nat.lt_succ_iff.mp k.2)]
  have hf0 : claimPmf ex5Measure 0 = 1 / 2 := by simpa [ex5Weights] using hf 0
  have hf1 : claimPmf ex5Measure 1 = 9 / 28 := by simpa [ex5Weights] using hf 1
  have hf2 : claimPmf ex5Measure 2 = 477 / 3136 := by simpa [ex5Weights] using hf 2
  have hf3 : claimPmf ex5Measure 3 = 543 / 21952 := by simpa [ex5Weights] using hf 3
  have hf4 : claimPmf ex5Measure 4 = 9433 / 19668992 := by simpa [ex5Weights] using hf 4
  have hf5 : claimPmf ex5Measure 5 = 46033 / 39337984 := by simpa [ex5Weights] using hf 5
  have hf6 : claimPmf ex5Measure 6 = 146689 / 1927561216 := by simpa [ex5Weights] using hf 6
  have hf7 : claimPmf ex5Measure 7 = 7155 / 1927561216 := by simpa [ex5Weights] using hf 7
  have hf8 : claimPmf ex5Measure 8 = 2809 / 1927561216 := by simpa [ex5Weights] using hf 8
  have hf8_pos : 0 < claimPmf ex5Measure 8 := by rw [hf8]; norm_num
  have hψ1 : 0.4162 < canonRuinProb ex5Measure 1 ∧ canonRuinProb ex5Measure 1 < 0.4163 := by
    rw [canonRuinProb_one_eq hint hmean, hf0, hmean_eq]; constructor <;> norm_num
  have hψ2 : 0.2077 < canonRuinProb ex5Measure 2 ∧ canonRuinProb ex5Measure 2 < 0.2078 := by
    rw [canonRuinProb_two_eq hint hmean, hf0, hf1, hmean_eq]; constructor <;> norm_num
  refine ⟨hmean_eq, hsupp, hf8_pos, hψ1, hψ2, ?_⟩
  apply Polynomial.funext
  intro y
  rw [ruinCharPoly_eval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [ruinRecCoeff_zero, ruinRecCoeff_succ, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8,
    eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_C]
  ring

/-- Section 5, Repaired Numerical Example 5 (`\label{Numerical-example-5}`):
complex factorization of `((ruinLinearRecurrence ex5Measure 8).map Complex.ofRealHom).charPoly`,
displaying the simple roots `1, 1 / 2` and multiplicity-`2` roots `-1 / 7` and `1 / 28 ± i / 8`. -/
theorem ex5_charPoly_factor_complex :
    ((ruinLinearRecurrence ex5Measure 8).map Complex.ofRealHom).charPoly =
      (X - 1) * (X - C (1 / 2 : ℂ)) * (X + C (1 / 7 : ℂ)) ^ 2 *
        (X - C (1 / 28 + Complex.I / 8 : ℂ)) ^ 2 *
        (X - C (1 / 28 - Complex.I / 8 : ℂ)) ^ 2 := by
  rw [LinearRecurrence.charPoly_map, ruinLinearRecurrence_charPoly_eq,
    ex5_charPoly_factor.2.2.2.2.2]
  apply Polynomial.funext
  intro z
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, eval_mul, eval_pow, eval_sub, eval_add,
    eval_X, eval_one, eval_C]
  simp only [show Complex.ofRealHom = (algebraMap ℝ ℂ) from rfl, Complex.coe_algebraMap]
  push_cast
  calc (z - 1) * (z - 1 / 2) * (z + 1 / 7) ^ 2 * ((z - 1 / 28) ^ 2 + 1 / 64) ^ 2
      = (z - 1) * (z - 1 / 2) * (z + 1 / 7) ^ 2 *
          ((z - (1 / 28 + Complex.I / 8)) * (z - (1 / 28 - Complex.I / 8))) ^ 2 := by
        congr 2
        ring_nf
        rw [Complex.I_sq]
        ring
    _ = (z - 1) * (z - 1 / 2) * (z + 1 / 7) ^ 2 * (z - (1 / 28 + Complex.I / 8)) ^ 2 *
          (z - (1 / 28 - Complex.I / 8)) ^ 2 := by ring

end NumericalExamples

end Papers.arxiv_2302_05568
