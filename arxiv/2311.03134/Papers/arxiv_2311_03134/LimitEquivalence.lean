module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Papers.arxiv_2311_03134.FunctionSpace
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.FunctionalLimit.BrokenLine
public import PaperLib.Probability.FunctionalLimit.PathSlutsky

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Asymptotic Limit Equivalences under Coboundary Perturbations

This module formalizes Proposition 1.4 of Dalibor Volný, *Martingale approximation of
non-stationary stochastic processes* (`arXiv:2311.03134`, Section 1, lines 575–703):
for square-integrable processes `X, Y, U : ℤ → Ω → ℝ` linked by `X_i = Y_i + U_i - U_{i+1}`
with `liminf_{n → ∞} n⁻¹ E[(∑_{i=1}^n Y_i)^2] > 0` and `n^{-1/2} U_n → 0` in `L²(μ)`:

1. **Variance ratio convergence (`variance_ratio_tendsto_one`)**:
   `σ_n(X) / σ_n(Y) → 1` and `σ_n(Y) / σ_n(X) → 1`.
2. **Central limit theorem equivalence (`proposition_1_4_clt`)**:
   `σ_n(X)⁻¹ S_n(X) ⇒ N(0, 1)` if and only if `σ_n(Y)⁻¹ S_n(Y) ⇒ N(0, 1)`.
3. **Donsker invariance principle equivalence (`proposition_1_4_invariance_principle`)**:
   Under the uniform `L²`-tail condition `(6)`, `normalizedDonskerPath μ X` converges in
   distribution to `stdWienerMeasure` if and only if `normalizedDonskerPath μ Y` does.
4. **Strassen functional LIL equivalence (`proposition_1_4_index_flil`, `proposition_1_4_flil`)**:
   Under the stochastic domination condition `(7')`, `HasStrassenFLIL` holds for `X` if and
   only if it holds for `Y` (under both `(n log log n)^{-1/2}` and
   `(2 σ_n^2 log log σ_n^2)^{-1/2}` normalizations).

## Main declarations

* `Papers.arxiv_2311_03134.partialSumSeq`,
  `Papers.arxiv_2311_03134.sumStdDev`,
  `Papers.arxiv_2311_03134.normalizedDonskerPath`,
  `Papers.arxiv_2311_03134.strassenFlilPath`,
  `Papers.arxiv_2311_03134.strassenIndexFlilPath`,
  `Papers.arxiv_2311_03134.strassenUnitBall`,
  `Papers.arxiv_2311_03134.HasStrassenFLIL`
* `Papers.arxiv_2311_03134.liminf_inv_mul_integral_sq_pos_iff`,
  `Papers.arxiv_2311_03134.variance_ratio_tendsto_one`,
  `Papers.arxiv_2311_03134.proposition_1_4_clt`,
  `Papers.arxiv_2311_03134.proposition_1_4_invariance_principle`,
  `Papers.arxiv_2311_03134.proposition_1_4_index_flil`,
  `Papers.arxiv_2311_03134.proposition_1_4_flil`

## Source correspondence

* `main.tex`, Section 1, Proposition 1.4 (`lines 575–703`,
  equations `(4)`–`(10)`).

## Formalization Notes

* Condition `(7')` restricts indices to `3 ≤ n` (where `log log n > 0`) and divides by
  `√(log log n)` so that Borel–Cantelli summability holds; see
  `Papers/arxiv_2311_03134/ErrataCounterexamples.lean`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

/-! ### Partial sums, standard deviations, and normalized path processes -/

section Definitions

/-- Partial sum `S_n(Z) = ∑_{i=1}^n Z_i` of a `ℤ`-indexed sequence of random variables. -/
@[expose] noncomputable def partialSumSeq {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n : ℤ), Z i ω

/-- Definitional unfolding of `partialSumSeq`. -/
theorem partialSumSeq_def {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSumSeq Z n ω = ∑ i ∈ Finset.Icc 1 (n : ℤ), Z i ω := rfl

/-- At `n = 0`, `partialSumSeq Z 0 ω = 0`. -/
@[simp]
theorem partialSumSeq_zero {Ω : Type*} (Z : ℤ → Ω → ℝ) (ω : Ω) :
    partialSumSeq Z 0 ω = 0 := by simp [partialSumSeq]

/-- Root-mean-square standard deviation `σ_n(Z) = (E[(∑_{i=1}^n Z_i)^2])^{1/2}`. -/
noncomputable def sumStdDev {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Z : ℤ → Ω → ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (∫ ω, (partialSumSeq Z n ω) ^ 2 ∂μ)

/-- `sumStdDev μ Z n` is always nonnegative. -/
theorem sumStdDev_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Z : ℤ → Ω → ℝ) (n : ℕ) : 0 ≤ sumStdDev μ Z n := Real.sqrt_nonneg _

/-- Squaring `sumStdDev μ Z n` recovers `∫ ω, (partialSumSeq Z n ω) ^ 2 ∂μ`. -/
theorem sumStdDev_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Z : ℤ → Ω → ℝ) (n : ℕ) :
    (sumStdDev μ Z n) ^ 2 = ∫ ω, (partialSumSeq Z n ω) ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Donsker broken-line path `W_n(Z) = σ_n(Z)⁻¹ • brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)` in
`C(unitInterval, ℝ)`. -/
noncomputable def normalizedDonskerPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  (sumStdDev μ Z n)⁻¹ • ProbabilityTheory.brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)

/-- Variance-normalized Strassen functional LIL path
`(2 * σ_n(Z)^2 * log(log(σ_n(Z)^2)))^{-1/2} • brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)`. -/
noncomputable def strassenFlilPath {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  (Real.sqrt (2 * (sumStdDev μ Z n) ^ 2 * Real.log (Real.log ((sumStdDev μ Z n) ^ 2))))⁻¹ •
    ProbabilityTheory.brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)

/-- Index-normalized Strassen functional LIL path
`(n * log(log n))^{-1/2} • brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)`. -/
noncomputable def strassenIndexFlilPath {Ω : Type*}
    (Z : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))⁻¹ •
    ProbabilityTheory.brokenLine n (fun j ↦ Z (j + 1 : ℤ) ω)

/-- The Strassen reproducing-kernel Hilbert space unit ball in `C(unitInterval, ℝ)`:
paths `h` with `h 0 = 0` and derivative `g ∈ L²([0, 1])` satisfying `∫_0^1 g(t)^2 dt ≤ 1`. -/
def strassenUnitBall : Set C(unitInterval, ℝ) :=
  {h : C(unitInterval, ℝ) | h 0 = 0 ∧ ∃ g : ℝ → ℝ,
    MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2) ≤ 1 ∧
    ∀ t : unitInterval, h t = ∫ s in Set.Icc (0 : ℝ) (t : ℝ), g s}

/-- A sequence of `C(unitInterval, ℝ)`-valued random paths satisfies Strassen's functional law
of the iterated logarithm under `μ` if for `μ`-almost every `ω`, the tail `(n ≥ 3)` is
relatively compact in `C(unitInterval, ℝ)` and its set of cluster points along `atTop` equals
`strassenUnitBall`. -/
def HasStrassenFLIL {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (paths : ℕ → Ω → C(unitInterval, ℝ)) (μ : Measure Ω) : Prop :=
  ∀ᵐ ω ∂μ,
    IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ paths n.1 ω))) ∧
      {h : C(unitInterval, ℝ) | MapClusterPt h atTop (fun n ↦ paths n ω)} = strassenUnitBall

end Definitions

/-! ### Private algebraic, `L²`, iterated-logarithm, and metric-space helpers -/

section Helpers

private lemma sum_range_shift_eq_sum_Icc (f : ℤ → ℝ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, f ((j : ℤ) + 1) = ∑ i ∈ Finset.Icc (1 : ℤ) (k : ℤ), f i
  | 0 => by simp
  | k + 1 => by
      have hIcc : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) =
          insert ((k : ℤ) + 1) (Finset.Icc (1 : ℤ) (k : ℤ)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, sum_range_shift_eq_sum_Icc f k, hIcc,
        Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_sub_succ (u : ℤ → ℝ) :
    ∀ n : ℕ, ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (u i - u (i + 1)) =
      if n = 0 then (0 : ℝ) else u 1 - u ((n : ℤ) + 1)
  | 0 => by simp
  | n + 1 => by
      have hIcc : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
          insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), sum_Icc_sub_succ u n]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
        push_cast; ring

private lemma partialSumSeq_coboundary_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y U : ℤ → Ω → ℝ}
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1)) {n : ℕ} (hn : 1 ≤ n) :
    partialSumSeq X n =ᵐ[μ] fun ω ↦ partialSumSeq Y n ω + (U 1 ω - U ((n : ℤ) + 1) ω) := by
  filter_upwards [ae_all_iff.mpr hXY] with ω hω
  simp only [partialSumSeq]
  have hsum : ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), X i ω =
      ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), (Y i ω + (U i ω - U (i + 1) ω)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi := hω i; simp only [Pi.add_apply, Pi.sub_apply] at hi; linarith
  rw [hsum, Finset.sum_add_distrib, sum_Icc_sub_succ (fun i ↦ U i ω) n,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma memLp_partialSumSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : ℤ → Ω → ℝ} (hZ : ∀ i : ℤ, MemLp (Z i) 2 μ) (n : ℕ) :
    MemLp (partialSumSeq Z n) 2 μ := by
  classical
  have hfin : ∀ s : Finset ℤ, MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 μ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have heq : (fun ω ↦ ∑ i ∈ insert a s, Z i ω) = Z a + fun ω ↦ ∑ i ∈ s, Z i ω := by
          ext ω; simp [Finset.sum_insert ha]
        rw [heq]; exact (hZ a).add ih
  exact hfin _

private lemma memLp_coboundary_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1)) (i : ℤ) : MemLp (X i) 2 μ :=
  (((hY i).add (hU i)).sub (hU (i + 1))).ae_eq (hXY i).symm

private lemma toReal_eLpNorm_two_eq_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _),
    Real.sqrt_eq_rpow]
  have hint : (∫ a, ‖f a‖ ^ (2 : ℝ) ∂μ) = ∫ ω, (f ω) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [show (2 : ℝ≥0∞).toReal = 2 by simp, hint]; norm_num

private lemma sumStdDev_eq_toReal_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {Z : ℤ → Ω → ℝ} (hZ : ∀ i : ℤ, MemLp (Z i) 2 μ) (n : ℕ) :
    sumStdDev μ Z n = (eLpNorm (partialSumSeq Z n) 2 μ).toReal :=
  (toReal_eLpNorm_two_eq_sqrt (memLp_partialSumSeq hZ n)).symm

private lemma tendsto_nat_succ_div_self :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have h : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ 1 + ((n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [tendsto_congr' h]
  simpa using tendsto_const_nhds.add (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop

private lemma tendsto_inv_sqrt_mul_eLpNorm_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {U : ℤ → Ω → ℝ}
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal)
      atTop (𝓝 0) := by
  have h5_real : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U (n : ℤ)) 2 μ).toReal)
      atTop (𝓝 0) :=
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5).congr fun n ↦ by
      dsimp only [Function.comp_def]
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hsr : Tendsto (fun n : ℕ ↦ Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp tendsto_nat_succ_div_self
  have hsqrt_rat : Tendsto
      (fun n : ℕ ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    refine hsr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _; rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hmul := hsqrt_rat.mul (h5_real.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  dsimp only [Function.comp_def]; push_cast
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, div_eq_mul_inv, mul_comm]

private lemma toReal_eLpNorm_smul_coboundary_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {U : ℤ → Ω → ℝ} (hU : ∀ i : ℤ, MemLp (U i) 2 μ) (c : ℝ) (n : ℕ) :
    (eLpNorm (fun ω ↦ c * (U 1 ω - U ((n : ℤ) + 1) ω)) 2 μ).toReal ≤
      |c| * ((eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal) := by
  have h1 : (fun ω ↦ c * (U 1 ω - U ((n : ℤ) + 1) ω)) = c • (U 1 - U ((n : ℤ) + 1)) := rfl
  rw [h1, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(hU 1).eLpNorm_ne_top, (hU ((n : ℤ) + 1)).eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by norm_num))).trans_eq
    (ENNReal.toReal_add (hU 1).eLpNorm_ne_top (hU ((n : ℤ) + 1)).eLpNorm_ne_top)

private lemma measure_norm_ge_le_of_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {R : Ω → ℝ} (hR : MemLp R 2 μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ ‖R ω‖} ≤ ENNReal.ofReal ((ε⁻¹ * (eLpNorm R 2 μ).toReal) ^ 2) := by
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hR.aestronglyMeasurable.eNorm.pow_const 2) (ENNReal.ofReal (ε ^ 2))
  have hsub : {ω | ε ≤ ‖R ω‖} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖R ω‖ₑ ^ (2 : ℕ)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, eNorm_eq_nnNorm] at hω ⊢
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 2)
  have hint_eq : ∫⁻ ω, ‖R ω‖ₑ ^ (2 : ℕ) ∂μ = ENNReal.ofReal (∫ ω, (R ω) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq hR.aestronglyMeasurable).mp hR)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      simp [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  calc
    μ {ω | ε ≤ ‖R ω‖}
        ≤ μ {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖R ω‖ₑ ^ (2 : ℕ)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ‖R ω‖ₑ ^ (2 : ℕ) ∂μ) / ENNReal.ofReal (ε ^ 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using hmarkov)
    _ = ENNReal.ofReal ((ε⁻¹ * (eLpNorm R 2 μ).toReal) ^ 2) := by
      rw [hint_eq, toReal_eLpNorm_two_eq_sqrt hR, div_eq_mul_inv,
        ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hε),
        ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      congr 1; rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; ring

private lemma measure_tail_le_setIntegral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    μ {ω | b ≤ |f ω|} ≤ ENNReal.ofReal (a⁻¹ ^ 2 * ∫ ω in {ω | a < |f ω|}, (f ω) ^ 2 ∂μ) ∧
      0 ≤ ∫ ω in {ω | a < |f ω|}, (f ω) ^ 2 ∂μ := by
  let f₀ : Ω → ℝ := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set A : Set Ω := {ω | a < |f ω|}
  set A₀ : Set Ω := {ω | a < |f₀ ω|}
  have hA₀_meas : MeasurableSet A₀ := measurableSet_lt measurable_const hf₀_meas.norm
  have hcongr_f : (∫ ω in A₀, (f₀ ω) ^ 2 ∂μ) = ∫ ω in A, (f ω) ^ 2 ∂μ :=
    (setIntegral_congr_ae hA₀_meas (hf_ae.mono fun _ h _ ↦ by simp [h])).trans
      (setIntegral_congr_set
        (eventuallyEqSet_iff.mpr (hf_ae.mono fun _ h ↦ by simp [A, A₀, h])).symm)
  refine ⟨?_, hcongr_f ▸ setIntegral_nonneg hA₀_meas fun _ _ ↦ sq_nonneg _⟩
  have hint_f₀ : Integrable (fun ω ↦ (f₀ ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf₀_meas.aestronglyMeasurable).mp (hf.ae_eq hf_ae)
  have hset_int : a ^ 2 * μ.real A₀ ≤ ∫ ω in A, (f ω) ^ 2 ∂μ := by
    rw [← hcongr_f, ← show (∫ _ in A₀, a ^ 2 ∂μ) = a ^ 2 * μ.real A₀ by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A₀))
      hint_f₀.integrableOn hA₀_meas fun ω hω ↦ ?_
    simp only [A₀, Set.mem_ofPred_eq] at hω
    exact sq_le_sq.mpr (by rw [abs_of_pos ha]; exact hω.le)
  have hreal_le : μ.real A₀ ≤ a⁻¹ ^ 2 * ∫ ω in A, (f ω) ^ 2 ∂μ := by
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos ha)]; exact hset_int
  calc
    μ {ω | b ≤ |f ω|} ≤ μ A :=
      measure_mono fun _ (hω : b ≤ |f _|) ↦ show a < |f _| from lt_of_lt_of_le hab hω
    _ = μ A₀ := measure_congr (hf_ae.mono fun _ h ↦ by simp [A, A₀, h])
    _ = ENNReal.ofReal (μ.real A₀) := (ENNReal.ofReal_toReal (measure_ne_top μ A₀)).symm
    _ ≤ ENNReal.ofReal (a⁻¹ ^ 2 * ∫ ω in A, (f ω) ^ 2 ∂μ) := ENNReal.ofReal_le_ofReal hreal_le

private lemma norm_brokenLine_coboundary_le {n : ℕ} (hn : 1 ≤ n) (u : ℤ → ℝ) :
    ‖ProbabilityTheory.brokenLine n (fun j : ℕ ↦ u ((j : ℤ) + 1) - u ((j : ℤ) + 2))‖ ≤
      2 * (Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).sup'
        ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩ (fun i ↦ |u i|) := by
  set S : Finset ℤ := Finset.Icc (1 : ℤ) ((n : ℤ) + 1)
  have hS : S.Nonempty := ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
  set M : ℝ := S.sup' hS (fun i ↦ |u i|)
  have hM_nonneg : 0 ≤ M :=
    le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |u i|) (Finset.left_mem_Icc.mpr (by omega)))
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  rw [Real.norm_eq_abs, ProbabilityTheory.brokenLine_apply]
  set k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  set θ : ℝ := (n : ℝ) * (t : ℝ) - (k : ℝ)
  have hθ₀ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1))
  have hθ₁ : θ ≤ 1 := by linarith [Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))]
  have hk_le : k ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)
  have hsum : ∑ j ∈ Finset.range k, (u ((j : ℤ) + 1) - u ((j : ℤ) + 2)) =
      if k = 0 then (0 : ℝ) else u 1 - u ((k : ℤ) + 1) := by
    have hcongr : (∑ j ∈ Finset.range k, (u ((j : ℤ) + 1) - u ((j : ℤ) + 2))) =
        ∑ j ∈ Finset.range k, (u ((j : ℤ) + 1) - u ((j : ℤ) + 1 + 1)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring_nf
    rw [hcongr, sum_range_shift_eq_sum_Icc (fun i ↦ u i - u (i + 1)) k, sum_Icc_sub_succ u k]
  rw [smul_eq_mul, hsum]
  have hbound_idx : ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) + 1 → |u i| ≤ M := fun i hi1 hi2 ↦
    Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)
  have h1 : |u 1| ≤ M := hbound_idx 1 le_rfl (by omega)
  rcases eq_or_lt_of_le hk_le with hkn | hk_lt
  · have hfl0 : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
    have hfl : (n : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
      linarith [show (k : ℝ) = (n : ℝ) by exact_mod_cast hkn]
    have hnt_eq : (n : ℝ) * (t : ℝ) = (n : ℝ) :=
      le_antisymm (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2) hfl
    rw [hkn, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      show θ = 0 by simp [θ, hkn, hnt_eq], zero_mul, add_zero]
    exact (abs_sub _ _).trans (by linarith [hbound_idx ((n : ℤ) + 1) (by omega) le_rfl])
  · have h2 : |u ((k : ℤ) + 1)| ≤ M := hbound_idx ((k : ℤ) + 1) (by omega) (by omega)
    have h3 : |u ((k : ℤ) + 2)| ≤ M := hbound_idx ((k : ℤ) + 2) (by omega) (by omega)
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, CharP.cast_eq_zero, zero_add]
      calc
        |θ * (u 1 - u 2)| = θ * |u 1 - u 2| := by rw [abs_mul, abs_of_nonneg hθ₀]
        _ ≤ 1 * (|u 1| + |u 2|) := mul_le_mul hθ₁ (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ ≤ 2 * M := by linarith [hbound_idx 2 (by omega) (by omega)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
      have hid : (u 1 - u ((k : ℤ) + 1)) + θ * (u ((k : ℤ) + 1) - u ((k : ℤ) + 2)) =
          u 1 - ((1 - θ) * u ((k : ℤ) + 1) + θ * u ((k : ℤ) + 2)) := by ring
      rw [hid]
      have ha := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hθ₁)
      have hb := mul_le_mul_of_nonneg_left h3 hθ₀
      have htri : |u 1 - ((1 - θ) * u ((k : ℤ) + 1) + θ * u ((k : ℤ) + 2))| ≤
          |u 1| + ((1 - θ) * |u ((k : ℤ) + 1)| + θ * |u ((k : ℤ) + 2)|) := by
        calc
          |u 1 - ((1 - θ) * u ((k : ℤ) + 1) + θ * u ((k : ℤ) + 2))|
              ≤ |u 1| + |(1 - θ) * u ((k : ℤ) + 1) + θ * u ((k : ℤ) + 2)| := abs_sub _ _
          _ ≤ |u 1| + (|(1 - θ) * u ((k : ℤ) + 1)| + |θ * u ((k : ℤ) + 2)|) :=
            add_le_add le_rfl (abs_add_le _ _)
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ₁), abs_of_nonneg hθ₀]
      linarith

private lemma aemeasurable_scale_brokenLine {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (a : ℝ) (n : ℕ) (W : ℕ → Ω → ℝ) (hW : ∀ j, AEMeasurable (W j) μ) :
    AEMeasurable (fun ω ↦ a • ProbabilityTheory.brokenLine n (fun j ↦ W j ω)) μ := by
  have heq : (a * Real.sqrt (n : ℝ)) • ProbabilityTheory.donskerWalk n W =
      fun ω ↦ a • ProbabilityTheory.brokenLine n (fun j ↦ W j ω) := by
    ext ω t
    simp only [Pi.smul_apply, ProbabilityTheory.donskerWalk_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    by_cases hn : n = 0
    · subst hn; simp
    · have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
  exact heq ▸ (ProbabilityTheory.aemeasurable_donskerWalk hW).const_smul _

private lemma tendstoInDistribution_congr_ae_id {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f g : ℕ → Ω → E} {ν : Measure E} [IsProbabilityMeasure ν]
    (hf_meas : ∀ n, AEMeasurable (f n) μ) (hfg : ∀ᶠ n in atTop, f n =ᵐ[μ] g n)
    (hg : TendstoInDistribution g atTop (id : E → E) (fun _ ↦ μ) ν) :
    TendstoInDistribution f atTop (id : E → E) (fun _ ↦ μ) ν := by
  refine ⟨hf_meas, aemeasurable_id, ?_⟩
  have hmap : (fun n ↦ (μ.map (f n)).toProbabilityMeasure) =ᶠ[atTop]
      fun n ↦ (μ.map (g n)).toProbabilityMeasure :=
    hfg.mono fun _ hn ↦ ProbabilityMeasure.toMeasure_injective (Measure.map_congr hn)
  exact hg.tendsto.congr' (hmap.symm.mono fun _ hn ↦ hn)

private lemma neg_coboundary_hypotheses {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0)) :
    (∀ i : ℤ, MemLp (X i) 2 μ) ∧ (∀ i : ℤ, MemLp ((-U) i) 2 μ) ∧
      (∀ i : ℤ, Y i =ᵐ[μ] X i + (-U) i - (-U) (i + 1)) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • (-U) (n : ℤ)) 2 μ)
        atTop (𝓝 0) := by
  refine ⟨memLp_coboundary_left hY hU hXY, fun i ↦ (hU i).neg, fun i ↦ ?_, ?_⟩
  · filter_upwards [hXY i] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hω ⊢; linarith
  · exact h5.congr fun n ↦ by
      rw [show (Real.sqrt (n : ℝ))⁻¹ • (-U) (n : ℤ) = -((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) by
        ext ω; simp, eLpNorm_neg]

private lemma three_gt_exp_one : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log (Real.log (n : ℝ)) := by
  refine Real.log_pos ?_; rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le three_gt_exp_one (by exact_mod_cast hn))

private lemma iterLogNorm_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (log_log_pos_of_three_le hn))

private lemma iterLogNorm_mono {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    Real.sqrt ((m : ℝ) * Real.log (Real.log (m : ℝ))) ≤
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  refine Real.sqrt_le_sqrt ?_
  have hlogm : 1 < Real.log (m : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le three_gt_exp_one (by exact_mod_cast hm))
  exact mul_le_mul (by exact_mod_cast hmn)
    (Real.log_le_log (zero_lt_one.trans hlogm)
      (Real.log_le_log (by positivity) (by exact_mod_cast hmn)))
    (Real.log_pos hlogm).le (by positivity)

private lemma tendsto_iterLogNorm_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' atTop ?_
    (Filter.Tendsto.atTop_mul_const (log_log_pos_of_three_le le_rfl)
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hlog3 : 0 < Real.log 3 := zero_lt_one.trans (by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) three_gt_exp_one)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
    (Nat.cast_nonneg n)

private lemma tendsto_log_div_log_one {f g : ℕ → ℝ}
    (hrat : Tendsto (fun n ↦ f n / g n) atTop (𝓝 1))
    (hg : Tendsto g atTop atTop) (hg_pos : ∀ᶠ n in atTop, 0 < g n) :
    Tendsto (fun n ↦ Real.log (f n) / Real.log (g n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ Real.log (f n)) atTop atTop := by
  have hlog_g : Tendsto (fun n ↦ Real.log (g n)) atTop atTop := Real.tendsto_log_atTop.comp hg
  have hdiff : Tendsto (fun n ↦ Real.log (f n / g n) / Real.log (g n)) atTop (𝓝 0) :=
    ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).div_atTop hlog_g
  have hadd : Tendsto (fun n ↦ (1 : ℝ) + Real.log (f n / g n) / Real.log (g n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiff
  have hquot : Tendsto (fun n ↦ Real.log (f n) / Real.log (g n)) atTop (𝓝 1) := by
    refine hadd.congr' ?_
    filter_upwards [hg_pos, hrat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hlog_g.eventually_gt_atTop 1] with n hgp hr hlg
    have hf_pos : 0 < f n := (mul_pos (by norm_num) hgp).trans_le ((le_div_iff₀ hgp).mp hr.le)
    rw [Real.log_div hf_pos.ne' hgp.ne']
    have hlg_ne : Real.log (g n) ≠ 0 := (zero_lt_one.trans hlg).ne'
    field_simp; ring
  refine ⟨hquot, (Filter.Tendsto.pos_mul_atTop zero_lt_one hquot hlog_g).congr' ?_⟩
  filter_upwards [hlog_g.eventually_gt_atTop 1] with n hlg
  exact div_mul_cancel₀ _ (zero_lt_one.trans hlg).ne'

private lemma tendsto_iterLogNorm_succ_div :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) /
        Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 1) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrat2 := (tendsto_log_div_log_one tendsto_nat_succ_div_self
    (tendsto_natCast_atTop_atTop (R := ℝ))
    ((eventually_ge_atTop 1).mono fun n hn ↦ by positivity)).1
  have hrat3 := (tendsto_log_div_log_one hrat2 hlog_nat (hlog_nat.eventually_gt_atTop 0)).1
  have hprod : Tendsto (fun n : ℕ ↦
      Real.sqrt (((n + 1 : ℕ) : ℝ) / (n : ℝ)) *
        Real.sqrt (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 1) := by
    simpa using ((Real.continuous_sqrt.tendsto 1).comp tendsto_nat_succ_div_self).mul
      ((Real.continuous_sqrt.tendsto 1).comp hrat3)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (log_log_pos_of_three_le (by omega)).le
  have h2 : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (log_log_pos_of_three_le hn).le
  rw [← Real.sqrt_div h1, ← Real.sqrt_mul (by positivity)]; congr 1; ring

private lemma mapClusterPt_iff_of_tendsto_dist_zero {E : Type*} [MetricSpace E]
    {x y : ℕ → E} (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) (z : E) :
    MapClusterPt z atTop x ↔ MapClusterPt z atTop y := by
  suffices h : ∀ {a b : ℕ → E}, Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) →
      MapClusterPt z atTop a → MapClusterPt z atTop b from
    ⟨h hdist, h (hdist.congr fun n ↦ dist_comm _ _)⟩
  intro a b hab ha
  rw [mapClusterPt_iff_frequently] at ha ⊢
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  rw [Filter.frequently_atTop]; intro N
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hab.eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hn)
  obtain ⟨n, hn_ge, hna⟩ := Filter.frequently_atTop.mp
    (ha (Metric.ball z (ε / 2)) (Metric.ball_mem_nhds z (half_pos hε))) (max N N₁)
  refine ⟨n, le_trans (le_max_left _ _) hn_ge, hball ?_⟩
  rw [Metric.mem_ball] at hna ⊢
  have h1 := hN₁ n (le_trans (le_max_right _ _) hn_ge)
  have h2 := dist_triangle (b n) (a n) z
  rw [dist_comm (b n) (a n)] at h2; linarith

private lemma isCompact_closure_range_tail_iff_of_tendsto_dist_zero {E : Type*}
    [MetricSpace E] [CompleteSpace E] {x y : ℕ → E}
    (hdist : Tendsto (fun n ↦ dist (x n) (y n)) atTop (𝓝 0)) :
    IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ x n.1))) ↔
      IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ y n.1))) := by
  classical
  suffices h : ∀ {a b : ℕ → E}, Tendsto (fun n ↦ dist (a n) (b n)) atTop (𝓝 0) →
      IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ a n.1))) →
      IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ b n.1))) from
    ⟨h hdist, h (hdist.congr fun n ↦ dist_comm _ _)⟩
  intro a b hab ha
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  have hta : TotallyBounded (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ a n.1)) :=
    (isCompact_iff_totallyBounded_isComplete.mp ha).1.subset subset_closure
  rw [Metric.totallyBounded_iff] at hta ⊢
  intro ε hε
  obtain ⟨t₁, ht₁_fin, ht₁_cov⟩ := hta (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hab.eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hn)
  refine ⟨t₁ ∪ ↑((Finset.Ico 3 N).image b), ht₁_fin.union (Finset.finite_toSet _), ?_⟩
  rintro _ ⟨⟨n, hn3⟩, rfl⟩
  by_cases hnN : n < N
  · refine Set.mem_iUnion₂.mpr ⟨b n, Or.inr ?_, Metric.mem_ball_self hε⟩
    simp only [Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico]
    exact ⟨n, ⟨hn3, hnN⟩, rfl⟩
  · obtain ⟨z, hz_t₁, hza⟩ := Set.mem_iUnion₂.mp (ht₁_cov ⟨⟨n, hn3⟩, rfl⟩)
    refine Set.mem_iUnion₂.mpr ⟨z, Or.inl hz_t₁, ?_⟩
    rw [Metric.mem_ball] at hza ⊢
    have h1 := hN n (Nat.not_lt.mp hnN)
    have h2 := dist_triangle (b n) (a n) z
    rw [dist_comm (b n) (a n)] at h2; linarith

private lemma hasStrassenFLIL_iff_of_ae_tendsto_norm_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {pathsX pathsY : ℕ → Ω → C(unitInterval, ℝ)}
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ‖pathsX n ω - pathsY n ω‖) atTop (𝓝 0)) :
    HasStrassenFLIL pathsX μ ↔ HasStrassenFLIL pathsY μ := by
  have hpt : ∀ᵐ ω ∂μ,
      (IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ pathsX n.1 ω))) ∧
        {h : C(unitInterval, ℝ) | MapClusterPt h atTop (fun n ↦ pathsX n ω)} =
          strassenUnitBall) ↔
      (IsCompact (closure (Set.range (fun n : {n : ℕ // 3 ≤ n} ↦ pathsY n.1 ω))) ∧
        {h : C(unitInterval, ℝ) | MapClusterPt h atTop (fun n ↦ pathsY n ω)} =
          strassenUnitBall) := by
    filter_upwards [hae] with ω hω
    have hdist : Tendsto (fun n ↦ dist (pathsX n ω) (pathsY n ω)) atTop (𝓝 0) :=
      hω.congr fun n ↦ (dist_eq_norm _ _).symm
    rw [isCompact_closure_range_tail_iff_of_tendsto_dist_zero hdist,
      show {h : C(unitInterval, ℝ) | MapClusterPt h atTop (fun n ↦ pathsX n ω)} =
        {h : C(unitInterval, ℝ) | MapClusterPt h atTop (fun n ↦ pathsY n ω)} by
          ext h; exact mapClusterPt_iff_of_tendsto_dist_zero hdist h]
  exact ⟨fun hX ↦ hpt.mp (hX.mono fun _ h1 h2 ↦ h2.mp h1),
    fun hY ↦ hpt.mp (hY.mono fun _ h1 h2 ↦ h2.mpr h1)⟩

end Helpers

/-! ### Part 1: Variance ratio convergence and CLT equivalence -/

section Part1CLT

/-- Equivalence between `liminf_{n → ∞} n⁻¹ E[S_n(Y)^2] > 0` in `EReal` and an eventual linear
lower bound `c * n ≤ E[S_n(Y)^2]` with `c > 0`. -/
theorem liminf_inv_mul_integral_sq_pos_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (Y : ℤ → Ω → ℝ) :
    0 < Filter.liminf
        (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop ↔
      ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ := by
  constructor
  · intro hpos
    obtain ⟨z, hz0, hzl⟩ := exists_between hpos
    have hev := eventually_lt_of_lt_liminf hzl
    by_cases hz_top : z = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (1 : ℝ) < (n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ :=
        EReal.coe_lt_coe_iff.mp (by rw [hz_top] at hn; exact lt_trans (EReal.coe_lt_top 1) hn)
      rw [← div_eq_inv_mul] at h1; linarith [(lt_div_iff₀ hn_pos).mp h1]
    · have hz_eq : ((z.toReal : ℝ) : EReal) = z :=
        EReal.coe_toReal hz_top (lt_of_le_of_lt bot_le hz0).ne'
      refine ⟨z.toReal, EReal.coe_pos.mp (hz_eq.symm ▸ hz0), ?_⟩
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1r : z.toReal < (n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ :=
        EReal.coe_lt_coe_iff.mp (hz_eq.symm ▸ hn)
      rw [← div_eq_inv_mul] at h1r; exact ((lt_div_iff₀ hn_pos).mp h1r).le
  · rintro ⟨c, hc, hev⟩
    refine lt_of_lt_of_le (EReal.coe_pos.mpr hc) (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact EReal.coe_le_coe_iff.mpr
      (by rw [← div_eq_inv_mul, le_div_iff₀' hn_pos]; linarith)

/-- Under `(4)` and `(5)`, `σ_n(X) / σ_n(Y) → 1` and `σ_n(Y) / σ_n(X) → 1` (equation `(8)`). -/
theorem variance_ratio_tendsto_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sumStdDev μ X n / sumStdDev μ Y n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ sumStdDev μ Y n / sumStdDev μ X n) atTop (𝓝 1) := by
  have hX : ∀ i : ℤ, MemLp (X i) 2 μ := memLp_coboundary_left hY hU hXY
  obtain ⟨c, hc, hev_c⟩ := (liminf_inv_mul_integral_sq_pos_iff μ Y).mp h4
  have h5_succ := tendsto_inv_sqrt_mul_eLpNorm_succ h5
  have hdiff_tendsto : Tendsto
      (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * |sumStdDev μ X n - sumStdDev μ Y n|)
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ (Real.sqrt (n : ℝ))⁻¹ * |sumStdDev μ X n - sumStdDev μ Y n| ∧
        (Real.sqrt (n : ℝ))⁻¹ * |sumStdDev μ X n - sumStdDev μ Y n| ≤
          (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U 1) 2 μ).toReal +
          (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      refine ⟨mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (abs_nonneg _), ?_⟩
      have hae := partialSumSeq_coboundary_ae_eq hXY hn
      have hmemX := memLp_partialSumSeq hX n
      have hmemY := memLp_partialSumSeq hY n
      have hmemU : MemLp (fun ω ↦ U 1 ω - U ((n : ℤ) + 1) ω) 2 μ :=
        (hU 1).sub (hU ((n : ℤ) + 1))
      have hle1 : eLpNorm (partialSumSeq X n) 2 μ ≤
          eLpNorm (partialSumSeq Y n) 2 μ + eLpNorm (fun ω ↦ U 1 ω - U ((n : ℤ) + 1) ω) 2 μ := by
        rw [eLpNorm_congr_ae hae]; exact eLpNorm_add_le (by norm_num)
      have hle2 : eLpNorm (partialSumSeq Y n) 2 μ ≤
          eLpNorm (partialSumSeq X n) 2 μ + eLpNorm (fun ω ↦ U 1 ω - U ((n : ℤ) + 1) ω) 2 μ := by
        have hae' : partialSumSeq Y n =ᵐ[μ]
            fun ω ↦ partialSumSeq X n ω - (U 1 ω - U ((n : ℤ) + 1) ω) := by
          filter_upwards [hae] with ω hω; linarith
        rw [eLpNorm_congr_ae hae']; exact eLpNorm_sub_le (by norm_num)
      have hU_toReal : (eLpNorm (fun ω ↦ U 1 ω - U ((n : ℤ) + 1) ω) 2 μ).toReal ≤
          (eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal := by
        simpa using toReal_eLpNorm_smul_coboundary_le hU 1 n
      have hdiff_le : |sumStdDev μ X n - sumStdDev μ Y n| ≤
          (eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal := by
        rw [sumStdDev_eq_toReal_eLpNorm hX n, sumStdDev_eq_toReal_eLpNorm hY n, abs_sub_le_iff]
        have h1' := (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hmemY.eLpNorm_ne_top, hmemU.eLpNorm_ne_top⟩) hle1).trans_eq
          (ENNReal.toReal_add hmemY.eLpNorm_ne_top hmemU.eLpNorm_ne_top)
        have h2' := (ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨hmemX.eLpNorm_ne_top, hmemU.eLpNorm_ne_top⟩) hle2).trans_eq
          (ENNReal.toReal_add hmemX.eLpNorm_ne_top hmemU.eLpNorm_ne_top)
        constructor <;> linarith
      calc
        (Real.sqrt (n : ℝ))⁻¹ * |sumStdDev μ X n - sumStdDev μ Y n|
            ≤ (Real.sqrt (n : ℝ))⁻¹ *
              ((eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal) :=
          mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = _ := by ring
    have hfirst : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U 1) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.mul tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hfirst.add h5_succ)
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hXY_one : Tendsto (fun n : ℕ ↦ sumStdDev μ X n / sumStdDev μ Y n) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hc_sqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    filter_upwards [hev_c,
      hdiff_tendsto.eventually (Metric.ball_mem_nhds 0 (mul_pos hε hc_sqrt)),
      eventually_ge_atTop 1] with n hn_c hn_d hn1
    have hSY_ge : Real.sqrt c * Real.sqrt (n : ℝ) ≤ sumStdDev μ Y n := by
      rw [← Real.sqrt_mul hc.le]; exact Real.sqrt_le_sqrt hn_c
    have hSY_pos : 0 < sumStdDev μ Y n :=
      lt_of_lt_of_le (mul_pos hc_sqrt (Real.sqrt_pos.mpr (by positivity))) hSY_ge
    rw [Real.dist_eq] at hn_d ⊢
    simp only [sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (abs_nonneg _))] at hn_d
    rw [div_sub_one hSY_pos.ne', abs_div, abs_of_pos hSY_pos, div_lt_iff₀ hSY_pos]
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hmul := mul_lt_mul_of_pos_left hn_d hsn_pos
    have hcancel : Real.sqrt (n : ℝ) *
        ((Real.sqrt (n : ℝ))⁻¹ * |sumStdDev μ X n - sumStdDev μ Y n|) =
        |sumStdDev μ X n - sumStdDev μ Y n| := by field_simp [hsn_pos.ne']
    rw [hcancel] at hmul; nlinarith
  refine ⟨hXY_one, ?_⟩
  have hinv := hXY_one.inv₀ one_ne_zero; rw [inv_one] at hinv
  exact hinv.congr fun n ↦ inv_div _ _

private lemma variance_liminf_pos_of_coboundary {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0)) :
    0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq X n ω) ^ 2 ∂μ : EReal)) atTop := by
  obtain ⟨c, hc, hev_c⟩ := (liminf_inv_mul_integral_sq_pos_iff μ Y).mp h4
  obtain ⟨hrat, _⟩ := variance_ratio_tendsto_one hY hU hXY h4 h5
  refine (liminf_inv_mul_integral_sq_pos_iff μ X).mpr ⟨c / 4, by positivity, ?_⟩
  filter_upwards [hev_c, hrat.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_ge_atTop 1] with n hn_c hn_h hn1
  have hSY_pos : 0 < sumStdDev μ Y n :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hc (by positivity)) hn_c)
  have hSX_ge : (1 / 2 : ℝ) * sumStdDev μ Y n ≤ sumStdDev μ X n := (le_div_iff₀ hSY_pos).mp hn_h
  have hsq : ((1 / 2 : ℝ) * sumStdDev μ Y n) ^ 2 ≤ (sumStdDev μ X n) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (sumStdDev_nonneg μ X n)]; exact hSX_ge)
  have hsq' : (1 / 4 : ℝ) * (sumStdDev μ Y n) ^ 2 ≤ (sumStdDev μ X n) ^ 2 := by linarith
  rw [sumStdDev_sq, sumStdDev_sq] at hsq'; linarith

private lemma clt_forward {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (hcltY : TendstoInDistribution (fun n ω ↦ (sumStdDev μ Y n)⁻¹ * partialSumSeq Y n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (ProbabilityTheory.gaussianReal 0 1)) :
    TendstoInDistribution (fun n ω ↦ (sumStdDev μ X n)⁻¹ * partialSumSeq X n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (ProbabilityTheory.gaussianReal 0 1) := by
  have hX : ∀ i : ℤ, MemLp (X i) 2 μ := memLp_coboundary_left hY hU hXY
  obtain ⟨c, hc, hev_c⟩ := (liminf_inv_mul_integral_sq_pos_iff μ Y).mp h4
  obtain ⟨_, hYX⟩ := variance_ratio_tendsto_one hY hU hXY h4 h5
  obtain ⟨cX, hcX, hev_cX⟩ := (liminf_inv_mul_integral_sq_pos_iff μ X).mp
    (variance_liminf_pos_of_coboundary hY hU hXY h4 h5)
  let c_seq : ℕ → Ω → ℝ := fun n _ ↦ sumStdDev μ Y n / sumStdDev μ X n
  let R : ℕ → Ω → ℝ := fun n ω ↦ (sumStdDev μ X n)⁻¹ * (U 1 ω - U ((n : ℤ) + 1) ω)
  have hR_L2 : Tendsto (fun n : ℕ ↦ (eLpNorm (R n) 2 μ).toReal) atTop (𝓝 0) := by
    have hfirst : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U 1) 2 μ).toReal)
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.mul tendsto_const_nhds
    have hupper : Tendsto (fun n : ℕ ↦ (Real.sqrt cX)⁻¹ *
        ((Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U 1) 2 μ).toReal +
          (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hfirst.add (tendsto_inv_sqrt_mul_eLpNorm_succ h5))
    have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ (eLpNorm (R n) 2 μ).toReal ∧
        (eLpNorm (R n) 2 μ).toReal ≤ (Real.sqrt cX)⁻¹ *
          ((Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U 1) 2 μ).toReal +
            (Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal) := by
      filter_upwards [hev_cX, eventually_ge_atTop 1] with n hn_c hn1
      refine ⟨ENNReal.toReal_nonneg, ?_⟩
      have hSX_ge : Real.sqrt cX * Real.sqrt (n : ℝ) ≤ sumStdDev μ X n := by
        rw [← Real.sqrt_mul hcX.le]; exact Real.sqrt_le_sqrt hn_c
      calc
        (eLpNorm (R n) 2 μ).toReal
            ≤ |(sumStdDev μ X n)⁻¹| *
              ((eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal) :=
          toReal_eLpNorm_smul_coboundary_le hU _ n
        _ ≤ (Real.sqrt cX * Real.sqrt (n : ℝ))⁻¹ *
              ((eLpNorm (U 1) 2 μ).toReal + (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal) := by
          rw [abs_of_nonneg (inv_nonneg.mpr (sumStdDev_nonneg μ X n))]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hSX_ge) (by positivity)
        _ = _ := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hslutsky := hcltY.smul_add_of_tendsto_measure_ge (c_seq := c_seq) (c := 1) (R := R)
    (fun _ ↦ aemeasurable_const)
    (fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hYX.eventually (Metric.ball_mem_nhds 1 hε)] with n hn
      rw [Real.dist_eq] at hn
      have hemp : {ω : Ω | ε ≤ |c_seq n ω - 1|} = ∅ := by ext ω; simp [c_seq, not_le.mpr hn]
      rw [hemp, measure_empty])
    (fun n ↦ show AEMeasurable (R n) μ from
      (((hU 1).sub (hU ((n : ℤ) + 1))).const_smul (sumStdDev μ X n)⁻¹).aemeasurable)
    (fun ε hε ↦ by
      have h1 := ((tendsto_const_nhds (x := ε⁻¹)).mul hR_L2).pow 2
      rw [mul_zero, zero_pow (by decide)] at h1
      have hsq : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((ε⁻¹ * (eLpNorm (R n) 2 μ).toReal) ^ 2))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
        (fun _ ↦ zero_le) fun n ↦
          measure_norm_ge_le_of_memLp_two
            (((hU 1).sub (hU ((n : ℤ) + 1))).const_smul (sumStdDev μ X n)⁻¹) hε)
  rw [show (fun ω' : ℝ ↦ (1 : ℝ) • id ω') = id from by ext x; simp] at hslutsky
  have htarget_ae : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ (sumStdDev μ X n)⁻¹ * partialSumSeq X n ω) =ᵐ[μ]
        (fun ω ↦ c_seq n ω • ((sumStdDev μ Y n)⁻¹ * partialSumSeq Y n ω) + R n ω) := by
    filter_upwards [hev_c, hev_cX, eventually_ge_atTop 1] with n hnY hnX hn1
    have hSY_pos : 0 < sumStdDev μ Y n :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hc (by positivity)) hnY)
    have hSX_pos : 0 < sumStdDev μ X n :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hcX (by positivity)) hnX)
    filter_upwards [partialSumSeq_coboundary_ae_eq hXY hn1] with ω hω
    simp only [c_seq, R, smul_eq_mul, hω]; field_simp [hSY_pos.ne', hSX_pos.ne']
  exact tendstoInDistribution_congr_ae_id
    (fun n ↦ show AEMeasurable (fun ω ↦ (sumStdDev μ X n)⁻¹ * partialSumSeq X n ω) μ from
      ((memLp_partialSumSeq hX n).const_smul (sumStdDev μ X n)⁻¹).aemeasurable)
    htarget_ae hslutsky

/-- **Proposition 1.4, part 1 (Central limit theorem equivalence)**:
For square-integrable processes `X_i = Y_i + U_i - U_{i+1}` satisfying `(4)` and `(5)`,
`σ_n(X)⁻¹ S_n(X)` converges in distribution to `N(0, 1)` if and only if
`σ_n(Y)⁻¹ S_n(Y)` does. -/
theorem proposition_1_4_clt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ (sumStdDev μ X n)⁻¹ * partialSumSeq X n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (ProbabilityTheory.gaussianReal 0 1) ↔
    TendstoInDistribution (fun n ω ↦ (sumStdDev μ Y n)⁻¹ * partialSumSeq Y n ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ μ) (ProbabilityTheory.gaussianReal 0 1) := by
  refine ⟨fun hcltX ↦ ?_, clt_forward hY hU hXY h4 h5⟩
  obtain ⟨hX, hU', hYX, h5'⟩ := neg_coboundary_hypotheses hY hU hXY h5
  exact clt_forward hX hU' hYX (variance_liminf_pos_of_coboundary hY hU hXY h4 h5) h5' hcltX

end Part1CLT

/-! ### Part 2: Donsker invariance principle equivalence -/

section Part2InvariancePrinciple

private lemma invariance_forward {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (h6 : ∀ ε > 0, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n : ℤ),
        ∫ ω in {ω | ε * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ)
      atTop (𝓝 0))
    (hinvY : TendstoInDistribution (normalizedDonskerPath μ Y)
      atTop (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (fun _ ↦ μ)
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ))) :
    TendstoInDistribution (normalizedDonskerPath μ X)
      atTop (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (fun _ ↦ μ)
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  have hX : ∀ i : ℤ, MemLp (X i) 2 μ := memLp_coboundary_left hY hU hXY
  obtain ⟨c, hc, hev_c⟩ := (liminf_inv_mul_integral_sq_pos_iff μ Y).mp h4
  obtain ⟨_, hYX⟩ := variance_ratio_tendsto_one hY hU hXY h4 h5
  obtain ⟨cX, hcX, hev_cX⟩ := (liminf_inv_mul_integral_sq_pos_iff μ X).mp
    (variance_liminf_pos_of_coboundary hY hU hXY h4 h5)
  let c_seq : ℕ → Ω → ℝ := fun n _ ↦ sumStdDev μ Y n / sumStdDev μ X n
  let R : ℕ → Ω → C(unitInterval, ℝ) := fun n ω ↦
    (sumStdDev μ X n)⁻¹ •
      ProbabilityTheory.brokenLine n (fun j : ℕ ↦ U ((j : ℤ) + 1) ω - U ((j : ℤ) + 2) ω)
  have hR_prob : ∀ ε > 0, Tendsto (fun n : ℕ ↦ μ {ω | ε ≤ ‖R n ω‖}) atTop (𝓝 0) := by
    intro ε hε
    set δ : ℝ := Real.sqrt cX; have hδ : 0 < δ := Real.sqrt_pos.mpr hcX
    set η₁ : ℝ := ε * δ / 4; have hη₁ : 0 < η₁ := by positivity
    set η₂ : ℝ := ε * δ / 2; have hη₂ : 0 < η₂ := by positivity
    have hterm1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (η₁⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n : ℤ),
          ∫ ω in {ω | η₁ * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ))) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := η₁⁻¹ ^ 2)).mul (h6 η₁ hη₁); rw [mul_zero] at h0
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have hterm2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((η₂⁻¹ *
        ((Real.sqrt (n : ℝ))⁻¹ * (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal)) ^ 2)) atTop (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := η₂⁻¹)).mul
        (tendsto_inv_sqrt_mul_eLpNorm_succ h5)).pow 2
      rw [mul_zero, zero_pow (by decide)] at h0
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    have hbound : ∀ᶠ n : ℕ in atTop, 0 ≤ μ {ω | ε ≤ ‖R n ω‖} ∧
        μ {ω | ε ≤ ‖R n ω‖} ≤
          ENNReal.ofReal (η₁⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n : ℤ),
            ∫ ω in {ω | η₁ * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ)) +
          ENNReal.ofReal ((η₂⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ *
            (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal)) ^ 2) := by
      filter_upwards [hev_cX, eventually_ge_atTop 1] with n hn_c hn1
      refine ⟨zero_le, ?_⟩
      have hSX_ge : δ * Real.sqrt (n : ℝ) ≤ sumStdDev μ X n := by
        rw [← Real.sqrt_mul hcX.le]; exact Real.sqrt_le_sqrt hn_c
      have hSX_pos : 0 < sumStdDev μ X n :=
        lt_of_lt_of_le (mul_pos hδ (Real.sqrt_pos.mpr (by positivity))) hSX_ge
      have hsub_sup : {ω : Ω | ε ≤ ‖R n ω‖} ⊆
          (⋃ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), {ω | η₂ * Real.sqrt (n : ℝ) ≤ |U i ω|}) ∪
            {ω | η₂ * Real.sqrt (n : ℝ) ≤ |U ((n : ℤ) + 1) ω|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, R, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hSX_pos.le)] at hω
        set S : Finset ℤ := Finset.Icc (1 : ℤ) ((n : ℤ) + 1)
        have hS : S.Nonempty := ⟨1, Finset.left_mem_Icc.mpr (by omega)⟩
        have hsup_ge : η₂ * Real.sqrt (n : ℝ) ≤ S.sup' hS (fun i ↦ |U i ω|) := by
          have h1 : ε * sumStdDev μ X n ≤ 2 * S.sup' hS (fun i ↦ |U i ω|) := by
            have := mul_le_mul_of_nonneg_left hω hSX_pos.le
            rw [mul_comm, mul_inv_cancel_left₀ hSX_pos.ne'] at this
            exact this.trans (norm_brokenLine_coboundary_le hn1 (fun i ↦ U i ω))
          have h2 := (mul_le_mul_of_nonneg_left hSX_ge hε.le).trans h1
          dsimp only [η₂]; linarith
        obtain ⟨i, hiS, hi_ge⟩ := (Finset.le_sup'_iff hS).mp hsup_ge
        simp only [S, Finset.mem_Icc] at hiS
        by_cases hin : i ≤ (n : ℤ)
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hiS.1, hin⟩, hi_ge⟩)
        · exact Or.inr (by simpa [show i = (n : ℤ) + 1 by omega] using hi_ge)
      have hpos1 : 0 < η₁ * Real.sqrt (n : ℝ) := mul_pos hη₁ (Real.sqrt_pos.mpr (by positivity))
      have hlt12 : η₁ * Real.sqrt (n : ℝ) < η₂ * Real.sqrt (n : ℝ) :=
        mul_lt_mul_of_pos_right (by dsimp only [η₁, η₂]; linarith [mul_pos hε hδ])
          (Real.sqrt_pos.mpr (by positivity))
      have hbulk_le : (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), μ {ω | η₂ * Real.sqrt (n : ℝ) ≤ |U i ω|}) ≤
          ENNReal.ofReal (η₁⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n : ℤ),
            ∫ ω in {ω | η₁ * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ)) := by
        calc
          ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ), μ {ω | η₂ * Real.sqrt (n : ℝ) ≤ |U i ω|}
              ≤ ∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ),
                  ENNReal.ofReal ((η₁ * Real.sqrt (n : ℝ))⁻¹ ^ 2 *
                    ∫ ω in {ω | η₁ * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ) :=
            Finset.sum_le_sum fun i _ ↦ (measure_tail_le_setIntegral_sq (hU i) hpos1 hlt12).1
          _ = ENNReal.ofReal (∑ i ∈ Finset.Icc (1 : ℤ) (n : ℤ),
                (η₁ * Real.sqrt (n : ℝ))⁻¹ ^ 2 *
                  ∫ ω in {ω | η₁ * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
              mul_nonneg (sq_nonneg _) (measure_tail_le_setIntegral_sq (hU i) hpos1 hlt12).2).symm
          _ = _ := by
            congr 1; rw [← Finset.mul_sum]
            have hsq_n : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
            rw [mul_inv, mul_pow, inv_pow, inv_pow, hsq_n]; ring
      have htail_le : μ {ω | η₂ * Real.sqrt (n : ℝ) ≤ |U ((n : ℤ) + 1) ω|} ≤
          ENNReal.ofReal ((η₂⁻¹ * ((Real.sqrt (n : ℝ))⁻¹ *
            (eLpNorm (U ((n : ℤ) + 1)) 2 μ).toReal)) ^ 2) := by
        refine (measure_norm_ge_le_of_memLp_two (hU ((n : ℤ) + 1))
          (mul_pos hη₂ (Real.sqrt_pos.mpr (by positivity)))).trans_eq ?_
        congr 1; rw [mul_inv]; ring
      exact ((measure_mono hsub_sup).trans ((measure_union_le _ _).trans
        (add_le_add (measure_biUnion_finset_le _ _) le_rfl))).trans
        (add_le_add hbulk_le htail_le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm1.add hterm2)
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hslutsky := hinvY.smul_add_of_tendsto_measure_ge (c_seq := c_seq) (c := 1) (R := R)
    (fun _ ↦ aemeasurable_const)
    (fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hYX.eventually (Metric.ball_mem_nhds 1 hε)] with n hn
      rw [Real.dist_eq] at hn
      have hemp : {ω : Ω | ε ≤ |c_seq n ω - 1|} = ∅ := by ext ω; simp [c_seq, not_le.mpr hn]
      rw [hemp, measure_empty])
    (fun n ↦ aemeasurable_scale_brokenLine _ n _ fun j ↦
      ((hU ((j : ℤ) + 1)).sub (hU ((j : ℤ) + 2))).aemeasurable)
    hR_prob
  rw [show (fun ω' : C(unitInterval, ℝ) ↦ (1 : ℝ) • id ω') = id from by ext x; simp] at hslutsky
  have htarget_ae : ∀ᶠ n : ℕ in atTop,
      normalizedDonskerPath μ X n =ᵐ[μ]
        fun ω ↦ c_seq n ω • normalizedDonskerPath μ Y n ω + R n ω := by
    filter_upwards [hev_c, hev_cX, eventually_ge_atTop 1] with n hnY hnX hn1
    have hSY_pos : 0 < sumStdDev μ Y n :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hc (by positivity)) hnY)
    have hSX_pos : 0 < sumStdDev μ X n :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos hcX (by positivity)) hnX)
    filter_upwards [ae_all_iff.mpr hXY] with ω hω
    have hbl : ProbabilityTheory.brokenLine n (fun j : ℕ ↦ X ((j : ℤ) + 1) ω) =
        ProbabilityTheory.brokenLine n (fun j : ℕ ↦ Y ((j : ℤ) + 1) ω) +
          ProbabilityTheory.brokenLine n (fun j : ℕ ↦ U ((j : ℤ) + 1) ω - U ((j : ℤ) + 2) ω) := by
      rw [← ProbabilityTheory.brokenLine_add]; congr 1; ext j
      have hj := hω ((j : ℤ) + 1); simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      have hidx : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
      rw [hidx] at hj; linarith
    ext t
    simp only [normalizedDonskerPath, c_seq, R, hbl, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    field_simp [hSY_pos.ne', hSX_pos.ne']
  exact tendstoInDistribution_congr_ae_id
    (fun n ↦ aemeasurable_scale_brokenLine _ n _ fun j ↦ (hX ((j : ℤ) + 1)).aemeasurable)
    htarget_ae hslutsky

/-- **Proposition 1.4, part 2 (Donsker invariance principle equivalence)**:
Under `(4)`, `(5)`, and the uniform `L²`-tail condition `(6)`, `normalizedDonskerPath μ X`
converges in distribution to `stdWienerMeasure` if and only if `normalizedDonskerPath μ Y`
does. -/
theorem proposition_1_4_invariance_principle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (h6 : ∀ ε > 0, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n : ℤ),
        ∫ ω in {ω | ε * Real.sqrt (n : ℝ) < |U i ω|}, (U i ω) ^ 2 ∂μ)
      atTop (𝓝 0)) :
    TendstoInDistribution (normalizedDonskerPath μ X)
      atTop (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (fun _ ↦ μ)
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) ↔
    TendstoInDistribution (normalizedDonskerPath μ Y)
      atTop (id : C(unitInterval, ℝ) → C(unitInterval, ℝ)) (fun _ ↦ μ)
      (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)) := by
  refine ⟨fun hinvX ↦ ?_, invariance_forward hY hU hXY h4 h5 h6⟩
  obtain ⟨hX, hU', hYX, h5'⟩ := neg_coboundary_hypotheses hY hU hXY h5
  exact invariance_forward hX hU' hYX
    (variance_liminf_pos_of_coboundary hY hU hXY h4 h5) h5'
    (fun ε hε ↦ by simpa using h6 ε hε) hinvX

end Part2InvariancePrinciple

/-! ### Part 3: Strassen functional law of the iterated logarithm equivalence -/

section Part3FLIL

private lemma ae_tendsto_abs_div_iterLogNorm_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : ℤ → Ω → ℝ}
    (h7 : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |U (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|}) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ |U (n : ℤ) ω| / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0) := by
  obtain ⟨Z, hZ, hdom⟩ := h7
  let Z₀ : Ω → ℝ := hZ.aestronglyMeasurable.mk Z
  have hZ_ae : Z =ᵐ[μ] Z₀ := hZ.aestronglyMeasurable.ae_eq_mk
  have hZ₀_meas : Measurable Z₀ := hZ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hZ₀_mem : MemLp Z₀ 2 μ := hZ.ae_eq hZ_ae
  have hrat : ∀ q : {q : ℚ // 0 < q}, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |U (n : ℤ) ω| / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ (q.1 : ℝ) := by
    rintro ⟨q, hq⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    let E : ℕ → Set Ω := fun n ↦
      {ω | (q : ℝ) < |U (n : ℤ) ω| / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))}
    let S₀ : ℕ → Set Ω := fun n ↦ {ω | (q : ℝ) * Real.sqrt (n : ℝ) < |Z₀ ω|}
    have hS₀_meas : ∀ n, MeasurableSet (S₀ n) := fun _ ↦
      measurableSet_lt measurable_const hZ₀_meas.norm
    let f : ℕ → Ω → ℝ≥0∞ := fun n ↦ if 3 ≤ n then (S₀ n).indicator (1 : Ω → ℝ≥0∞) else 0
    have hf_meas : ∀ n, Measurable (f n) := fun n ↦ by
      dsimp only [f]; split_ifs
      · exact measurable_const.indicator (hS₀_meas n)
      · exact measurable_const
    have hsum_finite : (∑' n : ℕ, μ (E n)) ≠ ⊤ := by
      have hterm : ∀ n : ℕ, 3 ≤ n → μ (E n) ≤ μ (S₀ n) := by
        intro n hn
        have hL_pos := iterLogNorm_pos hn
        rw [show E n = {ω | (q : ℝ) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
            |U (n : ℤ) ω|} by ext ω; simp only [E, Set.mem_ofPred_eq, lt_div_iff₀ hL_pos]]
        refine (hdom n hn _ (mul_pos hq_pos hL_pos)).trans_eq ?_
        have hll_pos : 0 < Real.sqrt (Real.log (Real.log (n : ℝ))) :=
          Real.sqrt_pos.mpr (log_log_pos_of_three_le hn)
        have hdiv : (q : ℝ) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) /
            Real.sqrt (Real.log (Real.log (n : ℝ))) = (q : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), mul_div_assoc, mul_div_cancel_right₀ _ hll_pos.ne']
        rw [hdiv]; exact measure_congr (hZ_ae.mono fun _ h ↦ by simp [S₀, h])
      have hlint_f : ∀ n : ℕ, ∫⁻ ω, f n ω ∂μ = if 3 ≤ n then μ (S₀ n) else 0 := fun n ↦ by
        dsimp only [f]; split_ifs
        · exact lintegral_indicator_one (hS₀_meas n)
        · simp
      have hpt_le : ∀ ω : Ω, (∑' n : ℕ, f n ω) ≤ ENNReal.ofReal ((Z₀ ω / (q : ℝ)) ^ 2) := by
        intro ω
        set K : ℕ := ⌊(Z₀ ω / (q : ℝ)) ^ 2⌋₊
        have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 K → f n ω = 0 := by
          intro n hn
          simp only [Finset.mem_Icc, not_and_or, not_le] at hn
          dsimp only [f]; split_ifs with hn3
          · rcases hn with hn1 | hnK
            · omega
            · have hnot : ω ∉ S₀ n := by
                simp only [S₀, Set.mem_ofPred_eq, not_lt]
                have hgt : (Z₀ ω / (q : ℝ)) ^ 2 < (n : ℝ) := (Nat.floor_lt (sq_nonneg _)).mp hnK
                have hsq_le : (Z₀ ω) ^ 2 ≤ ((q : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
                  have hmul := (div_lt_iff₀ (sq_pos_of_pos hq_pos)).mp (by
                    simpa [div_pow] using hgt)
                  linarith
                exact (sq_le_sq.mp hsq_le).trans_eq
                  (abs_of_nonneg (mul_nonneg hq_pos.le (Real.sqrt_nonneg _)))
              exact Set.indicator_of_notMem hnot _
          · rfl
        rw [tsum_eq_sum hsupp]
        calc
          ∑ n ∈ Finset.Icc 1 K, f n ω ≤ ∑ _ ∈ Finset.Icc 1 K, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun n _ ↦ by
              dsimp only [f]; split_ifs
              · exact Set.indicator_apply_le fun _ ↦ le_rfl
              · exact zero_le_one
          _ = (K : ℝ≥0∞) := by simp [Nat.card_Icc]
          _ ≤ ENNReal.ofReal ((Z₀ ω / (q : ℝ)) ^ 2) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (Nat.floor_le (sq_nonneg _))
      have htail_lt : (∑' n : {n : ℕ // n ∉ Finset.range 3}, μ (E n.1)) < ⊤ := by
        calc
          (∑' n : {n : ℕ // n ∉ Finset.range 3}, μ (E n.1))
              ≤ ∑' n : {n : ℕ // n ∉ Finset.range 3}, (if 3 ≤ n.1 then μ (S₀ n.1) else 0) :=
            tsum_le_tsum fun ⟨n, hn⟩ ↦ by
              have hn3 : 3 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; exact hn
              simp only [hn3, ↓reduceIte]; exact hterm n hn3
          _ ≤ ∑' n : ℕ, (if 3 ≤ n then μ (S₀ n) else 0) :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective
              (fun n : ℕ ↦ if 3 ≤ n then μ (S₀ n) else 0)
          _ = ∑' n : ℕ, ∫⁻ ω, f n ω ∂μ := tsum_congr fun n ↦ (hlint_f n).symm
          _ = ∫⁻ ω, ∑' n : ℕ, f n ω ∂μ := (lintegral_tsum fun n ↦ (hf_meas n).aemeasurable).symm
          _ ≤ ∫⁻ ω, ENNReal.ofReal ((Z₀ ω / (q : ℝ)) ^ 2) ∂μ := lintegral_mono hpt_le
          _ = ENNReal.ofReal (∫ ω, (Z₀ ω / (q : ℝ)) ^ 2 ∂μ) := by
            have hint := ((memLp_two_iff_integrable_sq hZ₀_meas.aestronglyMeasurable).mp
              hZ₀_mem).div_const ((q : ℝ) ^ 2)
            rw [← ofReal_integral_eq_lintegral_ofReal (hint.congr (Filter.Eventually.of_forall
              fun ω ↦ by simp [div_pow])) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
          _ < ⊤ := ENNReal.ofReal_lt_top
      rw [← sum_add_tsum_compl (Finset.range 3) (fun n ↦ μ (E n))]
      exact (ENNReal.add_lt_top.mpr
        ⟨ENNReal.sum_lt_top.mpr fun n _ ↦ measure_lt_top μ _, htail_lt⟩).ne
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum_finite] with ω hω
    exact hω.mono fun n hn ↦ by simpa [E, Set.mem_ofPred_eq, not_lt] using hn
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  filter_upwards [hω ⟨q, Rat.cast_pos.mp hq0⟩, eventually_ge_atTop 3] with n hnq hn3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (iterLogNorm_pos hn3).le)]
  exact lt_of_le_of_lt hnq hqε

private lemma tendsto_sup_abs_div_iterLogNorm_zero (u : ℤ → ℝ)
    (hu : Tendsto (fun n : ℕ ↦ |u (n : ℤ)| / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      ((Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).sup'
        ⟨1, Finset.left_mem_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℤ) n])⟩
        (fun i ↦ |u i|)) /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hu.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 3))).and
      (eventually_ge_atTop 3))
  let C : ℝ := (Finset.Icc (1 : ℤ) ((N₀ : ℤ) + 1)).sup'
    ⟨1, Finset.left_mem_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℤ) N₀])⟩ (fun i ↦ |u i|)
  have hL_large :=
    (tendsto_iterLogNorm_atTop.const_mul_atTop (by positivity : 0 < ε / 3)).eventually_gt_atTop C
  have hL_succ := tendsto_iterLogNorm_succ_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 3, hL_large, hL_succ]
    with n hnN₀ hn3 hLn hLsn
  have hLn_pos := iterLogNorm_pos hn3
  have h1_mem : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1) :=
    Finset.left_mem_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℤ) n])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i ↦ |u i|) h1_mem)) hLn_pos.le), div_lt_iff₀ hLn_pos]
  have hsup_le : (Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).sup' ⟨1, h1_mem⟩ (fun i ↦ |u i|) ≤
      (2 * ε / 3) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    by_cases hiN : i ≤ (N₀ : ℤ)
    · have hiC : |u i| ≤ C :=
        Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_Icc.mpr ⟨hi.1, hiN.trans (by omega)⟩)
      have hCn : C ≤ (ε / 3) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := hLn.le
      linarith [mul_nonneg hε.le hLn_pos.le]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      obtain ⟨hk_ball, hk3⟩ := hN₀ k (by exact_mod_cast (not_le.mp hiN).le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _)
        (iterLogNorm_pos hk3).le)] at hk_ball
      have huk : |u (k : ℤ)| ≤ (ε / 3) * Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) :=
        ((div_lt_iff₀ (iterLogNorm_pos hk3)).mp hk_ball).le
      have hmono := iterLogNorm_mono hk3 (by exact_mod_cast hi.2 : k ≤ n + 1)
      have hsucc2 : Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) ≤
          2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        (div_le_iff₀ hLn_pos).mp hLsn
      calc
        |u (k : ℤ)| ≤ (ε / 3) * Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) := huk
        _ ≤ (ε / 3) * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (ε / 3) * (2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsucc2 (by positivity)
        _ = (2 * ε / 3) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  linarith [mul_pos hε hLn_pos]

private lemma ae_tendsto_norm_sub_index_flil_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h7 : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |U (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|}) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖)
      atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr hXY, ae_tendsto_abs_div_iterLogNorm_zero h7] with ω hω hu
  have hsup := (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_sup_abs_div_iterLogNorm_zero (fun i ↦ U i ω) hu)
  rw [mul_zero] at hsup
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖ ∧
      ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖ ≤
        2 * (((Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).sup'
          ⟨1, Finset.left_mem_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℤ) n])⟩
            (fun i ↦ |U i ω|)) /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    refine ⟨norm_nonneg _, ?_⟩
    have hLn_pos := iterLogNorm_pos hn
    have hbl : ProbabilityTheory.brokenLine n (fun j : ℕ ↦ X ((j : ℤ) + 1) ω) -
        ProbabilityTheory.brokenLine n (fun j : ℕ ↦ Y ((j : ℤ) + 1) ω) =
        ProbabilityTheory.brokenLine n (fun j : ℕ ↦ U ((j : ℤ) + 1) ω - U ((j : ℤ) + 2) ω) := by
      rw [sub_eq_iff_eq_add', ← ProbabilityTheory.brokenLine_add]; congr 1; ext j
      have hj := hω ((j : ℤ) + 1); simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
      have hidx : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
      rw [hidx] at hj; linarith
    have hdiff : strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω =
        (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))))⁻¹ •
          ProbabilityTheory.brokenLine n (fun j : ℕ ↦ U ((j : ℤ) + 1) ω - U ((j : ℤ) + 2) ω) := by
      simp only [strassenIndexFlilPath, ← smul_sub, hbl]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hLn_pos.le),
      inv_mul_eq_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_brokenLine_coboundary_le (by omega) (fun i ↦ U i ω))
      hLn_pos.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- **Proposition 1.4, part 3a (Index-normalized Strassen functional LIL equivalence)**:
Under `(4)`, `(5)`, and `(7')`, `strassenIndexFlilPath X` satisfies Strassen's functional LIL
if and only if `strassenIndexFlilPath Y` does (equation `(10)`). -/
theorem proposition_1_4_index_flil {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (_hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (_hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (_h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (_h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (h7 : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |U (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|}) :
    HasStrassenFLIL (strassenIndexFlilPath X) μ ↔ HasStrassenFLIL (strassenIndexFlilPath Y) μ :=
  hasStrassenFLIL_iff_of_ae_tendsto_norm_sub (ae_tendsto_norm_sub_index_flil_zero hXY h7)

private lemma flil_forward {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (h7 : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |U (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|})
    (hflilY : HasStrassenFLIL (strassenFlilPath μ Y) μ) :
    HasStrassenFLIL (strassenFlilPath μ X) μ := by
  obtain ⟨c, hc, hev_c⟩ := (liminf_inv_mul_integral_sq_pos_iff μ Y).mp h4
  obtain ⟨hXY_rat, _⟩ := variance_ratio_tendsto_one hY hU hXY h4 h5
  let b : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * (sumStdDev μ X n) ^ 2 * Real.log (Real.log ((sumStdDev μ X n) ^ 2)))
  let d : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * (sumStdDev μ Y n) ^ 2 * Real.log (Real.log ((sumStdDev μ Y n) ^ 2)))
  let L : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hSY_sq_atTop : Tendsto (fun n : ℕ ↦ (sumStdDev μ Y n) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Filter.Tendsto.const_mul_atTop hc (tendsto_natCast_atTop_atTop (R := ℝ)))
    filter_upwards [hev_c] with n hn; rw [sumStdDev_sq]; exact hn
  have hSY_sq_pos : ∀ᶠ n : ℕ in atTop, 0 < (sumStdDev μ Y n) ^ 2 :=
    hSY_sq_atTop.eventually_gt_atTop 0
  have hsq_rat : Tendsto (fun n : ℕ ↦ (sumStdDev μ X n) ^ 2 / (sumStdDev μ Y n) ^ 2)
      atTop (𝓝 1) := by simpa [div_pow] using hXY_rat.pow 2
  have hlog_SY : Tendsto (fun n : ℕ ↦ Real.log ((sumStdDev μ Y n) ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hSY_sq_atTop
  have hll_SY : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((sumStdDev μ Y n) ^ 2))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_SY
  have hlog1 := tendsto_log_div_log_one hsq_rat hSY_sq_atTop hSY_sq_pos
  have hlog2 := tendsto_log_div_log_one hlog1.1 hlog_SY (hlog_SY.eventually_gt_atTop 0)
  have hdb_one : Tendsto (fun n : ℕ ↦ d n / b n) atTop (𝓝 1) := by
    have hinv_sq : Tendsto (fun n : ℕ ↦ (sumStdDev μ Y n) ^ 2 / (sumStdDev μ X n) ^ 2)
        atTop (𝓝 1) := by simpa using (hsq_rat.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
    have hlog_inv : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((sumStdDev μ Y n) ^ 2)) /
        Real.log (Real.log ((sumStdDev μ X n) ^ 2))) atTop (𝓝 1) := by
      simpa using (hlog2.1.inv₀ one_ne_zero).congr fun n ↦ inv_div _ _
    have hprod : Tendsto (fun n : ℕ ↦
        Real.sqrt ((sumStdDev μ Y n) ^ 2 / (sumStdDev μ X n) ^ 2) *
          Real.sqrt (Real.log (Real.log ((sumStdDev μ Y n) ^ 2)) /
            Real.log (Real.log ((sumStdDev μ X n) ^ 2)))) atTop (𝓝 1) := by
      simpa using ((Real.continuous_sqrt.tendsto 1).comp hinv_sq).mul
        ((Real.continuous_sqrt.tendsto 1).comp hlog_inv)
    refine hprod.congr' ?_
    filter_upwards [hSY_sq_pos, hsq_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hll_SY.eventually_gt_atTop 0, hlog2.2.eventually_gt_atTop 0] with n hSYp hsr hlY hlX
    have hSXp : 0 < (sumStdDev μ X n) ^ 2 :=
      (mul_pos (by norm_num) hSYp).trans_le ((le_div_iff₀ hSYp).mp hsr.le)
    dsimp only [b, d]
    rw [← Real.sqrt_div (by positivity), ← Real.sqrt_mul (div_nonneg hSYp.le hSXp.le)]
    congr 1; field_simp [hSXp.ne', hlX.ne']
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hll_nat : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hLd_bound : ∀ᶠ n : ℕ in atTop, L n / b n ≤ (Real.sqrt c)⁻¹ * 2 ∧ 0 < b n ∧ 0 < d n := by
    have hsqrt_nat := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hev_c, eventually_ge_atTop 3,
      (hsqrt_nat.const_mul_atTop hc).eventually_ge_atTop 1,
      hlog_nat.eventually_gt_atTop 2, hll_nat.eventually_ge_atTop (2 * Real.log 2),
      hdb_one.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hll_SY.eventually_gt_atTop 0, hlog2.2.eventually_gt_atTop 0,
      hsq_rat.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hSY_sq_pos] with n hn_c hn3 hcn hln2 hll2 hdb2 hlY hlX hsr hSYp
    have hSY_sq_ge : c * (n : ℝ) ≤ (sumStdDev μ Y n) ^ 2 := by rw [sumStdDev_sq]; exact hn_c
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (sumStdDev μ Y n) ^ 2 := by
      have h1 : Real.sqrt (n : ℝ) ≤ c * (n : ℝ) := by
        calc
          Real.sqrt (n : ℝ) = 1 * Real.sqrt (n : ℝ) := (one_mul _).symm
          _ ≤ (c * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_right hcn (Real.sqrt_nonneg _)
          _ = c * (n : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      exact h1.trans hSY_sq_ge
    have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log ((sumStdDev μ Y n) ^ 2) := by
      rw [← Real.log_sqrt (Nat.cast_nonneg n)]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    have hll_half : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        Real.log (Real.log ((sumStdDev μ Y n) ^ 2)) := by
      have h1 : Real.log (Real.log (n : ℝ)) - Real.log 2 ≤
          Real.log (Real.log ((sumStdDev μ Y n) ^ 2)) := by
        rw [← Real.log_div (by positivity) two_ne_zero]
        exact Real.log_le_log (by positivity) hlog_half
      linarith
    have hd_ge : Real.sqrt c * L n ≤ d n := by
      dsimp only [L, d]; rw [← Real.sqrt_mul hc.le]; refine Real.sqrt_le_sqrt ?_
      have hlln_pos := log_log_pos_of_three_le hn3
      calc
        c * ((n : ℝ) * Real.log (Real.log (n : ℝ)))
            = (2 * (c * (n : ℝ))) * ((1 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
        _ ≤ (2 * (sumStdDev μ Y n) ^ 2) * Real.log (Real.log ((sumStdDev μ Y n) ^ 2)) :=
          mul_le_mul (by linarith) hll_half (mul_nonneg (by positivity) hlln_pos.le) (by positivity)
    have hSXp : 0 < (sumStdDev μ X n) ^ 2 :=
      (mul_pos (by norm_num) hSYp).trans_le ((le_div_iff₀ hSYp).mp hsr.le)
    have hbp : 0 < b n := Real.sqrt_pos.mpr (by positivity)
    have hdp : 0 < d n :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr hc) (iterLogNorm_pos hn3)) hd_ge
    refine ⟨?_, hbp, hdp⟩
    have hLd : L n / d n ≤ (Real.sqrt c)⁻¹ := by
      rw [div_le_iff₀ hdp, inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr hc)]; linarith
    calc
      L n / b n = (L n / d n) * (d n / b n) := by field_simp [hbp.ne', hdp.ne']
      _ ≤ (Real.sqrt c)⁻¹ * 2 := mul_le_mul hLd hdb2 (div_nonneg hdp.le hbp.le) (by positivity)
  have hae_norm : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ‖strassenFlilPath μ X n ω - strassenFlilPath μ Y n ω‖)
        atTop (𝓝 0) := by
    filter_upwards [hflilY, ae_all_iff.mpr hXY, ae_tendsto_norm_sub_index_flil_zero hXY h7]
      with ω ⟨hcompY, _⟩ hω_xy hidx_ω
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hcompY.isBounded.subset subset_closure)
    set M' : ℝ := max M 0
    have hupper : Tendsto (fun n : ℕ ↦
        |d n / b n - 1| * M' +
          ((Real.sqrt c)⁻¹ * 2) * ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ |d n / b n - 1|) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hdb_one
      have h2 := (tendsto_const_nhds (x := (Real.sqrt c)⁻¹ * 2)).mul hidx_ω; rw [mul_zero] at h2
      simpa using (hsub.mul_const M').add h2
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ ‖strassenFlilPath μ X n ω - strassenFlilPath μ Y n ω‖ ∧
        ‖strassenFlilPath μ X n ω - strassenFlilPath μ Y n ω‖ ≤
          |d n / b n - 1| * M' + ((Real.sqrt c)⁻¹ * 2) *
            ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖ := by
      filter_upwards [hLd_bound, eventually_ge_atTop 3] with n ⟨hLb, hbp, hdp⟩ hn3
      refine ⟨norm_nonneg _, ?_⟩
      have hLn_pos := iterLogNorm_pos hn3
      have hMY : ‖strassenFlilPath μ Y n ω‖ ≤ M' :=
        (hM _ ⟨⟨n, hn3⟩, rfl⟩).trans (le_max_left _ _)
      have hbl : ProbabilityTheory.brokenLine n (fun j : ℕ ↦ X ((j : ℤ) + 1) ω) =
          ProbabilityTheory.brokenLine n (fun j : ℕ ↦ Y ((j : ℤ) + 1) ω) +
            ProbabilityTheory.brokenLine n (fun j : ℕ ↦ U ((j : ℤ) + 1) ω - U ((j : ℤ) + 2) ω) := by
        rw [← ProbabilityTheory.brokenLine_add]; congr 1; ext j
        have hj := hω_xy ((j : ℤ) + 1); simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
        have hidx : (j : ℤ) + 1 + 1 = (j : ℤ) + 2 := by ring
        rw [hidx] at hj; linarith
      have hdecomp : strassenFlilPath μ X n ω - strassenFlilPath μ Y n ω =
          (d n / b n - 1) • strassenFlilPath μ Y n ω +
            (L n / b n) • (strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω) := by
        ext t
        simp only [strassenFlilPath, strassenIndexFlilPath, hbl,
          ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
        change (b n)⁻¹ * _ - (d n)⁻¹ * _ =
          (d n / b n - 1) * ((d n)⁻¹ * _) + (L n / b n) * ((L n)⁻¹ * _ - (L n)⁻¹ * _)
        field_simp [hbp.ne', hdp.ne', hLn_pos.ne']
        rw [mul_right_comm (d n) (L n), mul_div_cancel_right₀ _ hLn_pos.ne']; ring
      rw [hdecomp]
      calc
        ‖(d n / b n - 1) • strassenFlilPath μ Y n ω +
            (L n / b n) • (strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω)‖
            ≤ ‖(d n / b n - 1) • strassenFlilPath μ Y n ω‖ +
              ‖(L n / b n) • (strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω)‖ :=
          norm_add_le _ _
        _ = |d n / b n - 1| * ‖strassenFlilPath μ Y n ω‖ +
              |L n / b n| * ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |d n / b n - 1| * M' +
              ((Real.sqrt c)⁻¹ * 2) *
                ‖strassenIndexFlilPath X n ω - strassenIndexFlilPath Y n ω‖ := by
          rw [abs_of_nonneg (div_nonneg hLn_pos.le hbp.le)]
          exact add_le_add (mul_le_mul_of_nonneg_left hMY (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hLb (norm_nonneg _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  exact (hasStrassenFLIL_iff_of_ae_tendsto_norm_sub hae_norm).mpr hflilY

/-- **Proposition 1.4, part 3b (Variance-normalized Strassen functional LIL equivalence)**:
Under `(4)`, `(5)`, and `(7')`, `strassenFlilPath μ X` satisfies Strassen's functional LIL
if and only if `strassenFlilPath μ Y` does. -/
theorem proposition_1_4_flil {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y U : ℤ → Ω → ℝ}
    (hY : ∀ i : ℤ, MemLp (Y i) 2 μ) (hU : ∀ i : ℤ, MemLp (U i) 2 μ)
    (hXY : ∀ i : ℤ, X i =ᵐ[μ] Y i + U i - U (i + 1))
    (h4 : 0 < Filter.liminf
      (fun n : ℕ ↦ ((n : ℝ)⁻¹ * ∫ ω, (partialSumSeq Y n ω) ^ 2 ∂μ : EReal)) atTop)
    (h5 : Tendsto (fun n : ℕ ↦ eLpNorm ((Real.sqrt (n : ℝ))⁻¹ • U (n : ℤ)) 2 μ)
      atTop (𝓝 0))
    (h7 : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |U (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|}) :
    HasStrassenFLIL (strassenFlilPath μ X) μ ↔ HasStrassenFLIL (strassenFlilPath μ Y) μ := by
  refine ⟨fun hflilX ↦ ?_, flil_forward hY hU hXY h4 h5 h7⟩
  obtain ⟨hX, hU', hYX, h5'⟩ := neg_coboundary_hypotheses hY hU hXY h5
  have h7' : ∃ Z : Ω → ℝ, MemLp Z 2 μ ∧ ∀ n : ℕ, 3 ≤ n → ∀ x > 0,
      μ {ω | x < |(-U) (n : ℤ) ω|} ≤
        μ {ω | x / Real.sqrt (Real.log (Real.log (n : ℝ))) < |Z ω|} := by
    obtain ⟨Z, hZ, hdom⟩ := h7
    exact ⟨Z, hZ, fun n hn x hx ↦ by simpa using hdom n hn x hx⟩
  exact flil_forward hX hU' hYX
    (variance_liminf_pos_of_coboundary hY hU hXY h4 h5) h5' h7' hflilX

end Part3FLIL

end Papers.arxiv_2311_03134
