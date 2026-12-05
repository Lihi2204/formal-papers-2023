module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Adapted

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Probability Space, Dyadic Step Size, and Filtrations for the MSE Counterexample

Constructs the heavy-tailed product probability space on `ℕ → StepSample`
(`StepSample = ℕ × Bool × Bool`), the dyadic Robbins–Monro step-size schedule `mseGamma`, and the
pre- and post-measurement filtrations (`preFiltration` and `postMeasFiltration`) used by
`Papers.arxiv_2303_08164.EstimatorVarianceCounterexample`.

## Main declarations

- `Papers.arxiv_2303_08164.StepSample`: per-step sample triple `(j, ξ_sign, Ŝ_sign)`.
- `Papers.arxiv_2303_08164.geomMeasure`, `Papers.arxiv_2303_08164.fairCoinMeasure`,
  `Papers.arxiv_2303_08164.stepMeasure`: geometric-1/2 and fair Bernoulli product probability
  measures with moment identities `Papers.arxiv_2303_08164.integral_geomMeasure_pow` and
  marginal pushforward laws.
- `Papers.arxiv_2303_08164.mseGamma`,
  `Papers.arxiv_2303_08164.isRobbinsMonroStepSize_mseGamma`: dyadic Robbins–Monro step-size
  schedule `k ↦ (25 / 36) ^ Nat.log 2 k` (`k ≥ 1`).
- `Papers.arxiv_2303_08164.preFiltration`, `Papers.arxiv_2303_08164.postMeasFiltration`:
  pre- and post-measurement filtrations with independence and conditional expectation lemmas.

## Source correspondence

Supporting probability infrastructure for the unconditional mean-square sensitivity counterexample
to Proposition 1 (`\label{prop:convergence_results}`, lines 465–478; eq (46)) in
`ACC_2023_Extended_Voltage_control.tex`
(`v1`), verified under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_08164

/-- Per-step sample space `ℕ × Bool × Bool` carrying a geometric tail index and two Rademacher
signs. -/
abbrev StepSample := ℕ × Bool × Bool

/-! ### 1. Product Probability Space and Dyadic Step Size -/

/-- Geometric probability measure on `ℕ` assigning mass `(1 / 2) ^ (j + 1)` to `j`. -/
public noncomputable abbrev geomMeasure : Measure ℕ :=
  ProbabilityTheory.geometricMeasure ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `geomMeasure`. -/
theorem geomMeasure_def :
    geomMeasure = Measure.sum fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)) • Measure.dirac j := by
  dsimp only [geomMeasure]
  rw [ProbabilityTheory.geometricMeasure_eq
    (by intro h; have := congrArg Subtype.val h; norm_num at this)]
  congr 1
  funext j
  congr 1
  rw [show (1 - (1 / 2 : ℝ)) ^ j * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (j + 1) by ring,
    ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ← one_div]

/-- Fair Bernoulli probability measure on `Bool` assigning mass `1 / 2` to `true` and `false`. -/
public noncomputable abbrev fairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- Definitional unfolding of `fairCoinMeasure`. -/
theorem fairCoinMeasure_def :
    fairCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
  dsimp only [fairCoinMeasure]
  rw [ProbabilityTheory.bernoulliMeasure_def]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← one_div]
  have h1 : ((unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ : ℝ≥0) : ℝ≥0∞) =
      1 / 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    exact hhalf
  have h2 : ((unitInterval.toNNReal
      (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    norm_num [hhalf]
  rw [← Measure.coe_nnreal_smul, h1, ← Measure.coe_nnreal_smul, h2]

/-- Product probability measure `geomMeasure × fairCoinMeasure × fairCoinMeasure` on `StepSample`.
-/
@[expose] noncomputable def stepMeasure : Measure StepSample :=
  geomMeasure.prod (fairCoinMeasure.prod fairCoinMeasure)

/-- Definitional unfolding of `stepMeasure`. -/
theorem stepMeasure_def :
    stepMeasure = geomMeasure.prod (fairCoinMeasure.prod fairCoinMeasure) := by
  rfl

/-- `geomMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geomMeasure : IsProbabilityMeasure geomMeasure :=
  inferInstance

/-- `fairCoinMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure :=
  inferInstance

/-- `stepMeasure` is a probability measure on `StepSample`. -/
theorem isProbabilityMeasure_stepMeasure : IsProbabilityMeasure stepMeasure := by
  have := isProbabilityMeasure_geomMeasure
  have := isProbabilityMeasure_fairCoinMeasure
  dsimp only [stepMeasure]
  infer_instance

/-- Measure of a singleton `{j}` under `geomMeasure`. -/
theorem geomMeasure_singleton (j : ℕ) : geomMeasure {j} = (1 / 2 : ℝ≥0∞) ^ (j + 1) := by
  rw [ProbabilityTheory.geometricMeasure_singleton
    (by intro h; have := congrArg Subtype.val h; norm_num at this)]
  rw [show (1 - (1 / 2 : ℝ)) ^ j * (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (j + 1) by ring,
    ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ← one_div]

/-- Measure of a singleton `{b}` under `fairCoinMeasure`. -/
theorem fairCoinMeasure_singleton (b : Bool) : fairCoinMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  rw [fairCoinMeasure_def]
  cases b <;> simp

/-- Bochner integral with respect to `fairCoinMeasure`. -/
theorem integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂fairCoinMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  norm_num

/-- Summability of weighted geometric powers `((1 / 2) ^ (j + 1)).toReal * ‖r ^ j‖` for
`0 ≤ r < 2`. -/
theorem summable_geom_pow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    Summable (fun j : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (j + 1)).toReal * ‖r ^ j‖) := by
  refine ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ r / 2)
    (by linarith)).mul_left (1 / 2 : ℝ)).congr fun j ↦ ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    Real.norm_of_nonneg (pow_nonneg hr0 j)]
  ring

/-- Integrability of `j ↦ r ^ j` with respect to `geomMeasure` for `0 ≤ r < 2`. -/
theorem integrable_geomMeasure_pow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    Integrable (fun j : ℕ ↦ r ^ j) geomMeasure := by
  rw [ProbabilityTheory.integrable_geometricMeasure_iff
    (by intro h; have := congrArg Subtype.val h; norm_num at this)]
  refine (summable_geom_pow hr0 hr2).congr fun j ↦ ?_
  rw [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

/-- Exact expectation `∫ j, r ^ j ∂geomMeasure = 1 / (2 - r)` for `0 ≤ r < 2`. -/
theorem integral_geomMeasure_pow {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    ∫ j : ℕ, r ^ j ∂geomMeasure = 1 / (2 - r) := by
  rw [ProbabilityTheory.integral_geometricMeasure'
    (by intro h; have := congrArg Subtype.val h; norm_num at this)
    (integrable_geomMeasure_pow hr0 hr2)]
  have heq : (fun j : ℕ ↦ ((1 - (1 / 2 : ℝ)) ^ j * (1 / 2 : ℝ)) • r ^ j) =
      fun j ↦ (1 / 2 : ℝ) * (r / 2) ^ j := funext fun j ↦ by
    rw [smul_eq_mul]
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
  field_simp [show (2 : ℝ) - r ≠ 0 by linarith]

/-- Marginal law of the first coordinate `(ω k).1` under the infinite product measure of
`stepMeasure`. -/
theorem map_eval_fst_mu (k : ℕ) :
    Measure.map (fun ω : ℕ → StepSample ↦ (ω k).1)
      (Measure.infinitePi (fun _ ↦ stepMeasure)) = geomMeasure := by
  have := isProbabilityMeasure_geomMeasure
  have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  rw [show (fun ω : ℕ → StepSample ↦ (ω k).1) = Prod.fst ∘ (fun ω ↦ ω k) from rfl,
    ← Measure.map_map measurable_fst (measurable_pi_apply k),
    Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k]
  exact Measure.fst_prod

/-- Marginal law of the third coordinate `(ω k).2.2` under the infinite product measure of
`stepMeasure`. -/
theorem map_eval_snd_snd_mu (k : ℕ) :
    Measure.map (fun ω : ℕ → StepSample ↦ (ω k).2.2)
      (Measure.infinitePi (fun _ ↦ stepMeasure)) = fairCoinMeasure := by
  have := isProbabilityMeasure_geomMeasure
  have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  calc Measure.map (fun ω : ℕ → StepSample ↦ (ω k).2.2)
        (Measure.infinitePi fun _ ↦ stepMeasure)
      = Measure.map Prod.snd (Measure.map Prod.snd (Measure.map (fun ω : ℕ → StepSample ↦ ω k)
          (Measure.infinitePi fun _ ↦ stepMeasure))) := by
          rw [show (fun ω : ℕ → StepSample ↦ (ω k).2.2) = Prod.snd ∘ (Prod.snd ∘ fun ω ↦ ω k)
              from rfl,
            ← Measure.map_map measurable_snd (measurable_snd.comp (measurable_pi_apply k)),
            ← Measure.map_map measurable_snd (measurable_pi_apply k)]
    _ = Measure.map Prod.snd (fairCoinMeasure.prod fairCoinMeasure) := by
          rw [Measure.infinitePi_map_eval (fun _ ↦ stepMeasure) k, stepMeasure]
          exact congrArg (Measure.map Prod.snd) Measure.snd_prod
    _ = fairCoinMeasure := Measure.snd_prod

/-- Dyadic step-size schedule equal to `1` at `0` and `(25 / 36) ^ Nat.log 2 k` for `k ≥ 1`. -/
@[expose] noncomputable def mseGamma (k : ℕ) : ℝ :=
  if k = 0 then 1 else (25 / 36 : ℝ) ^ Nat.log 2 k

/-- Definitional unfolding of `mseGamma`. -/
theorem mseGamma_def :
    mseGamma = fun k : ℕ ↦ if k = 0 then 1 else (25 / 36 : ℝ) ^ Nat.log 2 k := by
  rfl

/-- Evaluation formula for `mseGamma`. -/
theorem mseGamma_apply (k : ℕ) :
    mseGamma k = if k = 0 then 1 else (25 / 36 : ℝ) ^ Nat.log 2 k := by
  rfl

/-- Value of `mseGamma` at `0`. -/
@[simp]
theorem mseGamma_zero : mseGamma 0 = 1 := by
  rfl

/-- Value of `mseGamma` at `k + 1`. -/
@[simp]
theorem mseGamma_succ (k : ℕ) : mseGamma (k + 1) = (25 / 36 : ℝ) ^ Nat.log 2 (k + 1) := by
  simp [mseGamma]

/-- Positivity of `mseGamma k` for all `k : ℕ`. -/
theorem mseGamma_pos (k : ℕ) : 0 < mseGamma k := by
  rw [mseGamma_apply]
  split_ifs <;> positivity

/-- Dyadic grouping identity summing `f (Nat.log 2 (k + 1))` over `k < 2 ^ R - 1`. -/
theorem sum_range_dyadic_log {M : Type*} [AddCommMonoid M] (f : ℕ → M) (R : ℕ) :
    ∑ k ∈ Finset.range (2 ^ R - 1), f (Nat.log 2 (k + 1)) =
      ∑ r ∈ Finset.range R, 2 ^ r • f r := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hpow : 1 ≤ 2 ^ R := Nat.one_le_two_pow
    have hle : 2 ^ R - 1 ≤ 2 ^ (R + 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ R)) 1
    have hico : ∑ k ∈ Finset.Ico (2 ^ R - 1) (2 ^ (R + 1) - 1), f (Nat.log 2 (k + 1)) =
        2 ^ R • f R := by
      have hlog : ∀ k ∈ Finset.Ico (2 ^ R - 1) (2 ^ (R + 1) - 1), Nat.log 2 (k + 1) = R := by
        intro k hk; rw [Finset.mem_Ico] at hk
        refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_ <;> omega
      rw [Finset.sum_congr rfl fun k hk ↦ congrArg f (hlog k hk), Finset.sum_const, Nat.card_Ico]
      congr 1; have : 2 ^ (R + 1) = 2 ^ R + 2 ^ R := by ring
      omega
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hle,
      Nat.Ico_zero_eq_range, ih, hico, Finset.sum_range_succ]

/-- The shifted dyadic schedule `k ↦ mseGamma (k + 1)` satisfies `IsRobbinsMonroStepSize`. -/
theorem isRobbinsMonroStepSize_mseGamma :
    IsRobbinsMonroStepSize (fun k ↦ mseGamma (k + 1)) := by
  rw [isRobbinsMonroStepSize_iff]
  refine ⟨fun k ↦ (mseGamma_pos (k + 1)).le, ?_, ?_⟩
  · intro hs
    obtain ⟨R, _hR⟩ := exists_nat_gt (∑' k, mseGamma (k + 1))
    have hblock : (R : ℝ) ≤ ∑ k ∈ Finset.range (2 ^ R - 1), mseGamma (k + 1) := by
      rw [show (fun k ↦ mseGamma (k + 1)) = fun k ↦ (25 / 36 : ℝ) ^ Nat.log 2 (k + 1) from
        funext fun k ↦ by simp, sum_range_dyadic_log]
      calc (R : ℝ) = ∑ _r ∈ Finset.range R, (1 : ℝ) := by simp
        _ ≤ ∑ r ∈ Finset.range R, 2 ^ r • (25 / 36 : ℝ) ^ r := Finset.sum_le_sum fun r _ ↦ by
            rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
            exact one_le_pow₀ (by norm_num)
    linarith [hs.sum_le_tsum (Finset.range (2 ^ R - 1)) fun k _ ↦ (mseGamma_pos (k + 1)).le]
  · have hgeo : Summable (fun r : ℕ ↦ (1250 / 1296 : ℝ) ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine summable_of_sum_range_le (c := ∑' r : ℕ, (1250 / 1296 : ℝ) ^ r)
      (fun _ ↦ sq_nonneg _) fun N ↦ ?_
    let R : ℕ := Nat.log 2 N + 1
    have hNR : N ≤ 2 ^ R - 1 := by
      have hlt : N < 2 ^ R := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
      omega
    have heq : (fun k ↦ mseGamma (k + 1) ^ 2) = fun k ↦ (625 / 1296 : ℝ) ^ Nat.log 2 (k + 1) := by
      ext k; simp only [mseGamma_succ]
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    calc ∑ k ∈ Finset.range N, mseGamma (k + 1) ^ 2
        ≤ ∑ k ∈ Finset.range (2 ^ R - 1), mseGamma (k + 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNR) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ r ∈ Finset.range R, (1250 / 1296 : ℝ) ^ r := by
          rw [heq, sum_range_dyadic_log]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      _ ≤ ∑' r : ℕ, (1250 / 1296 : ℝ) ^ r := hgeo.sum_le_tsum _ fun _ _ ↦ by positivity

/-! ### 2. Pre- and Post-Measurement Filtrations and Independence -/

/-- Pre-measurement filtration on `ℕ → α`: equals `⊥` at `0` and `Filtration.piLE (k - 1)` at
`k ≥ 1`. -/
@[expose] def preFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) where
  seq k := if k = 0 then ⊥ else Filtration.piLE (X := fun _ : ℕ ↦ α) (k - 1)
  mono' i j hij := by
    change (if i = 0 then ⊥ else _) ≤ (if j = 0 then ⊥ else _)
    split_ifs <;> first | exact le_rfl | exact bot_le | omega |
      exact (Filtration.piLE (X := fun _ : ℕ ↦ α)).mono (by omega)
  le' k := by
    change (if k = 0 then ⊥ else _) ≤ MeasurableSpace.pi
    split_ifs <;> [exact bot_le; exact (Filtration.piLE (X := fun _ : ℕ ↦ α)).le _]

/-- Evaluation formula for `preFiltration`. -/
theorem preFiltration_apply (α : Type*) [MeasurableSpace α] (k : ℕ) :
    preFiltration α k = if k = 0 then ⊥ else Filtration.piLE (X := fun _ : ℕ ↦ α) (k - 1) := by
  rfl

/-- At step `0`, `preFiltration α 0` equals `⊥`. -/
theorem preFiltration_zero (α : Type*) [MeasurableSpace α] : preFiltration α 0 = ⊥ := by
  rfl

/-- At step `k + 1`, `preFiltration α (k + 1)` equals `Filtration.piLE k`. -/
theorem preFiltration_succ (α : Type*) [MeasurableSpace α] (k : ℕ) :
    preFiltration α (k + 1) = Filtration.piLE (X := fun _ : ℕ ↦ α) k := by
  rfl

/-- `preFiltration α k` is contained in `Filtration.piLE k`. -/
theorem preFiltration_le_piLE (α : Type*) [MeasurableSpace α] (k : ℕ) :
    preFiltration α k ≤ Filtration.piLE (X := fun _ : ℕ ↦ α) k := by
  rw [preFiltration_apply]
  cases k with
  | zero => exact bot_le
  | succ m => exact (Filtration.piLE (X := fun _ : ℕ ↦ α)).mono (Nat.le_succ m)

/-- Characterization of `Filtration.piLE m` on `ℕ → α` as the supremum of coordinate comap
σ-algebras for `j ≤ m`. -/
theorem piLE_eq_iSup {α : Type*} [MeasurableSpace α] (m : ℕ) :
    (Filtration.piLE (X := fun _ : ℕ ↦ α) m) =
      ⨆ j ∈ Set.Iic m, MeasurableSpace.comap (fun ω : ℕ → α ↦ ω j) inferInstance := by
  change MeasurableSpace.pi.comap (Preorder.restrictLe m) = _
  have h1 : (MeasurableSpace.pi : MeasurableSpace (Set.Iic m → α)).comap (Preorder.restrictLe m) =
      ⨆ j : Set.Iic m, MeasurableSpace.comap (fun ω : ℕ → α ↦ ω j.1) inferInstance := by
    rw [← MeasurableSpace.comap_process_pi]; rfl
  rw [h1, iSup_subtype']

/-- Coordinate evaluation `ω ↦ ω k` is measurable with respect to `Filtration.piLE m` whenever
`k ≤ m`. -/
theorem measurable_eval_piLE {α : Type*} [MeasurableSpace α] {k m : ℕ} (hkm : k ≤ m) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) m] (fun ω : ℕ → α ↦ ω k) := by
  rw [piLE_eq_iSup]
  exact measurable_iff_comap_le.mpr
    (le_biSup (fun j ↦ MeasurableSpace.comap (fun ω : ℕ → α ↦ ω j) inferInstance) hkm)

/-- Post-measurement filtration on `ℕ → StepSample`: extends `preFiltration StepSample k` by the
step-`k` geometric index and disturbance sign `((ω k).1, (ω k).2.1)`. -/
@[expose] def postMeasFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → StepSample)) where
  seq k := preFiltration StepSample k ⊔
    MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ((ω k).1, (ω k).2.1)) inferInstance
  mono' i j hij := sup_le (((preFiltration StepSample).mono hij).trans le_sup_left) <| by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_sup_right
    · have hm : Measurable[preFiltration StepSample j]
          (fun ω : ℕ → StepSample ↦ ((ω i).1, (ω i).2.1)) := by
        rw [preFiltration_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
        exact (measurable_of_countable (fun p : StepSample ↦ (p.1, p.2.1))).comp
          (measurable_eval_piLE (by omega))
      exact (measurable_iff_comap_le.mp hm).trans le_sup_left
  le' k := sup_le ((preFiltration StepSample).le k) (measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : StepSample ↦ (p.1, p.2.1))).comp (measurable_pi_apply k)))

/-- Evaluation formula for `postMeasFiltration`. -/
theorem postMeasFiltration_apply (k : ℕ) :
    postMeasFiltration k =
      preFiltration StepSample k ⊔
        MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ((ω k).1, (ω k).2.1)) inferInstance := by
  rfl

/-- `preFiltration StepSample k` is contained in `postMeasFiltration k`. -/
theorem preFiltration_le_postMeasFiltration (k : ℕ) :
    preFiltration StepSample k ≤ postMeasFiltration k := by
  rw [postMeasFiltration_apply]
  exact le_sup_left

/-- Step-`k` sample `ω k` is independent of the pre-measurement σ-algebra
`preFiltration StepSample k`. -/
theorem indep_eval_preFiltration (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ω k) inferInstance)
      (preFiltration StepSample k) (Measure.infinitePi (fun _ ↦ stepMeasure)) := by
  have := isProbabilityMeasure_stepMeasure
  rw [preFiltration_apply]
  cases k with
  | zero => exact indep_bot_right _
  | succ m =>
    have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ stepMeasure) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
    have hdisj : Disjoint ({m + 1} : Set ℕ) (Set.Iic m) := by
      simp only [Set.disjoint_singleton_left, Set.mem_Iic]; omega
    have hsup := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind hdisj
    rwa [iSup_singleton, ← piLE_eq_iSup] at hsup

/-- Conditional expectation of `ω ↦ g (ω k)` given `preFiltration StepSample k` equals its
unconditional expectation under `stepMeasure`. -/
theorem condExp_eval_preFiltration_ae_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : StepSample → E} (hg : StronglyMeasurable g) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ stepMeasure))[fun ω ↦ g (ω k) | preFiltration StepSample k]
      =ᵐ[Measure.infinitePi (fun _ ↦ stepMeasure)] fun _ ↦ ∫ x, g x ∂stepMeasure := by
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le ((preFiltration StepSample).le k)
    (hg.comp_measurable (measurable_iff_comap_le.mpr le_rfl)) (indep_eval_preFiltration k)
  have hint : ∫ ω, g (ω k) ∂μ = ∫ x, g x ∂stepMeasure := by
    rw [← integral_map (measurable_pi_apply k).aemeasurable ((Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ stepMeasure) k).symm ▸ hg.aestronglyMeasurable),
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) k]
  exact hcond.trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

/-- Within step `k`, `((ω k).1, (ω k).2.1)` and `(ω k).2.2` are independent under the infinite
product measure of `stepMeasure`. -/
theorem indep_snd_snd_stepMeasure (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ ((ω k).1, (ω k).2.1)) inferInstance)
      (MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ (ω k).2.2) inferInstance)
      (Measure.infinitePi (fun _ ↦ stepMeasure)) := by
  have := isProbabilityMeasure_geomMeasure
  have := isProbabilityMeasure_fairCoinMeasure
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  rw [Indep_iff]; rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
  have hmap : ∀ (s : Set StepSample), MeasurableSet s → μ ((fun ω ↦ ω k) ⁻¹' s) = stepMeasure s :=
    fun s hs ↦ by rw [← Measure.map_apply (measurable_pi_apply k) hs,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure) k]
  have hm12 : MeasurableSet {p : StepSample | (p.1, p.2.1) ∈ s₁ ∧ p.2.2 ∈ s₂} :=
    (measurable_of_countable (fun p : StepSample ↦ ((p.1, p.2.1), p.2.2))) (hs₁.prod hs₂)
  have hm1 : MeasurableSet {p : StepSample | (p.1, p.2.1) ∈ s₁} :=
    (measurable_of_countable (fun p : StepSample ↦ (p.1, p.2.1))) hs₁
  have hm2 : MeasurableSet {p : StepSample | p.2.2 ∈ s₂} :=
    (measurable_of_countable (fun p : StepSample ↦ p.2.2)) hs₂
  change μ ((fun ω ↦ ω k) ⁻¹' {p : StepSample | (p.1, p.2.1) ∈ s₁ ∧ p.2.2 ∈ s₂}) =
    μ ((fun ω ↦ ω k) ⁻¹' {p : StepSample | (p.1, p.2.1) ∈ s₁}) *
      μ ((fun ω ↦ ω k) ⁻¹' {p : StepSample | p.2.2 ∈ s₂})
  rw [hmap _ hm12, hmap _ hm1, hmap _ hm2, stepMeasure, Measure.prod_apply hm12,
    Measure.prod_apply hm1, Measure.prod_apply hm2]
  have hrow12 : ∀ j : ℕ, (fairCoinMeasure.prod fairCoinMeasure)
      (Prod.mk j ⁻¹' {p : StepSample | (p.1, p.2.1) ∈ s₁ ∧ p.2.2 ∈ s₂}) =
      fairCoinMeasure {b : Bool | (j, b) ∈ s₁} * fairCoinMeasure s₂ := fun j ↦
    Measure.prod_prod {b : Bool | (j, b) ∈ s₁} s₂
  have hrow1 : ∀ j : ℕ, (fairCoinMeasure.prod fairCoinMeasure)
      (Prod.mk j ⁻¹' {p : StepSample | (p.1, p.2.1) ∈ s₁}) =
      fairCoinMeasure {b : Bool | (j, b) ∈ s₁} := fun j ↦ by
    rw [show Prod.mk j ⁻¹' {p : StepSample | (p.1, p.2.1) ∈ s₁} =
      {b : Bool | (j, b) ∈ s₁} ×ˢ Set.univ by ext ⟨_, _⟩; simp, Measure.prod_prod, measure_univ,
      mul_one]
  have hrow2 : ∀ j : ℕ, (fairCoinMeasure.prod fairCoinMeasure)
      (Prod.mk j ⁻¹' {p : StepSample | p.2.2 ∈ s₂}) = fairCoinMeasure s₂ := fun j ↦ by
    rw [show Prod.mk j ⁻¹' {p : StepSample | p.2.2 ∈ s₂} = Set.univ ×ˢ s₂ by ext ⟨_, _⟩; simp,
      Measure.prod_prod, measure_univ, one_mul]
  simp_rw [hrow12, hrow1, hrow2]
  rw [lintegral_mul_const _ (measurable_of_countable _), lintegral_const, measure_univ, mul_one]

/-- The sensitivity sign `(ω k).2.2` is independent of the post-measurement σ-algebra
`postMeasFiltration k`. -/
theorem indep_snd_snd_postMeasFiltration (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ℕ → StepSample ↦ (ω k).2.2) inferInstance)
      (postMeasFiltration k) (Measure.infinitePi (fun _ ↦ stepMeasure)) := by
  have := isProbabilityMeasure_stepMeasure
  let μ : Measure (ℕ → StepSample) := Measure.infinitePi (fun _ ↦ stepMeasure)
  let mk : MeasurableSpace (ℕ → StepSample) := MeasurableSpace.comap (fun ω ↦ ω k) inferInstance
  let mA : MeasurableSpace (ℕ → StepSample) :=
    MeasurableSpace.comap (fun ω ↦ ((ω k).1, (ω k).2.1)) inferInstance
  let mB : MeasurableSpace (ℕ → StepSample) :=
    MeasurableSpace.comap (fun ω ↦ (ω k).2.2) inferInstance
  let P : Set (Set (ℕ → StepSample)) :=
    {t | ∃ S A, MeasurableSet[preFiltration StepSample k] S ∧ MeasurableSet[mA] A ∧ t = S ∩ A}
  have hmA_le : mA ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : StepSample ↦ (p.1, p.2.1))).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hmB_le : mB ≤ mk := measurable_iff_comap_le.mp
    ((measurable_of_countable (fun p : StepSample ↦ p.2.2)).comp
      (measurable_iff_comap_le.mpr le_rfl))
  have hpi : IsPiSystem P := by
    rintro _ ⟨S₁, A₁, hS₁, hA₁, rfl⟩ _ ⟨S₂, A₂, hS₂, hA₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, A₁ ∩ A₂, hS₁.inter hS₂, hA₁.inter hA₂,
      by ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen : postMeasFiltration k = MeasurableSpace.generateFrom P := by
    rw [postMeasFiltration_apply]
    refine le_antisymm (sup_le (fun S hS ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨S, Set.univ, hS, .univ, (Set.inter_univ S).symm⟩)
      (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, A, .univ, hA, (Set.univ_inter A).symm⟩))
      (MeasurableSpace.generateFrom_le ?_)
    rintro _ ⟨S, A, hS, hA, rfl⟩
    exact ((@le_sup_left (MeasurableSpace (ℕ → StepSample)) _ _ _) S hS).inter
      ((@le_sup_right (MeasurableSpace (ℕ → StepSample)) _ _ _) A hA)
  have hind_sets : IndepSets {B | MeasurableSet[mB] B} P μ := by
    rw [IndepSets_iff]; rintro B _ hB ⟨S, A, hS, hA, rfl⟩
    have hAB_mk : MeasurableSet[mk] (A ∩ B) := (hmA_le _ hA).inter (hmB_le _ hB)
    have h1 : μ (B ∩ (S ∩ A)) = μ S * μ (A ∩ B) := by
      rw [show B ∩ (S ∩ A) = (A ∩ B) ∩ S by ext ω; simp [and_comm, and_left_comm],
        (Indep_iff _ _ μ).mp (indep_eval_preFiltration k) (A ∩ B) S hAB_mk hS, mul_comm]
    have h2 : μ (A ∩ B) = μ A * μ B := (Indep_iff _ _ μ).mp (indep_snd_snd_stepMeasure k) A B hA hB
    have h3 : μ (S ∩ A) = μ S * μ A := by
      rw [Set.inter_comm, (Indep_iff _ _ μ).mp (indep_eval_preFiltration k) A S (hmA_le _ hA) hS,
        mul_comm]
    rw [h1, h2, h3]; ring
  exact IndepSets.indep (measurable_iff_comap_le.mp
      ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply k)))
    (postMeasFiltration.le k) (@MeasurableSpace.isPiSystem_measurableSet (ℕ → StepSample) mB) hpi
    (@MeasurableSpace.generateFrom_measurableSet (ℕ → StepSample) mB).symm hgen hind_sets

end Papers.arxiv_2303_08164

end
