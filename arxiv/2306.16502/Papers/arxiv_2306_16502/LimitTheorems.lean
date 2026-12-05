module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16502.Ergodicity
public import PaperLib.Probability.MarkovChain.WeightedCLT
public import PaperLib.Probability.MarkovChain.HarrisErgodic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Law of Large Numbers, Central Limit Theorem, Non-Vacuity, and `L¹ \ L²` Clarifying Counterexample

Pathwise Strong Law of Large Numbers (`cor:LLN`) for arbitrary `π`-integrable observables from any
initial probability measure `μ₀`, Markov Chain Central Limit Theorem with asymptotic variance limit
identity (`thm:CLT`, `thm:app-Limits`) for linear-growth observables, joint standing-hypothesis
non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`, and a clarifying `L¹ \ L²` counterexample for a
statement discrepancy in `Appendix/App-minor.tex:224` (`π(|φ|) < ∞` vs. linear growth / `L²(π)`),
all formalized under standard Lean axioms.

## Main declarations

- **Law of Large Numbers & Main Result**: `cor_LLN_sgda`, `cor_LLN_seg`, `cor_LLN`, `cor_LLN_dirac`,
  `thm_main_result`.
- **Central Limit Theorem & combined limits**: `inv_sqrt_natCast_eq_rpow`, `thm_CLT_sgda`,
  `thm_CLT_seg`, `thm_CLT`, `thm_app_Limits`.
- **Canonical 1D Gaussian witness & clarifying counterexample**: `realToEuclidOne`,
  `exists_joint_nonvacuity_witness`, `erratum_clt_L1_not_L2`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Body/Results.tex`: `\label{cor:LLN}`, and `inftheorem*` Main Result
  (`Body/Results.tex:4-6`, using `\label{asm:uniformbound}` from `Body/Results.tex:22-26`).
- `Appendix/App-minor.tex`: `\label{thm:app-Limits}`.

## Formalization Notes

1. In `Appendix/App-minor.tex:224`, the restated CLT hypothesis writes
   only `π(|φ|) < ∞` instead of the linear-growth (or `L²(π)`) condition of `\label{thm:CLT}`
   (`Body/Results.tex:109`) (a statement discrepancy). On the 1D Gaussian SGDA chain (`V = id`,
   `γ = 1 / 2`, standard normal noise), the unique stationary law is `N(0, 1 / 3)`, and
   `φ(x) = exp(x₀ ^ 2)` satisfies `Integrable φ π` while `¬ Integrable (fun x ↦ (φ x) ^ 2) π`
   and `¬ Integrable (fun ω ↦ (cesaroSumIcc (φ - π(φ)) ω 1) ^ 2) (markovChainLaw π κ)`;
   `erratum_clt_L1_not_L2` provides a clarifying counterexample.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology MeasureTheory ProbabilityTheory

/-! ### 1. Law of Large Numbers (`cor:LLN`) -/

section LawOfLargeNumbers

variable {d : ℕ}

private lemma cesaroSumIcc_eq_sum_range_succ (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    cesaroSumIcc φ ω T = ∑ n ∈ Finset.range T, φ (ω (n + 1)) := by
  rw [cesaroSumIcc_apply]
  exact (Finset.sum_bij (fun n _ ↦ n + 1)
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos n, Finset.mem_range.mp hn⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega),
      by have := Finset.mem_Icc.mp ht; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma cesaroMean_eq_cesaroMeanIcc_add (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    cesaroMean φ ω T = cesaroMeanIcc φ ω T + (T : ℝ)⁻¹ * φ (ω 0) := by
  rw [cesaroMean_apply, cesaroMeanIcc_apply, cesaroSum_apply, Finset.sum_range_succ',
    cesaroSumIcc_eq_sum_range_succ, mul_add]

private lemma ae_tendsto_cesaro_of_harris
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {π : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure π]
    (hharris : Kernel.IsHarrisRecurrent κ π) (hπ : κ.Invariant π)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Integrable φ π)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] :
    (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
      Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
    (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
      Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) := by
  have hIcc : ∀ᵐ ω ∂(markovChainLaw μ₀ κ),
      Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π)) :=
    (hharris.ae_tendsto_cesaro_succ hπ hφ μ₀).mono fun ω hω ↦
      hω.congr fun T ↦ by rw [cesaroMeanIcc_apply, cesaroSumIcc_eq_sum_range_succ]
  refine ⟨hIcc, hIcc.mono fun ω hω ↦ ?_⟩
  have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * φ (ω 0)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (φ (ω 0))
  simpa only [add_zero] using
    (hω.add h0).congr fun T ↦ (cesaroMean_eq_cesaroMeanIcc_add φ ω T).symm

/-- **Strong Law of Large Numbers for SGDA** (`cor:LLN`): for the unique invariant probability
measure `π`, any `π`-integrable observable `φ`, and any initial probability measure `μ₀`, both
`cesaroMeanIcc φ ω T` and `cesaroMean φ ω T` converge almost surely to `∫ x, φ x ∂π`. -/
theorem cor_LLN_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2) :
    ∃ (_ : IsMarkovKernel (sgdaKernel V gamma νU)) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ (sgdaKernel V gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
        ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
          (∀ᵐ ω ∂(markovChainLaw μ₀ (sgdaKernel V gamma νU)),
            Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
          (∀ᵐ ω ∂(markovChainLaw μ₀ (sgdaKernel V gamma νU)),
            Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) := by
  let ⟨hmk, _, _, _, _, π, hp, hi, hu, _, _, _, hharris, _⟩ :=
    lem_properties_sgda hV hwqsm hlg hνU hdecomp hgp hgl
  have : IsMarkovKernel (sgdaKernel V gamma νU) := hmk
  exact ⟨hmk, π, hp, hi, hu, fun φ hφ μ₀ _ ↦
    ae_tendsto_cesaro_of_harris hharris hi φ hφ μ₀⟩

/-- **Strong Law of Large Numbers for SEG** (`cor:LLN`): for the unique invariant probability
measure `π`, any `π`-integrable observable `φ`, and any initial probability measure `μ₀`, both
`cesaroMeanIcc φ ω T` and `cesaroMean φ ω T` converge almost surely to `∫ x, φ x ∂π`. -/
theorem cor_LLN_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hgp : 0 < gamma)
    (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ (_ : IsMarkovKernel (segKernel V alpha gamma νU)) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ (segKernel V alpha gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
        ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
          (∀ᵐ ω ∂(markovChainLaw μ₀ (segKernel V alpha gamma νU)),
            Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
          (∀ᵐ ω ∂(markovChainLaw μ₀ (segKernel V alpha gamma νU)),
            Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) := by
  let ⟨hmk, _, _, _, _, π, hp, hi, hu, _, _, _, hharris, _⟩ :=
    lem_properties_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl
  have : IsMarkovKernel (segKernel V alpha gamma νU) := hmk
  exact ⟨hmk, π, hp, hi, hu, fun φ hφ μ₀ _ ↦
    ae_tendsto_cesaro_of_harris hharris hi φ hφ μ₀⟩

/-- **Unified Strong Law of Large Numbers** (`cor:LLN`) for both SGDA and SEG from any initial
probability measure `μ₀`. -/
theorem cor_LLN
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
        ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
          (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
            Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
          (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
            Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) := by
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, rfl⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, rfl⟩
  · exact cor_LLN_sgda hV hwqsm hlg hνU hdecomp hgp hgl
  · exact cor_LLN_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl

/-- Point-initialization (`Measure.dirac x₀`) specialization of `cor_LLN`. -/
theorem cor_LLN_dirac
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
        ∀ (x₀ : EuclideanSpace ℝ (Fin d)),
          (∀ᵐ ω ∂(markovChainLaw (Measure.dirac x₀) κ),
            Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
          (∀ᵐ ω ∂(markovChainLaw (Measure.dirac x₀) κ),
            Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) := by
  obtain ⟨hκ, π, hp, hi, hu, hlln⟩ := cor_LLN hwqsm hνU hdecomp halg
  exact ⟨hκ, π, hp, hi, hu, fun φ hφ x₀ ↦ hlln φ hφ (Measure.dirac x₀)⟩

end LawOfLargeNumbers

/-! ### 2. Central Limit Theorem (`thm:CLT`) and Combined Limit Theorems (`thm:app-Limits`) -/

section CentralLimitTheorem

variable {d : ℕ}

/-- Equivalence of the CLT normalizations `(Real.sqrt n)⁻¹` and `(n : ℝ) ^ (-(1 / 2 : ℝ))` for
every `n : ℕ`. -/
theorem inv_sqrt_natCast_eq_rpow (n : ℕ) :
    (Real.sqrt n)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]

private lemma clt_of_sqrt_energy_weightedTVDist
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {xStar : EuclideanSpace ℝ (Fin d)} {π : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hEπ : Integrable (lyapunovEnergy xStar) π)
    (hWpow : ∀ x₀ n, Integrable (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y)) ((κ ^ n) x₀))
    {M ρ : ℝ} (hM : 0 < M) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hgeom : ∀ x n, weightedTVDist (fun y ↦ 1 + Real.sqrt (lyapunovEnergy xStar y))
      ((κ ^ n) x) π ≤ M * (1 + Real.sqrt (lyapunovEnergy xStar x)) * ρ ^ n)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {Lφ : ℝ} (hφ : Measurable φ) (hLφ : 0 < Lφ)
    (hbound : ∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2 ∂(markovChainLaw π κ))
      atTop (𝓝 (κ.weightedAsymptoticVariance π φ)) ∧
    ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
      TendstoInDistribution
        (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
          (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
        atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ κ)
        (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π φ))) := by
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.sqrt (lyapunovEnergy xStar y)
  have hW_meas : Measurable W := (measurable_lyapunovEnergy xStar).sqrt
  have hW0 : ∀ y, 0 ≤ W y := fun _ ↦ Real.sqrt_nonneg _
  have hW2 : Integrable (fun y ↦ W y ^ 2) π :=
    hEπ.congr (Filter.Eventually.of_forall fun y ↦
      (Real.sq_sqrt (lyapunovEnergy_pos xStar y).le).symm)
  have hWk : ∀ n x₀, Integrable W ((κ ^ n) x₀) := fun n x₀ ↦
    ((hWpow x₀ n).sub (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply, W]; ring)
  let S : ℝ := Lφ * Real.sqrt 2 * (1 + ‖xStar‖)
  have hS : 0 ≤ S := by positivity
  have hφ_bdd : ∀ x, |φ x| ≤ S * (1 + W x) :=
    linearGrowth_le_sqrt_lyapunovEnergy xStar hLφ.le hbound
  refine ⟨?_, fun μ₀ _ ↦ ?_⟩
  · simpa only [cesaroSumIcc_apply] using
      Kernel.tendsto_inv_mul_integral_sq_of_weightedTVDist hπ hW_meas hW0 hW2 hWk hρ.1.le hρ.2
        hM.le hgeom hφ hS hφ_bdd
  · have hZ : HasLaw (id : ℝ → ℝ)
        (gaussianReal 0 ⟨κ.weightedAsymptoticVariance π φ,
          κ.weightedAsymptoticVariance_nonneg π φ⟩)
        (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π φ))) :=
      ⟨aemeasurable_id, by
        rw [Measure.map_id]
        exact congrArg (gaussianReal 0)
          (NNReal.eq (Real.coe_toNNReal _ (κ.weightedAsymptoticVariance_nonneg π φ)))⟩
    have hclt := Kernel.tendstoInDistribution_Icc_of_weightedTVDist (μ₀ := μ₀) hπ hW_meas hW0 hW2
      hWk hρ.1.le hρ.2 hM.le hgeom hφ hS hφ_bdd hZ
    refine hclt.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [Real.sqrt_inv, cesaroSumIcc_apply]

/-- **Markov Chain Central Limit Theorem for SGDA** (`thm:CLT`): for the unique invariant
probability measure `π`, any measurable linear-growth observable `φ`, and any initial probability
measure `μ₀`, the normalized stationary second moment converges to
`σ² := (sgdaKernel V gamma νU).weightedAsymptoticVariance π φ` and
`(Real.sqrt n)⁻¹ * cesaroSumIcc (φ - ∫ φ dπ) ω n` converges in distribution to `N(0, σ²)`. -/
theorem thm_CLT_sgda
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam L sigma gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hV : Measurable V) (hwqsm : IsWQSM V xStar mu lam) (hlg : HasLinearGrowth V L)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (hgp : 0 < gamma) (hgl : gamma < mu / L ^ 2) :
    ∃ (_ : IsMarkovKernel (sgdaKernel V gamma νU)) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ (sgdaKernel V gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V gamma νU).Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
        Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
              ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2
                ∂(markovChainLaw π (sgdaKernel V gamma νU)))
            atTop (𝓝 ((sgdaKernel V gamma νU).weightedAsymptoticVariance π φ)) ∧
          ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
            TendstoInDistribution
              (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
                (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
              atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ (sgdaKernel V gamma νU))
              (gaussianReal 0
                (Real.toNNReal ((sgdaKernel V gamma νU).weightedAsymptoticVariance π φ))) := by
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  obtain ⟨π, hp, hi, hu, hEπ, _, M, hM, ρ, hρ, hgeom⟩ :=
    sgdaKernel_sqrt_energy_weightedTVDist hV hwqsm hlg hνU hdecomp hgp hgl
  exact ⟨inferInstance, π, hp, hi, hu, fun φ Lφ hφ hLφ hbound ↦
    clt_of_sqrt_energy_weightedTVDist hi hEπ
      (fun x₀ n ↦ (sgdaKernel_pow_integrable_sqrt_energy hV hwqsm hlg hνU hgp hgl x₀ n).2)
      hM hρ hgeom hφ hLφ hbound⟩

/-- **Markov Chain Central Limit Theorem for SEG** (`thm:CLT`): for the unique invariant
probability measure `π`, any measurable linear-growth observable `φ`, and any initial probability
measure `μ₀`, the normalized stationary second moment converges to
`σ² := (segKernel V alpha gamma νU).weightedAsymptoticVariance π φ` and
`(Real.sqrt n)⁻¹ * cesaroSumIcc (φ - ∫ φ dπ) ω n` converges in distribution to `N(0, σ²)`. -/
theorem thm_CLT_seg
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu lam ell sigma alpha gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hgp : 0 < gamma)
    (hgl : gamma < 1 / (2 * mu + Real.sqrt 3 * ell)) :
    ∃ (_ : IsMarkovKernel (segKernel V alpha gamma νU)) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ (segKernel V alpha gamma νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (segKernel V alpha gamma νU).Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
        Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
              ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2
                ∂(markovChainLaw π (segKernel V alpha gamma νU)))
            atTop (𝓝 ((segKernel V alpha gamma νU).weightedAsymptoticVariance π φ)) ∧
          ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
            TendstoInDistribution
              (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
                (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
              atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ (segKernel V alpha gamma νU))
              (gaussianReal 0
                (Real.toNNReal ((segKernel V alpha gamma νU).weightedAsymptoticVariance π φ))) := by
  have : IsMarkovKernel νU := hdecomp.isMarkovKernel
  obtain ⟨π, hp, hi, hu, hEπ, _, M, hM, ρ, hρ, hgeom⟩ :=
    segKernel_sqrt_energy_weightedTVDist hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl
  exact ⟨inferInstance, π, hp, hi, hu, fun φ Lφ hφ hLφ hbound ↦
    clt_of_sqrt_energy_weightedTVDist hi hEπ
      (fun x₀ n ↦ (segKernel_pow_integrable_sqrt_energy hwqsm hlip hνU ha0 ha1 hgp hgl x₀ n).2)
      hM hρ hgeom hφ hLφ hbound⟩

/-- **Unified Markov Chain Central Limit Theorem** (`thm:CLT`) for both SGDA and SEG from any
initial probability measure `μ₀`. -/
theorem thm_CLT
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
        Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
              ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2 ∂(markovChainLaw π κ))
            atTop (𝓝 (κ.weightedAsymptoticVariance π φ)) ∧
          ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
            TendstoInDistribution
              (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
                (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
              atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ κ)
              (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π φ))) := by
  rcases halg with ⟨L, gamma, hV, hlg, hgp, hgl, rfl⟩ |
      ⟨ell, alpha, gamma, hlip, ha0, ha1, hgp, hgl, rfl⟩
  · exact thm_CLT_sgda hV hwqsm hlg hνU hdecomp hgp hgl
  · exact thm_CLT_seg hwqsm hlip hνU hdecomp ha0 ha1 hgp hgl

/-- **Combined Limit Theorems** (`thm:app-Limits`): for both SGDA and SEG, the unique invariant
probability measure `π` simultaneously satisfies the Strong Law of Large Numbers for every
`π`-integrable observable and the Central Limit Theorem (with asymptotic variance limit identity)
for every measurable linear-growth observable, from any initial probability measure `μ₀`. -/
theorem thm_app_Limits
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ) (π : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
        ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
          (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
            Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
          (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
            Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π)))) ∧
      (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
        Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
          Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
              ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2 ∂(markovChainLaw π κ))
            atTop (𝓝 (κ.weightedAsymptoticVariance π φ)) ∧
          ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
            TendstoInDistribution
              (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
                (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
              atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ κ)
              (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π φ)))) := by
  obtain ⟨hκ, π, hp, hi, hu, hlln⟩ := cor_LLN hwqsm hνU hdecomp halg
  obtain ⟨_, π', hp', hi', _, hclt⟩ := thm_CLT hwqsm hνU hdecomp halg
  have hpi : π' = π := hu π' hp' hi'
  rw [hpi] at hclt
  exact ⟨hκ, π, hp, hi, hu, hlln, hclt⟩

/-- **Main Result overview** (`inftheorem*`, `Body/Results.tex:4-6`; using `asm:uniformbound` as
introduced at `Body/Results.tex:22-26`): under the standing assumptions, both SGDA and SEG with
constant step-size are `volume`-irreducible, strongly aperiodic, positive Harris recurrent Markov
chains with a unique stationary distribution `π`, converge to `π` in total variation from every
initial point, and satisfy both the Strong Law of Large Numbers and the Central Limit Theorem. -/
theorem thm_main_result
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    {mu lam sigma : ℝ} {νU κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (hwqsm : IsWQSM V xStar mu lam) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (hdecomp : HasDecomposedUniformBoundedDensity νU)
    (halg :
      (∃ L gamma : ℝ, Measurable V ∧ HasLinearGrowth V L ∧
        0 < gamma ∧ gamma < mu / L ^ 2 ∧ κ = sgdaKernel V gamma νU) ∨
      (∃ ell alpha gamma : ℝ, IsLipschitzOp V ell ∧ 0 < alpha ∧ alpha < 1 ∧
        0 < gamma ∧ gamma < 1 / (2 * mu + Real.sqrt 3 * ell) ∧ κ = segKernel V alpha gamma νU)) :
    ∃ (_ : IsMarkovKernel κ),
      IsPhiIrreducible κ volume ∧ IsStronglyAperiodic κ ∧
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure π ∧ κ.Invariant π ∧
        (∀ π', IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
        IsChainHarrisRecurrent κ π ∧ IsChainPositiveRecurrent κ π ∧
        IsChainHarrisRecurrent κ volume ∧ IsChainPositiveRecurrent κ volume ∧
        Integrable (fun x ↦ ‖x‖ ^ 2) π ∧ Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
        (∃ ρ_tv ∈ Set.Ioo (0 : ℝ) 1, ∃ R_tv > 0, ∀ x₀ t,
          tvDist ((κ ^ t) x₀) π ≤ R_tv * (1 + Real.sqrt (lyapunovEnergy xStar x₀)) * ρ_tv ^ t) ∧
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), Integrable φ π →
          ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
            (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
              Tendsto (fun T : ℕ ↦ cesaroMeanIcc φ ω T) atTop (𝓝 (∫ x, φ x ∂π))) ∧
            (∀ᵐ ω ∂(markovChainLaw μ₀ κ),
              Tendsto (fun T : ℕ ↦ cesaroMean φ ω T) atTop (𝓝 (∫ x, φ x ∂π)))) ∧
        (∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ) (Lφ : ℝ),
          Measurable φ → 0 < Lφ → (∀ x, |φ x| ≤ Lφ * (1 + ‖x‖)) →
            Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
                ∫ ω, (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n) ^ 2 ∂(markovChainLaw π κ))
              atTop (𝓝 (κ.weightedAsymptoticVariance π φ)) ∧
            ∀ (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀],
              TendstoInDistribution
                (fun (n : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦
                  (Real.sqrt n)⁻¹ * cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω n)
                atTop (id : ℝ → ℝ) (fun _ ↦ markovChainLaw μ₀ κ)
                (gaussianReal 0 (Real.toNNReal (κ.weightedAsymptoticVariance π φ)))) := by
  let ⟨hmk, hirr, hsa, π, hp, hi, hu, hch, hcp, hchv, hcpv⟩ :=
    lem_properties hwqsm hνU hdecomp halg
  obtain ⟨π₁, hp₁, hi₁, _, hnorm2, hdiff, _, htv, _⟩ := thm_close hwqsm hνU hdecomp halg
  obtain ⟨_, π₂, hp₂, hi₂, _, hlln, hclt⟩ := thm_app_Limits hwqsm hνU hdecomp halg
  rw [hu π₁ hp₁ hi₁] at hnorm2 hdiff htv
  rw [hu π₂ hp₂ hi₂] at hlln hclt
  exact ⟨hmk, hirr, hsa, π, hp, hi, hu, hch, hcp, hchv, hcpv, hnorm2, hdiff, htv, hlln, hclt⟩

end CentralLimitTheorem

/-! ### 3. Canonical 1D Gaussian Model & Joint Standing-Hypothesis Non-Vacuity Witness -/

section GaussianWitness

/-- Canonical linear isometry equivalence identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def realToEuclidOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 fun _ ↦ t
  invFun x := x 0
  map_add' _ _ := by ext i; fin_cases i; rfl
  map_smul' _ _ := by ext i; fin_cases i; rfl
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem realToEuclidOne_apply (t : ℝ) (i : Fin 1) :
    realToEuclidOne t i = t := rfl

@[simp, grind =]
theorem realToEuclidOne_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToEuclidOne.symm x = x 0 := rfl

private lemma norm_euclidOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simpa only [realToEuclidOne_symm_apply, Real.norm_eq_abs] using
    (realToEuclidOne.symm.norm_map x).symm

private lemma integral_pow_four_gaussianReal_std :
    ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h0 : ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) =
      iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [h0, mgf_fun_id_gaussianReal]
  have hf_eq : (fun t : ℝ ↦ Real.exp (0 * t + (1 : ℝ≥0) * t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (t ^ 2 / 2) := by ext t; simp
  rw [hf_eq]
  have hd_exp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 / 2))
      (t * Real.exp (t ^ 2 / 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      have := ((hasDerivAt_pow 2 t).div_const (2 : ℝ))
      simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
    simpa [mul_comm] using h1.exp
  have hd1 : deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) = fun t ↦ t * Real.exp (t ^ 2 / 2) :=
    funext fun t ↦ (hd_exp t).deriv
  have hd2 : deriv (fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := funext fun t ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ s * Real.exp (s ^ 2 / 2))
        (1 * Real.exp (t ^ 2 / 2) + t * (t * Real.exp (t ^ 2 / 2))) t :=
      (hasDerivAt_id' t).mul (hd_exp t)
    rw [h.deriv]; ring
  have hd3 : deriv (fun t : ℝ ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := funext fun t ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * Real.exp (s ^ 2 / 2))
        ((0 + (2 : ℕ) * t ^ (2 - 1)) * Real.exp (t ^ 2 / 2) +
          (1 + t ^ 2) * (t * Real.exp (t ^ 2 / 2))) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).mul (hd_exp t)
    rw [h.deriv]; norm_num; ring
  have hd4 : deriv (fun t : ℝ ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := funext fun t ↦ by
    have h : HasDerivAt (fun s : ℝ ↦ (3 * s + s ^ 3) * Real.exp (s ^ 2 / 2))
        ((3 * 1 + (3 : ℕ) * t ^ (3 - 1)) * Real.exp (t ^ 2 / 2) +
          (3 * t + t ^ 3) * (t * Real.exp (t ^ 2 / 2))) t :=
      (((hasDerivAt_id' t).const_mul (3 : ℝ)).add (hasDerivAt_pow 3 t)).mul (hd_exp t)
    rw [h.deriv]; norm_num; ring
  have hiter : ∀ f : ℝ → ℝ, iteratedDeriv 4 f 0 = deriv (deriv (deriv (deriv f))) 0 := fun f ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
      show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hiter, hd1, hd2, hd3, hd4]
  norm_num

private lemma gaussianReal_map_realToEuclidOne_eq_withDensity :
    (gaussianReal 0 1).map realToEuclidOne =
      volume.withDensity (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal (gaussianPDFReal 0 1 (z 0))) := by
  have hme := realToEuclidOne.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmp : MeasurePreserving realToEuclidOne volume volume :=
    realToEuclidOne.measurePreserving
  ext s hs
  rw [Measure.map_apply realToEuclidOne.continuous.measurable hs,
    gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs.preimage
      realToEuclidOne.continuous.measurable), withDensity_apply _ hs]
  have hcomp := hmp.setLIntegral_comp_preimage_emb hme
    (fun z : EuclideanSpace ℝ (Fin 1) ↦ ENNReal.ofReal (gaussianPDFReal 0 1 (z 0))) s
  simpa only [Function.comp_def, realToEuclidOne_apply, gaussianPDF_def] using hcomp

private lemma stdGaussianOne_isZeroMeanBoundedVarNoise :
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
    IsZeroMeanBoundedVarNoise νU 1 := by
  intro νU
  have hmeas : Measurable (realToEuclidOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    realToEuclidOne.continuous.measurable
  have h1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint_sq : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa only [sub_zero, NNReal.coe_one] using hv
  refine isZeroMeanBoundedVarNoise_iff.mpr ⟨inferInstance, one_pos, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [Kernel.const_apply]
    refine ⟨(integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).mpr
      (realToEuclidOne.toContinuousLinearMap.integrable_comp h1), ?_⟩
    change ∫ u, id u ∂((gaussianReal 0 1).map realToEuclidOne) = 0
    rw [integral_map hmeas.aemeasurable aestronglyMeasurable_id]
    change ∫ t, realToEuclidOne.toContinuousLinearMap t ∂(gaussianReal 0 1) = 0
    have h1' : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := h1
    rw [realToEuclidOne.toContinuousLinearMap.integral_comp_comm h1', integral_id_gaussianReal,
      map_zero]
  · rw [Kernel.const_apply]
    have hsq_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ ^ 2) :=
      continuous_norm.pow 2
    have hnorm_eq : (fun t : ℝ ↦ ‖realToEuclidOne t‖ ^ 2) = fun t ↦ t ^ 2 := funext fun t ↦ by
      rw [realToEuclidOne.norm_map, Real.norm_eq_abs, sq_abs]
    refine ⟨(integrable_map_measure hsq_cont.aestronglyMeasurable hmeas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hnorm_eq] using h2), ?_⟩
    rw [integral_map hmeas.aemeasurable hsq_cont.aestronglyMeasurable]
    change ∫ t, ‖realToEuclidOne t‖ ^ 2 ∂(gaussianReal 0 1) ≤ 1 ^ 2
    rw [hnorm_eq, hint_sq]; norm_num

private lemma stdGaussianOne_hasDecomposedUniformBoundedDensity :
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
    HasDecomposedUniformBoundedDensity νU := by
  intro νU
  let νUb : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    Kernel.const _ (Measure.dirac 0)
  let p : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ z ↦ gaussianPDFReal 0 1 (z 0)
  refine hasDecomposedUniformBoundedDensity_iff.mpr
    ⟨νU, νUb, p, ?_, fun _ z ↦ gaussianPDFReal_nonneg 0 1 (z 0), inferInstance, inferInstance,
      fun _ ↦ ?_, fun _ ↦ gaussianReal_map_realToEuclidOne_eq_withDensity,
      fun _ K _ hK ↦ ?_, fun _ _ ↦ ?_⟩
  · exact (measurable_gaussianPDFReal 0 1).comp
      (realToEuclidOne.symm.continuous.measurable.comp measurable_snd)
  · simp only [νU, νUb, Kernel.const_apply]
    rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    change ((gaussianReal 0 1).map realToEuclidOne) =
      ((gaussianReal 0 1).map realToEuclidOne).map (fun y ↦ y + 0)
    simp
  · obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let R₀ : ℝ := max R 0
    refine ⟨gaussianPDFReal 0 1 R₀, gaussianPDFReal_pos 0 1 R₀ one_ne_zero, fun _ _ z hz ↦ ?_⟩
    have hzR : |z 0| ≤ R₀ := by
      have hdist := Metric.mem_closedBall.mp (hKR hz)
      rw [dist_zero_right, norm_euclidOne] at hdist
      exact hdist.trans (le_max_left R 0)
    have hsq : (z 0) ^ 2 ≤ R₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (z 0)) hzR 2
      rwa [sq_abs] at this
    dsimp only [p]
    rw [gaussianPDFReal_def]; dsimp only
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    simp only [sub_zero, NNReal.coe_one, mul_one]
    linarith
  · refine ⟨0, le_rfl, 1, one_pos, fun _ _ ↦ ?_⟩
    simp [νUb]

private lemma stdGaussianOne_hasFourthOrderSmoothNoise :
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
    HasFourthOrderSmoothNoise id νU 1 2 1 := by
  intro νU
  have hmeas : Measurable (realToEuclidOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    realToEuclidOne.continuous.measurable
  have h4_int : Integrable (fun t : ℝ ↦ t ^ 4) (gaussianReal 0 1) := by
    have hmem := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow (by norm_num)
      (by norm_num)
    refine hmem.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    have h4 : ((4 : ℝ≥0) : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
    simp only [id_eq, Real.norm_eq_abs, h4, Real.rpow_natCast]
    exact (show Even (4 : ℕ) by decide).pow_abs t
  have hcov_const : noiseCovOp νU = fun _ ↦ noiseCovOp νU 0 := by
    ext x v; simp [noiseCovOp_def, νU]
  have hid_fderiv : fderiv ℝ (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    funext fun _ ↦ fderiv_fun_id
  refine hasFourthOrderSmoothNoise_iff.mpr
    ⟨isLipschitzOp_iff.mpr ⟨one_pos, fun _ _ ↦ by simp⟩, contDiff_id, fun i hi ↦ ?_,
      ⟨by norm_num, inferInstance⟩, fun _ ↦ ?_, one_pos, hcov_const ▸ contDiff_const,
      fun i hi x ↦ ?_⟩
  · rcases hi with rfl | rfl | rfl | rfl
    · refine ⟨1, zero_le_one, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        norm_iteratedFDeriv_zero, hid_fderiv]
      exact ContinuousLinearMap.norm_id_le
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        hid_fderiv, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        hid_fderiv, iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, norm_zero]
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        hid_fderiv, iteratedFDeriv_const_of_ne (by norm_num), Pi.zero_apply, norm_zero]
  · rw [Kernel.const_apply]
    have h4_cont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ ‖u‖ ^ 4) :=
      continuous_norm.pow 4
    have hnorm4 : (fun t : ℝ ↦ ‖realToEuclidOne t‖ ^ 4) = fun t ↦ t ^ 4 := funext fun t ↦ by
      rw [realToEuclidOne.norm_map, Real.norm_eq_abs]
      exact (show Even (4 : ℕ) by decide).pow_abs t
    refine ⟨(integrable_map_measure h4_cont.aestronglyMeasurable hmeas.aemeasurable).mpr
      (by simpa only [Function.comp_def, hnorm4] using h4_int), ?_⟩
    rw [integral_map hmeas.aemeasurable h4_cont.aestronglyMeasurable]
    change ∫ t, ‖realToEuclidOne t‖ ^ 4 ∂(gaussianReal 0 1) < 2 ^ 4
    rw [hnorm4, integral_pow_four_gaussianReal_std]
    norm_num
  · have hi0 : i ≠ 0 := by rcases hi with rfl | rfl | rfl <;> omega
    rw [hcov_const, iteratedFDeriv_const_of_ne hi0, Pi.zero_apply, norm_zero]
    exact one_pos

/-- **Joint standing-hypothesis non-vacuity witness**: on `EuclideanSpace ℝ (Fin 1)`, the identity
operator `V = id` with `xStar = 0` and standard Gaussian noise `νU = const N(0, 1)` simultaneously
satisfies `HasBoundedSolution`, `IsWQSM`, `IsLipschitzOp`, `HasLinearGrowth`, `IsMonotoneOp`,
`IsZeroMeanBoundedVarNoise`, `HasDecomposedUniformBoundedDensity`, `HasFourthOrderSmoothNoise`,
and both SGDA (`γ = 1 / 2`) and SEG (`α = 1 / 2`, `γ_seg = 1 / 4`) step-size conditions. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 1))
      (νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (mu lam L ell sigma deltaKyrt G gamma_sgda alpha gamma_seg : ℝ),
      HasBoundedSolution V 0 ∧ IsWQSM V xStar mu lam ∧ IsLipschitzOp V ell ∧
        HasLinearGrowth V L ∧ IsMonotoneOp V ∧ IsZeroMeanBoundedVarNoise νU sigma ∧
        HasDecomposedUniformBoundedDensity νU ∧
        HasFourthOrderSmoothNoise V νU ell deltaKyrt G ∧
        0 < gamma_sgda ∧ gamma_sgda < mu / L ^ 2 ∧
        0 < alpha ∧ alpha < 1 ∧ 0 < gamma_seg ∧ gamma_seg < 1 / (2 * mu + Real.sqrt 3 * ell) := by
  let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
    Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
  refine ⟨id, 0, νU, 1, 0, 1, 1, 1, 2, 1, 1 / 2, 1 / 2, 1 / 4,
    hasBoundedSolution_iff.mpr ⟨0, mem_viSolutions_iff.mpr rfl, by simp⟩,
    isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr rfl, one_pos, le_rfl, fun x ↦ by simp⟩,
    isLipschitzOp_iff.mpr ⟨one_pos, fun _ _ ↦ by simp⟩,
    hasLinearGrowth_iff.mpr ⟨one_pos, fun x ↦ by simp⟩,
    isMonotoneOp_iff.mpr fun x y ↦ by simp,
    stdGaussianOne_isZeroMeanBoundedVarNoise,
    stdGaussianOne_hasDecomposedUniformBoundedDensity,
    stdGaussianOne_hasFourthOrderSmoothNoise,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < 2 * (1 : ℝ) + Real.sqrt 3 * 1 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

end GaussianWitness

/-! ### 4. `L¹ \ L²` Clarifying Counterexample for `thm:app-Limits` -/

section ClarifyingCounterexample

private lemma sgdaKernel_stdGaussianOne_invariant :
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
    let π : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 (1 / 3 : ℝ≥0)).map realToEuclidOne
    (sgdaKernel id (1 / 2) νU).Invariant π := by
  intro νU π
  have hmeas : Measurable (realToEuclidOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    realToEuclidOne.continuous.measurable
  have hstep (x : EuclideanSpace ℝ (Fin 1)) :
      sgdaKernel id (1 / 2) νU x =
        (gaussianReal ((1 / 2 : ℝ) * x 0) (1 / 4 : ℝ≥0)).map realToEuclidOne := by
    rw [sgdaKernel_apply measurable_id (1 / 2) νU x, Kernel.const_apply]
    have hsm : Measurable (sgdaStep (id : EuclideanSpace ℝ (Fin 1) → _) (1 / 2) x) :=
      (measurable_uncurry_sgdaStep measurable_id (1 / 2)).comp
        (measurable_const.prodMk measurable_id)
    rw [Measure.map_map hsm hmeas]
    have hcomp : sgdaStep (id : EuclideanSpace ℝ (Fin 1) → _) (1 / 2) x ∘ realToEuclidOne =
        realToEuclidOne ∘ (fun t : ℝ ↦ (1 / 2 : ℝ) * x 0 + t) ∘
          (fun u : ℝ ↦ (-(1 / 2 : ℝ)) * u) := by
      ext u i; fin_cases i
      simp only [Function.comp_apply, sgdaStep_apply, id_eq, realToEuclidOne_apply,
        PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.mk_zero]
      ring
    rw [hcomp, ← Measure.map_map hmeas (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 2
    · ring
    · ext; norm_num
  change π.bind (sgdaKernel id (1 / 2) νU) = π
  have hκ_eq : (fun t : ℝ ↦ sgdaKernel id (1 / 2) νU (realToEuclidOne t)) =
      fun t : ℝ ↦ ((gaussianReal 0 (1 / 4 : ℝ≥0)).map ((1 / 2 : ℝ) * t + ·)).map
        realToEuclidOne := funext fun t ↦ by
    rw [hstep (realToEuclidOne t), realToEuclidOne_apply, gaussianReal_map_const_add, zero_add]
  have hmap_meas : Measurable (fun t : ℝ ↦ (gaussianReal 0 (1 / 4 : ℝ≥0)).map
      ((1 / 2 : ℝ) * t + ·)) := by
    have : (fun t : ℝ ↦ (gaussianReal 0 (1 / 4 : ℝ≥0)).map ((1 / 2 : ℝ) * t + ·)) =
        fun t : ℝ ↦ gaussianReal ((1 / 2 : ℝ) * t) (1 / 4 : ℝ≥0) := funext fun t ↦ by
      rw [gaussianReal_map_const_add, zero_add]
    rw [this]
    exact measurable_gaussianReal.comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)
  rw [show π.bind (sgdaKernel id (1 / 2) νU) =
      (gaussianReal 0 (1 / 3 : ℝ≥0)).bind (fun t ↦ sgdaKernel id (1 / 2) νU (realToEuclidOne t))
      from Measure.bind_map hmeas.aemeasurable (sgdaKernel id (1 / 2) νU).measurable.aemeasurable,
    hκ_eq, ← Measure.map_bind hmap_meas.aemeasurable hmeas.aemeasurable]
  congr 1
  have hconv : (gaussianReal 0 (1 / 3 : ℝ≥0)).bind
      (fun t : ℝ ↦ (gaussianReal 0 (1 / 4 : ℝ≥0)).map ((1 / 2 : ℝ) * t + ·)) =
      ((gaussianReal 0 (1 / 3 : ℝ≥0)).map ((1 / 2 : ℝ) * ·)) ∗ gaussianReal 0 (1 / 4 : ℝ≥0) := by
    ext s hs
    have hshift_meas : Measurable (fun x : ℝ ↦ (gaussianReal 0 (1 / 4 : ℝ≥0))
        (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s))) := by
      have heq : (fun x : ℝ ↦ (gaussianReal 0 (1 / 4 : ℝ≥0))
            (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s))) =
          fun x : ℝ ↦ (gaussianReal x (1 / 4 : ℝ≥0)) s := funext fun x ↦ by
        rw [show gaussianReal x (1 / 4 : ℝ≥0) = (gaussianReal 0 (1 / 4 : ℝ≥0)).map (x + ·) by
          rw [gaussianReal_map_const_add, zero_add],
          Measure.map_apply (measurable_const_add x) hs]
        rfl
      rw [heq]
      exact (Measure.measurable_coe hs).comp
        (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_add
    rw [Measure.bind_apply hs hmap_meas.aemeasurable, Measure.conv,
      Measure.map_apply hadd_meas hs, Measure.prod_apply (hadd_meas hs),
      lintegral_map hshift_meas (measurable_const_mul (1 / 2 : ℝ))]
    refine lintegral_congr fun t ↦ ?_
    rw [Measure.map_apply (measurable_const_add ((1 / 2 : ℝ) * t)) hs]
    rfl
  rw [hconv, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · ext; norm_num

/-- **Clarifying counterexample for a statement discrepancy in `Appendix/App-minor.tex:224`
(`thm:app-Limits`)**: on the 1D Gaussian SGDA chain (`V = id`, `gamma = 1 / 2`,
`νU = const N(0, 1)`), every standing assumption of the paper holds, the unique invariant
probability measure is `π = (gaussianReal 0 (1 / 3)).map realToEuclidOne`, and
`φ x := Real.exp ((x 0) ^ 2)` satisfies `Integrable φ π` while
`¬ Integrable (fun x ↦ (φ x) ^ 2) π` and
`¬ Integrable (fun ω ↦ (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω 1) ^ 2) (markovChainLaw π κ)`,
clarifying the `π(|φ|) < ∞` vs. `L²(π)` hypothesis of `Appendix/App-minor.tex:224` for the CLT
asymptotic variance. -/
theorem erratum_clt_L1_not_L2 :
    let V : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let νU : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) :=
      Kernel.const _ ((gaussianReal 0 1).map realToEuclidOne)
    let π : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 (1 / 3 : ℝ≥0)).map realToEuclidOne
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp ((x 0) ^ 2)
    HasBoundedSolution V 0 ∧ IsWQSM V 0 1 0 ∧ IsLipschitzOp V 1 ∧ HasLinearGrowth V 1 ∧
      IsMonotoneOp V ∧ IsZeroMeanBoundedVarNoise νU 1 ∧
      HasDecomposedUniformBoundedDensity νU ∧ HasFourthOrderSmoothNoise V νU 1 2 1 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 / 1 ^ 2 ∧
      IsProbabilityMeasure π ∧ (sgdaKernel V (1 / 2) νU).Invariant π ∧
      (∀ π', IsProbabilityMeasure π' → (sgdaKernel V (1 / 2) νU).Invariant π' → π' = π) ∧
      Integrable φ π ∧
      ¬ Integrable (fun x ↦ (φ x) ^ 2) π ∧
      ¬ Integrable (fun ω ↦ (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω 1) ^ 2)
        (markovChainLaw π (sgdaKernel V (1 / 2) νU)) := by
  intro V νU π φ
  have hmeas : Measurable (realToEuclidOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
    realToEuclidOne.continuous.measurable
  have hνU : IsZeroMeanBoundedVarNoise νU 1 := stdGaussianOne_isZeroMeanBoundedVarNoise
  have hdecomp : HasDecomposedUniformBoundedDensity νU :=
    stdGaussianOne_hasDecomposedUniformBoundedDensity
  have hpi_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi_inv : (sgdaKernel V (1 / 2) νU).Invariant π := sgdaKernel_stdGaussianOne_invariant
  have hpi_uniq :
      ∀ π', IsProbabilityMeasure π' → (sgdaKernel V (1 / 2) νU).Invariant π' → π' = π := by
    obtain ⟨π₀, _, _, hu, _⟩ := thm_close_sgda (V := V) (xStar := 0) (mu := 1) (lam := 0)
      (L := 1) (sigma := 1) (gamma := 1 / 2) measurable_id
      (isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr rfl, one_pos, le_rfl, fun x ↦ by simp [V]⟩)
      (hasLinearGrowth_iff.mpr ⟨one_pos, fun x ↦ by simp [V]⟩)
      hνU hdecomp (by norm_num) (by norm_num)
    have h0 : π = π₀ := hu π hpi_prob hpi_inv
    exact fun π' hp' hi' ↦ (hu π' hp' hi').trans h0.symm
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp ((realToEuclidOne.symm.continuous).pow 2)
  have hv_ne : (1 / 3 : ℝ≥0) ≠ 0 := by norm_num
  have hφ_int : Integrable φ π := by
    refine (integrable_map_measure hφ_cont.aestronglyMeasurable hmeas.aemeasurable).mpr ?_
    change Integrable (fun t : ℝ ↦ Real.exp (t ^ 2)) (gaussianReal 0 (1 / 3 : ℝ≥0))
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 (1 / 3 : ℝ≥0))
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)]
    have heq : (fun t : ℝ ↦ (gaussianPDF 0 (1 / 3 : ℝ≥0) t).toReal • Real.exp (t ^ 2)) =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * ((1 / 3 : ℝ≥0) : ℝ)))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * t ^ 2) := funext fun t ↦ by
      rw [toReal_gaussianPDF, gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2; simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
    rw [heq]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hφ_sq_not_int : ¬ Integrable (fun x ↦ (φ x) ^ 2) π := by
    intro hsq
    have hsq_real : Integrable (fun t : ℝ ↦ (Real.exp (t ^ 2)) ^ 2)
        (gaussianReal 0 (1 / 3 : ℝ≥0)) :=
      (integrable_map_measure (hφ_cont.pow 2).aestronglyMeasurable hmeas.aemeasurable).mp hsq
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 (1 / 3 : ℝ≥0))
        (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hsq_real
    let c : ℝ := (Real.sqrt (2 * Real.pi * ((1 / 3 : ℝ≥0) : ℝ)))⁻¹
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hconst_int : Integrable (fun _ : ℝ ↦ c) volume := by
      refine hsq_real.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [toReal_gaussianPDF, gaussianPDFReal_def, smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
      dsimp only
      have hexp : Real.exp (-(t - 0) ^ 2 / (2 * ((1 / 3 : ℝ≥0) : ℝ))) * (Real.exp (t ^ 2)) ^ 2 =
          Real.exp ((1 / 2 : ℝ) * t ^ 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        simp only [sub_zero, Nat.cast_ofNat, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        ring
      rw [mul_assoc, hexp]
      exact le_mul_of_one_le_right hc_pos.le (Real.one_le_exp (by positivity))
    rw [integrable_const_iff] at hconst_int
    rcases hconst_int with hc0 | hvol
    · exact hc_pos.ne' hc0
    · exact hvol.measure_univ_lt_top.ne Real.volume_univ
  have hces_not_int : ¬ Integrable (fun ω ↦ (cesaroSumIcc (fun x ↦ φ x - ∫ y, φ y ∂π) ω 1) ^ 2)
      (markovChainLaw π (sgdaKernel V (1 / 2) νU)) := by
    intro hces
    set c : ℝ := ∫ y, φ y ∂π
    have hmap1 : (markovChainLaw π (sgdaKernel V (1 / 2) νU)).map
        (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω 1) = π := by
      rw [Measure.markovChainLaw_map_eval, hpi_inv.pow_comp 1]
    have h1_eq : (fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦
        (cesaroSumIcc (fun x ↦ φ x - c) ω 1) ^ 2) =
        fun ω ↦ (φ (ω 1) - c) ^ 2 := funext fun ω ↦ by
      simp [cesaroSumIcc_apply]
    rw [h1_eq] at hces
    have hsub_sq : Integrable (fun x ↦ (φ x - c) ^ 2) π := by
      rw [← hmap1]
      exact (integrable_map_measure ((hφ_cont.sub continuous_const).pow 2).aestronglyMeasurable
        (measurable_pi_apply 1).aemeasurable).mpr hces
    have hsq : Integrable (fun x ↦ (φ x) ^ 2) π := by
      have hid : (fun x ↦ (φ x) ^ 2) =
          fun x ↦ (φ x - c) ^ 2 + (2 * c) * φ x - c ^ 2 := funext fun x ↦ by ring
      rw [hid]
      exact (hsub_sq.add (hφ_int.const_mul (2 * c))).sub (integrable_const (c ^ 2))
    exact hφ_sq_not_int hsq
  exact ⟨hasBoundedSolution_iff.mpr ⟨0, mem_viSolutions_iff.mpr rfl, by simp⟩,
    isWQSM_iff.mpr ⟨mem_viSolutions_iff.mpr rfl, one_pos, le_rfl, fun x ↦ by simp [V]⟩,
    isLipschitzOp_iff.mpr ⟨one_pos, fun _ _ ↦ by simp [V]⟩,
    hasLinearGrowth_iff.mpr ⟨one_pos, fun x ↦ by simp [V]⟩,
    isMonotoneOp_iff.mpr fun x y ↦ by simp [V],
    hνU, hdecomp, stdGaussianOne_hasFourthOrderSmoothNoise,
    by norm_num, by norm_num, hpi_prob, hpi_inv, hpi_uniq, hφ_int, hφ_sq_not_int, hces_not_int⟩

end ClarifyingCounterexample

end Papers.arxiv_2306_16502
