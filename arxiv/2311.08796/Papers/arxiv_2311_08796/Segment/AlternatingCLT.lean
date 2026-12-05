module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.ConditionalConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2311_08796.Segment.AlternatingMartingale

import PaperLib.Probability.CentralLimitTheorem.MartingaleTailCLT
import PaperLib.Probability.CentralLimitTheorem.MartingaleTailSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Central Limit Theorem and Weak Mixture Convergence for Alternating LERRW

Formalization of `lemma:weakconv` (`tendstoInDistribution_of_almostSureCondConverges_sub_zero`),
the tail quadratic variation limit `eq:secon_step`, the almost sure conditional CLT
`thm:main-alternating` (ii) / `eq:altwalkersclt` (`altWalkersCLT_subfiltration`,
`altWalkersCLT_proportionFiltration`, `altWalkersCLT_naturalFiltration`), and the corrected
unconditional weak convergence to a centered Gaussian mixture for `N_n - M_∞^{\mathrm{alt}}` under
standard Lean axioms, from Gantert--Michel--Reis (`arXiv:2311.08796v1`, §2.2, §3.1, §3.3).

## Main declarations

* `Papers.arxiv_2311_08796.tendstoInDistribution_of_almostSureCondConverges_sub_zero`: bridge
  from almost sure conditional convergence and `|X_n - Y_n| → 0` a.s. to weak convergence to the
  conditional mixture (`lemma:weakconv`).
* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.ae_tendsto_tailQuadVar_altMartingale`:
  tail quadratic variation limit `n ∑_{j ≥ n} (M_{j-1}^{\mathrm{alt}} - M_j^{\mathrm{alt}})^2 →
  (1 / 2) M_∞^{\mathrm{alt}} (1 - M_∞^{\mathrm{alt}})` a.s. (`eq:secon_step`).
* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.altWalkersCLT_subfiltration` and
  `altWalkersCLT_proportionFiltration`: almost sure conditional CLT
  `√n (M_n^{\mathrm{alt}} - M_∞^{\mathrm{alt}}) → 𝒩(0, (1 / 2) M_∞^{\mathrm{alt}} (1 -
  M_∞^{\mathrm{alt}}))` (`thm:main-alternating` (ii), `eq:altwalkersclt`).
* `Papers.arxiv_2311_08796.IsAlternatingSegmentERRW.`
  `tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit`:
  weak convergence of `√n (N_n - M_∞^{\mathrm{alt}})` to the mixture
  `gaussianMixture P (fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω))` (repairing the missing
  factor of `4` from `n ≈ 4(n/4)` in `main.tex`, lines 771--774).

## Formalization notes

In `main.tex` (lines 771--774), the paper infers from `\eqref{eq:altwalkersclt}` and
`N_n - M_∞^{\mathrm{alt}} → 0` via `lemma:weakconv` that `√n (N_n - M_∞^{\mathrm{alt}})`
converges weakly to `gaussianMixture P (fun ω ↦ (1 / 2) * altLimit X ω * (1 - altLimit X ω))`.
Since `M_n^{\mathrm{alt}} = N_{4n}`, passing from `M_n^{\mathrm{alt}}` to `N_n` rescales the time
index by `4`, so `√n` instead of `√(n / 4)` introduces an extra factor `2` in the random standard
deviation and `4` in the mixing variance, giving limiting mixture
`gaussianMixture P (fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω))`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Conditional-to-Weak Mixture Bridge (`lemma:weakconv`) -/

/-- **Lemma `lemma:weakconv`** (`main.tex`, lines 628--644): if `(X_n)` converges almost surely
conditionally to a random probability measure `κ` along `(ℱ_n)` and `|X_n - Y_n| → 0` almost
surely, then `(Y_n)` converges in distribution to the mixture measure `condMixture P κ`. -/
theorem tendstoInDistribution_of_almostSureCondConverges_sub_zero
    {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E] [Nonempty E]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : ℕ → MeasurableSpace Ω} {hℱ : ∀ n, ℱ n ≤ mΩ}
    {X Y : ℕ → Ω → E} {κ : Ω → ProbabilityMeasure E}
    (h : AlmostSureCondConverges P ℱ hℱ X κ)
    (hX : ∀ n, @AEMeasurable Ω E _ mΩ (X n) P)
    (hY : ∀ n, @AEMeasurable Ω E _ mΩ (Y n) P)
    (hκ : @AEMeasurable Ω (ProbabilityMeasure E) _ mΩ κ P)
    (hsub : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖X n ω - Y n ω‖) atTop (𝓝 0)) :
    @TendstoInDistribution ℕ E E (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _ Y atTop id (fun _ ↦ P) _
      (condMixture P κ) (isProbabilityMeasure_condMixture P hκ) := by
  refine tendstoInDistribution_of_almostSureCondConverges_of_ae_sub_zero h hX hY hκ ?_
  filter_upwards [hsub] with ω hω
  exact tendsto_zero_iff_norm_tendsto_zero.mpr <| hω.congr fun n ↦ norm_sub_rev (X n ω) (Y n ω)

/-! ### Measurability of `altLimit` Along `altNaturalFiltration` -/

/-- Strong measurability of `altLimit X` with respect to `⨆ n, altNaturalFiltration X hX n`. -/
theorem stronglyMeasurable_altLimit_iSup_altNaturalFiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    StronglyMeasurable[⨆ n, altNaturalFiltration X hX n] (altLimit X) := by
  have hadp := Filtration.stronglyAdapted_natural
    (fun n ↦ (measurable_altMartingale hX n).stronglyMeasurable)
  have hm : ∀ n, Measurable[⨆ k, altNaturalFiltration X hX k] (altMartingale X n) := fun n ↦ by
    have hsm : StronglyMeasurable[altNaturalFiltration X hX n] (altMartingale X n) := by
      rw [altNaturalFiltration_def]; exact hadp n
    exact hsm.measurable.mono (le_iSup (fun k ↦ altNaturalFiltration X hX k) n) le_rfl
  rw [show altLimit X = fun ω ↦
      (Filter.limsup (fun n ↦ ENNReal.ofReal (altMartingale X n ω)) atTop).toReal from
    funext (altLimit_def X)]
  exact ((Measurable.limsup fun n ↦ (hm n).ennreal_ofReal).ennreal_toReal).stronglyMeasurable

/-! ### Tail Quadratic Variation, Conditional CLT, and Mixture Weak Convergence -/

namespace IsAlternatingSegmentERRW

/-- Conditional variance target `(1 / 2) * M_∞^{\mathrm{alt}} * (1 - M_∞^{\mathrm{alt}})`. -/
noncomputable def altCLTVar {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω)

/-- Unfolding identity for `altCLTVar`. -/
theorem altCLTVar_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    altCLTVar X ω = (1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω) := by rfl

/-- Nonnegativity `0 ≤ altCLTVar X ω`. -/
theorem altCLTVar_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    0 ≤ altCLTVar X ω := by
  rw [altCLTVar_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (altLimit_nonneg X ω))
    (sub_nonneg.mpr (altLimit_le_one X ω))

/-- Strong measurability of `altCLTVar X` with respect to `⨆ n, proportionSubfiltration X hX n`. -/
theorem stronglyMeasurable_altCLTVar_iSup_proportionSubfiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    StronglyMeasurable[⨆ n, proportionSubfiltration X hX n] (altCLTVar X) := by
  have hm := (stronglyMeasurable_altLimit_iSup_proportionSubfiltration hX).measurable
  exact (((measurable_const.mul hm).mul (measurable_const.sub hm))).stronglyMeasurable

/-- Ambient measurability of `altCLTVar X`. -/
theorem measurable_altCLTVar {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    Measurable (altCLTVar X) :=
  (stronglyMeasurable_altCLTVar_iSup_proportionSubfiltration hX).measurable.mono
    (iSup_le fun n ↦ (proportionSubfiltration X hX).le n) le_rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Almost sure convergence of the 1-based tail quadratic variation (`eq:secon_step`):
`n * ∑_{k ≥ 0} (M_{n + k - 1}^{\mathrm{alt}} - M_{n + k}^{\mathrm{alt}})^2 →
(1 / 2) M_∞^{\mathrm{alt}} (1 - M_∞^{\mathrm{alt}})` almost surely as `n → ∞`. -/
theorem ae_tendsto_tailQuadVar_altMartingale (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P,
      (∀ n ≥ 1, Summable (fun k : ℕ ↦
        (altMartingale X (n + k - 1) ω - altMartingale X (n + k) ω) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ,
        (altMartingale X (n + k - 1) ω - altMartingale X (n + k) ω) ^ 2)
        atTop (𝓝 (altCLTVar X ω)) := by
  let Z : ℕ → Ω → ℝ := fun | 0 => 0 | n + 1 => altScaledSqDiff X n
  have hZ_sm : ∀ n, StronglyMeasurable[proportionSubfiltration X h.measurable_X (n + 1)]
      (Z (n + 1)) := fun n ↦ stronglyMeasurable_altScaledSqDiff h.measurable_X n
  have hZ_mem : ∀ n, MemLp (Z (n + 1)) 2 P := fun n ↦ memLp_altScaledSqDiff h.measurable_X P 2 n
  have hZ_sum : Summable (fun n : ℕ ↦ (∫ ω, Z (n + 1) ω ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2) :=
    h.summable_integral_sq_altScaledSqDiff_div
  have hZ_cond : ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[Z (n + 1) | proportionSubfiltration X h.measurable_X n] ω)
      atTop (𝓝 (altCLTVar X ω)) := h.ae_tendsto_condExp_altScaledSqDiff
  filter_upwards [ae_tendsto_mul_tsum_tail_sq_div_nat hZ_sm hZ_mem hZ_sum hZ_cond] with ω
    ⟨hsum, hlim⟩
  have hterm : ∀ {m : ℕ}, 1 ≤ m →
      Z m ω / (m : ℝ) ^ 2 = (altMartingale X (m - 1) ω - altMartingale X m ω) ^ 2 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hj1 : 1 + j = j + 1 := by omega
    have hj_sub : j + 1 - 1 = j := by omega
    have hnz : ((j : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    rw [hj1]; simp only [Z, altScaledSqDiff_def, hj_sub]
    push_cast; field_simp [hnz]
  refine ⟨fun n hn ↦ (hsum n hn).congr fun k ↦ hterm (by omega), ?_⟩
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  congr 1; exact tsum_congr fun k ↦ hterm (by omega)

/-- Almost sure convergence of the centered tail quadratic variation
`n * ∑_{k ≥ 0} (M_{n + k}^{\mathrm{alt}} - M_{n + k + 1}^{\mathrm{alt}})^2 → altCLTVar X`. -/
theorem ae_tendsto_zero_tailQuadVar_altMartingale (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P,
      (∀ n : ℕ, Summable (fun k : ℕ ↦
        (altMartingale X (n + k) ω - altMartingale X (n + k + 1) ω) ^ 2)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑' k : ℕ,
        (altMartingale X (n + k) ω - altMartingale X (n + k + 1) ω) ^ 2)
        atTop (𝓝 (altCLTVar X ω)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine h1.congr fun m ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]; ring
  filter_upwards [h.ae_tendsto_tailQuadVar_altMartingale] with ω ⟨hsum, hlim⟩
  have hsum0 : ∀ n : ℕ, Summable (fun k : ℕ ↦
      (altMartingale X (n + k) ω - altMartingale X (n + k + 1) ω) ^ 2) := fun n ↦ by
    refine (hsum (n + 1) (by omega)).congr fun k ↦ ?_
    rw [show n + 1 + k - 1 = n + k by omega, show n + 1 + k = n + k + 1 by omega]
  refine ⟨hsum0, ?_⟩
  have hshift : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∑' k : ℕ,
      (altMartingale X (n + k) ω - altMartingale X (n + k + 1) ω) ^ 2)
      atTop (𝓝 (altCLTVar X ω)) := by
    refine ((tendsto_add_atTop_iff_nat 1).mpr hlim).congr fun n ↦ ?_
    push_cast; congr 1; exact tsum_congr fun k ↦ by
      rw [show n + 1 + k - 1 = n + k by omega, show n + 1 + k = n + k + 1 by omega]
  have hprod := hdiv.mul hshift
  rw [one_mul] at hprod
  exact hprod.congr fun n ↦ by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]

/-- **Theorem `thm:main-alternating` (ii) / `eq:altwalkersclt`** (subfiltration form along
`ℱ_n = proportionSubfiltration X h.measurable_X n`):
`√n (M_n^{\mathrm{alt}} - M_∞^{\mathrm{alt}}) → 𝒩(0, (1 / 2) M_∞^{\mathrm{alt}} (1 -
M_∞^{\mathrm{alt}}))` in the sense of almost sure conditional convergence. -/
theorem altWalkersCLT_subfiltration (h : IsAlternatingSegmentERRW X P) :
    AlmostSureCondConverges P (fun n ↦ proportionSubfiltration X h.measurable_X n)
      (proportionSubfiltration X h.measurable_X).le
      (fun n ω ↦ Real.sqrt n * (altMartingale X n ω - altLimit X ω))
      (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
  have hdom : ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
      (Real.sqrt ((n : ℝ) + 1) * |altMartingale X n ω - altMartingale X (n + 1) ω|)) ∂P < ⊤ := by
    have hle : ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
        (Real.sqrt ((n : ℝ) + 1) * |altMartingale X n ω - altMartingale X (n + 1) ω|)) ∂P ≤ 1 := by
      calc ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
            (Real.sqrt ((n : ℝ) + 1) * |altMartingale X n ω - altMartingale X (n + 1) ω|)) ∂P
          = ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
            (Real.sqrt ((n : ℝ) + 1) * |altMartingale X (n + 1) ω - altMartingale X n ω|)) ∂P := by
              refine lintegral_congr fun ω ↦ iSup_congr fun n ↦ ?_
              rw [abs_sub_comm]
        _ ≤ 1 := h.lintegral_iSup_sqrt_mul_abs_altMartingale_diff_le_one
    exact hle.trans_lt ENNReal.one_lt_top
  refine Martingale.almostSureCondConverges_sqrt_mul_sub_limit_gaussian_of_bdd_of_qv_prev
    h.martingale_altMartingale_proportionSubfiltration
    ⟨1, fun n ↦ ae_of_all _ fun ω ↦ by
      rw [abs_of_nonneg (altMartingale_nonneg X n ω)]
      exact altMartingale_le_one X n ω⟩
    h.ae_tendsto_altMartingale
    hdom
    (h.ae_tendsto_tailQuadVar_altMartingale.mono fun ω hω ↦ hω.2)

/-- **Theorem `thm:main-alternating` (ii) / `eq:altwalkersclt`** along the proportion filtration
`𝒢_n = proportionFiltration X h.measurable_X n = σ(N_0, …, N_n)` (`main.tex`, lines 766--770). -/
theorem altWalkersCLT_proportionFiltration (h : IsAlternatingSegmentERRW X P) :
    AlmostSureCondConverges P (fun n ↦ proportionFiltration X h.measurable_X n)
      (proportionFiltration X h.measurable_X).le
      (fun n ω ↦ Real.sqrt n * (altMartingale X n ω - altLimit X ω))
      (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
  have hκ : @Measurable Ω (ProbabilityMeasure ℝ) (⨆ n, proportionFiltration X h.measurable_X n) _
      (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
    refine measurable_gaussianKernel.comp ?_
    rw [← iSup_proportionSubfiltration_eq X h.measurable_X,
      show (fun ω ↦ (1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω)) = altCLTVar X from
        funext fun ω ↦ (altCLTVar_def X ω).symm]
    exact (stronglyMeasurable_altCLTVar_iSup_proportionSubfiltration h.measurable_X).measurable
  exact h.altWalkersCLT_subfiltration.mono_filtration
    (fun n ↦ ((measurable_altMartingale h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _ |>.aemeasurable)
    (fun _ _ hij ↦ (proportionFiltration X h.measurable_X).mono hij)
    (fun n ↦ proportionFiltration_le_proportionSubfiltration X h.measurable_X n) hκ

/-- **Theorem `thm:main-alternating` (ii) / `eq:altwalkersclt`** along the natural filtration
`altNaturalFiltration X h.measurable_X` of `altMartingale`. -/
theorem altWalkersCLT_naturalFiltration (h : IsAlternatingSegmentERRW X P) :
    AlmostSureCondConverges P (fun n ↦ altNaturalFiltration X h.measurable_X n)
      (altNaturalFiltration X h.measurable_X).le
      (fun n ω ↦ Real.sqrt n * (altMartingale X n ω - altLimit X ω))
      (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
  have hκ : @Measurable Ω (ProbabilityMeasure ℝ) (⨆ n, altNaturalFiltration X h.measurable_X n) _
      (fun ω ↦ gaussianKernel ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
    have hm := (stronglyMeasurable_altLimit_iSup_altNaturalFiltration h.measurable_X).measurable
    exact measurable_gaussianKernel.comp ((measurable_const.mul hm).mul (measurable_const.sub hm))
  exact h.altWalkersCLT_subfiltration.mono_filtration
    (fun n ↦ ((measurable_altMartingale h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _ |>.aemeasurable)
    (fun _ _ hij ↦ (altNaturalFiltration X h.measurable_X).mono hij)
    (fun n ↦ altNaturalFiltration_le_proportionSubfiltration X h.measurable_X n) hκ

/-! ### Repaired Weak Convergence of `√n (N_n - M_∞^{\mathrm{alt}})` -/

private theorem ae_tendsto_sqrt_div_four_sub_leftProportion (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - altLimit X ω) -
      Real.sqrt ((n / 4 : ℕ) : ℝ) * (leftProportion X n ω - altLimit X ω))
      atTop (𝓝 0) := by
  have hbound0 : Tendsto (fun n : ℕ ↦ 3 * Real.sqrt ((n / 4 : ℕ) : ℝ) /
      (4 * ((n / 4 : ℕ) : ℝ) + 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun k : ℕ ↦ 3 * Real.sqrt k / (4 * (k : ℝ) + 2)) atTop (𝓝 0) := by
      have hsqrt_le : ∀ k : ℕ, 0 ≤ 3 * Real.sqrt k / (4 * (k : ℝ) + 2) := fun k ↦ by positivity
      have hupper : ∀ k : ℕ, 3 * Real.sqrt k / (4 * (k : ℝ) + 2) ≤
          3 / Real.sqrt ((k : ℝ) + 1) := fun k ↦ by
        rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
        have hsq : (Real.sqrt k * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), Real.sq_sqrt (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hlt := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
        linarith
      have hinv : Tendsto (fun k : ℕ ↦ 3 / Real.sqrt ((k : ℝ) + 1)) atTop (𝓝 0) := by
        have hsq_top : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1)) atTop atTop :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
              fun k ↦ (Real.sqrt_eq_rpow ((k : ℝ) + 1)).symm
        simpa using tendsto_const_nhds.div_atTop hsq_top
      exact squeeze_zero hsqrt_le hupper hinv
    exact hdiv.comp (tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨4 * b, fun m hm ↦ by omega⟩)
  filter_upwards [h.validSegmentStep_ae] with ω hv
  refine squeeze_zero_norm (fun n ↦ ?_) hbound0
  rw [Real.norm_eq_abs, show
      Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - altLimit X ω) -
        Real.sqrt ((n / 4 : ℕ) : ℝ) * (leftProportion X n ω - altLimit X ω) =
        Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - leftProportion X n ω) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
  have hm_eq : 4 * (n / 4) + n % 4 = n := by omega
  have hmod : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n % 4 ≤ 3)
  have hstep := abs_leftProportion_add_sub_le_div_sum (X := X) (n := 4 * (n / 4)) (k := n % 4)
    (ω := ω) fun j _ ↦ hv _
  rw [hm_eq, segmentWeight_sum_eq fun j _ ↦ hv j, ← altMartingale_def] at hstep
  have hden : ((4 * (n / 4) : ℕ) : ℝ) + 2 = 4 * ((n / 4 : ℕ) : ℝ) + 2 := by push_cast; ring
  rw [hden] at hstep
  calc Real.sqrt ((n / 4 : ℕ) : ℝ) * |leftProportion X n ω - altMartingale X (n / 4) ω|
      ≤ Real.sqrt ((n / 4 : ℕ) : ℝ) * (((n % 4 : ℕ) : ℝ) / (4 * ((n / 4 : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((n / 4 : ℕ) : ℝ) * (3 / (4 * ((n / 4 : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmod (by positivity))
          (Real.sqrt_nonneg _)
    _ = 3 * Real.sqrt ((n / 4 : ℕ) : ℝ) / (4 * ((n / 4 : ℕ) : ℝ) + 2) := by ring

private theorem ae_tendsto_sqrt_div_four_sub_sqrt_mul_div_two (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Real.sqrt ((n / 4 : ℕ) : ℝ) * (leftProportion X n ω - altLimit X ω) -
      (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω))
      atTop (𝓝 0) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  filter_upwards [h.ae_tendsto_abs_leftProportion_sub_altLimit] with ω hω
  have hdiff_bd : ∀ n : ℕ, |Real.sqrt ((n / 4 : ℕ) : ℝ) - Real.sqrt n / 2| ≤ 1 := fun n ↦ by
    have hn_le : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      have : 4 * ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * (n / 4) ≤ n)
      linarith
    have hsqrt_eq : Real.sqrt ((n : ℝ) / 4) = Real.sqrt n / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg n), hsqrt4]
    have hsqrt_le : Real.sqrt ((n / 4 : ℕ) : ℝ) ≤ Real.sqrt n / 2 :=
      (Real.sqrt_le_sqrt hn_le).trans_eq hsqrt_eq
    have hsqrt_ge : Real.sqrt n / 2 - 1 ≤ Real.sqrt ((n / 4 : ℕ) : ℝ) := by
      have hsub1 : (n : ℝ) / 4 - 1 ≤ ((n / 4 : ℕ) : ℝ) := by
        have : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by
          exact_mod_cast (by omega : n ≤ 4 * (n / 4) + 3)
        linarith
      by_cases hn4 : (n : ℝ) / 4 < 1
      · have hsq1 : Real.sqrt n / 2 < 1 := by
          rw [← hsqrt_eq, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hn4
        linarith [Real.sqrt_nonneg ((n / 4 : ℕ) : ℝ)]
      · have h1le : 1 ≤ Real.sqrt ((n : ℝ) / 4) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hsq_le : (Real.sqrt ((n : ℝ) / 4) - 1) ^ 2 ≤ ((n / 4 : ℕ) : ℝ) := by
          have h1 : (Real.sqrt ((n : ℝ) / 4) - 1) ^ 2 ≤ Real.sqrt ((n : ℝ) / 4) ^ 2 - 1 := by
            nlinarith
          exact h1.trans (by rw [Real.sq_sqrt (by positivity)]; exact hsub1)
        have h_nonneg : 0 ≤ Real.sqrt ((n : ℝ) / 4) - 1 := sub_nonneg.mpr h1le
        have hle' := (Real.sqrt_sq h_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
        rwa [← hsqrt_eq]
    rw [abs_le]; constructor <;> linarith
  have hsqueeze : Tendsto (fun n : ℕ ↦
      ‖Real.sqrt ((n / 4 : ℕ) : ℝ) * (leftProportion X n ω - altLimit X ω) -
        (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hdiff_bd n))
      hω
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqueeze

/-- Weak convergence of `(1 / 2) √n (N_n - M_∞^{\mathrm{alt}})` to the mixture
`gaussianMixture P (fun ω ↦ (1 / 2) * altLimit X ω * (1 - altLimit X ω))`. -/
theorem tendstoInDistribution_sqrt_div_two_mul_leftProportion_sub_altLimit
    (h : IsAlternatingSegmentERRW X P) :
    let V : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω)
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
      (fun n ω ↦ (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω))
      atTop id (fun _ ↦ P) _
      (gaussianMixture P V)
      (isProbabilityMeasure_gaussianMixture P
        (((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
          (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable)) := by
  intro V
  have hdiv : Tendsto (fun n : ℕ ↦ n / 4) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨4 * b, fun m hm ↦ by omega⟩
  have hclt_div : AlmostSureCondConverges P
      (fun n ↦ proportionSubfiltration X h.measurable_X (n / 4))
      (fun n ↦ (proportionSubfiltration X h.measurable_X).le (n / 4))
      (fun n ω ↦ Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - altLimit X ω))
      (fun ω ↦ gaussianKernel (V ω)) := by
    rw [almostSureCondConverges_def]
    filter_upwards [(almostSureCondConverges_def _ _ _ _ _).mp h.altWalkersCLT_subfiltration] with
      ω hω
    exact hω.comp hdiv
  have hX_meas : ∀ n : ℕ, @AEMeasurable Ω ℝ _ mΩ
      (fun ω ↦ Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - altLimit X ω)) P :=
    fun n ↦ (((measurable_altMartingale h.measurable_X (n / 4)).sub
      (measurable_altLimit h.measurable_X)).const_mul _).aemeasurable
  have hY_meas : ∀ n : ℕ, @AEMeasurable Ω ℝ _ mΩ
      (fun ω ↦ (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω)) P :=
    fun n ↦ (((measurable_leftProportion h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _).aemeasurable
  have hκ_meas : @AEMeasurable Ω (ProbabilityMeasure ℝ) _ mΩ (fun ω ↦ gaussianKernel (V ω)) P :=
    (measurable_gaussianKernel.comp
      ((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
        (measurable_const.sub (measurable_altLimit h.measurable_X)))).aemeasurable
  have hsub_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ‖Real.sqrt ((n / 4 : ℕ) : ℝ) * (altMartingale X (n / 4) ω - altLimit X ω) -
        (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω)‖) atTop (𝓝 0) := by
    filter_upwards [h.ae_tendsto_sqrt_div_four_sub_leftProportion,
      h.ae_tendsto_sqrt_div_four_sub_sqrt_mul_div_two] with ω h1 h2
    have hsum := h1.add h2
    rw [add_zero] at hsum
    simpa [sub_add_sub_cancel] using hsum.norm
  have hres := tendstoInDistribution_of_almostSureCondConverges_sub_zero hclt_div hX_meas hY_meas
    hκ_meas hsub_ae
  have _ : IsProbabilityMeasure (gaussianMixture P V) :=
    isProbabilityMeasure_gaussianMixture P
      (((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
        (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable)
  have _ : IsProbabilityMeasure (condMixture P (fun ω ↦ gaussianKernel (V ω))) :=
    isProbabilityMeasure_condMixture P hκ_meas
  refine ⟨hres.forall_aemeasurable, aemeasurable_id, ?_⟩
  have ht := hres.tendsto
  have hlim : (⟨(condMixture P (fun ω ↦ gaussianKernel (V ω))).map id, inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianMixture P V).map id, inferInstance⟩ :=
    Subtype.ext (by simp only [gaussianMixture_def])
  rwa [hlim] at ht

/-- Weak convergence of `√n (N_n - M_∞^{\mathrm{alt}})` to the rescaled Gaussian mixture
`gaussianMixture P (fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω))` (repairing the variance
scaling factor in `main.tex`, lines 771--774, where `M_n^{\mathrm{alt}} = N_{4n}`). -/
theorem tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit
    (h : IsAlternatingSegmentERRW X P) :
    let V2 : Ω → ℝ := fun ω ↦ 2 * altLimit X ω * (1 - altLimit X ω)
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ Ω) (fun _ ↦ mΩ) _ _ _ _
      (fun n ω ↦ Real.sqrt n * (leftProportion X n ω - altLimit X ω))
      atTop id (fun _ ↦ P) _
      (gaussianMixture P V2) (isProbabilityMeasure_gaussianMixture P
        (((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
          (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable)) := by
  intro V2
  let V : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω)
  have hV_ae : @AEMeasurable Ω ℝ _ mΩ V P :=
    ((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
      (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable
  have hV2_ae : @AEMeasurable Ω ℝ _ mΩ V2 P :=
    (((measurable_const.mul (measurable_altLimit h.measurable_X)).mul
      (measurable_const.sub (measurable_altLimit h.measurable_X))).aemeasurable)
  have _ : IsProbabilityMeasure (gaussianMixture P V) :=
    isProbabilityMeasure_gaussianMixture P hV_ae
  have _ : IsProbabilityMeasure (gaussianMixture P V2) :=
    isProbabilityMeasure_gaussianMixture P hV2_ae
  let g : ℝ → ℝ := fun x ↦ 2 * x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hcomp :=
    (h.tendstoInDistribution_sqrt_div_two_mul_leftProportion_sub_altLimit).continuous_comp hg
  have hmap_eq : (gaussianMixture P V).map g = gaussianMixture P V2 := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [show g = ((2 : ℝ) * ·) from rfl, charFun_map_mul,
      charFun_gaussianMixture P hV_ae (2 * t), charFun_gaussianMixture P hV2_ae t]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    have hV_nn : 0 ≤ V ω := altCLTVar_nonneg X ω
    have hV2_nn : 0 ≤ V2 ω :=
      mul_nonneg (mul_nonneg (by norm_num) (altLimit_nonneg X ω))
        (sub_nonneg.mpr (altLimit_le_one X ω))
    have hcastV : ((Real.toNNReal (V ω) : ℝ≥0) : ℂ) = (V ω : ℂ) := by
      exact_mod_cast Real.coe_toNNReal (V ω) hV_nn
    have hcastV2 : ((Real.toNNReal (V2 ω) : ℝ≥0) : ℂ) = (V2 ω : ℂ) := by
      exact_mod_cast Real.coe_toNNReal (V2 ω) hV2_nn
    change Complex.exp (-(((Real.toNNReal (V ω) : ℝ≥0) : ℂ) * ((2 * t : ℝ) : ℂ) ^ 2 / 2)) =
        Complex.exp (-(((Real.toNNReal (V2 ω) : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2))
    rw [hcastV, hcastV2]
    congr 1
    have hreal : -(V ω * (2 * t) ^ 2 / 2) = -(V2 ω * t ^ 2 / 2) := by
      dsimp only [V, V2]; ring
    exact_mod_cast hreal
  have hY_meas : ∀ n : ℕ, @AEMeasurable Ω ℝ _ mΩ
      (fun ω ↦ Real.sqrt n * (leftProportion X n ω - altLimit X ω)) P := fun n ↦
    ((measurable_leftProportion h.measurable_X n).sub
      (measurable_altLimit h.measurable_X)).const_mul _ |>.aemeasurable
  refine ⟨hY_meas, aemeasurable_id, ?_⟩
  have ht := hcomp.tendsto
  have hfun : (fun n : ℕ ↦ (⟨P.map (g ∘ fun ω ↦
      (Real.sqrt n / 2) * (leftProportion X n ω - altLimit X ω)), inferInstance⟩ :
      ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ (⟨P.map (fun ω ↦
        Real.sqrt n * (leftProportion X n ω - altLimit X ω)), inferInstance⟩ :
      ProbabilityMeasure ℝ) := by
    ext1 n
    refine Subtype.ext (congrArg (P.map ·) (funext fun ω ↦ ?_))
    dsimp only [Function.comp_apply, g]; ring
  have hlim : (⟨(gaussianMixture P V).map (g ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianMixture P V2).map id, inferInstance⟩ :=
    Subtype.ext (by simp only [Function.comp_id, Measure.map_id, hmap_eq])
  rw [hfun, hlim] at ht
  exact ht

end IsAlternatingSegmentERRW

/-! ### Unconditional Canonical Specializations on `(multiCoord, alternatingSegmentMeasure)` -/

/-- Unconditional canonical almost sure conditional CLT along `proportionSubfiltration` on
`(multiCoord, alternatingSegmentMeasure)` (`thm:main-alternating` (ii), `eq:altwalkersclt`). -/
theorem altWalkersCLT_subfiltration_canonical :
    AlmostSureCondConverges alternatingSegmentMeasure
      (fun n ↦ proportionSubfiltration (multiCoord (K := 2)) measurable_multiCoord n)
      (proportionSubfiltration (multiCoord (K := 2)) measurable_multiCoord).le
      (fun n ω ↦ Real.sqrt n * (altMartingale multiCoord n ω - altLimit multiCoord ω))
      (fun ω ↦ gaussianKernel
        ((1 / 2 : ℝ) * altLimit multiCoord ω * (1 - altLimit multiCoord ω))) :=
  isAlternatingSegmentERRW_canonical.altWalkersCLT_subfiltration

/-- Unconditional canonical almost sure conditional CLT along `proportionFiltration` on
`(multiCoord, alternatingSegmentMeasure)` (`thm:main-alternating` (ii), `eq:altwalkersclt`). -/
theorem altWalkersCLT_proportionFiltration_canonical :
    AlmostSureCondConverges alternatingSegmentMeasure
      (fun n ↦ proportionFiltration (multiCoord (K := 2)) measurable_multiCoord n)
      (proportionFiltration (multiCoord (K := 2)) measurable_multiCoord).le
      (fun n ω ↦ Real.sqrt n * (altMartingale multiCoord n ω - altLimit multiCoord ω))
      (fun ω ↦ gaussianKernel
        ((1 / 2 : ℝ) * altLimit multiCoord ω * (1 - altLimit multiCoord ω))) :=
  isAlternatingSegmentERRW_canonical.altWalkersCLT_proportionFiltration

/-- Unconditional canonical weak convergence of `√n (N_n - M_∞^{\mathrm{alt}})` to the mixture
`gaussianMixture alternatingSegmentMeasure (fun ω ↦ 2 * altLimit multiCoord ω * (1 - altLimit
multiCoord ω))`. -/
theorem tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit_canonical :
    @TendstoInDistribution ℕ ℝ ℝ (fun _ ↦ MultiPathSpace 2) (fun _ ↦ inferInstance) _ _ _ _
      (fun n ω ↦ Real.sqrt n * (leftProportion multiCoord n ω - altLimit multiCoord ω))
      atTop id (fun _ ↦ alternatingSegmentMeasure) _
      (gaussianMixture alternatingSegmentMeasure
        (fun ω ↦ 2 * altLimit multiCoord ω * (1 - altLimit multiCoord ω)))
      (isProbabilityMeasure_gaussianMixture alternatingSegmentMeasure
        (((measurable_const.mul (measurable_altLimit measurable_multiCoord)).mul
          (measurable_const.sub (measurable_altLimit measurable_multiCoord))).aemeasurable)) :=
  isAlternatingSegmentERRW_canonical.tendstoInDistribution_sqrt_mul_leftProportion_sub_altLimit

end Papers.arxiv_2311_08796

end
