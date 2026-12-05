module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Nagar, Mario Fernández-Pendás,
   Jesús María Sanz-Serna, Elena Akhmatskaya, "Adaptive multi-stage integration schemes for
   Hamiltonian Monte Carlo", arXiv:2307.02096 (v1), https://arxiv.org/abs/2307.02096v1, DOI:
   https://doi.org/10.1016/j.jcp.2024.112800. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_02096/README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ThreeStageSplitting.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ThreeStageSplitting.Stability
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Expectation
public import Mathlib.Topology.Order.Compact

/-!
# Canonical 2-Stage and 3-Stage Splitting Schemes and AIA / s-AIA Minimax Existence

Formalization of Sections 3.2–3.3, Section 4.1 (`eq:boptsAIA`), Table 1 (`tab:IntegratorsTable`),
and Appendix A of Nagar, Fernández-Pendás, Sanz-Serna, and Akhmatskaya (*Adaptive multi-stage
integration schemes for Hamiltonian Monte Carlo*, `arXiv:2307.02096v1`):
1. **Canonical 2-Stage & 3-Stage Schemes (`sec:ExamplesTwoThreeStageSchemes`,
   `tab:IntegratorsTable`)**: Parameters `bVV2`, `bBCSS2`, `bME2`, `bVV3`, `aVV3`, `bBCSS3`,
   `aBCSS3`, `bME3`, `aME3`, consistency and time-symmetry of the resulting palindromic splitting
   weights, the 3-stage hyperbola locus `6ab - 2a - b + 1/2 = 0`, the sixth-order truncation
   condition for `ME3`, and Appendix A energy-error formulas.
2. **Stability Limits & Table 1 Erratum Witness (`tab:IntegratorsTable`)**:
   Exact stability limits for `VV2` (`4`) and `VV3` (`6`), sharp rational enclosures for
   `BCSS2` (`(2.634, 2.635)`), `ME2` (`(2.553, 2.554)`), `BCSS3` (`(4.661, 4.662)`), and
   `ME3` (`(4.583, 4.584)`), and a counterexample witness at `h = 2.54` showing that `ME2`
   remains linearly stable beyond Table 1's reported `(0, 2.533)`.
3. **Small-`h` Fourth-Order Asymptotics (`eq:HamiltonianTruncationError`)**:
   Exact $\mathcal{O}(h^4)$ limits of `bcssRhoReal h b / h ^ 4` and `bcssRho3Real h b / h ^ 4`
   as `h → 0`.
4. **AIA & s-AIA Minimax Optimal Coefficient Existence & Abort Theorems (`alg:AIA`,
   `eq:boptsAIA`)**: Joint continuity of the expected energy-error bounds $\rho_2(h, b)$ and
   $\rho_3(h, b)$ on sub-stability compact rectangles, continuity and attainment of minimizers
   for `twoStageWorstCaseRho` and `threeStageWorstCaseRho` (including `[bME2, bBCSS2]`,
   `[bME2, bVV2]`, `[bME3, bBCSS3]`, `[bME3, bVV3]`), and abort theorems for $\overline{h} \ge 4$
   and $\overline{h} \ge 6$.
-/

public section
noncomputable section
open Filter
open scoped Matrix Topology
namespace Papers.arxiv_2307_02096

/-! ### 1. Canonical 2-Stage and 3-Stage Schemes (`tab:IntegratorsTable`) -/

section CanonicalSchemes

/-- 2-stage Velocity Verlet (VV2) coefficient `b = 1 / 4` (`tab:IntegratorsTable`). -/
def bVV2 : ℝ := 1 / 4
/-- Definitional unfolding of `bVV2`. -/
theorem bVV2_def : bVV2 = 1 / 4 := by dsimp [bVV2]

/-- 2-stage BCSS (BCSS2) coefficient `b = 0.211781` (`tab:IntegratorsTable`). -/
def bBCSS2 : ℝ := 211781 / 1000000
/-- Definitional unfolding of `bBCSS2`. -/
theorem bBCSS2_def : bBCSS2 = 211781 / 1000000 := by dsimp [bBCSS2]

/-- 2-stage Minimum Error (ME2) coefficient `b = 0.193183` (`tab:IntegratorsTable`). -/
def bME2 : ℝ := 193183 / 1000000
/-- Definitional unfolding of `bME2`. -/
theorem bME2_def : bME2 = 193183 / 1000000 := by dsimp [bME2]

/-- 3-stage Velocity Verlet (VV3) kick coefficient `b = 1 / 6` (`tab:IntegratorsTable`). -/
def bVV3 : ℝ := 1 / 6
/-- Definitional unfolding of `bVV3`. -/
theorem bVV3_def : bVV3 = 1 / 6 := by dsimp [bVV3]

/-- 3-stage Velocity Verlet (VV3) drift coefficient `a = 1 / 3` (`tab:IntegratorsTable`). -/
def aVV3 : ℝ := 1 / 3
/-- Definitional unfolding of `aVV3`. -/
theorem aVV3_def : aVV3 = 1 / 3 := by dsimp [aVV3]

/-- 3-stage BCSS (BCSS3) kick coefficient `b = 0.118880` (`tab:IntegratorsTable`). -/
def bBCSS3 : ℝ := 118880 / 1000000
/-- Definitional unfolding of `bBCSS3`. -/
theorem bBCSS3_def : bBCSS3 = 118880 / 1000000 := by dsimp [bBCSS3]

/-- 3-stage BCSS (BCSS3) drift coefficient `a = 0.296195` (`tab:IntegratorsTable`). -/
def aBCSS3 : ℝ := 296195 / 1000000
/-- Definitional unfolding of `aBCSS3`. -/
theorem aBCSS3_def : aBCSS3 = 296195 / 1000000 := by dsimp [aBCSS3]

/-- 3-stage Minimum Error (ME3) kick coefficient `b = 0.108991` (`tab:IntegratorsTable`). -/
def bME3 : ℝ := 108991 / 1000000
/-- Definitional unfolding of `bME3`. -/
theorem bME3_def : bME3 = 108991 / 1000000 := by dsimp [bME3]

/-- 3-stage Minimum Error (ME3) drift coefficient `a = 0.290486` (`tab:IntegratorsTable`). -/
def aME3 : ℝ := 290486 / 1000000
/-- Definitional unfolding of `aME3`. -/
theorem aME3_def : aME3 = 290486 / 1000000 := by dsimp [aME3]

/-- Ordering `0 < bME2 < bBCSS2 < bVV2 < 1 / 2` among canonical 2-stage parameters. -/
theorem twoStage_canonical_ordering :
    0 < bME2 ∧ bME2 < bBCSS2 ∧ bBCSS2 < bVV2 ∧ bVV2 < 1 / 2 := by
  rw [bME2_def, bBCSS2_def, bVV2_def]; norm_num

/-- Ordering `0 < bME3 < bBCSS3 < bVV3 < 1 / 4` and `a ∈ (0, 1 / 2)` for canonical 3-stage
schemes. -/
theorem threeStage_canonical_ordering :
    0 < bME3 ∧ bME3 < bBCSS3 ∧ bBCSS3 < bVV3 ∧ bVV3 < 1 / 4 ∧
      aME3 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ aBCSS3 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      aVV3 ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  rw [bME3_def, bBCSS3_def, bVV3_def, aME3_def, aBCSS3_def, aVV3_def]
  simp only [Set.mem_Ioo]; norm_num

/-- Consistency and time-symmetry of the canonical 2-stage schemes `VV2`, `BCSS2`, and `ME2`. -/
theorem canonical_twoStageWeights_consistent_and_symmetric :
    (SeparableSplitting.IsConsistentWeights (NumericalAnalysis.twoStageWeights bVV2) ∧
      SeparableSplitting.IsTimeSymmetricWeights (NumericalAnalysis.twoStageWeights bVV2)) ∧
    (SeparableSplitting.IsConsistentWeights (NumericalAnalysis.twoStageWeights bBCSS2) ∧
      SeparableSplitting.IsTimeSymmetricWeights (NumericalAnalysis.twoStageWeights bBCSS2)) ∧
    (SeparableSplitting.IsConsistentWeights (NumericalAnalysis.twoStageWeights bME2) ∧
      SeparableSplitting.IsTimeSymmetricWeights (NumericalAnalysis.twoStageWeights bME2)) :=
  ⟨⟨NumericalAnalysis.isConsistentWeights_twoStageWeights _,
      NumericalAnalysis.isTimeSymmetricWeights_twoStageWeights _⟩,
   ⟨NumericalAnalysis.isConsistentWeights_twoStageWeights _,
      NumericalAnalysis.isTimeSymmetricWeights_twoStageWeights _⟩,
   ⟨NumericalAnalysis.isConsistentWeights_twoStageWeights _,
      NumericalAnalysis.isTimeSymmetricWeights_twoStageWeights _⟩⟩

/-- Consistency and time-symmetry of the canonical 3-stage schemes `VV3`, `BCSS3`, and `ME3`. -/
theorem canonical_threeStageWeights_consistent_and_symmetric :
    (SeparableSplitting.IsConsistentWeights (NumericalAnalysis.threeStageWeights aVV3 bVV3) ∧
      SeparableSplitting.IsTimeSymmetricWeights
        (NumericalAnalysis.threeStageWeights aVV3 bVV3)) ∧
    (SeparableSplitting.IsConsistentWeights
        (NumericalAnalysis.threeStageWeights aBCSS3 bBCSS3) ∧
      SeparableSplitting.IsTimeSymmetricWeights
        (NumericalAnalysis.threeStageWeights aBCSS3 bBCSS3)) ∧
    (SeparableSplitting.IsConsistentWeights (NumericalAnalysis.threeStageWeights aME3 bME3) ∧
      SeparableSplitting.IsTimeSymmetricWeights
        (NumericalAnalysis.threeStageWeights aME3 bME3)) :=
  ⟨⟨NumericalAnalysis.isConsistentWeights_threeStageWeights _ _,
      NumericalAnalysis.isTimeSymmetricWeights_threeStageWeights _ _⟩,
   ⟨NumericalAnalysis.isConsistentWeights_threeStageWeights _ _,
      NumericalAnalysis.isTimeSymmetricWeights_threeStageWeights _ _⟩,
   ⟨NumericalAnalysis.isConsistentWeights_threeStageWeights _ _,
      NumericalAnalysis.isTimeSymmetricWeights_threeStageWeights _ _⟩⟩

/-- `VV3` lies exactly on the 3-stage stability hyperbola `6ab - 2a - b + 1/2 = 0`
(`Manuscript.tex:265`). -/
theorem isThreeStageHyperbola_vv3 : NumericalAnalysis.IsThreeStageHyperbola aVV3 bVV3 := by
  rw [aVV3_def, bVV3_def]; exact NumericalAnalysis.isThreeStageHyperbola_vv3

/-- `aBCSS3 = 0.296195` matches the hyperbola value `a(bBCSS3)` to within `10⁻⁷`. -/
theorem threeStageHyperbolaA_bcss3_approx :
    |NumericalAnalysis.threeStageHyperbolaA bBCSS3 - aBCSS3| < 1 / 10000000 := by
  rw [NumericalAnalysis.threeStageHyperbolaA_def, bBCSS3_def, aBCSS3_def]; norm_num

/-- `aME3 = 0.290486` matches the hyperbola value `a(bME3)` to within `10⁻⁶`. -/
theorem threeStageHyperbolaA_me3_approx :
    |NumericalAnalysis.threeStageHyperbolaA bME3 - aME3| < 1 / 1000000 := by
  rw [NumericalAnalysis.threeStageHyperbolaA_def, bME3_def, aME3_def]; norm_num

/-- Sixth-order truncation error condition (`Manuscript.tex:302`): at `bME3 = 0.108991`, the
fourth-order energy-error polynomial `threeStageHyperbolaNumPoly 0 bME3` vanishes to `< 10⁻⁶`. -/
theorem me3_fourth_order_coeff_small :
    |NumericalAnalysis.threeStageHyperbolaNumPoly 0 bME3| < 1 / 1000000 := by
  rw [NumericalAnalysis.threeStageHyperbolaNumPoly_apply, bME3_def]; norm_num

/-- Appendix A (`eq:rhoDefinition`, `eq:rho2stage`): for `h ≠ 0` and
`0 < twoStageStabilityDenom h b`, `(B_h - C_h)^2 / (2 B_h C_h)` equals `bcssRhoReal h b`. -/
theorem appendixA_twoStage_rho_eq {h b : ℝ} (hh : h ≠ 0)
    (hden : 0 < NumericalAnalysis.twoStageStabilityDenom h b) :
    (NumericalAnalysis.twoStageOscB h b - NumericalAnalysis.twoStageOscC h b) ^ 2 /
        (2 * (NumericalAnalysis.twoStageOscB h b * NumericalAnalysis.twoStageOscC h b)) =
      NumericalAnalysis.bcssRhoReal h b :=
  NumericalAnalysis.div_two_mul_eq_bcssRhoReal hh hden

/-- Appendix A (`eq:rhoDefinition`, `eq:rho3stage`): along the hyperbola `a = a(b)`,
`(B_h + C_h)^2 / (2 (1 - A_h^2))` equals `bcssRho3Real h b` away from resonances. -/
theorem appendixA_threeStage_rho_eq {h b : ℝ} (hb : b ≠ 1 / 3) (hh : h ≠ 0)
    (hden : 0 < NumericalAnalysis.threeStageHyperbolaDenom h b)
    (hres : (4 * b ^ 2 - 4 * b + 1) * h ^ 2 + 24 * b - 8 ≠ 0) :
    (NumericalAnalysis.threeStageOscB h (NumericalAnalysis.threeStageHyperbolaA b) b +
        NumericalAnalysis.threeStageOscC h (NumericalAnalysis.threeStageHyperbolaA b) b) ^ 2 /
      (2 *
        (1 - NumericalAnalysis.threeStageOscA h (NumericalAnalysis.threeStageHyperbolaA b) b ^ 2)) =
      NumericalAnalysis.bcssRho3Real h b :=
  NumericalAnalysis.bcssRho3Real_eq_div hb hh hden hres

end CanonicalSchemes

/-! ### 2. Stability Interval Limits and Table 1 Erratum Witness (`tab:IntegratorsTable`) -/

section StabilityBounds

private lemma twoStageStabilityLimit_eq_sqrt_of_lt_quarter {b : ℝ} (hb : b < 1 / 4) :
    NumericalAnalysis.twoStageStabilityLimit b = Real.sqrt (2 / (1 / 2 - b)) := by
  have hq : b ≠ 1 / 4 := hb.ne
  have hmax : max b (1 / 2 - b) = 1 / 2 - b := max_eq_right (by linarith)
  simp only [NumericalAnalysis.twoStageStabilityLimit_def, hq, ↓reduceIte, hmax]

private lemma threeStageStabilityLimit_eq_sqrt_of_lt_sixth {b : ℝ} (hb : b < 1 / 6) :
    NumericalAnalysis.threeStageStabilityLimit b =
      Real.sqrt ((1 - 3 * b) ^ 2 / ((1 / 4 - b) * (1 / 2 - b) ^ 2)) := by
  have hne : b ≠ 1 / 6 := hb.ne
  have hle : b ≤ 1 / 6 := hb.le
  simp only [NumericalAnalysis.threeStageStabilityLimit_apply, hne, hle, ↓reduceIte]
  congr 1
  have hden1 : (b - 1 / 4) * (b - 1 / 2) ^ 2 ≠ 0 := by nlinarith
  have hden2 : (1 / 4 - b) * (1 / 2 - b) ^ 2 ≠ 0 := by nlinarith
  rw [div_eq_div_iff hden1 hden2]; ring

/-- `VV2` has stability limit `4` (`tab:IntegratorsTable`). -/
theorem twoStageStabilityLimit_vv2 : NumericalAnalysis.twoStageStabilityLimit bVV2 = 4 := by
  rw [bVV2_def]; exact NumericalAnalysis.twoStageStabilityLimit_quarter

/-- `BCSS2` (`b = 0.211781`) has stability limit in `(2.634, 2.635)` (`tab:IntegratorsTable`). -/
theorem twoStageStabilityLimit_bcss2_mem :
    NumericalAnalysis.twoStageStabilityLimit bBCSS2 ∈ Set.Ioo (2634 / 1000 : ℝ) (2635 / 1000) := by
  rw [twoStageStabilityLimit_eq_sqrt_of_lt_quarter (by rw [bBCSS2_def]; norm_num), bBCSS2_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2634 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2635 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `ME2` (`b = 0.193183`) has exact stability limit in `(2.553, 2.554)`. -/
theorem twoStageStabilityLimit_me2_mem :
    NumericalAnalysis.twoStageStabilityLimit bME2 ∈ Set.Ioo (2553 / 1000 : ℝ) (2554 / 1000) := by
  rw [twoStageStabilityLimit_eq_sqrt_of_lt_quarter (by rw [bME2_def]; norm_num), bME2_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2553 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2554 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Table 1 Erratum Discrepancy Witness (`Manuscript.tex:314`, `tab:IntegratorsTable`)**:
Table 1 reports the stability interval of 2-stage Minimum Error (`bME2 = 0.193183`) as `(0, 2.533)`,
whereas `twoStageStabilityLimit bME2 ∈ (2.553, 2.554)`. At `h = 2.54 > 2.533`, the stability
denominator remains strictly positive and every harmonic-oscillator trajectory stays uniformly
bounded for all iterates `I : ℕ`. -/
theorem erratum_tab1_me2_stability_limit :
    (2533 / 1000 : ℝ) < NumericalAnalysis.twoStageStabilityLimit bME2 ∧
    0 < NumericalAnalysis.twoStageStabilityDenom (254 / 100) bME2 ∧
    ∀ v : Fin 2 → ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ I : ℕ, ‖NumericalAnalysis.twoStageOscillatorMatrix (254 / 100) bME2 ^ I *ᵥ v‖ ≤ C := by
  have hlim := twoStageStabilityLimit_me2_mem.1
  have hlt254 : (254 / 100 : ℝ) < NumericalAnalysis.twoStageStabilityLimit bME2 := by linarith
  refine ⟨by linarith, ?_,
    NumericalAnalysis.twoStageOscillatorMatrix_pow_bounded_of_lt_limit (by norm_num) hlt254⟩
  rw [NumericalAnalysis.twoStageStabilityDenom_def, bME2_def]; norm_num

/-- `VV3` has stability limit `6` (`tab:IntegratorsTable`). -/
theorem threeStageStabilityLimit_vv3 : NumericalAnalysis.threeStageStabilityLimit bVV3 = 6 := by
  rw [bVV3_def]; exact NumericalAnalysis.threeStageStabilityLimit_vv3

/-- `BCSS3` (`b = 0.118880`) has stability limit in `(4.661, 4.662)` (`tab:IntegratorsTable`). -/
theorem threeStageStabilityLimit_bcss3_mem :
    NumericalAnalysis.threeStageStabilityLimit bBCSS3 ∈
      Set.Ioo (4661 / 1000 : ℝ) (4662 / 1000) := by
  rw [threeStageStabilityLimit_eq_sqrt_of_lt_sixth (by rw [bBCSS3_def]; norm_num), bBCSS3_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4661 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4662 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- `ME3` (`b = 0.108991`) has stability limit in `(4.583, 4.584)` (`tab:IntegratorsTable`). -/
theorem threeStageStabilityLimit_me3_mem :
    NumericalAnalysis.threeStageStabilityLimit bME3 ∈ Set.Ioo (4583 / 1000 : ℝ) (4584 / 1000) := by
  rw [threeStageStabilityLimit_eq_sqrt_of_lt_sixth (by rw [bME3_def]; norm_num), bME3_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4583 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4584 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end StabilityBounds

/-! ### 3. Small-`h` Fourth-Order Energy-Error Asymptotics (`eq:HamiltonianTruncationError`) -/

section SmallHAsymptotics

/-- Leading $\mathcal{O}(h^4)$ coefficient of the 2-stage energy-error bound `bcssRhoReal h b` as
`h → 0` for `b ≠ 1 / 4` (`Manuscript.tex:288-290`). -/
theorem tendsto_bcssRhoReal_div_pow_four {b : ℝ} (hb : b ≠ 1 / 4) :
    Tendsto (fun h ↦ NumericalAnalysis.bcssRhoReal h b / h ^ 4) (𝓝[≠] 0)
      (𝓝 ((4 * b ^ 2 - 6 * b + 1) ^ 2 / 32)) := by
  have hcont_den : Continuous (fun h : ℝ ↦ NumericalAnalysis.twoStageStabilityDenom h b) := by
    simp_rw [NumericalAnalysis.twoStageStabilityDenom_def]; fun_prop
  have hden0 : 0 < NumericalAnalysis.twoStageStabilityDenom 0 b := by
    rw [NumericalAnalysis.twoStageStabilityDenom_zero]; norm_num
  have hev_den : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < NumericalAnalysis.twoStageStabilityDenom h b :=
    hcont_den.continuousAt.eventually (lt_mem_nhds hden0)
  have hev_eq : (fun h ↦ NumericalAnalysis.bcssRhoReal h b / h ^ 4) =ᶠ[𝓝[≠] 0]
      (fun h ↦ (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
        (8 * NumericalAnalysis.twoStageStabilityDenom h b)) := by
    filter_upwards [nhdsWithin_le_nhds hev_den, self_mem_nhdsWithin] with h hden hh0
    have hne : h ≠ 0 := hh0
    simp only [NumericalAnalysis.bcssRhoReal_def, hb, hden, ↓reduceIte]
    field_simp [hne]
  refine Tendsto.congr' hev_eq.symm (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hlim : Tendsto (fun h : ℝ ↦
        (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
          (8 * NumericalAnalysis.twoStageStabilityDenom h b)) (𝓝 0)
      (𝓝 ((2 * b ^ 2 * (1 / 2 - b) * 0 ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2 /
        (8 * NumericalAnalysis.twoStageStabilityDenom 0 b))) :=
    ((by fun_prop : Continuous fun h : ℝ ↦
        (2 * b ^ 2 * (1 / 2 - b) * h ^ 2 + 4 * b ^ 2 - 6 * b + 1) ^ 2).tendsto 0).div
      ((continuous_const.mul hcont_den).tendsto 0) (by linarith)
  simpa only [NumericalAnalysis.twoStageStabilityDenom_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, show (8 : ℝ) * 4 = 32 by norm_num] using hlim

/-- Leading $\mathcal{O}(h^4)$ coefficient of the 3-stage hyperbola energy-error bound
`bcssRho3Real h b` as `h → 0` for `b ∈ (0, 1/4)` with `b ≠ 1/6` (`Manuscript.tex:301-303`). -/
theorem tendsto_bcssRho3Real_div_pow_four {b : ℝ} (hb₀ : 0 < b) (hb₄ : b < 1 / 4)
    (hb16 : b ≠ 1 / 6) :
    Tendsto (fun h ↦ NumericalAnalysis.bcssRho3Real h b / h ^ 4) (𝓝[≠] 0)
      (𝓝 (NumericalAnalysis.threeStageHyperbolaNumPoly 0 b ^ 2 /
        (2 * NumericalAnalysis.threeStageHyperbolaDenom 0 b))) := by
  have hcont_den : Continuous (fun h : ℝ ↦ NumericalAnalysis.threeStageHyperbolaDenom h b) := by
    simp_rw [NumericalAnalysis.threeStageHyperbolaDenom_def]; fun_prop
  have hcont_num : Continuous (fun h : ℝ ↦ NumericalAnalysis.threeStageHyperbolaNumPoly h b) := by
    simp_rw [NumericalAnalysis.threeStageHyperbolaNumPoly_def]; fun_prop
  have hden0 : 0 < NumericalAnalysis.threeStageHyperbolaDenom 0 b := by
    rw [NumericalAnalysis.threeStageHyperbolaDenom_apply]
    have heq : (3 * b - b * 0 ^ 2 * (b - 1 / 4) - 1) *
        (1 - 3 * b - b * 0 ^ 2 * (b - 1 / 2) ^ 2) *
        (-9 * b ^ 2 + 6 * b - 0 ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) =
        (1 - 3 * b) ^ 4 := by ring
    rw [heq]; exact pow_pos (by linarith) 4
  have hev_den : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < NumericalAnalysis.threeStageHyperbolaDenom h b :=
    hcont_den.continuousAt.eventually (lt_mem_nhds hden0)
  have hev_eq : (fun h ↦ NumericalAnalysis.bcssRho3Real h b / h ^ 4) =ᶠ[𝓝[≠] 0]
      (fun h ↦ NumericalAnalysis.threeStageHyperbolaNumPoly h b ^ 2 /
        (2 * NumericalAnalysis.threeStageHyperbolaDenom h b)) := by
    filter_upwards [nhdsWithin_le_nhds hev_den, self_mem_nhdsWithin] with h hden hh0
    have hne : h ≠ 0 := hh0
    simp only [NumericalAnalysis.bcssRho3Real_apply, hb16, hden, ↓reduceIte]
    field_simp [hne]
  refine Tendsto.congr' hev_eq.symm (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  exact ((hcont_num.pow 2).tendsto 0).div
    ((continuous_const.mul hcont_den).tendsto 0) (by linarith)

end SmallHAsymptotics

/-! ### 4. AIA and s-AIA Minimax Optimal Coefficient Existence & Abort Theorems (`eq:boptsAIA`) -/

section MinimaxExistence

/-- Worst-case 2-stage energy-error bound `sup_{0 ≤ h ≤ hbar} ρ₂(h, b)` (`alg:AIA`,
`eq:boptsAIA`). -/
def twoStageWorstCaseRho (hbar b : ℝ) : ℝ :=
  sSup ((fun h ↦ NumericalAnalysis.bcssRhoReal h b) '' Set.Icc 0 hbar)

/-- Definitional unfolding of `twoStageWorstCaseRho`. -/
theorem twoStageWorstCaseRho_def (hbar b : ℝ) :
    twoStageWorstCaseRho hbar b =
      sSup ((fun h ↦ NumericalAnalysis.bcssRhoReal h b) '' Set.Icc 0 hbar) := by
  dsimp [twoStageWorstCaseRho]

/-- Worst-case 3-stage energy-error bound `sup_{0 ≤ h ≤ hbar} ρ₃(h, b)` (`eq:boptsAIA`). -/
def threeStageWorstCaseRho (hbar b : ℝ) : ℝ :=
  sSup ((fun h ↦ NumericalAnalysis.bcssRho3Real h b) '' Set.Icc 0 hbar)

/-- Definitional unfolding of `threeStageWorstCaseRho`. -/
theorem threeStageWorstCaseRho_def (hbar b : ℝ) :
    threeStageWorstCaseRho hbar b =
      sSup ((fun h ↦ NumericalAnalysis.bcssRho3Real h b) '' Set.Icc 0 hbar) := by
  dsimp [threeStageWorstCaseRho]

private lemma twoStageStabilityLimit_mono_lt_quarter {b₁ b₂ : ℝ} (hb₁₂ : b₁ ≤ b₂)
    (hb₂ : b₂ < 1 / 4) :
    NumericalAnalysis.twoStageStabilityLimit b₁ ≤ NumericalAnalysis.twoStageStabilityLimit b₂ := by
  rw [twoStageStabilityLimit_eq_sqrt_of_lt_quarter (hb₁₂.trans_lt hb₂),
    twoStageStabilityLimit_eq_sqrt_of_lt_quarter hb₂]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

private lemma twoStageStabilityDenom_pos_on_rect {hbar b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1 / 4)
    (hlim : hbar < NumericalAnalysis.twoStageStabilityLimit b₁)
    (hq : b₂ = 1 / 4 → hbar < 2 * Real.sqrt 2)
    {h b : ℝ} (hh : h ∈ Set.Icc 0 hbar) (hb : b ∈ Set.Icc b₁ b₂) :
    0 < NumericalAnalysis.twoStageStabilityDenom h b := by
  rcases eq_or_lt_of_le hh.1 with rfl | hhpos
  · rw [NumericalAnalysis.twoStageStabilityDenom_zero]; norm_num
  · have hb_le_14 : b ≤ 1 / 4 := hb.2.trans hb₂
    have hsq : h ^ 2 < 2 / max b (1 / 2 - b) := by
      have hmax : max b (1 / 2 - b) = 1 / 2 - b := max_eq_right (by linarith)
      rw [hmax]
      by_cases hb14 : b = 1 / 4
      · have hb2_eq : b₂ = 1 / 4 := le_antisymm hb₂ (hb14 ▸ hb.2)
        have hh22 : h < 2 * Real.sqrt 2 := hh.2.trans_lt (hq hb2_eq)
        have hsq8 : h ^ 2 < 8 := by
          have : h ^ 2 < (2 * Real.sqrt 2) ^ 2 := sq_lt_sq' (by linarith) hh22
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hb14]; linarith
      · have hb_lt_14 : b < 1 / 4 := lt_of_le_of_ne hb_le_14 hb14
        have hlt_lim : h < NumericalAnalysis.twoStageStabilityLimit b :=
          hh.2.trans_lt (hlim.trans_le (twoStageStabilityLimit_mono_lt_quarter hb.1 hb_lt_14))
        rw [twoStageStabilityLimit_eq_sqrt_of_lt_quarter hb_lt_14] at hlt_lim
        have : h ^ 2 < (Real.sqrt (2 / (1 / 2 - b))) ^ 2 := sq_lt_sq' (by linarith) hlt_lim
        rwa [Real.sq_sqrt (div_nonneg (by norm_num) (by linarith))] at this
    exact (NumericalAnalysis.twoStageStabilityDenom_pos_of_lt hhpos hsq).1

/-- Joint continuity of `(h, b) ↦ bcssRhoReal h b` on `Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂`
whenever `0 ≤ hbar`, `b₁ ≤ b₂ ≤ 1 / 4`, `hbar < twoStageStabilityLimit b₁`, and
`b₂ = 1 / 4 → hbar < 2 * √2`. -/
theorem continuousOn_bcssRhoReal_prod {hbar b₁ b₂ : ℝ} (hb₂ : b₂ ≤ 1 / 4)
    (hlim : hbar < NumericalAnalysis.twoStageStabilityLimit b₁)
    (hq : b₂ = 1 / 4 → hbar < 2 * Real.sqrt 2) :
    ContinuousOn (fun p : ℝ × ℝ ↦ NumericalAnalysis.bcssRhoReal p.1 p.2)
      (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂) := by
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ NumericalAnalysis.bcssRhoReal p.1 p.2)
      (fun p : ℝ × ℝ ↦ p.1 ^ 4 * (2 * p.2 ^ 2 * (1 / 2 - p.2) * p.1 ^ 2 +
        4 * p.2 ^ 2 - 6 * p.2 + 1) ^ 2 /
        (8 * NumericalAnalysis.twoStageStabilityDenom p.1 p.2))
      (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂) := fun p hp ↦ by
    have hden := twoStageStabilityDenom_pos_on_rect hb₂ hlim hq hp.1 hp.2
    have hraw := (NumericalAnalysis.bcssRho_eq_bcssRhoRaw_of_pos hden).2
    simp only [NumericalAnalysis.bcssRhoRaw_def, hden, ↓reduceIte] at hraw
    exact (WithTop.coe_eq_coe.mp hraw).symm
  have hcont_den : Continuous fun p : ℝ × ℝ ↦
      8 * NumericalAnalysis.twoStageStabilityDenom p.1 p.2 := by
    simp_rw [NumericalAnalysis.twoStageStabilityDenom_def]; fun_prop
  refine ContinuousOn.congr
    (ContinuousOn.div (by fun_prop) hcont_den.continuousOn fun p hp ↦ ?_) heq
  exact (mul_pos (by norm_num)
    (twoStageStabilityDenom_pos_on_rect hb₂ hlim hq hp.1 hp.2)).ne'

private lemma threeStageStabilityLimit_mono_lt_sixth {b₁ b₂ : ℝ} (hb₁₂ : b₁ ≤ b₂)
    (hb₂ : b₂ < 1 / 6) :
    NumericalAnalysis.threeStageStabilityLimit b₁ ≤
      NumericalAnalysis.threeStageStabilityLimit b₂ := by
  rw [threeStageStabilityLimit_eq_sqrt_of_lt_sixth (hb₁₂.trans_lt hb₂),
    threeStageStabilityLimit_eq_sqrt_of_lt_sixth hb₂]
  refine Real.sqrt_le_sqrt ?_
  have hd₁ : 0 < (1 / 4 - b₁) * (1 / 2 - b₁) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  have hd₂ : 0 < (1 / 4 - b₂) * (1 / 2 - b₂) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  rw [div_le_div_iff₀ hd₁ hd₂]
  set x : ℝ := 1 / 6 - b₁
  set y : ℝ := 1 / 6 - b₂
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hxy : 0 ≤ b₂ - b₁ := by linarith
  have hid : 16 * ((1 - 3 * b₂) ^ 2 * ((1 / 4 - b₁) * (1 / 2 - b₁) ^ 2) -
      (1 - 3 * b₁) ^ 2 * ((1 / 4 - b₂) * (1 / 2 - b₂) ^ 2)) =
      (b₂ - b₁) * (2 / 9 + 5 / 3 * (x + y) + 4 * x ^ 2 + 16 * x * y + 4 * y ^ 2 +
        48 * x * y * (x + y) + 144 * x ^ 2 * y ^ 2) := by
    dsimp [x, y]; ring
  have hpos : 0 ≤ (b₂ - b₁) * (2 / 9 + 5 / 3 * (x + y) + 4 * x ^ 2 + 16 * x * y +
      4 * y ^ 2 + 48 * x * y * (x + y) + 144 * x ^ 2 * y ^ 2) := by positivity
  linarith

private lemma threeStageHyperbolaDenom_pos_on_rect {hbar b₁ b₂ : ℝ} (hb₀ : 0 < b₁)
    (hb₂ : b₂ ≤ 1 / 6) (hlim : hbar < NumericalAnalysis.threeStageStabilityLimit b₁)
    (h16 : b₂ = 1 / 6 → hbar < 3 * Real.sqrt 3)
    {h b : ℝ} (hh : h ∈ Set.Icc 0 hbar) (hb : b ∈ Set.Icc b₁ b₂) :
    0 < NumericalAnalysis.threeStageHyperbolaDenom h b := by
  have hb_pos : 0 < b := hb₀.trans_le hb.1
  have hb_lt4 : b < 1 / 4 := (hb.2.trans hb₂).trans_lt (by norm_num)
  rcases eq_or_lt_of_le hh.1 with rfl | hhpos
  · rw [NumericalAnalysis.threeStageHyperbolaDenom_apply]
    have heq : (3 * b - b * 0 ^ 2 * (b - 1 / 4) - 1) *
        (1 - 3 * b - b * 0 ^ 2 * (b - 1 / 2) ^ 2) *
        (-9 * b ^ 2 + 6 * b - 0 ^ 2 * (b ^ 3 - 5 / 4 * b ^ 2 + b / 2 - 1 / 16) - 1) =
        (1 - 3 * b) ^ 4 := by ring
    rw [heq]; exact pow_pos (by linarith) 4
  · by_cases hb16 : b = 1 / 6
    · have hb2_eq : b₂ = 1 / 6 := le_antisymm hb₂ (hb16 ▸ hb.2)
      have hh_lt27 : h < 3 * Real.sqrt 3 := hh.2.trans_lt (h16 hb2_eq)
      have hh_lt6 : h < NumericalAnalysis.threeStageStabilityLimit b := by
        rw [hb16, NumericalAnalysis.threeStageStabilityLimit_vv3]
        have : Real.sqrt 3 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      exact (NumericalAnalysis.threeStageHyperbolaDenom_pos_of_lt_limit hb_pos hb_lt4 hhpos hh_lt6
        (fun _ ↦ hh_lt27.ne)).1
    · have hb_lt6 : b < 1 / 6 := lt_of_le_of_ne (hb.2.trans hb₂) hb16
      have hlt_lim : h < NumericalAnalysis.threeStageStabilityLimit b :=
        hh.2.trans_lt (hlim.trans_le (threeStageStabilityLimit_mono_lt_sixth hb.1 hb_lt6))
      exact (NumericalAnalysis.threeStageHyperbolaDenom_pos_of_lt_limit hb_pos hb_lt4 hhpos hlt_lim
        (fun h0 ↦ absurd h0 hb16)).1

/-- Joint continuity of `(h, b) ↦ bcssRho3Real h b` on `Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂`
whenever `0 < b₁`, `b₂ ≤ 1 / 6`, `hbar < threeStageStabilityLimit b₁`, and
`b₂ = 1 / 6 → hbar < 3 * √3`. -/
theorem continuousOn_bcssRho3Real_prod {hbar b₁ b₂ : ℝ} (hb₀ : 0 < b₁) (hb₂ : b₂ ≤ 1 / 6)
    (hlim : hbar < NumericalAnalysis.threeStageStabilityLimit b₁)
    (h16 : b₂ = 1 / 6 → hbar < 3 * Real.sqrt 3) :
    ContinuousOn (fun p : ℝ × ℝ ↦ NumericalAnalysis.bcssRho3Real p.1 p.2)
      (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂) := by
  have heq : Set.EqOn (fun p : ℝ × ℝ ↦ NumericalAnalysis.bcssRho3Real p.1 p.2)
      (fun p : ℝ × ℝ ↦ p.1 ^ 4 * NumericalAnalysis.threeStageHyperbolaNumPoly p.1 p.2 ^ 2 /
        (2 * NumericalAnalysis.threeStageHyperbolaDenom p.1 p.2))
      (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂) := fun p hp ↦ by
    have hden := threeStageHyperbolaDenom_pos_on_rect hb₀ hb₂ hlim h16 hp.1 hp.2
    have hraw := (NumericalAnalysis.bcssRho3_eq_bcssRho3Raw_of_pos hden).2
    simp only [NumericalAnalysis.bcssRho3Raw_apply, hden, ↓reduceIte] at hraw
    exact (WithTop.coe_eq_coe.mp hraw).symm
  have hcont_num : Continuous fun p : ℝ × ℝ ↦
      p.1 ^ 4 * NumericalAnalysis.threeStageHyperbolaNumPoly p.1 p.2 ^ 2 := by
    simp_rw [NumericalAnalysis.threeStageHyperbolaNumPoly_def]; fun_prop
  have hcont_den : Continuous fun p : ℝ × ℝ ↦
      2 * NumericalAnalysis.threeStageHyperbolaDenom p.1 p.2 := by
    simp_rw [NumericalAnalysis.threeStageHyperbolaDenom_def]; fun_prop
  refine ContinuousOn.congr
    (ContinuousOn.div hcont_num.continuousOn hcont_den.continuousOn fun p hp ↦ ?_) heq
  exact (mul_pos (by norm_num)
    (threeStageHyperbolaDenom_pos_on_rect hb₀ hb₂ hlim h16 hp.1 hp.2)).ne'

private lemma continuousOn_sSup_Icc_of_continuousOn {f : ℝ × ℝ → ℝ} {hbar b₁ b₂ : ℝ}
    (hhbar : 0 ≤ hbar) (hf : ContinuousOn f (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂)) :
    ContinuousOn (fun b ↦ sSup ((fun h ↦ f (h, b)) '' Set.Icc 0 hbar)) (Set.Icc b₁ b₂) := by
  have huc : UniformContinuousOn f (Set.Icc 0 hbar ×ˢ Set.Icc b₁ b₂) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun b' hb' hdist ↦ ?_⟩
  have hsup_le (x y : ℝ) (hx : x ∈ Set.Icc b₁ b₂) (hy : y ∈ Set.Icc b₁ b₂)
      (hxy : dist x y < δ) :
      sSup ((fun h ↦ f (h, x)) '' Set.Icc 0 hbar) ≤
        sSup ((fun h ↦ f (h, y)) '' Set.Icc 0 hbar) + ε / 2 := by
    have hne : ((fun h ↦ f (h, x)) '' Set.Icc 0 hbar).Nonempty :=
      ⟨f (0, x), 0, ⟨le_rfl, hhbar⟩, rfl⟩
    have hbdd : BddAbove ((fun h ↦ f (h, y)) '' Set.Icc 0 hbar) :=
      (isCompact_Icc.image_of_continuousOn
        (hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun h hh ↦ ⟨hh, hy⟩))).bddAbove
    refine csSup_le hne ?_
    rintro _ ⟨h, hh, rfl⟩
    have hpair : dist (h, x) (h, y) < δ := by
      simpa [Prod.dist_eq, max_eq_right (dist_nonneg : 0 ≤ dist x y)] using hxy
    have hdiff : dist (f (h, x)) (f (h, y)) < ε / 2 :=
      hδ_prop (h, x) ⟨hh, hx⟩ (h, y) ⟨hh, hy⟩ hpair
    rw [Real.dist_eq] at hdiff
    have hle_y : f (h, y) ≤ sSup ((fun h ↦ f (h, y)) '' Set.Icc 0 hbar) :=
      le_csSup hbdd ⟨h, hh, rfl⟩
    linarith [(abs_lt.mp hdiff).2]
  have h1 := hsup_le b' b hb' hb hdist
  have h2 := hsup_le b b' hb hb' (dist_comm b' b ▸ hdist)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity and existence of a minimax optimal 2-stage parameter `b_opt ∈ [b₁, b₂]` minimizing
`twoStageWorstCaseRho hbar` (`alg:AIA`, `eq:boptsAIA`). -/
theorem continuousOn_and_exists_minOn_twoStageWorstCaseRho {hbar b₁ b₂ : ℝ} (hhbar : 0 ≤ hbar)
    (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1 / 4)
    (hlim : hbar < NumericalAnalysis.twoStageStabilityLimit b₁)
    (hq : b₂ = 1 / 4 → hbar < 2 * Real.sqrt 2) :
    ContinuousOn (twoStageWorstCaseRho hbar) (Set.Icc b₁ b₂) ∧
      ∃ b_opt ∈ Set.Icc b₁ b₂, IsMinOn (twoStageWorstCaseRho hbar) (Set.Icc b₁ b₂) b_opt := by
  have hcont : ContinuousOn (twoStageWorstCaseRho hbar) (Set.Icc b₁ b₂) :=
    continuousOn_sSup_Icc_of_continuousOn hhbar
      (continuousOn_bcssRhoReal_prod hb₂ hlim hq)
  exact ⟨hcont, isCompact_Icc.exists_isMinOn ⟨b₁, le_rfl, hb₁₂⟩ hcont⟩

/-- Continuity and existence of a minimax optimal 3-stage parameter `b_opt ∈ [b₁, b₂]` minimizing
`threeStageWorstCaseRho hbar` (`eq:boptsAIA`). -/
theorem continuousOn_and_exists_minOn_threeStageWorstCaseRho {hbar b₁ b₂ : ℝ} (hhbar : 0 ≤ hbar)
    (hb₀ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ 1 / 6)
    (hlim : hbar < NumericalAnalysis.threeStageStabilityLimit b₁)
    (h16 : b₂ = 1 / 6 → hbar < 3 * Real.sqrt 3) :
    ContinuousOn (threeStageWorstCaseRho hbar) (Set.Icc b₁ b₂) ∧
      ∃ b_opt ∈ Set.Icc b₁ b₂, IsMinOn (threeStageWorstCaseRho hbar) (Set.Icc b₁ b₂) b_opt := by
  have hcont : ContinuousOn (threeStageWorstCaseRho hbar) (Set.Icc b₁ b₂) :=
    continuousOn_sSup_Icc_of_continuousOn hhbar
      (continuousOn_bcssRho3Real_prod hb₀ hb₂ hlim h16)
  exact ⟨hcont, isCompact_Icc.exists_isMinOn ⟨b₁, le_rfl, hb₁₂⟩ hcont⟩

/-- Existence of a 2-stage s-AIA minimax optimal parameter in `[bME2, bBCSS2]` and `[bME2, bVV2]`
for every `0 ≤ hbar < 2.553` (`eq:boptsAIA`). -/
theorem exists_minOn_twoStageWorstCaseRho_sAIA {hbar : ℝ} (hhbar₀ : 0 ≤ hbar)
    (hhbar₁ : hbar < 2553 / 1000) :
    (∃ b_opt ∈ Set.Icc bME2 bBCSS2,
        IsMinOn (twoStageWorstCaseRho hbar) (Set.Icc bME2 bBCSS2) b_opt) ∧
      (∃ b_opt ∈ Set.Icc bME2 bVV2,
        IsMinOn (twoStageWorstCaseRho hbar) (Set.Icc bME2 bVV2) b_opt) := by
  have hlim : hbar < NumericalAnalysis.twoStageStabilityLimit bME2 :=
    hhbar₁.trans twoStageStabilityLimit_me2_mem.1
  have hlt_sqrt : hbar < 2 * Real.sqrt 2 := by
    have h2553 : (2553 / 1000 : ℝ) < 2 * Real.sqrt 2 := by
      rw [← show Real.sqrt 8 = 2 * Real.sqrt 2 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)], ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2553 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hhbar₁.trans h2553
  exact ⟨(continuousOn_and_exists_minOn_twoStageWorstCaseRho hhbar₀
      (by rw [bME2_def, bBCSS2_def]; norm_num) (by rw [bBCSS2_def]; norm_num) hlim
      (fun h0 ↦ by rw [bBCSS2_def] at h0; norm_num at h0)).2,
    (continuousOn_and_exists_minOn_twoStageWorstCaseRho hhbar₀
      (by rw [bME2_def, bVV2_def]; norm_num) (by rw [bVV2_def]) hlim
      (fun _ ↦ hlt_sqrt)).2⟩

/-- Existence of a 3-stage s-AIA minimax optimal parameter in `[bME3, bBCSS3]` and `[bME3, bVV3]`
for every `0 ≤ hbar < 4.583` (`eq:boptsAIA`). -/
theorem exists_minOn_threeStageWorstCaseRho_sAIA {hbar : ℝ} (hhbar₀ : 0 ≤ hbar)
    (hhbar₁ : hbar < 4583 / 1000) :
    (∃ b_opt ∈ Set.Icc bME3 bBCSS3,
        IsMinOn (threeStageWorstCaseRho hbar) (Set.Icc bME3 bBCSS3) b_opt) ∧
      (∃ b_opt ∈ Set.Icc bME3 bVV3,
        IsMinOn (threeStageWorstCaseRho hbar) (Set.Icc bME3 bVV3) b_opt) := by
  have hlim : hbar < NumericalAnalysis.threeStageStabilityLimit bME3 :=
    hhbar₁.trans threeStageStabilityLimit_me3_mem.1
  have hlt_sqrt : hbar < 3 * Real.sqrt 3 := by
    have h4583 : (4583 / 1000 : ℝ) < 3 * Real.sqrt 3 := by
      rw [← show Real.sqrt 27 = 3 * Real.sqrt 3 by
        rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)], ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4583 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hhbar₁.trans h4583
  exact ⟨(continuousOn_and_exists_minOn_threeStageWorstCaseRho hhbar₀
      (by rw [bME3_def]; norm_num) (by rw [bME3_def, bBCSS3_def]; norm_num)
      (by rw [bBCSS3_def]; norm_num) hlim
      (fun h0 ↦ by rw [bBCSS3_def] at h0; norm_num at h0)).2,
    (continuousOn_and_exists_minOn_threeStageWorstCaseRho hhbar₀
      (by rw [bME3_def]; norm_num) (by rw [bME3_def, bVV3_def]; norm_num)
      (by rw [bVV3_def]) hlim
      (fun _ ↦ hlt_sqrt)).2⟩

/-- **2-Stage AIA Abort Theorem (`alg:AIA`, line 349)**: when `4 ≤ hbar`, no real parameter `b`
has `hbar` strictly inside the open stability interval `(0, twoStageStabilityLimit b)`. -/
theorem twoStage_no_stable_param_of_four_le {hbar : ℝ} (hhbar : 4 ≤ hbar) (b : ℝ) :
    ¬ (hbar < NumericalAnalysis.twoStageStabilityLimit b) :=
  not_lt_of_ge ((NumericalAnalysis.twoStageStabilityLimit_le_four b).trans hhbar)

/-- When `4 < hbar`, no real parameter `b` even satisfies `hbar ≤ twoStageStabilityLimit b`. -/
theorem twoStage_no_stable_param_of_four_lt {hbar : ℝ} (hhbar : 4 < hbar) (b : ℝ) :
    ¬ (hbar ≤ NumericalAnalysis.twoStageStabilityLimit b) :=
  not_le_of_gt ((NumericalAnalysis.twoStageStabilityLimit_le_four b).trans_lt hhbar)

/-- **3-Stage AIA / s-AIA Abort Theorem**: when `6 ≤ hbar`, no parameter `b ∈ (0, 1/4)` has
`hbar` strictly inside the open stability interval `(0, threeStageStabilityLimit b)`. -/
theorem threeStage_no_stable_param_of_six_le {hbar : ℝ} (hhbar : 6 ≤ hbar) {b : ℝ}
    (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    ¬ (hbar < NumericalAnalysis.threeStageStabilityLimit b) :=
  not_lt_of_ge ((NumericalAnalysis.threeStageStabilityLimit_le_six hb₀ hb₄).trans hhbar)

/-- When `6 < hbar`, no parameter `b ∈ (0, 1/4)` satisfies `hbar ≤ threeStageStabilityLimit b`. -/
theorem threeStage_no_stable_param_of_six_lt {hbar : ℝ} (hhbar : 6 < hbar) {b : ℝ}
    (hb₀ : 0 < b) (hb₄ : b < 1 / 4) :
    ¬ (hbar ≤ NumericalAnalysis.threeStageStabilityLimit b) :=
  not_le_of_gt ((NumericalAnalysis.threeStageStabilityLimit_le_six hb₀ hb₄).trans_lt hhbar)

end MinimaxExistence

end Papers.arxiv_2307_02096
