module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Nazarian Sarkooh, Azam Ehsani, Zeynal
   Pashaei, Roghayeh Abdi, "Variational principle for neutralized Bowen topological entropy on
   subsets of non-autonomous dynamical systems", arXiv:2303.10132,
   https://arxiv.org/abs/2303.10132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10132.BasicProperties
public import Papers.arxiv_2303_10132.DynamicalFrostman
public import Papers.arxiv_2303_10132.WeightedEquivalence

import Mathlib.Probability.ProductMeasure

/-!
# Variational Principle for Neutralized Bowen Topological Entropy

This module establishes the main variational principles of `arXiv:2303.10132` (Theorem A and
Corollary B) relating neutralized Bowen topological entropy `neutralizedBowenEntropy` and
neutralized weighted Bowen topological entropy `neutralizedWeightedEntropy` on non-empty compact
subsets `Z` of a compact metric space `X` to the small-scale limits (`ε → 0⁺`) of the suprema of
scale-`ε` lower neutralized Brin–Katok local entropy `lowerNeutralizedBrinKatokScaleEntropy` and
scale-`ε` neutralized Katok entropy `neutralizedKatokScaleEntropy` over Borel probability
measures supported on `Z`:

1. **Katok scale entropy upper bound**: for every Borel probability measure `μ` with `μ Z = 1`
   and every scale `ε : ℝ`,
   `neutralizedKatokScaleEntropy f μ ε ≤ neutralizedBowenScaleEntropy f ε Z`
   (`neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy`).
2. **Frostman local-entropy lower bound**: if `μ (neutralizedBowenBall f m x ε) ≤
   C₀ * ENNReal.ofReal (Real.exp (-α * m))` for all `m ≥ n` with `0 < α` and `0 < C₀ < ⊤`, then
   `ENNReal.ofReal α ≤ lowerNeutralizedBrinKatokPointwise f μ ε x`
   (`lowerNeutralizedBrinKatokPointwise_ge_of_neutralizedBowenBall_le`), yielding
   `neutralizedBowenScaleEntropy f ε Z ≤ ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ)
   (_ : μ Z = 1), lowerNeutralizedBrinKatokScaleEntropy f μ (2 * ε)` on non-empty compact `Z`
   (`neutralizedBowenScaleEntropy_le_iSup_lowerNeutralizedBrinKatokScaleEntropy_two_mul`).
3. **Theorem A (Non-autonomous variational principle)**:
   `variational_principle_neutralizedBowenEntropy` (infimum form) and
   `tendsto_variational_principle_neutralizedBowenEntropy` (`Tendsto ... (𝓝[>] 0)` limit form).
4. **Corollary B (Autonomous variational principle)**:
   `variational_principle_neutralizedBowenEntropy_const` and
   `tendsto_variational_principle_neutralizedBowenEntropy_const`.
5. **Intended-domain non-vacuity and positivity witness**: on the compact metric Cantor space
   `ℕ → Bool` under the one-sided full shift `fullBinaryShift` and `Z = Set.univ`, all hypotheses
   of Theorem A and Corollary B hold simultaneously and the common variational entropy is strictly
   positive (`fullBinaryShift_variational_pos`).

## Main declarations

- `neutralizedKatokDeltaEntropy_le_neutralizedBowenScaleEntropy`,
  `neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy`,
  `iSup_neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy`: Katok scale-entropy upper
  bounds for probability measures supported on `Z`.
- `lowerNeutralizedBrinKatokPointwise_ge_of_neutralizedBowenBall_le`,
  `neutralizedBowenScaleEntropy_le_iSup_lowerNeutralizedBrinKatokScaleEntropy_two_mul`:
  Frostman-based lower bound for the supremum of scale-`2ε` lower neutralized Brin–Katok local
  entropies.
- `variational_principle_neutralizedBowenEntropy`,
  `tendsto_variational_principle_neutralizedBowenEntropy`: Theorem A for non-autonomous dynamical
  systems on compact metric spaces.
- `variational_principle_neutralizedBowenEntropy_const`,
  `tendsto_variational_principle_neutralizedBowenEntropy_const`: Corollary B for autonomous
  dynamical systems on compact metric spaces.
- `fullBinaryShift`, `continuous_fullBinaryShift`, `fullBinaryShift_variational_pos`: concrete
  non-degenerate intended-domain witness with strictly positive neutralized Bowen entropy
  (`≥ ENNReal.ofReal (Real.log 2) > 0`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.10132v1`, Section 1 and
Section 3):

- Section 1, Theorem A (`main.tex` lines 108–116) and Section 3 (`Proof of Theorem A`, `main.tex`
  lines 368–384): `variational_principle_neutralizedBowenEntropy` and
  `tendsto_variational_principle_neutralizedBowenEntropy`.
- Section 1, Corollary B (`main.tex` lines 118–126):
  `variational_principle_neutralizedBowenEntropy_const` and
  `tendsto_variational_principle_neutralizedBowenEntropy_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_10132

open Dynamics Set Filter Topology ENNReal MeasureTheory
open scoped NNReal ENNReal

/-! ## Section 1: Scale-Level Upper and Lower Bounds -/

section ScaleBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma neutralizedKatokPremeasure_le_neutralizedBowenPremeasure (f : ℕ → X → X) (n : ℕ)
    (α ε : ℝ) {Z : Set X} {μ : Measure X} (hμZ : μ Z = 1) {δ : ℝ} (hδ : 0 < δ) :
    neutralizedKatokPremeasure f n α ε μ δ ≤ neutralizedBowenPremeasure f n α ε Z := by
  rw [neutralizedBowenPremeasure_def]
  refine le_iInf fun I ↦ le_iInf fun hI ↦ le_iInf fun hn ↦ le_iInf fun hcov ↦ ?_
  have hlt_one : ENNReal.ofReal (1 - δ) < 1 := by
    have h1 : ENNReal.ofReal (1 - δ) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    simpa using h1
  have hmeas_gt : ENNReal.ofReal (1 - δ) < μ (⋃ p ∈ I, neutralizedBowenBall f p.2 p.1 ε) :=
    hlt_one.trans_le (hμZ ▸ measure_mono hcov)
  exact neutralizedKatokPremeasure_le_tsum hI hn hmeas_gt

private lemma neutralizedKatokMeasure_le_neutralizedBowenMeasure (f : ℕ → X → X) (α ε : ℝ)
    {Z : Set X} {μ : Measure X} (hμZ : μ Z = 1) {δ : ℝ} (hδ : 0 < δ) :
    neutralizedKatokMeasure f α ε μ δ ≤ neutralizedBowenMeasure f α ε Z := by
  rw [neutralizedKatokMeasure_def, neutralizedBowenMeasure_def]
  exact iSup_mono fun n ↦ neutralizedKatokPremeasure_le_neutralizedBowenPremeasure f n α ε hμZ hδ

/-- For any measure `μ` with `μ Z = 1` and any `δ > 0`, the `(ε, δ)`-neutralized Katok threshold
entropy is bounded above by the neutralized Bowen scale entropy at scale `ε`. -/
theorem neutralizedKatokDeltaEntropy_le_neutralizedBowenScaleEntropy (f : ℕ → X → X) (ε : ℝ)
    {Z : Set X} {μ : Measure X} (hμZ : μ Z = 1) {δ : ℝ} (hδ : 0 < δ) :
    neutralizedKatokDeltaEntropy f ε μ δ ≤ neutralizedBowenScaleEntropy f ε Z := by
  rw [neutralizedKatokDeltaEntropy_def, neutralizedBowenScaleEntropy_def]
  refine iInf_mono fun α ↦ iInf_mono' fun hM ↦ ⟨?_, le_rfl⟩
  exact nonpos_iff_eq_zero.mp
    ((neutralizedKatokMeasure_le_neutralizedBowenMeasure f (α : ℝ) ε hμZ hδ).trans_eq hM)

/-- For every measure `μ` with `μ Z = 1` and every scale `ε : ℝ`,
`h_μ^{NK}(f_{1,∞}, ε) ≤ M_{f_{1,∞}}(ε, Z)`. -/
theorem neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy (f : ℕ → X → X) (ε : ℝ)
    {Z : Set X} {μ : Measure X} (hμZ : μ Z = 1) :
    neutralizedKatokScaleEntropy f μ ε ≤ neutralizedBowenScaleEntropy f ε Z := by
  rw [neutralizedKatokScaleEntropy_def]
  exact iSup_le fun δ ↦ neutralizedKatokDeltaEntropy_le_neutralizedBowenScaleEntropy f ε hμZ δ.2.1

/-- Taking the supremum over all Borel probability measures `μ` with `μ Z = 1`,
`sup_{μ(Z) = 1} h_μ^{NK}(f_{1,∞}, ε) ≤ M_{f_{1,∞}}(ε, Z)`. -/
theorem iSup_neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy (f : ℕ → X → X)
    (ε : ℝ) (Z : Set X) :
    (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
      neutralizedKatokScaleEntropy f μ ε) ≤
    neutralizedBowenScaleEntropy f ε Z :=
  iSup₂_le fun _ _ ↦ iSup_le fun hμZ ↦
    neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy f ε hμZ

/-- Supremum comparison between scale-`ε / 2` lower neutralized Brin–Katok local entropy and
scale-`ε` neutralized Katok entropy over Borel probability measures supported on `Z`. -/
theorem iSup_lowerNeutralizedBrinKatokScaleEntropy_half_le_iSup_neutralizedKatokScaleEntropy
    [OpensMeasurableSpace X] {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) (Z : Set X) {ε : ℝ}
    (hε : 0 < ε) :
    (⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
      lowerNeutralizedBrinKatokScaleEntropy f μ (ε / 2)) ≤
    ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
      neutralizedKatokScaleEntropy f μ ε :=
  iSup₂_le fun μ hprob ↦ iSup_le fun hμZ ↦
    (lowerNeutralizedBrinKatokScaleEntropy_half_le_neutralizedKatokScaleEntropy hf μ hε).trans
      (le_iSup₂_of_le μ hprob (le_iSup_of_le hμZ le_rfl))

private lemma neg_log_div_ge_of_le_exp_neg_mul {u : ℝ≥0∞} {β : ℝ} {m : ℕ} (hβ : 0 ≤ β)
    (hm : 1 ≤ m) (hu : u ≤ ENNReal.ofReal (Real.exp (-β * (m : ℝ)))) :
    ENNReal.ofReal β ≤ (-ENNReal.log u).toENNReal / (m : ℝ≥0∞) := by
  have hlog : ENNReal.log u ≤ ((-β * (m : ℝ) : ℝ) : EReal) := by
    calc ENNReal.log u ≤ ENNReal.log (ENNReal.ofReal (Real.exp (-β * (m : ℝ)))) :=
          ENNReal.log_monotone hu
      _ = ((-β * (m : ℝ) : ℝ) : EReal) := by
          rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hneg : ((β * (m : ℝ) : ℝ) : EReal) ≤ -ENNReal.log u := by
    have h1 := EReal.neg_le_neg_iff.mpr hlog
    rwa [← EReal.coe_neg, show -(-β * (m : ℝ)) = β * (m : ℝ) by ring] at h1
  have hto : ENNReal.ofReal β * (m : ℝ≥0∞) ≤ (-ENNReal.log u).toENNReal := by
    let x₀ : ℝ≥0 := ⟨β * (m : ℝ), mul_nonneg hβ m.cast_nonneg⟩
    have hcoe : ((β * (m : ℝ) : ℝ) : EReal).toENNReal = ENNReal.ofReal β * (m : ℝ≥0∞) := by
      change (x₀ : EReal).toENNReal = ENNReal.ofReal β * (m : ℝ≥0∞)
      rw [EReal.toENNReal_coe]
      calc (x₀ : ℝ≥0∞) = ENNReal.ofReal (β * (m : ℝ)) := (ENNReal.ofReal_eq_coe_nnreal _).symm
        _ = ENNReal.ofReal β * (m : ℝ≥0∞) := by rw [ENNReal.ofReal_mul hβ, ENNReal.ofReal_natCast]
    exact hcoe ▸ EReal.toENNReal_le_toENNReal hneg
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ENNReal.ofReal β = (ENNReal.ofReal β * (m : ℝ≥0∞)) / (m : ℝ≥0∞) :=
        (ENNReal.mul_div_cancel_right hm0 (ENNReal.natCast_ne_top m)).symm
    _ ≤ (-ENNReal.log u).toENNReal / (m : ℝ≥0∞) := ENNReal.div_le_div_right hto (m : ℝ≥0∞)

/-- **Pointwise Frostman lower bound for lower neutralized Brin–Katok local entropy**: if a
measure `μ` satisfies `μ (neutralizedBowenBall f m x ε) ≤ C₀ * ENNReal.ofReal (Real.exp (-α * m))`
for all `m ≥ n` with `0 < α` and `0 < C₀ < ⊤`, then
`ENNReal.ofReal α ≤ lowerNeutralizedBrinKatokPointwise f μ ε x`. -/
theorem lowerNeutralizedBrinKatokPointwise_ge_of_neutralizedBowenBall_le (f : ℕ → X → X)
    (μ : Measure X) (ε : ℝ) {α : ℝ} (hα : 0 < α) {C₀ : ℝ≥0∞} (hC₀_pos : 0 < C₀)
    (hC₀_lt : C₀ < ⊤) (n : ℕ) (x : X)
    (hball : ∀ m ≥ n,
      μ (neutralizedBowenBall f m x ε) ≤ C₀ * ENNReal.ofReal (Real.exp (-α * (m : ℝ)))) :
    ENNReal.ofReal α ≤ lowerNeutralizedBrinKatokPointwise f μ ε x := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  have hc_top : c < ⊤ := hc.trans ENNReal.ofReal_lt_top
  let β : ℝ := c.toReal
  have hβ_lt_α : β < α := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hc
    rwa [ENNReal.toReal_ofReal hα.le] at h1
  have hc_eq : ENNReal.ofReal β = c := ENNReal.ofReal_toReal hc_top.ne
  let δ : ℝ := α - β
  have hδ : 0 < δ := sub_pos.mpr hβ_lt_α
  let r₀ : ℝ := C₀.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos hC₀_pos.ne' hC₀_lt.ne
  have hr₀_eq : ENNReal.ofReal r₀ = C₀ := ENNReal.ofReal_toReal hC₀_lt.ne
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)).eventually_ge_atTop r₀
  let N : ℕ := max (max n N₁) 1
  rw [← hc_eq, lowerNeutralizedBrinKatokPointwise_def]
  refine le_liminf_of_le ⟨⊤, fun _ _ ↦ le_top⟩
    (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
  have hmn : n ≤ m := (le_max_left n N₁).trans ((le_max_left _ 1).trans hm)
  have hmN₁ : N₁ ≤ m := (le_max_right n N₁).trans ((le_max_left _ 1).trans hm)
  have hm1 : 1 ≤ m := (le_max_right _ 1).trans hm
  have hexp_le : r₀ * Real.exp (-α * (m : ℝ)) ≤ Real.exp (-β * (m : ℝ)) := by
    calc r₀ * Real.exp (-α * (m : ℝ))
        ≤ Real.exp (δ * (m : ℝ)) * Real.exp (-α * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hN₁ m hmN₁) (Real.exp_nonneg _)
      _ = Real.exp (-β * (m : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [δ]
          ring
  have hball_β : μ (neutralizedBowenBall f m x ε) ≤
      ENNReal.ofReal (Real.exp (-β * (m : ℝ))) := by
    calc μ (neutralizedBowenBall f m x ε)
        ≤ C₀ * ENNReal.ofReal (Real.exp (-α * (m : ℝ))) := hball m hmn
      _ = ENNReal.ofReal (r₀ * Real.exp (-α * (m : ℝ))) := by
          rw [← hr₀_eq, ← ENNReal.ofReal_mul hr₀_pos.le]
      _ ≤ ENNReal.ofReal (Real.exp (-β * (m : ℝ))) := ENNReal.ofReal_le_ofReal hexp_le
  exact neg_log_div_ge_of_le_exp_neg_mul ENNReal.toReal_nonneg hm1 hball_β

private lemma monotone_iSup_lowerNeutralizedBrinKatokScaleEntropy (f : ℕ → X → X) (Z : Set X) :
    Monotone fun ε : ℝ ↦
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
        lowerNeutralizedBrinKatokScaleEntropy f μ ε := fun _ _ hε ↦
  iSup₂_mono fun μ _ ↦ iSup_mono fun _ ↦ lowerNeutralizedBrinKatokScaleEntropy_mono_eps f μ hε

private lemma monotone_iSup_neutralizedKatokScaleEntropy (f : ℕ → X → X) (Z : Set X) :
    Monotone fun ε : ℝ ↦
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
        neutralizedKatokScaleEntropy f μ ε := fun _ _ hε ↦
  iSup₂_mono fun μ _ ↦ iSup_mono fun _ ↦ neutralizedKatokScaleEntropy_mono_eps f μ hε

end ScaleBounds

/-! ## Section 2: Dynamical Frostman Lower Bound and Theorem A / Corollary B -/

section VariationalPrinciple

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Frostman scale-entropy lower bound**: on a compact metric space `X` under continuous maps
`f k`, for every compact subset `Z ⊆ X` and every `ε > 0`,
`M_{f_{1,∞}}(ε, Z) ≤ sup_{μ ∈ M(X), μ(Z) = 1} \underline{h}_μ^{NBK}(f_{1,∞}, 2ε)`. -/
theorem neutralizedBowenScaleEntropy_le_iSup_lowerNeutralizedBrinKatokScaleEntropy_two_mul
    {f : ℕ → X → X} (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z)
    {ε : ℝ} (hε : 0 < ε) :
    neutralizedBowenScaleEntropy f ε Z ≤
      ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
        lowerNeutralizedBrinKatokScaleEntropy f μ (2 * ε) := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact zero_le
  have hc_top : c < ⊤ := hc.trans_le le_top
  let α : ℝ := c.toReal
  have hα_pos : 0 < α := ENNReal.toReal_pos hc0 hc_top.ne
  rw [← ENNReal.ofReal_toReal hc_top.ne] at hc ⊢
  let α₀ : ℝ≥0 := ⟨α, hα_pos.le⟩
  have hW_gt : (α₀ : ℝ≥0∞) < neutralizedWeightedScaleEntropy f (2 * ε) Z := by
    have hhalf : neutralizedBowenScaleEntropy f ((2 * ε) / 2) Z ≤
        neutralizedWeightedScaleEntropy f (2 * ε) Z :=
      neutralizedBowenScaleEntropy_half_le_neutralizedWeightedScaleEntropy hf Z (mul_pos two_pos hε)
    rw [mul_div_cancel_left₀ ε two_ne_zero] at hhalf
    have hα₀_eq : (α₀ : ℝ≥0∞) = ENNReal.ofReal α := (ENNReal.ofReal_eq_coe_nnreal hα_pos.le).symm
    rw [hα₀_eq]
    exact hc.trans_le hhalf
  have hW_top : neutralizedWeightedMeasure f α (2 * ε) Z = ⊤ :=
    neutralizedWeightedMeasure_eq_top_of_lt hW_gt
  have hex_n : ∃ n : ℕ, 0 < neutralizedWeightedPremeasure f n α (2 * ε) Z := by
    by_contra! hall0
    have h0 : ∀ n : ℕ, neutralizedWeightedPremeasure f n α (2 * ε) Z = 0 :=
      fun n ↦ nonpos_iff_eq_zero.mp (hall0 n)
    rw [neutralizedWeightedMeasure_def] at hW_top
    simp [h0] at hW_top
  obtain ⟨n, hn_pos⟩ := hex_n
  set W₀ : ℝ≥0∞ := neutralizedWeightedPremeasure f n α (2 * ε) Z
  have hW₀_lt : W₀ < ⊤ := neutralizedWeightedPremeasure_lt_top_of_isCompact hf hZ n α (2 * ε)
  obtain ⟨μ, hprob, hμZ, hball⟩ :=
    exists_probabilityMeasure_neutralizedBowenBall_le_of_weightedPremeasure_pos hf hZ hn_pos
  have hpt : ∀ x : X,
      ENNReal.ofReal α ≤ lowerNeutralizedBrinKatokPointwise f μ (2 * ε) x := fun x ↦
    lowerNeutralizedBrinKatokPointwise_ge_of_neutralizedBowenBall_le f μ (2 * ε) hα_pos
      (ENNReal.inv_pos.mpr hW₀_lt.ne) (ENNReal.inv_lt_top.mpr hn_pos) n x (hball x)
  have hint : ENNReal.ofReal α ≤ lowerNeutralizedBrinKatokScaleEntropy f μ (2 * ε) := by
    rw [lowerNeutralizedBrinKatokScaleEntropy_def]
    calc ENNReal.ofReal α = ENNReal.ofReal α * μ Set.univ := by simp
      _ = ∫⁻ _ : X, ENNReal.ofReal α ∂μ := (lintegral_const _).symm
      _ ≤ ∫⁻ x, lowerNeutralizedBrinKatokPointwise f μ (2 * ε) x ∂μ := lintegral_mono hpt
  exact hint.trans (le_iSup₂_of_le μ hprob (le_iSup_of_le hμZ le_rfl))

private lemma iInf_pos_half_eq {g : ℝ → ℝ≥0∞} :
    (⨅ ε : {ε : ℝ // 0 < ε}, g (ε.1 / 2)) = ⨅ ε : {ε : ℝ // 0 < ε}, g ε.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ε ↦ ?_
    exact iInf_le_of_le ⟨2 * ε.1, mul_pos two_pos ε.2⟩ (by simp)
  · refine le_iInf fun ε ↦ ?_
    exact iInf_le_of_le ⟨ε.1 / 2, half_pos ε.2⟩ le_rfl

private lemma iInf_pos_two_mul_eq {g : ℝ → ℝ≥0∞} :
    (⨅ ε : {ε : ℝ // 0 < ε}, g (2 * ε.1)) = ⨅ ε : {ε : ℝ // 0 < ε}, g ε.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ε ↦ ?_
    exact iInf_le_of_le ⟨ε.1 / 2, half_pos ε.2⟩
      (by dsimp only; rw [mul_div_cancel₀ _ two_ne_zero])
  · refine le_iInf fun ε ↦ ?_
    exact iInf_le_of_le ⟨2 * ε.1, mul_pos two_pos ε.2⟩ le_rfl

private lemma tendsto_nhdsGT_zero_iInf_pos {g : ℝ → ℝ≥0∞} (hg : Monotone g) :
    Tendsto g (𝓝[>] 0) (𝓝 (⨅ ε : {ε : ℝ // 0 < ε}, g ε.1)) := by
  have heq : sInf (g '' Set.Ioi 0) = ⨅ ε : {ε : ℝ // 0 < ε}, g ε.1 := by
    rw [sInf_image, iInf_subtype]
    rfl
  exact heq ▸ hg.tendsto_nhdsGT 0

/-- **Theorem A (Variational principle for neutralized Bowen topological entropy on subsets of
non-autonomous dynamical systems — infimum form)**: for a non-autonomous dynamical system
`(X, f_{1,∞})` of continuous maps on a compact metric space `X` and a non-empty compact subset
`Z ⊆ X`, `{μ ∈ M(X) : μ(Z) = 1}` is non-empty and
$$h_{\mathrm{top}}^{NB}(f_{1,\infty}, Z) = h_{\mathrm{top}}^{NWB}(f_{1,\infty}, Z) =
\inf_{\varepsilon > 0} \sup_{\mu(Z) = 1} \underline{h}_\mu^{NBK}(f_{1,\infty}, \varepsilon) =
\inf_{\varepsilon > 0} \sup_{\mu(Z) = 1} h_\mu^{NK}(f_{1,\infty}, \varepsilon).$$ -/
theorem variational_principle_neutralizedBowenEntropy {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1) ∧
    neutralizedBowenEntropy f Z = neutralizedWeightedEntropy f Z ∧
    neutralizedBowenEntropy f Z =
      (⨅ ε : {ε : ℝ // 0 < ε},
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          lowerNeutralizedBrinKatokScaleEntropy f μ ε.1) ∧
    neutralizedBowenEntropy f Z =
      (⨅ ε : {ε : ℝ // 0 < ε},
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          neutralizedKatokScaleEntropy f μ ε.1) := by
  obtain ⟨z₀, hz₀⟩ := hZ_ne
  let supNBK : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
      lowerNeutralizedBrinKatokScaleEntropy f μ ε
  let supNK : ℝ → ℝ≥0∞ := fun ε ↦
    ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
      neutralizedKatokScaleEntropy f μ ε
  have h1 : (⨅ ε : {ε : ℝ // 0 < ε}, supNBK ε.1) ≤ ⨅ ε : {ε : ℝ // 0 < ε}, supNK ε.1 := by
    rw [← iInf_pos_half_eq (g := supNBK)]
    exact iInf_mono fun ε ↦
      iSup_lowerNeutralizedBrinKatokScaleEntropy_half_le_iSup_neutralizedKatokScaleEntropy hf Z ε.2
  have h2 : (⨅ ε : {ε : ℝ // 0 < ε}, supNK ε.1) ≤ neutralizedBowenEntropy f Z := by
    rw [neutralizedBowenEntropy_def]
    exact iInf_mono fun ε ↦
      iSup_neutralizedKatokScaleEntropy_le_neutralizedBowenScaleEntropy f ε.1 Z
  have h3 : neutralizedBowenEntropy f Z ≤ ⨅ ε : {ε : ℝ // 0 < ε}, supNBK ε.1 := by
    rw [neutralizedBowenEntropy_def, ← iInf_pos_two_mul_eq (g := supNBK)]
    exact iInf_mono fun ε ↦
      neutralizedBowenScaleEntropy_le_iSup_lowerNeutralizedBrinKatokScaleEntropy_two_mul hf hZ ε.2
  exact ⟨⟨Measure.dirac z₀, inferInstance, Measure.dirac_apply_of_mem hz₀⟩,
    neutralizedBowenEntropy_eq_neutralizedWeightedEntropy hf Z,
    le_antisymm h3 (h1.trans h2),
    le_antisymm (h3.trans h1) h2⟩

/-- **Theorem A (`ε → 0⁺` right-hand limit form)**: for a non-autonomous dynamical system
`(X, f_{1,∞})` of continuous maps on a compact metric space `X` and a non-empty compact subset
`Z ⊆ X`, `{μ ∈ M(X) : μ(Z) = 1}` is non-empty and both small-scale suprema converge as `ε → 0⁺`
(`𝓝[>] 0`) to `neutralizedBowenEntropy f Z = neutralizedWeightedEntropy f Z`. -/
theorem tendsto_variational_principle_neutralizedBowenEntropy {f : ℕ → X → X}
    (hf : ∀ k, Continuous (f k)) {Z : Set X} (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1) ∧
    neutralizedBowenEntropy f Z = neutralizedWeightedEntropy f Z ∧
    Tendsto
      (fun ε : ℝ ↦
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          lowerNeutralizedBrinKatokScaleEntropy f μ ε)
      (𝓝[>] 0) (𝓝 (neutralizedBowenEntropy f Z)) ∧
    Tendsto
      (fun ε : ℝ ↦
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          neutralizedKatokScaleEntropy f μ ε)
      (𝓝[>] 0) (𝓝 (neutralizedBowenEntropy f Z)) := by
  obtain ⟨hfeas, hweq, hnbk, hnk⟩ := variational_principle_neutralizedBowenEntropy hf hZ hZ_ne
  refine ⟨hfeas, hweq, ?_, ?_⟩
  · rw [hnbk]
    exact tendsto_nhdsGT_zero_iInf_pos (monotone_iSup_lowerNeutralizedBrinKatokScaleEntropy f Z)
  · rw [hnk]
    exact tendsto_nhdsGT_zero_iInf_pos (monotone_iSup_neutralizedKatokScaleEntropy f Z)

/-- **Corollary B (Autonomous variational principle — infimum form)**: for a continuous map
`T : X → X` on a compact metric space `X` and a non-empty compact subset `Z ⊆ X`,
`{μ ∈ M(X) : μ(Z) = 1}` is non-empty and
$$h_{\mathrm{top}}^{NB}(T, Z) = h_{\mathrm{top}}^{NWB}(T, Z) =
\inf_{\varepsilon > 0} \sup_{\mu(Z) = 1} \underline{h}_\mu^{NBK}(T, \varepsilon) =
\inf_{\varepsilon > 0} \sup_{\mu(Z) = 1} h_\mu^{NK}(T, \varepsilon).$$ -/
theorem variational_principle_neutralizedBowenEntropy_const {T : X → X} (hT : Continuous T)
    {Z : Set X} (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1) ∧
    neutralizedBowenEntropy (fun _ ↦ T) Z = neutralizedWeightedEntropy (fun _ ↦ T) Z ∧
    neutralizedBowenEntropy (fun _ ↦ T) Z =
      (⨅ ε : {ε : ℝ // 0 < ε},
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          lowerNeutralizedBrinKatokScaleEntropy (fun _ ↦ T) μ ε.1) ∧
    neutralizedBowenEntropy (fun _ ↦ T) Z =
      (⨅ ε : {ε : ℝ // 0 < ε},
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          neutralizedKatokScaleEntropy (fun _ ↦ T) μ ε.1) :=
  variational_principle_neutralizedBowenEntropy (fun _ ↦ hT) hZ hZ_ne

/-- **Corollary B (`ε → 0⁺` right-hand limit form)**: for a continuous map `T : X → X` on a
compact metric space `X` and a non-empty compact subset `Z ⊆ X`, `{μ ∈ M(X) : μ(Z) = 1}` is
non-empty and both small-scale suprema converge as `ε → 0⁺` (`𝓝[>] 0`) to
`neutralizedBowenEntropy (fun _ ↦ T) Z`. -/
theorem tendsto_variational_principle_neutralizedBowenEntropy_const {T : X → X} (hT : Continuous T)
    {Z : Set X} (hZ : IsCompact Z) (hZ_ne : Z.Nonempty) :
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Z = 1) ∧
    neutralizedBowenEntropy (fun _ ↦ T) Z = neutralizedWeightedEntropy (fun _ ↦ T) Z ∧
    Tendsto
      (fun ε : ℝ ↦
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          lowerNeutralizedBrinKatokScaleEntropy (fun _ ↦ T) μ ε)
      (𝓝[>] 0) (𝓝 (neutralizedBowenEntropy (fun _ ↦ T) Z)) ∧
    Tendsto
      (fun ε : ℝ ↦
        ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Z = 1),
          neutralizedKatokScaleEntropy (fun _ ↦ T) μ ε)
      (𝓝[>] 0) (𝓝 (neutralizedBowenEntropy (fun _ ↦ T) Z)) :=
  tendsto_variational_principle_neutralizedBowenEntropy (fun _ ↦ hT) hZ hZ_ne

end VariationalPrinciple

/-! ## Section 3: Non-Vacuity and Strict Positivity Witness on the Full Binary Shift -/

section NonVacuityWitness

/-- One-sided full binary shift `(σ x) n = x (n + 1)` on the Cantor space `ℕ → Bool`. -/
def fullBinaryShift (x : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ x (n + 1)

/-- Definitional unfolding of `fullBinaryShift`. -/
theorem fullBinaryShift_def (x : ℕ → Bool) :
    fullBinaryShift x = fun n ↦ x (n + 1) := rfl

@[simp, grind =] theorem fullBinaryShift_apply (x : ℕ → Bool) (n : ℕ) :
    fullBinaryShift x n = x (n + 1) := rfl

@[simp] theorem fullBinaryShift_iterate_apply (x : ℕ → Bool) (j n : ℕ) :
    fullBinaryShift^[j] x n = x (n + j) := by
  induction j generalizing x n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, fullBinaryShift_apply]
    congr 1

/-- Continuity of `fullBinaryShift` in the product topology on `ℕ → Bool`. -/
theorem continuous_fullBinaryShift : Continuous fullBinaryShift :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

/-- **Joint intended-domain non-vacuity and strict positivity witness**: on the compact metric
Cantor space `ℕ → Bool` (`PiNat.metricSpace`) with the one-sided full binary shift
`fullBinaryShift` and `Z = Set.univ`, all hypotheses of Theorem A and Corollary B hold
simultaneously and the common variational entropy is at least `ENNReal.ofReal (Real.log 2) > 0`. -/
theorem fullBinaryShift_variational_pos :
    let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
    0 < neutralizedBowenEntropy (fun _ ↦ fullBinaryShift) Set.univ ∧
    ENNReal.ofReal (Real.log 2) ≤
      neutralizedBowenEntropy (fun _ ↦ fullBinaryShift) Set.univ := by
  let _ : MetricSpace (ℕ → Bool) := PiNat.metricSpace
  let μ₀ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1⟩
  let μ : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hμ₀_sing : ∀ b : Bool, μ₀ {b} = (1 / 2 : ℝ≥0∞) := fun b ↦ by cases b <;> simp [μ₀]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hscale : ∀ ε : {ε : ℝ // 0 < ε},
      ENNReal.ofReal (Real.log 2) ≤
        ⨆ (ν : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure ν) (_ : ν Set.univ = 1),
          lowerNeutralizedBrinKatokScaleEntropy (fun _ ↦ fullBinaryShift) ν ε.1 := by
    rintro ⟨ε, hε⟩
    have hball_meas : ∀ m ≥ 1, ∀ x : ℕ → Bool,
        μ (neutralizedBowenBall (fun _ ↦ fullBinaryShift) m x ε) ≤
          1 * ENNReal.ofReal (Real.exp (-Real.log 2 * (m : ℝ))) := by
      intro m _ x
      have hsub : neutralizedBowenBall (fun _ ↦ fullBinaryShift) m x ε ⊆
          Set.pi (Finset.range m : Set ℕ) (fun k ↦ ({x k} : Set Bool)) := by
        intro y hy k hk
        have hk_lt : k < m := Finset.mem_range.mp hk
        have hyk := (mem_neutralizedBowenBall_iff.mp hy) k hk_lt
        rw [nonautonIter_const] at hyk
        have hexp_le_one : Real.exp (-(m : ℝ) * ε) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.cast_nonneg) hε.le)
        have hdist_lt_one : dist (fullBinaryShift^[k] x) (fullBinaryShift^[k] y) < 1 :=
          hyk.trans_le hexp_le_one
        change y k = x k
        by_contra hne_k
        have hne_seq : fullBinaryShift^[k] x ≠ fullBinaryShift^[k] y := fun h ↦ by
          have h0 := congrFun h 0
          simp only [fullBinaryShift_iterate_apply, zero_add] at h0
          exact hne_k h0.symm
        have hfd0 : PiNat.firstDiff (fullBinaryShift^[k] x) (fullBinaryShift^[k] y) = 0 := by
          by_contra hpos
          have h0 := PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos)
          simp only [fullBinaryShift_iterate_apply, zero_add] at h0
          exact hne_k h0.symm
        rw [PiNat.dist_eq_of_ne hne_seq, hfd0, pow_zero] at hdist_lt_one
        exact lt_irrefl 1 hdist_lt_one
      have hmeas_cyl : μ (Set.pi (Finset.range m : Set ℕ) (fun k ↦ ({x k} : Set Bool))) =
          (1 / 2 : ℝ≥0∞) ^ m := by
        rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ₀) (s := Finset.range m)
          (fun k _ ↦ measurableSet_singleton (x k))]
        simp [hμ₀_sing]
      have hpow_le : (1 / 2 : ℝ≥0∞) ^ m ≤
          1 * ENNReal.ofReal (Real.exp (-Real.log 2 * (m : ℝ))) := by
        have hexp_half : (1 / 2 : ℝ) ^ m = Real.exp (-Real.log 2 * (m : ℝ)) := by
          rw [show -Real.log 2 * (m : ℝ) = (m : ℝ) * (-Real.log 2) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
        have henn_eq : (1 / 2 : ℝ≥0∞) ^ m = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [one_mul, henn_eq, hexp_half]
      exact (measure_mono hsub).trans (hmeas_cyl.trans_le hpow_le)
    have hpt : ∀ x : ℕ → Bool,
        ENNReal.ofReal (Real.log 2) ≤
          lowerNeutralizedBrinKatokPointwise (fun _ ↦ fullBinaryShift) μ ε x := fun x ↦
      lowerNeutralizedBrinKatokPointwise_ge_of_neutralizedBowenBall_le (fun _ ↦ fullBinaryShift) μ ε
        hlog2 zero_lt_one ENNReal.one_lt_top 1 x (hball_meas · · x)
    have hnbk : ENNReal.ofReal (Real.log 2) ≤
        lowerNeutralizedBrinKatokScaleEntropy (fun _ ↦ fullBinaryShift) μ ε := by
      rw [lowerNeutralizedBrinKatokScaleEntropy_def]
      calc ENNReal.ofReal (Real.log 2) = ENNReal.ofReal (Real.log 2) * μ Set.univ := by simp
        _ = ∫⁻ _ : ℕ → Bool, ENNReal.ofReal (Real.log 2) ∂μ := (lintegral_const _).symm
        _ ≤ ∫⁻ x, lowerNeutralizedBrinKatokPointwise (fun _ ↦ fullBinaryShift) μ ε x ∂μ :=
            lintegral_mono hpt
    exact hnbk.trans (le_iSup₂_of_le μ hμ_prob (le_iSup_of_le measure_univ le_rfl))
  obtain ⟨_, _, hnbk_vp, _⟩ :=
    variational_principle_neutralizedBowenEntropy_const continuous_fullBinaryShift
      isCompact_univ Set.univ_nonempty
  have hge : ENNReal.ofReal (Real.log 2) ≤
      neutralizedBowenEntropy (fun _ ↦ fullBinaryShift) Set.univ := by
    rw [hnbk_vp]
    exact le_iInf hscale
  exact ⟨(ENNReal.ofReal_pos.mpr hlog2).trans_le hge, hge⟩

end NonVacuityWitness

end Papers.arxiv_2303_10132
