module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Michael Gnewuch, Christian
   Weiß, "New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices",
   arXiv:2305.04686v1, https://arxiv.org/abs/2305.04686v1, DOI:
   https://doi.org/10.1007/978-3-031-59762-6_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BracketingCover.DeltaCover
public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumberTheory.BracketingCover.Geometry
public import PaperLib.NumberTheory.BracketingCover.SharpUpperBound
public import PaperLib.NumberTheory.Discrepancy.KoksmaHlawka
public import PaperLib.Probability.Concentration.MaximalBernstein
public import Papers.arxiv_2305_04686.ConstantEnvelopes
public import Papers.arxiv_2305_04686.Constants
public import Papers.arxiv_2305_04686.Defs
public import Papers.arxiv_2305_04686.DiscrepancyBounds

/-!
# Main Theorems: Extreme and Star Discrepancy of Double-Infinite Matrices

This module collects the headline results of Fiedler, Gnewuch, and Weiß (*New Bounds for the
Extreme and the Star Discrepancy of Double-Infinite Matrices*, `arXiv:2305.04686v1`):

1. **Background inequalities cited in Sections 1–2** (all proved under standard Lean axioms):
   - Koksma–Hlawka inequality and its sharpness (`koksma_hlawka_inequality`,
     `koksma_hlawka_inequality_sharp`).
   - Extreme vs. star discrepancy comparison (`extreme_le_two_pow_mul_star`).
   - Einmahl–Mason maximal Bernstein inequality (`maximal_bernstein_inequality`).
   - Covering and bracketing number comparison, sharp repair, and counterexample to the
     unadjusted upper bound (`covering_le_two_mul_bracketing`,
     `two_mul_bracketing_le_covering_add_one_mul`, `covering_bracketing_counterexample`).
   - Gnewuch–Puchhammer–Weiß bracketing upper bound (`gpw_bracketing_upper_bound`) and
     Gnewuch's unanchored-vs-anchored squaring bounds (`unanchored_covering_le_sq`,
     `unanchored_bracketing_le_sq`).
2. **Aistleitner–Weimar bound (Section 1, Theorem 2)**:
   - `aistleitner_weimar_star_discrepancy` with explicit constants `A = 1165`, `B = 178`, and
     `α > ζ⁻¹(2)`.
3. **Main Star Discrepancy Bound (Section 1, Theorem 4)**:
   - `star_discrepancy_double_infinite` with `B = 178`, `A_s = constAStar s` (`constAStar 2 ≤ 942`,
     uniformly `≤ 942` for `s ≥ 2`, strictly decreasing on `1 ≤ s ≤ 101`).
   - `star_discrepancy_double_infinite_monotone` using the globally antitone envelope
     `constAStarEnvelope s` (repairing the non-monotonicity at `s = 101 → 102` witnessed by
     `constAStar_101_lt_102`).
4. **Main Extreme Discrepancy Bound (Section 1, Theorem 5)**:
   - `extreme_discrepancy_double_infinite` with `B = 178`, `A_s = constAExt s` (`≤ 2548` for all
     `s ≥ 1`, strictly decreasing on `1 ≤ s ≤ 101`).
   - `extreme_discrepancy_double_infinite_monotone` using the globally antitone envelope
     `constAExtEnvelope s` (repairing `constAExt_101_lt_102`).
5. **Non-vacuous deterministic existence corollaries** on the canonical infinite-product
   probability space `doubleInfiniteUniformMeasure`, including the explicit symmetric choice
   `α = β = 1.73` from Section 3.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_04686

open MeasureTheory ProbabilityTheory NumberTheory.BracketingCover NumberTheory.Discrepancy
  PaperLib.MeasureTheory

/-! ### 1. Background Theorems from Sections 1 and 2 -/

/-- **Koksma–Hlawka inequality** (Section 1, Theorem 1): for any `f : (Fin s → ℝ) → ℝ` of finite
Hardy–Krause variation and points `x₁, …, xₙ ∈ [0, 1)^s`, the numerical integration error is
bounded by `V_HK(f) · D_n^{*s}(x)`. -/
theorem koksma_hlawka_inequality {s n : ℕ} (hn : 1 ≤ n) {f : (Fin s → ℝ) → ℝ}
    (hf : hardyKrauseVariation f ≠ ⊤) {x : Fin n → Fin s → ℝ}
    (hx : ∀ k, x k ∈ unitCube s) :
    |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) - ∫ z in closedUnitCube s, f z| ≤
      (hardyKrauseVariation f).toReal * starDiscrepancy x :=
  koksma_hlawka hn hf hx

/-- **Sharpness of Koksma–Hlawka** (Section 1, Theorem 1): for any `n ≥ 1`, `s ≥ 1`, point set
`x`, and `ε > 0`, there is a function `f` with `V_HK(f) = 1` whose integration error exceeds
`D_n^{*s}(x) - ε`. -/
theorem koksma_hlawka_inequality_sharp {s n : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (x : Fin n → Fin s → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (Fin s → ℝ) → ℝ, hardyKrauseVariation f = 1 ∧
      starDiscrepancy x - ε <
        |(1 / (n : ℝ)) * ∑ k : Fin n, f (x k) - ∫ z in closedUnitCube s, f z| :=
  koksma_hlawka_sharp hn hs x hε

/-- Classical exponential-in-dimension comparison `D_N^s(x) ≤ 2^s D_N^{*s}(x)` (Section 1). -/
theorem extreme_le_two_pow_mul_star {s N : ℕ} (x : Fin N → Fin s → ℝ) :
    extremeDiscrepancy x ≤ (2 : ℝ) ^ s * starDiscrepancy x :=
  extremeDiscrepancy_le_two_pow_mul_star x

/-- **Maximal Bernstein inequality** (Section 1, Theorem 3; Einmahl–Mason, Lemma 2.2):
for independent mean-zero random variables bounded a.s. by `M > 0`,
the maximum of `|∑_{i<k} X_i|` for `1 ≤ k ≤ n` satisfies the Bernstein tail bound. -/
theorem maximal_bernstein_inequality {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    {n : ℕ} (hn : 1 ≤ n) {M t : ℝ} (hX : ∀ i < n, AEMeasurable (X i) μ)
    (hmean : ∀ i < n, μ[X i] = 0) (hM : ∀ i < n, ∀ᵐ ω ∂μ, |X i ω| ≤ M)
    (hM_pos : 0 < M) (ht : 0 < t) :
    μ.real {ω | t < (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn)
        (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, ∫ ω, X i ω ^ 2 ∂μ) +
        (2 / 3 : ℝ) * M * t)) :=
  h_indep.measureReal_sup'_abs_partialSum_gt_le_two_mul_exp_bernstein hn hX hmean hM hM_pos ht

/-- Left inequality relating covering and bracketing numbers:
`N(δ, 𝓕) ≤ 2 N_[](δ, 𝓕)` (Section 2). -/
theorem covering_le_two_mul_bracketing {s : ℕ} (𝓕 : Set (Set (Fin s → ℝ))) (δ : ℝ) :
    setCoveringNumber 𝓕 δ ≤ 2 * setBracketingNumber 𝓕 δ :=
  setCoveringNumber_le_two_mul_setBracketingNumber 𝓕 δ

/-- Sharp repaired right inequality relating bracketing and covering numbers when `∅ ∈ 𝓕`:
`2 N_[](δ, 𝓕) ≤ (N(δ, 𝓕) + 1)(N(δ, 𝓕) + 2)` (Section 2). -/
theorem two_mul_bracketing_le_covering_add_one_mul {s : ℕ} {𝓕 : Set (Set (Fin s → ℝ))}
    (hEmpty : (∅ : Set (Fin s → ℝ)) ∈ 𝓕) (δ : ℝ) :
    2 * setBracketingNumber 𝓕 δ ≤
      (setCoveringNumber 𝓕 δ + 1) * (setCoveringNumber 𝓕 δ + 2) :=
  two_mul_setBracketingNumber_le_setCoveringNumber_add_one_mul hEmpty δ

/-- Counterexample witnessing that the unadjusted bound `2 N_[](δ, 𝓕) ≤ N(δ, 𝓕)(1 + N(δ, 𝓕))`
fails under Definition 2 when `∅ ∉ Γ` is allowed via `Γ ∪ {∅}`: for `𝓕 = {∅, [0, 1)} ⊆ 𝒞¹` and
`δ = 1/2`, one has `N(1/2, 𝓕) = 1` and `N_[](1/2, 𝓕) = 2`, so `2 N_[] = 4 > 2 = N(1 + N)`. -/
theorem covering_bracketing_counterexample :
    ∃ 𝓕 : Set (Set (Fin 1 → ℝ)),
      𝓕 ⊆ anchoredBoxes 1 ∧ (∅ : Set (Fin 1 → ℝ)) ∈ 𝓕 ∧
      setCoveringNumber 𝓕 (1 / 2 : ℝ) = 1 ∧ setBracketingNumber 𝓕 (1 / 2 : ℝ) = 2 ∧
      setCoveringNumber 𝓕 (1 / 2 : ℝ) * (setCoveringNumber 𝓕 (1 / 2 : ℝ) + 1) <
        2 * setBracketingNumber 𝓕 (1 / 2 : ℝ) :=
  exists_setCoveringNumber_two_mul_bracketing_gt

/-- **Gnewuch–Puchhammer–Weiß bracketing bound** (Section 2, Theorem 6; GPW Theorem 2.5):
`N_[](δ, 𝒞^s) ≤ C_s · (s^s / s!) · (δ⁻¹ + 1)^s` with `C_s = max(1, 1.1^{s - 101})`. -/
theorem gpw_bracketing_upper_bound {s : ℕ} (hs : 1 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ((setBracketingNumber (anchoredBoxes s) δ).toNat : ℝ) ≤
      gpwConstant s * ((s : ℝ) ^ s / (s.factorial : ℝ)) * (δ⁻¹ + 1) ^ s :=
  setBracketingNumber_anchoredBoxes_toNat_le_gpw hs hδ

/-- **Unanchored covering bound** (Section 2, Theorem 7; Gnewuch, Lemma 1.17):
`N(δ, ℛ^s) ≤ N(δ/2, 𝒞^s)^2`. -/
theorem unanchored_covering_le_sq (s : ℕ) (δ : ℝ) :
    setCoveringNumber (unanchoredBoxes s) δ ≤
      (setCoveringNumber (anchoredBoxes s) (δ / 2)) ^ 2 :=
  setCoveringNumber_unanchoredBoxes_le_sq s δ

/-- **Unanchored bracketing bound** (Section 2, Theorem 7; Gnewuch, Lemma 1.18):
`N_[](δ, ℛ^s) ≤ N_[](δ/2, 𝒞^s)^2`. -/
theorem unanchored_bracketing_le_sq (s : ℕ) (δ : ℝ) :
    setBracketingNumber (unanchoredBoxes s) δ ≤
      (setBracketingNumber (anchoredBoxes s) (δ / 2)) ^ 2 :=
  setBracketingNumber_unanchoredBoxes_le_sq s δ

/-! ### 2. Monotonicity Helper for Probability Events -/

private lemma measureReal_discrepancy_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {D : (s N : ℕ) → Ω → ℝ} {α β B₁ B₂ : ℝ} {A₁ A₂ : ℕ → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : ∀ s, 1 ≤ s → A₁ s ≤ A₂ s) (hB : B₁ ≤ B₂) :
    P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        D s N ω ≤
          Real.sqrt (α * A₁ s + β * B₁ * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} ≤
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        D s N ω ≤
          Real.sqrt (α * A₂ s + β * B₂ * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  refine measureReal_mono (fun ω hω s hs N hN ↦ (hω s hs N hN).trans ?_) (measure_ne_top P _)
  have hlog : 0 ≤ Real.log (log2 (N : ℝ)) / (s : ℝ) :=
    div_nonneg (log_log2_nonneg_of_two_le hN) (Nat.cast_nonneg s)
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (hA s hs) hα)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hβ) hlog)

/-! ### 3. Aistleitner–Weimar Bound (Theorem 2) -/

/-- **Aistleitner–Weimar star discrepancy bound** (Section 1, Theorem 2): for `α > ζ⁻¹(2)`,
one has `0 ≤ 1 - (ζ(α) - 1)^2` and, with probability strictly larger than `1 - (ζ(α) - 1)^2`,
every finite prefix `𝒫_{N, S}` (`S ≥ 1`, `N ≥ 2`) satisfies
`D_N^{*S}(𝒫_{N, S}) ≤ √α · √(1165 + 178 · ln(log₂ N) / S) · √(S / N)`. -/
theorem aistleitner_weimar_star_discrepancy {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α : ℝ} (hα : zetaInvTwo < α) :
    0 ≤ 1 - (realZeta α - 1) ^ 2 ∧
    1 - (realZeta α - 1) ^ 2 <
      P.real {ω | ∀ S, 1 ≤ S → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N S ω) ≤
          Real.sqrt α *
            Real.sqrt (1165 + 178 * (Real.log (log2 (N : ℝ)) / (S : ℝ))) *
            Real.sqrt ((S : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  have hα_gt : 1 < α := one_lt_zetaInvTwo.trans hα
  have hζ_lt : realZeta α < 2 := (realZeta_lt_two_iff hα_gt).mpr hα
  have hζ_pos : 0 < realZeta α - 1 := realZeta_sub_one_pos hα_gt
  refine ⟨by nlinarith, ?_⟩
  refine (prob_starDiscrepancy_aw_diag_bound hX hα_gt).trans_le ?_
  refine measureReal_mono (fun ω hω S hS N hN ↦ (hω S hS N hN).trans ?_) (measure_ne_top P _)
  have hlog : 0 ≤ Real.log (log2 (N : ℝ)) / (S : ℝ) :=
    div_nonneg (log_log2_nonneg_of_two_le hN) (Nat.cast_nonneg S)
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)
  exact add_le_add (constAAW_le_1165 hS) (mul_le_mul_of_nonneg_right constB_lt_178.le hlog)

/-! ### 4. Main Star Discrepancy Bound (Theorem 4) -/

/-- **Main star discrepancy bound** (Section 1, Theorem 4): for an i.i.d. uniform
double-infinite matrix `X` and `α, β > 1` with `(ζ(α) - 1)(ζ(β) - 1) < 1`, the simultaneous
star discrepancy bound holds for all `s ≥ 1`, `N ≥ 2` (the natural domain where `ln(log₂ N)` is
defined, matching Theorem 2 and the Section 2 dyadic proof; `main.tex` uses `ℕ = {1, 2, ...}`)
with `B = 178` (`constB < 178`) and `A_s = constAStar s` (`constAStar 2 ≤ 942`, uniformly
`≤ 942` for `s ≥ 2`, strictly decreasing on `1 ≤ s ≤ 101`, increasing at `101 → 102`) with
probability strictly exceeding `1 - (ζ(α) - 1)(ζ(β) - 1)`. -/
theorem star_discrepancy_double_infinite {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    0 < 1 - (realZeta α - 1) * (realZeta β - 1) ∧
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAStar s + β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  refine ⟨by linarith, (prob_starDiscrepancy_bound hX hα hβ).trans_le ?_⟩
  exact measureReal_discrepancy_mono (by linarith) (by linarith) (fun _ _ ↦ le_rfl)
    constB_lt_178.le

/-- **Monotone-envelope repair of the star discrepancy bound**: replacing `constAStar s` (which
increases at `s = 101 → 102`, see `constAStar_101_lt_102`) by its globally antitone envelope
`constAStarEnvelope s` yields a nonincreasing dimension-dependent constant satisfying
`constAStarEnvelope 2 ≤ 942` and the exact same simultaneous probability bound. -/
theorem star_discrepancy_double_infinite_monotone {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    Antitone constAStarEnvelope ∧ constAStarEnvelope 2 ≤ 942 ∧
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAStarEnvelope s +
              β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  refine ⟨constAStarEnvelope_antitone, constAStarEnvelope_le_942 le_rfl, ?_⟩
  refine (star_discrepancy_double_infinite hX hα hβ hζ).2.trans_le ?_
  exact measureReal_discrepancy_mono (by linarith) (by linarith)
    (fun _ hs ↦ constAStar_le_envelope hs) le_rfl

/-! ### 5. Main Extreme Discrepancy Bound (Theorem 5) -/

/-- **Main extreme discrepancy bound** (Section 1, Theorem 5): for an i.i.d. uniform
double-infinite matrix `X` and `α, β > 1` with `(ζ(α) - 1)(ζ(β) - 1) < 1`, the simultaneous
extreme discrepancy bound holds for all `s ≥ 1`, `N ≥ 2` (the natural domain where `ln(log₂ N)`
is defined, matching Theorem 2 and the Section 2 dyadic proof; `main.tex` uses `ℕ = {1, 2, ...}`)
with `B = 178` (`constB < 178`) and `A_s = constAExt s` (`constAExt s ≤ 2548` for all `s ≥ 1`,
strictly decreasing on `1 ≤ s ≤ 101`, increasing at `101 → 102`) with probability strictly
exceeding `1 - (ζ(α) - 1)(ζ(β) - 1)`. -/
theorem extreme_discrepancy_double_infinite {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    0 < 1 - (realZeta α - 1) * (realZeta β - 1) ∧
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        extremeDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAExt s + β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  refine ⟨by linarith, (prob_extremeDiscrepancy_bound hX hα hβ).trans_le ?_⟩
  exact measureReal_discrepancy_mono (by linarith) (by linarith) (fun _ _ ↦ le_rfl)
    constB_lt_178.le

/-- **Monotone-envelope repair of the extreme discrepancy bound**: replacing `constAExt s` (which
increases at `s = 101 → 102`, see `constAExt_101_lt_102`) by its globally antitone envelope
`constAExtEnvelope s` yields a nonincreasing dimension-dependent constant satisfying
`constAExtEnvelope s ≤ 2548` for all `s` and the exact same simultaneous probability bound. -/
theorem extreme_discrepancy_double_infinite_monotone {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (hX : IsDoubleInfiniteUniform X P)
    {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    Antitone constAExtEnvelope ∧ (∀ s, constAExtEnvelope s ≤ 2548) ∧
    1 - (realZeta α - 1) * (realZeta β - 1) <
      P.real {ω | ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        extremeDiscrepancy (prefixMatrix X N s ω) ≤
          Real.sqrt (α * constAExtEnvelope s +
              β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ))} := by
  have := hX.isProbabilityMeasure
  refine ⟨constAExtEnvelope_antitone, constAExtEnvelope_le_2548, ?_⟩
  refine (extreme_discrepancy_double_infinite hX hα hβ hζ).2.trans_le ?_
  exact measureReal_discrepancy_mono (by linarith) (by linarith)
    (fun _ hs ↦ constAExt_le_envelope hs) le_rfl

/-! ### 6. Non-Vacuous Deterministic Existence Corollaries & Section 3 Parameters -/

/-- The symmetric Section 3 parameter choice `α = β = 1.73` satisfies
`(ζ(1.73) - 1) * (ζ(1.73) - 1) < 1`. -/
theorem section3_symmetric_param_valid :
    (realZeta (173 / 100) - 1) * (realZeta (173 / 100) - 1) < 1 := by
  have hpos : 0 < realZeta (173 / 100) - 1 := realZeta_sub_one_pos (by norm_num)
  have hlt : realZeta (173 / 100) < 2 := realZeta_173_lt_two
  nlinarith

private lemma exists_mem_of_measureReal_pos_and_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} {R : Ω → Prop}
    (hE : 0 < P.real E) (hR : ∀ᵐ ω ∂P, R ω) : ∃ ω, R ω ∧ ω ∈ E := by
  have hE_ne : P E ≠ 0 := by
    intro h0
    simp [Measure.real, h0] at hE
  let S : Set Ω := {ω | R ω}
  have hSc : P Sᶜ = 0 := by rwa [ae_iff] at hR
  have hES : P (E ∩ S) ≠ 0 := by
    intro h0
    have hsub : E ⊆ (E ∩ S) ∪ Sᶜ := fun ω hω ↦ by
      by_cases h : ω ∈ S
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    have hle : P E ≤ P (E ∩ S) + P Sᶜ := (measure_mono hsub).trans (measure_union_le _ _)
    rw [h0, hSc, add_zero] at hle
    exact hE_ne (le_antisymm hle zero_le)
  by_contra hnone
  push Not at hnone
  have hempty : E ∩ S = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨h1, h2⟩ ↦ hnone ω h2 h1
  exact hES (by rw [hempty, measure_empty])

/-- **Deterministic existence of a double-infinite matrix with the star discrepancy bound**:
for any `α, β > 1` with `(ζ(α) - 1)(ζ(β) - 1) < 1`, there exists a double-infinite matrix
`x : ℕ → ℕ → ℝ` with all entries in `[0, 1)` simultaneously satisfying the star discrepancy bound
for all `s ≥ 1` and `N ≥ 2`. -/
theorem exists_doubleInfinite_star_discrepancy {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    ∃ x : ℕ → ℕ → ℝ, (∀ n s, x n s ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        starDiscrepancy (fun (i : Fin N) (j : Fin s) ↦ x i.val j.val) ≤
          Real.sqrt (α * constAStar s + β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ)) := by
  have hX := isDoubleInfiniteUniform_doubleInfiniteUniformCoord
  have ⟨hpos, hprob⟩ := star_discrepancy_double_infinite hX hα hβ hζ
  obtain ⟨ω, hω_range, hω_bound⟩ :=
    exists_mem_of_measureReal_pos_and_ae (hpos.trans hprob) hX.ae_mem_Ico
  exact ⟨fun n s ↦ doubleInfiniteUniformCoord n s ω, hω_range,
    fun s hs N hN ↦ by simpa only [prefixMatrix_def] using hω_bound s hs N hN⟩

/-- **Deterministic existence of a double-infinite matrix with the extreme discrepancy bound**:
for any `α, β > 1` with `(ζ(α) - 1)(ζ(β) - 1) < 1`, there exists a double-infinite matrix
`x : ℕ → ℕ → ℝ` with all entries in `[0, 1)` simultaneously satisfying the extreme discrepancy
bound for all `s ≥ 1` and `N ≥ 2`. -/
theorem exists_doubleInfinite_extreme_discrepancy {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hζ : (realZeta α - 1) * (realZeta β - 1) < 1) :
    ∃ x : ℕ → ℕ → ℝ, (∀ n s, x n s ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        extremeDiscrepancy (fun (i : Fin N) (j : Fin s) ↦ x i.val j.val) ≤
          Real.sqrt (α * constAExt s + β * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ)) := by
  have hX := isDoubleInfiniteUniform_doubleInfiniteUniformCoord
  have ⟨hpos, hprob⟩ := extreme_discrepancy_double_infinite hX hα hβ hζ
  obtain ⟨ω, hω_range, hω_bound⟩ :=
    exists_mem_of_measureReal_pos_and_ae (hpos.trans hprob) hX.ae_mem_Ico
  exact ⟨fun n s ↦ doubleInfiniteUniformCoord n s ω, hω_range,
    fun s hs N hN ↦ by simpa only [prefixMatrix_def] using hω_bound s hs N hN⟩

/-- Explicit deterministic existence witness at the Section 3 symmetric parameter `α = β = 1.73`,
simultaneously providing a double-infinite matrix in `[0, 1)` satisfying the extreme discrepancy
bound with `constAExt s ≤ 2548` and `B = 178`. -/
theorem exists_doubleInfinite_extreme_discrepancy_173 :
    ∃ x : ℕ → ℕ → ℝ, (∀ n s, x n s ∈ Set.Ico (0 : ℝ) 1) ∧
      ∀ s, 1 ≤ s → ∀ N, 2 ≤ N →
        extremeDiscrepancy (fun (i : Fin N) (j : Fin s) ↦ x i.val j.val) ≤
          Real.sqrt ((173 / 100 : ℝ) * constAExt s +
              (173 / 100 : ℝ) * 178 * (Real.log (log2 (N : ℝ)) / (s : ℝ))) *
            Real.sqrt ((s : ℝ) / (N : ℝ)) :=
  exists_doubleInfinite_extreme_discrepancy (by norm_num) (by norm_num)
    section3_symmetric_param_valid

end Papers.arxiv_2305_04686
