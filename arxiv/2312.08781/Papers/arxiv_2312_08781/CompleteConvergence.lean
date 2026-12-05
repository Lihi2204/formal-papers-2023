module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08781.CenteringDecay
public import Papers.arxiv_2312_08781.WeightedTruncation

import PaperLib.Analysis.Asymptotics.DyadicSlowVariation
import Mathlib.Data.PNat.Basic

/-!
# Complete Convergence for Weighted Sums of END Random Variables

This module proves the headline complete convergence theorems for weighted sums of identically
distributed extended negatively dependent (END) random variables under sublinear expectations from
Section 2 and Section 4 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear
expectations and applications", `arXiv:2312.08781v1`) under standard Lean axioms, together with
non-degenerate intended-domain witnesses across all parameter regimes.

## Main declarations

* `Papers.arxiv_2312_08781.thm2_4_upper`, `Papers.arxiv_2312_08781.thm2_4`: complete
  convergence for weighted sums of identically distributed END observables when `0 < p < 2`,
  `α > 0`, and `α * p > 1` (one-sided upper-tail `(M6)` and two-sided `(M7)` forms).
* `Papers.arxiv_2312_08781.thm2_5_upper`, `Papers.arxiv_2312_08781.thm2_5`: critical-scaling
  complete convergence at `α = 1 / p` (`0 < p < 2`) under `Eh (max (|X|^p - c) 0) → 0` when
  `1 ≤ p < 2` (one-sided upper-tail `(M8)` and two-sided forms).
* `Papers.arxiv_2312_08781.exists_thm2_4_witness_lt_one`,
  `Papers.arxiv_2312_08781.exists_thm2_4_witness_p_one`,
  `Papers.arxiv_2312_08781.exists_thm2_4_witness_gt_one`,
  `Papers.arxiv_2312_08781.exists_thm2_5_witness`: non-degenerate intended-domain witnesses on
  `infinitePiSymmetricCredal` with strict Knightian ambiguity `1 < 4`, non-constant slowly varying
  `l(x) = Real.log (max x 2)`, and non-constant weights `a n i = 1 + i / n`.

## Source correspondence

Corresponds to Theorems 2.4 and 2.5 in Section 2 and Section 4 of
`main.tex`:
- Weighted complete convergence (`Theorem 2.4`, `(M6)`--`(M7)`): `thm2_4_upper`, `thm2_4`.
- Critical-scaling weighted complete convergence (`Theorem 2.5`, `(M8)` and two-sided):
  `thm2_5_upper`, `thm2_5`.
- Intended-domain witnesses: `exists_thm2_4_witness_lt_one`, `exists_thm2_4_witness_p_one`,
  `exists_thm2_4_witness_gt_one`, `exists_thm2_5_witness`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace Papers.arxiv_2312_08781

/-! ### 1. Main complete convergence theorems -/

section MainTheorems

/-- **Complete convergence for weighted sums of END random variables (one-sided upper tail,
`α * p > 1`)**: for `0 < p < 2`, `α > 0`, `α * p > 1`, `p < q`, nonnegative weights satisfying
`∑_{i=1}^n a_{ni}^q ≤ C * n`, identically distributed END observables `{X; X_n}` with
`Eh X = 0` and `Eh |X|^p < ∞` when `p > 1`, measurable slowly varying `l > 0`, and
`ChoquetIntegrable V (|X|^p * l(|X|^(1/α)))`, the series
`∑ n^(α*p - 2) * l(n) * V(∑_{i=1}^n a_{ni} X_i > ε n^α)` converges for every `ε > 0`. -/
theorem thm2_4_upper {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p α q K : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hα : 0 < α) (hαp : 1 < α * p) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    (hEND : IsENDWith Eh Xseq K)
    (hmean : 1 < p → Eh X = 0 ∧ Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω}) := by
  rcases lt_or_ge p 1 with hp1 | hp1
  · exact complete_conv_lt_one hEh hp0 hp1 hα hpq hX hXseq hid hl hl_meas hl_pos
      ha_nn ha_bound hC hε
  · refine complete_conv_ge_one_of_centering hEh hp1 hp2 hα hpq hX hXseq hid hEND
      hl hl_meas hl_pos ha_nn ha_bound hC ?_ hε
    rcases hp1.eq_or_lt with rfl | hp1_gt
    · have hα1 : 1 < α := by linarith
      have hC1 : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ (1 : ℝ) * l (|X ω| ^ (1 / α))) := hC
      exact centering_eq_one hEh hα1 hX hl hl_meas hl_pos hC1
    · exact centering_gt_one hEh hp1_gt hαp hX (hmean hp1_gt).1 (hmean hp1_gt).2

/-- **Complete convergence for weighted sums of END random variables (two-sided, `α * p > 1`)**:
adding `pengLowerExpectation Eh X = 0` when `p > 1` yields convergence of
`∑ n^(α*p - 2) * l(n) * V(|∑_{i=1}^n a_{ni} X_i| > ε n^α)` for every `ε > 0`. -/
theorem thm2_4 {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p α q K : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hα : 0 < α) (hαp : 1 < α * p) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    (hEND : IsENDWith Eh Xseq K)
    (hmean : 1 < p → Eh X = 0 ∧ Eh (fun ω ↦ |X ω| ^ p) ≠ ⊤)
    (hlower : 1 < p → pengLowerExpectation Eh X = 0)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ α < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|}) := by
  have hpos := thm2_4_upper hEh hp0 hp2 hα hαp hpq hX hXseq hid hEND hmean
    hl hl_meas hl_pos ha_nn ha_bound hC hε
  have hneg := thm2_4_upper hEh hp0 hp2 hα hαp hpq
    (hEh.isPengObservableSpace.neg_mem hX)
    (fun n ↦ hEh.isPengObservableSpace.neg_mem (hXseq n))
    (fun n ↦ (hid n).comp isPengLocalLip_id.neg) hEND.neg
    (fun hp1 ↦ ⟨by
        have hlo := hlower hp1
        rw [pengLowerExpectation_apply] at hlo
        simpa using congrArg Neg.neg hlo,
      by simpa [abs_neg] using (hmean hp1).2⟩)
    hl hl_meas hl_pos ha_nn ha_bound
    (by simpa only [Pi.neg_apply, abs_neg] using hC) hε
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
    (hEh.pengUpperCapacity_nonneg _)) (fun n ↦ ?_) (hpos.add hneg)
  have hsub : {ω | ε * (n : ℝ) ^ α < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|} ⊆
      {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ∪
        {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (-Xseq i ω)} := fun ω hω ↦ by
    have hω' : ε * (n : ℝ) ^ α < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω| := hω
    rcases lt_abs.mp hω' with hp | hn
    · exact Or.inl hp
    · exact Or.inr (by simpa [mul_neg, Finset.sum_neg_distrib] using hn)
  have hsub' : {ω | ε * (n : ℝ) ^ α < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|} ⊆
      {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ∪
        {ω | ε * (n : ℝ) ^ α < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (-Xseq i) ω} := by
    simpa only [Pi.neg_apply] using hsub
  have hcap := (hEh.pengUpperCapacity_mono hsub').trans (hEh.pengUpperCapacity_union_le _ _)
  have hpref_nn : 0 ≤ (n : ℝ) ^ (α * p - 2) * l (n : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le
  exact (mul_le_mul_of_nonneg_left hcap hpref_nn).trans_eq (mul_add _ _ _)

/-- **Complete convergence for weighted sums of END random variables (one-sided upper tail,
critical `α * p = 1`)**: for `0 < p < 2`, `p < q`, nonnegative weights satisfying
`∑_{i=1}^n a_{ni}^q ≤ C * n`, identically distributed END observables `{X; X_n}` with `Eh X = 0`
and `Eh (max (|X|^p - c) 0) → 0` when `p ≥ 1`, measurable slowly varying `l > 0`, and
`ChoquetIntegrable V (|X|^p * l(|X|^p))`, the series
`∑ n^(-1) * l(n) * V(∑_{i=1}^n a_{ni} X_i > ε n^(1/p))` converges for every `ε > 0`. -/
theorem thm2_5_upper {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p q K : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    (hEND : IsENDWith Eh Xseq K)
    (hmean : 1 ≤ p → Eh X = 0 ∧
      Filter.Tendsto (fun c : ℝ ↦ Eh (fun ω ↦ max (|X ω| ^ p - c) 0))
        Filter.atTop (nhds 0))
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh) (fun ω ↦ |X ω| ^ p * l (|X ω| ^ p)))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (-1 : ℝ) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ (1 / p) < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω}) := by
  have hα : 0 < 1 / p := one_div_pos.mpr hp0
  have hC' : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / (1 / p)))) := by
    simpa only [one_div_one_div] using hC
  have hexp : ∀ n : ℕ+, (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ ((1 / p) * p - 2) := fun n ↦ by
    congr 1; rw [one_div_mul_cancel hp0.ne']; norm_num
  simp_rw [hexp]
  rcases lt_or_ge p 1 with hp1 | hp1
  · exact complete_conv_lt_one hEh hp0 hp1 hα hpq hX hXseq hid hl hl_meas hl_pos
      ha_nn ha_bound hC' hε
  · refine complete_conv_ge_one_of_centering hEh hp1 hp2 hα hpq hX hXseq hid hEND
      hl hl_meas hl_pos ha_nn ha_bound hC' ?_ hε
    exact centering_critical hEh hp1 hX (hmean hp1).1 (hmean hp1).2

/-- **Complete convergence for weighted sums of END random variables (two-sided, critical
`α * p = 1`)**: adding `pengLowerExpectation Eh X = 0` when `p ≥ 1` yields convergence of
`∑ n^(-1) * l(n) * V(|∑_{i=1}^n a_{ni} X_i| > ε n^(1/p))` for every `ε > 0`. -/
theorem thm2_5 {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {p q K : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q)
    {X : Ω → ℝ} {Xseq : ℕ+ → Ω → ℝ}
    (hX : X ∈ 𝓗) (hXseq : ∀ n, Xseq n ∈ 𝓗) (hid : ∀ n, HasPengSameDist Eh (Xseq n) Eh X)
    (hEND : IsENDWith Eh Xseq K)
    (hmean : 1 ≤ p → Eh X = 0 ∧
      Filter.Tendsto (fun c : ℝ ↦ Eh (fun ω ↦ max (|X ω| ^ p - c) 0))
        Filter.atTop (nhds 0))
    (hlower : 1 ≤ p → pengLowerExpectation Eh X = 0)
    {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l)
    (hl_pos : ∀ x > 0, 0 < l x)
    {a : ℕ+ → ℕ+ → ℝ} (ha_nn : ∀ n i : ℕ+, i ≤ n → 0 ≤ a n i)
    (ha_bound : ∃ C > (0 : ℝ), ∀ n : ℕ+, ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i ^ q ≤ C * (n : ℝ))
    (hC : ChoquetIntegrable (pengUpperCapacity 𝓗 Eh) (fun ω ↦ |X ω| ^ p * l (|X ω| ^ p)))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (-1 : ℝ) * l (n : ℝ) *
        pengUpperCapacity 𝓗 Eh
          {ω | ε * (n : ℝ) ^ (1 / p) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|}) := by
  have hpos := thm2_5_upper hEh hp0 hp2 hpq hX hXseq hid hEND hmean
    hl hl_meas hl_pos ha_nn ha_bound hC hε
  have hneg := thm2_5_upper hEh hp0 hp2 hpq
    (hEh.isPengObservableSpace.neg_mem hX)
    (fun n ↦ hEh.isPengObservableSpace.neg_mem (hXseq n))
    (fun n ↦ (hid n).comp isPengLocalLip_id.neg) hEND.neg
    (fun hp1 ↦ ⟨by
        have hlo := hlower hp1
        rw [pengLowerExpectation_apply] at hlo
        simpa using congrArg Neg.neg hlo,
      by simpa [abs_neg] using (hmean hp1).2⟩)
    hl hl_meas hl_pos ha_nn ha_bound
    (by simpa only [Pi.neg_apply, abs_neg] using hC) hε
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
    (hEh.pengUpperCapacity_nonneg _)) (fun n ↦ ?_) (hpos.add hneg)
  have hsub : {ω | ε * (n : ℝ) ^ (1 / p) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|} ⊆
      {ω | ε * (n : ℝ) ^ (1 / p) < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ∪
        {ω | ε * (n : ℝ) ^ (1 / p) < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (-Xseq i ω)} :=
    fun ω hω ↦ by
      have hω' : ε * (n : ℝ) ^ (1 / p) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω| := hω
      rcases lt_abs.mp hω' with hp | hn
      · exact Or.inl hp
      · exact Or.inr (by simpa [mul_neg, Finset.sum_neg_distrib] using hn)
  have hsub' : {ω | ε * (n : ℝ) ^ (1 / p) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|} ⊆
      {ω | ε * (n : ℝ) ^ (1 / p) < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω} ∪
        {ω | ε * (n : ℝ) ^ (1 / p) < ∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * (-Xseq i) ω} := by
    simpa only [Pi.neg_apply] using hsub
  have hcap := (hEh.pengUpperCapacity_mono hsub').trans (hEh.pengUpperCapacity_union_le _ _)
  have hpref_nn : 0 ≤ (n : ℝ) ^ (-1 : ℝ) * l (n : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (Nat.cast_pos.mpr n.pos)).le
  exact (mul_le_mul_of_nonneg_left hcap hpref_nn).trans_eq (mul_add _ _ _)

end MainTheorems

/-! ### 2. Non-vacuity intended-domain witnesses -/

section NonVacuityWitnesses

private lemma pengUpperCapacity_infinitePiSymmetricCredal_gt_two_eq_zero :
    pengUpperCapacity (credalMomentPengDomain infinitePiSymmetricCredal)
      (credalPengUpperExpectation infinitePiSymmetricCredal)
      {ω : ℕ+ → ℝ | 2 < |pnatCoord 1 ω|} = 0 := by
  have hmeas : MeasurableSet {ω : ℕ+ → ℝ | 2 < |pnatCoord 1 ω|} := by
    simp only [pnatCoord_apply]
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply 1))
  rw [pengUpperCapacity_credalMoment_eq_upperProb nonempty_infinitePiSymmetricCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_infinitePiSymmetricCredal hP) hmeas]
  have hP0 : ∀ P ∈ infinitePiSymmetricCredal,
      P.real {ω : ℕ+ → ℝ | 2 < |pnatCoord 1 ω|} = 0 := fun P hP ↦ by
    have hmap_eq : ∀ a : ℝ, (a = 1 ∨ a = 2) →
        (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)).real
          {ω : ℕ+ → ℝ | 2 < |pnatCoord 1 ω|} = 0 := fun a ha ↦ by
      have hpre : {ω : ℕ+ → ℝ | 2 < |pnatCoord 1 ω|} =
          (pnatCoord 1) ⁻¹' {x : ℝ | 2 < |x|} := rfl
      have hmeas_x : MeasurableSet {x : ℝ | 2 < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      rw [hpre, Measure.real_def, pnatCoord_def,
        ← Measure.map_apply (measurable_pi_apply 1) hmeas_x,
        Measure.infinitePi_map_eval, twoPointSymmMeasure_apply]
      have h1 : Measure.dirac (-a) {x : ℝ | 2 < |x|} = 0 := by
        rw [Measure.dirac_apply' _ hmeas_x]
        have hnot : (-a : ℝ) ∉ {x : ℝ | 2 < |x|} := by
          simp only [Set.mem_ofPred_eq, abs_neg, not_lt]
          rcases ha with rfl | rfl <;> norm_num
        simp [hnot]
      have h2 : Measure.dirac a {x : ℝ | 2 < |x|} = 0 := by
        rw [Measure.dirac_apply' _ hmeas_x]
        have hnot : a ∉ {x : ℝ | 2 < |x|} := by
          simp only [Set.mem_ofPred_eq, not_lt]
          rcases ha with rfl | rfl <;> norm_num
        simp [hnot]
      simp [h1, h2]
    rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl
    · exact hmap_eq 1 (Or.inl rfl)
    · exact hmap_eq 2 (Or.inr rfl)
  apply le_antisymm
  · rw [upperProb_apply]
    refine csSup_le (nonempty_infinitePiSymmetricCredal.image _) ?_
    rintro _ ⟨P, hP, rfl⟩; exact (hP0 P hP).le
  · exact upperProb_nonneg nonempty_infinitePiSymmetricCredal
      (fun _ hP ↦ isProbabilityMeasure_of_mem_infinitePiSymmetricCredal hP) _

private lemma choquetIntegrable_infinitePiSymmetricCredal_log_max_two
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) :
    ChoquetIntegrable (pengUpperCapacity (credalMomentPengDomain infinitePiSymmetricCredal)
      (credalPengUpperExpectation infinitePiSymmetricCredal))
      (fun ω ↦ |pnatCoord 1 ω| ^ p * Real.log (max (|pnatCoord 1 ω| ^ γ) 2)) := by
  let V := pengUpperCapacity (credalMomentPengDomain infinitePiSymmetricCredal)
    (credalPengUpperExpectation infinitePiSymmetricCredal)
  let Y : (ℕ+ → ℝ) → ℝ := fun ω ↦
    |pnatCoord 1 ω| ^ p * Real.log (max (|pnatCoord 1 ω| ^ γ) 2)
  have hEh := isPengSublinearExpectation_infinitePiSymmetricCredal
  have hl_pos : ∀ x : ℝ, 0 < Real.log (max x 2) := fun x ↦
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right x 2))
  have hY_nn : ∀ ω, 0 ≤ Y ω := fun ω ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hl_pos _).le
  rw [choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg hEh.pengUpperCapacity_univ hY_nn]
  let M : ℝ := 2 ^ p * Real.log (max (2 ^ γ) 2)
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg zero_le_two _) (hl_pos _).le
  have hV_zero : ∀ t > M, V {ω | t ≤ Y ω} = 0 := fun t ht ↦ by
    refine le_antisymm ?_ (hEh.pengUpperCapacity_nonneg _)
    calc V {ω | t ≤ Y ω} ≤ V {ω | 2 < |pnatCoord 1 ω|} := by
          refine hEh.pengUpperCapacity_mono fun ω hω ↦ ?_
          by_contra hle
          have h2 : |pnatCoord 1 ω| ≤ 2 := not_lt.mp hle
          have hY_le : Y ω ≤ M := by
            dsimp only [Y, M]
            have h1 : |pnatCoord 1 ω| ^ p ≤ 2 ^ p := Real.rpow_le_rpow (abs_nonneg _) h2 hp.le
            have h2g : |pnatCoord 1 ω| ^ γ ≤ 2 ^ γ := Real.rpow_le_rpow (abs_nonneg _) h2 hγ.le
            have h3 : Real.log (max (|pnatCoord 1 ω| ^ γ) 2) ≤ Real.log (max (2 ^ γ) 2) :=
              Real.log_le_log (lt_of_lt_of_le two_pos (le_max_right _ _)) (max_le_max h2g le_rfl)
            exact mul_le_mul h1 h3 (hl_pos _).le (Real.rpow_nonneg zero_le_two _)
          linarith [Set.mem_ofPred_eq.mp hω]
      _ = 0 := pengUpperCapacity_infinitePiSymmetricCredal_gt_two_eq_zero
  have h_lint : choquetIntegralPos V Y ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    rw [choquetIntegralPos_apply]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    by_cases htM : t ≤ M
    · have ht_mem : t ∈ Set.Ioc (0 : ℝ) M := ⟨ht, htM⟩
      rw [Set.indicator_of_mem ht_mem]
      exact ENNReal.ofReal_le_one.mpr (hEh.pengUpperCapacity_le_one _)
    · have ht_not : t ∉ Set.Ioc (0 : ℝ) M := fun h ↦ htM h.2
      rw [Set.indicator_of_notMem ht_not, hV_zero t (not_le.mp htM), ENNReal.ofReal_zero]
  have h_val : (∫⁻ t in Set.Ioi (0 : ℝ),
      (Set.Ioc (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) = ENNReal.ofReal M := by
    rw [MeasureTheory.setLIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioi_self), MeasureTheory.setLIntegral_const,
      one_mul, Real.volume_Ioc, sub_zero]
  exact (lt_of_le_of_lt (h_lint.trans_eq h_val) ENNReal.ofReal_lt_top).ne

private lemma weights_one_add_div_props {q : ℝ} (hq : 0 ≤ q) :
    (∀ n i : ℕ+, i ≤ n → 0 ≤ (1 + (i : ℝ) / (n : ℝ))) ∧
    ∃ C > (0 : ℝ), ∀ n : ℕ+,
      ∑ i ∈ Finset.Icc (1 : ℕ+) n, (1 + (i : ℝ) / (n : ℝ)) ^ q ≤ C * (n : ℝ) := by
  refine ⟨fun n i _ ↦ by positivity, 2 ^ q, Real.rpow_pos_of_pos two_pos q, fun n ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  calc ∑ i ∈ Finset.Icc (1 : ℕ+) n, (1 + (i : ℝ) / (n : ℝ)) ^ q
      ≤ ∑ _i ∈ Finset.Icc (1 : ℕ+) n, (2 : ℝ) ^ q := Finset.sum_le_sum fun i hi ↦ by
        have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        exact Real.rpow_le_rpow (by positivity) (by linarith [(div_le_one hn_pos).mpr hi_le]) hq
    _ = 2 ^ q * (n : ℝ) := by
        rw [Finset.sum_const, PNat.card_Icc, nsmul_eq_mul, mul_comm]; simp

private lemma infinitePiSymmetricCredal_abs_rpow_ne_top {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ |pnatCoord 1 ω| ^ p) ≠ ⊤ := by
  have hEh := isPengSublinearExpectation_infinitePiSymmetricCredal
  have hX1 := pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal 1
  have hXp_mem := hEh.isPengObservableSpace.abs_rpow_mem hX1 hp1
  have hX2_mem := hEh.isPengObservableSpace.pow_mem hX1 2
  have hpt : (fun ω ↦ |pnatCoord 1 ω| ^ p) ≤ fun ω ↦ (1 : ℝ) + pnatCoord 1 ω ^ 2 := fun ω ↦ by
    change |pnatCoord 1 ω| ^ p ≤ 1 + pnatCoord 1 ω ^ 2
    rcases le_or_gt |pnatCoord 1 ω| 1 with h1 | h1
    · linarith [Real.rpow_le_rpow (abs_nonneg _) h1 (zero_le_one.trans hp1),
        Real.one_rpow p, sq_nonneg (pnatCoord 1 ω)]
    · have h2 : |pnatCoord 1 ω| ^ p ≤ |pnatCoord 1 ω| ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le hp2
      rw [Real.rpow_two, sq_abs] at h2; linarith
  have hm := hEh.mono hXp_mem (hEh.isPengObservableSpace.add_mem hEh.isPengObservableSpace.one_mem
    hX2_mem) hpt
  have hadd := hEh.map_add_const hX2_mem 1
  have hle : credalPengUpperExpectation infinitePiSymmetricCredal
      (fun ω ↦ |pnatCoord 1 ω| ^ p) ≤ 5 := by
    calc credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ |pnatCoord 1 ω| ^ p)
        ≤ credalPengUpperExpectation infinitePiSymmetricCredal
            ((1 : (ℕ+ → ℝ) → ℝ) + fun ω ↦ pnatCoord 1 ω ^ 2) := hm
      _ = credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ pnatCoord 1 ω ^ 2 + 1) := by
            congr 1; ext ω; simp [add_comm]
      _ = credalPengUpperExpectation infinitePiSymmetricCredal (fun ω ↦ pnatCoord 1 ω ^ 2) + 1 :=
            hadd
      _ = 4 + 1 := by rw [credalPengUpperExpectation_pnatCoord_sq_infinitePiSymmetricCredal 1]
      _ = 5 := by norm_num
  exact (hle.trans_lt (EReal.coe_lt_top 5)).ne

private lemma infinitePiSymmetricCredal_tail_tendsto_zero {p : ℝ} (hp1 : 1 ≤ p) :
    Filter.Tendsto (fun c : ℝ ↦
      credalPengUpperExpectation infinitePiSymmetricCredal
        (fun ω ↦ max (|pnatCoord 1 ω| ^ p - c) 0)) Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2 ^ p, fun c hc ↦ ?_⟩)
  let g : ℝ → ℝ := fun x ↦ max (|x| ^ p - c) 0
  have hg : Measurable g :=
    (((continuous_abs.rpow_const fun _ ↦ Or.inr (zero_le_one.trans hp1)).sub
      continuous_const).max continuous_const).measurable
  have hg_val : ∀ x : ℝ, |x| ≤ 2 → g x = 0 := fun x hx ↦
    max_eq_right (sub_nonpos.mpr
      ((Real.rpow_le_rpow (abs_nonneg x) hx (zero_le_one.trans hp1)).trans hc))
  have hev : ∀ a : ℝ, (a = 1 ∨ a = 2) →
      extendedIntegral (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a))
        (fun ω ↦ (g (pnatCoord 1 ω) : EReal)) = 0 := fun a ha ↦ by
    have hmap : Measure.map (pnatCoord 1)
        (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) = twoPointSymmMeasure a := by
      rw [pnatCoord_def]; exact Measure.infinitePi_map_eval _ 1
    have hp_meas : Measurable (pnatCoord 1) := by rw [pnatCoord_def]; exact measurable_pi_apply 1
    have hint : Integrable (fun ω ↦ g (pnatCoord 1 ω))
        (Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) :=
      (integrable_map_measure hg.aestronglyMeasurable hp_meas.aemeasurable).mp
        (by rw [hmap]; exact integrable_twoPointSymmMeasure a g)
    have h_int_eq : ∫ ω, g (pnatCoord 1 ω)
        ∂(Measure.infinitePi (fun _ : ℕ+ ↦ twoPointSymmMeasure a)) = 0 := by
      rw [← integral_map hp_meas.aemeasurable hg.aestronglyMeasurable, hmap,
        integral_twoPointSymmMeasure]
      have ha2 : |a| ≤ 2 := by rcases ha with rfl | rfl <;> norm_num
      rw [hg_val (-a) (by simpa [abs_neg] using ha2), hg_val a ha2]; ring
    rw [extendedIntegral_coe_of_integrable hint, h_int_eq, EReal.coe_zero]
  dsimp only
  symm
  rw [credalPengUpperExpectation_apply, credalExtendedUpperExpectation_apply]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · rcases mem_infinitePiSymmetricCredal_iff.mp hP with rfl | rfl
    · exact (hev 1 (Or.inl rfl)).le
    · exact (hev 2 (Or.inr rfl)).le
  · rw [← hev 1 (Or.inl rfl)]
    exact le_iSup₂ (f := fun Q _ ↦ extendedIntegral Q (fun ω ↦ (g (pnatCoord 1 ω) : EReal)))
      _ (mem_infinitePiSymmetricCredal_iff.mpr (Or.inl rfl))

private lemma log_max_two_slowlyVarying_props :
    Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.log (max x 2)) ∧
      Measurable (fun x : ℝ ↦ Real.log (max x 2)) ∧
      (∀ x > (0 : ℝ), 0 < Real.log (max x 2)) :=
  ⟨Asymptotics.isSlowlyVarying_log_max_two,
    Continuous.measurable ((continuous_id.max continuous_const).log fun x ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right x 2)).ne'),
    fun x _ ↦ Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right x 2))⟩

private lemma infinitePiSymmetricCredal_thm2_4_witness {p α q : ℝ}
    (hp0 : 0 < p) (hp2 : p < 2) (hα : 0 < α) (hαp : 1 < α * p) (hpq : p < q)
    (hmean_bd : 1 < p → (credalPengUpperExpectation infinitePiSymmetricCredal
      (fun ω ↦ |pnatCoord 1 ω| ^ p) ≠ ⊤)) :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal)
      (X : (ℕ+ → ℝ) → ℝ) (Xseq : ℕ+ → (ℕ+ → ℝ) → ℝ) (l : ℝ → ℝ) (a : ℕ+ → ℕ+ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ (∀ n, Xseq n ∈ 𝓗) ∧
        (∀ n, HasPengSameDist Eh (Xseq n) Eh X) ∧ IsENDWith Eh Xseq 1 ∧
        Eh X = 0 ∧ pengLowerExpectation Eh X = 0 ∧
        pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧ Eh (fun ω ↦ X ω ^ 2) = 4 ∧
        Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
        ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))) ∧
        (∀ {ε : ℝ}, 0 < ε → Summable (fun n : ℕ+ ↦
          (n : ℝ) ^ (α * p - 2) * l (n : ℝ) *
            pengUpperCapacity 𝓗 Eh
              {ω | ε * (n : ℝ) ^ α < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|})) := by
  let 𝓗 := credalMomentPengDomain infinitePiSymmetricCredal
  let Eh := credalPengUpperExpectation infinitePiSymmetricCredal
  let l : ℝ → ℝ := fun x ↦ Real.log (max x 2)
  let a : ℕ+ → ℕ+ → ℝ := fun n i ↦ 1 + (i : ℝ) / (n : ℝ)
  have hEh := isPengSublinearExpectation_infinitePiSymmetricCredal
  have hX1 := pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal 1
  have hXseq := pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal
  have hid : ∀ n, HasPengSameDist Eh (pnatCoord n) Eh (pnatCoord 1) :=
    fun n ↦ hasPengSameDist_pnatCoord_infinitePiSymmetricCredal n 1
  have hEND := isENDWith_pnatCoord_infinitePiSymmetricCredal
  have hmean_u := credalPengUpperExpectation_pnatCoord_infinitePiSymmetricCredal 1
  have hmean_l := pengLowerExpectation_pnatCoord_infinitePiSymmetricCredal 1
  have hvar_l := pengLowerExpectation_pnatCoord_sq_infinitePiSymmetricCredal 1
  have hvar_u := credalPengUpperExpectation_pnatCoord_sq_infinitePiSymmetricCredal 1
  obtain ⟨hl, hl_meas, hl_pos⟩ := log_max_two_slowlyVarying_props
  have ha := weights_one_add_div_props (hp0.trans hpq).le
  have hC := choquetIntegrable_infinitePiSymmetricCredal_log_max_two hp0 (one_div_pos.mpr hα)
  refine ⟨𝓗, Eh, pnatCoord 1, pnatCoord, l, a, hEh, hX1, hXseq, hid, hEND, hmean_u, hmean_l,
    hvar_l, hvar_u, hl, hl_meas, hl_pos, hC, fun {ε} hε ↦ ?_⟩
  exact thm2_4 hEh hp0 hp2 hα hαp hpq hX1 hXseq hid hEND
    (fun hp1 ↦ ⟨hmean_u, hmean_bd hp1⟩) (fun _ ↦ hmean_l)
    hl hl_meas hl_pos ha.1 ha.2 hC hε

/-- **Non-vacuity witness for `thm2_4` (`0 < p < 1`)**: on `ℕ+ → ℝ` with
`infinitePiSymmetricCredal`, strict second-moment Knightian ambiguity `1 < 4`, non-constant
slowly varying `l(x) = Real.log (max x 2)`, non-constant weights `a n i = 1 + i / n`, and
parameters `p = 1/2`, `α = 3`, `q = 1`, all hypotheses of `thm2_4` hold and the two-sided
complete convergence series converges. -/
theorem exists_thm2_4_witness_lt_one :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal)
      (X : (ℕ+ → ℝ) → ℝ) (Xseq : ℕ+ → (ℕ+ → ℝ) → ℝ) (l : ℝ → ℝ) (a : ℕ+ → ℕ+ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ (∀ n, Xseq n ∈ 𝓗) ∧
        (∀ n, HasPengSameDist Eh (Xseq n) Eh X) ∧ IsENDWith Eh Xseq 1 ∧
        pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧ Eh (fun ω ↦ X ω ^ 2) = 4 ∧
        Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
        ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ (1 / 2 : ℝ) * l (|X ω| ^ (1 / (3 : ℝ)))) ∧
        (∀ {ε : ℝ}, 0 < ε → Summable (fun n : ℕ+ ↦
          (n : ℝ) ^ ((3 : ℝ) * (1 / 2 : ℝ) - 2) * l (n : ℝ) *
            pengUpperCapacity 𝓗 Eh
              {ω | ε * (n : ℝ) ^ (3 : ℝ) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|})) := by
  obtain ⟨𝓗, Eh, X, Xseq, l, a, hEh, hX, hXseq, hid, hEND,
      _, _, hvl, hvu, hl, hlm, hlp, hC, hsum⟩ :=
    infinitePiSymmetricCredal_thm2_4_witness (p := 1 / 2) (α := 3) (q := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h ↦ by linarith)
  exact ⟨𝓗, Eh, X, Xseq, l, a, hEh, hX, hXseq, hid, hEND, hvl, hvu, hl, hlm, hlp, hC, hsum⟩

/-- **Non-vacuity witness for `thm2_4` (`p = 1`, `α > 1`)**: on `ℕ+ → ℝ` with
`infinitePiSymmetricCredal`, strict second-moment Knightian ambiguity `1 < 4`, non-constant
slowly varying `l(x) = Real.log (max x 2)`, non-constant weights `a n i = 1 + i / n`, and
parameters `p = 1`, `α = 2`, `q = 3/2`, all hypotheses of `thm2_4` hold and the two-sided
complete convergence series converges. -/
theorem exists_thm2_4_witness_p_one :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal)
      (X : (ℕ+ → ℝ) → ℝ) (Xseq : ℕ+ → (ℕ+ → ℝ) → ℝ) (l : ℝ → ℝ) (a : ℕ+ → ℕ+ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ (∀ n, Xseq n ∈ 𝓗) ∧
        (∀ n, HasPengSameDist Eh (Xseq n) Eh X) ∧ IsENDWith Eh Xseq 1 ∧
        pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧ Eh (fun ω ↦ X ω ^ 2) = 4 ∧
        Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
        ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ (1 : ℝ) * l (|X ω| ^ (1 / (2 : ℝ)))) ∧
        (∀ {ε : ℝ}, 0 < ε → Summable (fun n : ℕ+ ↦
          (n : ℝ) ^ ((2 : ℝ) * (1 : ℝ) - 2) * l (n : ℝ) *
            pengUpperCapacity 𝓗 Eh
              {ω | ε * (n : ℝ) ^ (2 : ℝ) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|})) := by
  obtain ⟨𝓗, Eh, X, Xseq, l, a, hEh, hX, hXseq, hid, hEND,
      _, _, hvl, hvu, hl, hlm, hlp, hC, hsum⟩ :=
    infinitePiSymmetricCredal_thm2_4_witness (p := 1) (α := 2) (q := 3 / 2)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun h ↦ by linarith)
  exact ⟨𝓗, Eh, X, Xseq, l, a, hEh, hX, hXseq, hid, hEND, hvl, hvu, hl, hlm, hlp, hC, hsum⟩

/-- **Non-vacuity witness for `thm2_4` (`1 < p < 2`)**: on `ℕ+ → ℝ` with
`infinitePiSymmetricCredal`, strict second-moment Knightian ambiguity `1 < 4`, non-constant
slowly varying `l(x) = Real.log (max x 2)`, non-constant weights `a n i = 1 + i / n`, and
parameters `p = 3/2`, `α = 1`, `q = 2`, all hypotheses of `thm2_4` hold and the two-sided
complete convergence series converges. -/
theorem exists_thm2_4_witness_gt_one :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal)
      (X : (ℕ+ → ℝ) → ℝ) (Xseq : ℕ+ → (ℕ+ → ℝ) → ℝ) (l : ℝ → ℝ) (a : ℕ+ → ℕ+ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ (∀ n, Xseq n ∈ 𝓗) ∧
        (∀ n, HasPengSameDist Eh (Xseq n) Eh X) ∧ IsENDWith Eh Xseq 1 ∧
        Eh X = 0 ∧ pengLowerExpectation Eh X = 0 ∧
        pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧ Eh (fun ω ↦ X ω ^ 2) = 4 ∧
        Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
        ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ (3 / 2 : ℝ) * l (|X ω| ^ (1 / (1 : ℝ)))) ∧
        (∀ {ε : ℝ}, 0 < ε → Summable (fun n : ℕ+ ↦
          (n : ℝ) ^ ((1 : ℝ) * (3 / 2 : ℝ) - 2) * l (n : ℝ) *
            pengUpperCapacity 𝓗 Eh
              {ω | ε * (n : ℝ) ^ (1 : ℝ) < |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|})) :=
  infinitePiSymmetricCredal_thm2_4_witness (p := 3 / 2) (α := 1) (q := 2)
    (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num)
    fun _ ↦ infinitePiSymmetricCredal_abs_rpow_ne_top (by norm_num) (by norm_num)

/-- **Non-vacuity witness for `thm2_5` (critical `α = 1 / p`)**: on `ℕ+ → ℝ` with
`infinitePiSymmetricCredal`, strict second-moment Knightian ambiguity `1 < 4`, non-constant
slowly varying `l(x) = Real.log (max x 2)`, non-constant weights `a n i = 1 + i / n`, and
parameters `p = 3/2`, `q = 2`, all hypotheses of `thm2_5` hold and the two-sided critical complete
convergence series converges. -/
theorem exists_thm2_5_witness :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal)
      (X : (ℕ+ → ℝ) → ℝ) (Xseq : ℕ+ → (ℕ+ → ℝ) → ℝ) (l : ℝ → ℝ) (a : ℕ+ → ℕ+ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧ (∀ n, Xseq n ∈ 𝓗) ∧
        (∀ n, HasPengSameDist Eh (Xseq n) Eh X) ∧ IsENDWith Eh Xseq 1 ∧
        Eh X = 0 ∧ pengLowerExpectation Eh X = 0 ∧
        pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧ Eh (fun ω ↦ X ω ^ 2) = 4 ∧
        Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
        ChoquetIntegrable (pengUpperCapacity 𝓗 Eh)
          (fun ω ↦ |X ω| ^ (3 / 2 : ℝ) * l (|X ω| ^ (3 / 2 : ℝ))) ∧
        (∀ {ε : ℝ}, 0 < ε → Summable (fun n : ℕ+ ↦
          (n : ℝ) ^ (-1 : ℝ) * l (n : ℝ) *
            pengUpperCapacity 𝓗 Eh
              {ω | ε * (n : ℝ) ^ (1 / (3 / 2 : ℝ)) <
                |∑ i ∈ Finset.Icc (1 : ℕ+) n, a n i * Xseq i ω|})) := by
  have ha := weights_one_add_div_props (q := (2 : ℝ)) (by norm_num)
  have hC := choquetIntegrable_infinitePiSymmetricCredal_log_max_two (p := 3 / 2) (γ := 3 / 2)
    (by norm_num) (by norm_num)
  have htail := infinitePiSymmetricCredal_tail_tendsto_zero (p := 3 / 2) (by norm_num)
  obtain ⟨hl, hl_meas, hl_pos⟩ := log_max_two_slowlyVarying_props
  refine ⟨credalMomentPengDomain infinitePiSymmetricCredal,
    credalPengUpperExpectation infinitePiSymmetricCredal, pnatCoord 1, pnatCoord,
    (fun x ↦ Real.log (max x 2)), (fun n i ↦ 1 + (i : ℝ) / (n : ℝ)),
    isPengSublinearExpectation_infinitePiSymmetricCredal,
    pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal 1,
    pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal,
    fun n ↦ hasPengSameDist_pnatCoord_infinitePiSymmetricCredal n 1,
    isENDWith_pnatCoord_infinitePiSymmetricCredal,
    credalPengUpperExpectation_pnatCoord_infinitePiSymmetricCredal 1,
    pengLowerExpectation_pnatCoord_infinitePiSymmetricCredal 1,
    pengLowerExpectation_pnatCoord_sq_infinitePiSymmetricCredal 1,
    credalPengUpperExpectation_pnatCoord_sq_infinitePiSymmetricCredal 1,
    hl, hl_meas, hl_pos, hC, fun {ε} hε ↦ ?_⟩
  exact thm2_5 isPengSublinearExpectation_infinitePiSymmetricCredal
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    (by norm_num : (3 / 2 : ℝ) < 2)
    (pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal 1)
    pnatCoord_mem_credalMomentPengDomain_infinitePiSymmetricCredal
    (fun n ↦ hasPengSameDist_pnatCoord_infinitePiSymmetricCredal n 1)
    isENDWith_pnatCoord_infinitePiSymmetricCredal
    (fun _ ↦ ⟨credalPengUpperExpectation_pnatCoord_infinitePiSymmetricCredal 1, htail⟩)
    (fun _ ↦ pengLowerExpectation_pnatCoord_infinitePiSymmetricCredal 1)
    hl hl_meas hl_pos ha.1 ha.2 hC hε

end NonVacuityWitnesses

end Papers.arxiv_2312_08781
