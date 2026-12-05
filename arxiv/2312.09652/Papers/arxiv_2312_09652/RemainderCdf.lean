module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira W. Herbst, Jesper Møller, Anne Marie Svane,
"The asymptotic distribution of the remainder in a certain base-β expansion",
arXiv:2312.09652, https://arxiv.org/abs/2312.09652.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2312_09652.Partition

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cumulative Distribution Function and Remainder Density Properties

Formalization of Section 3 and Proposition 3.2 of Section 3.1 of Herbst, Møller, and Svane (2023):

- **Lemma 3.1 (`\label{l:2}`, `\eqref{e:Fn-beta1}`, `\eqref{e:Fn-beta2}`)**:
  `cdf_map_iterate_betaMap_of_lt_inv`, `cdf_map_iterate_betaMap_of_inv_le`, and their
  random-variable forms `cdf_rv_iterate_betaMap_of_lt_inv`, `cdf_rv_iterate_betaMap_of_inv_le`,
  expressing the cumulative distribution function $F_n$ of $T_\varphi^n(X)$ in terms of the CDF $F$
  of $X$ when $F$ is continuous at the endpoints of every partition interval $I_{n, J}$
  ($J \in \Omega_n$).
- **Remainder probability density (`\eqref{e:newfn}`)**: `integrableOn_remainderPdf`,
  `isUnitPdf_remainderPdf`, `remainderPdf_succ_eq_one`, and `map_iterate_betaMap_pdfMeasure`,
  proving that for $n \ge 1$ and any unit pdf $f$ on $[0, 1)$, `remainderPdf f n` is a unit pdf on
  $[0, 1)$ and represents the pushforward law of $T_\varphi^n$ under `pdfMeasure f`.
- **Proposition 3.2**: `remainderPdf_eq_goldenDensity_of_piecewiseConst` (when
  $f = C_J$ on each $I_{m, J}$) and `remainderPdf_ae_eq_goldenDensity_of_piecewiseConst` (when
  $f = C_J$ Lebesgue almost everywhere on each $I_{m, J}$), together with
  `errata_eq_con_unsatisfiable` showing that the swapped sums printed in `\eqref{eq:con}` are
  unsatisfiable for any $m \ge 1$ and $C_J \ge 0$.

## Main declarations

- `cdf_map_iterate_betaMap_of_lt_inv`, `cdf_map_iterate_betaMap_of_inv_le`,
  `cdf_rv_iterate_betaMap_of_lt_inv`, `cdf_rv_iterate_betaMap_of_inv_le`.
- `integrableOn_remainderPdf`, `isUnitPdf_remainderPdf`, `remainderPdf_succ_eq_one`,
  `map_iterate_betaMap_pdfMeasure`.
- `remainderPdf_eq_goldenDensity_of_piecewiseConst`,
  `remainderPdf_ae_eq_goldenDensity_of_piecewiseConst`, `errata_eq_con_unsatisfiable`.

## Source correspondence (`main.tex`)

- `\label{l:2}`, `\label{e:Fn-beta2}`:
  `cdf_map_iterate_betaMap_of_lt_inv`, `cdf_map_iterate_betaMap_of_inv_le`,
  `cdf_rv_iterate_betaMap_of_lt_inv`, `cdf_rv_iterate_betaMap_of_inv_le`.
- `\label{e:newfn}`: `integrableOn_remainderPdf`, `isUnitPdf_remainderPdf`,
  `remainderPdf_succ_eq_one`, `map_iterate_betaMap_pdfMeasure`.
- Proposition 3.2 (`\label{eq:con}`, `main.tex:232-239`):
  `remainderPdf_eq_goldenDensity_of_piecewiseConst`,
  `remainderPdf_ae_eq_goldenDensity_of_piecewiseConst`, `errata_eq_con_unsatisfiable`.

## Formalization Notes

- In `main.tex:236`, the right-hand sides $\beta^m (1 + \beta) / \sqrt{5}$ and
  $\beta^m \beta / \sqrt{5}$ are swapped between $\sum_{J \in \Omega_{m, 0}} C_J$ and
  $\sum_{J \in \Omega_m} C_J$. Since $\Omega_{m, 0} \subseteq \Omega_m$ and $C_J \ge 0$, the printed
  equations are unsatisfiable (`errata_eq_con_unsatisfiable`); the proof (`main.tex:244, 251`)
  uses the corrected assignment formalized in `remainderPdf_eq_goldenDensity_of_piecewiseConst`.
-/

public section

namespace Papers.arxiv_2312_09652

open MeasureTheory Set
open scoped BigOperators ENNReal

section GoldenHelpers

private lemma goldenRatio_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos

private lemma goldenRatio_inv_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_inv_eq_sub_one : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right <| by
    calc Real.goldenRatio * (Real.goldenRatio - 1)
        = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring

private lemma goldenRatio_add_inv_eq_sqrt_five : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
  rw [goldenRatio_inv_eq_sub_one, Real.goldenRatio]; ring

private lemma goldenRatio_inv_pow_add_succ (k : ℕ) :
    Real.goldenRatio⁻¹ ^ (k + 2) + Real.goldenRatio⁻¹ ^ (k + 1) = Real.goldenRatio⁻¹ ^ k := by
  have hsq : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
    rw [goldenRatio_inv_eq_sub_one]
    calc (Real.goldenRatio - 1) ^ 2 + (Real.goldenRatio - 1)
        = Real.goldenRatio ^ 2 - Real.goldenRatio := by ring
      _ = 1 := by rw [Real.goldenRatio_sq]; ring
  generalize Real.goldenRatio⁻¹ = r at hsq ⊢
  calc r ^ (k + 2) + r ^ (k + 1) = r ^ k * (r ^ 2 + r) := by ring
    _ = r ^ k := by rw [hsq, mul_one]

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private noncomputable def blockLength (n : ℕ) (hn : 1 ≤ n) (J : Fin n → ℕ) : ℝ :=
  (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
    (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n

private lemma blockInterval_eq_Ico_add_blockLength {n : ℕ} (hn : 1 ≤ n) (J : Fin n → ℕ) :
    blockInterval n J = Set.Ico (blockEndpoint n J) (blockEndpoint n J + blockLength n hn J) := by
  rw [blockInterval_of_pos hn, blockLength]; ring_nf

private lemma blockLength_of_last_zero {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (h0 : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0) :
    blockLength n hn J = Real.goldenRatio⁻¹ ^ n := by
  rw [blockLength, h0]; simp

private lemma blockLength_of_last_one {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (h1 : J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1) :
    blockLength n hn J = Real.goldenRatio⁻¹ ^ (n + 1) := by
  rw [blockLength, h1]; simp

private lemma blockLength_ge {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) :
    Real.goldenRatio⁻¹ ^ (n + 1) ≤ blockLength n hn J := by
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · rw [blockLength_of_last_zero hn h0]
    exact pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)
  · rw [blockLength_of_last_one hn h1]

private lemma omegaFinset_one_eq :
    omegaFinset 1 = ({fun _ : Fin 1 ↦ 0, fun _ : Fin 1 ↦ 1} : Finset (Fin 1 → ℕ)) := by
  ext J
  rw [mem_omegaFinset_iff, isGoldenBlock_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨h01, _⟩ ↦ ?_, fun hJ ↦ ?_⟩
  · rcases h01 0 with h0 | h1
    · exact .inl (funext fun i ↦ by fin_cases i; exact h0)
    · exact .inr (funext fun i ↦ by fin_cases i; exact h1)
  · rcases hJ with rfl | rfl
    · exact ⟨fun _ ↦ .inl rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩
    · exact ⟨fun _ ↦ .inr rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩

private lemma omegaSubFinset_one_zero_eq : omegaSubFinset 1 0 = {fun _ : Fin 1 ↦ 0} := by
  ext J
  rw [mem_omegaSubFinset_iff Nat.zero_lt_one, mem_omegaFinset_iff, isGoldenBlock_iff,
    Finset.mem_singleton]
  refine ⟨fun ⟨_, hlast⟩ ↦ funext fun i ↦ by fin_cases i; exact hlast, fun hJ ↦ ?_⟩
  subst hJ
  exact ⟨⟨fun _ ↦ .inl rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩, rfl⟩

end GoldenHelpers

section Lemma31Cdf

private lemma measureReal_eq_measureReal_inter_Ico {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Ico 0 1)ᶜ = 0) {S : Set ℝ} (hS : MeasurableSet S) :
    μ.real S = μ.real (Ico 0 1 ∩ S) := by
  have hdiff : μ (S \ Ico 0 1) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ
  have hdisj : Disjoint (Ico 0 1 ∩ S) (S \ Ico 0 1) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.1
  have hunion : (Ico 0 1 ∩ S) ∪ (S \ Ico 0 1) = S := by
    ext y; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
  conv_lhs => rw [← hunion]
  rw [measureReal_union hdisj (hS.diff measurableSet_Ico),
    measureReal_def (s := S \ Ico 0 1), hdiff, ENNReal.toReal_zero, add_zero]

private lemma measureReal_Icc_of_continuousAt_left {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (ha : ContinuousAt (ProbabilityTheory.cdf μ) a) :
    μ.real (Icc a b) = ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a := by
  conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
  rw [measureReal_def, StieltjesFunction.measure_Icc,
    (ha.continuousWithinAt (s := Iic a)).leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((ProbabilityTheory.cdf μ).mono hab))]

private lemma measureReal_Ico_of_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b)
    (ha : ContinuousAt (ProbabilityTheory.cdf μ) a)
    (hb : ContinuousAt (ProbabilityTheory.cdf μ) b) :
    μ.real (Ico a b) = ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a := by
  conv_lhs => rw [← ProbabilityTheory.measure_cdf μ]
  rw [measureReal_def, StieltjesFunction.measure_Ico,
    (ha.continuousWithinAt (s := Iic a)).leftLim_eq,
    (hb.continuousWithinAt (s := Iic b)).leftLim_eq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((ProbabilityTheory.cdf μ).mono hab))]

private lemma measureReal_inter_preimage_of_lt_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (ha : ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.goldenRatio⁻¹) :
    μ.real (blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) =
      ProbabilityTheory.cdf μ (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
        ProbabilityTheory.cdf μ (blockEndpoint n J) := by
  set a : ℝ := blockEndpoint n J
  set r : ℝ := Real.goldenRatio⁻¹
  have hx_lt_len : x * r ^ n < blockLength n hn J := by
    calc x * r ^ n < r * r ^ n := mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos n)
      _ = r ^ (n + 1) := by rw [pow_succ']
      _ ≤ blockLength n hn J := blockLength_ge hn hJ
  have hmin : min (x * r ^ n) (blockLength n hn J) = x * r ^ n := min_eq_left hx_lt_len.le
  have hsub2 : blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x ⊆
      Icc a (a + x * r ^ n) := by
    have h := inter_preimage_iterate_betaMap_Iic_subset_Icc hn hJ x
    change blockInterval n J ∩ _ ⊆ Icc a (a + min (x * r ^ n) (blockLength n hn J)) at h
    rwa [hmin] at h
  have hsub3 : Icc a (a + x * r ^ n) ⊆
      blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x := by
    intro y ⟨hy0, hy1⟩
    have hyI : y ∈ blockInterval n J := by
      rw [blockInterval_eq_Ico_add_blockLength hn]
      exact ⟨hy0, hy1.trans_lt (by linarith)⟩
    refine ⟨hyI, ?_⟩
    rw [mem_preimage, mem_Iic, iterate_betaMap_eq_on_blockInterval hJ y hyI]
    have hprod : Real.goldenRatio * r = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
    calc Real.goldenRatio ^ n * (y - a)
        ≤ Real.goldenRatio ^ n * (x * r ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Real.goldenRatio_pos.le n)
      _ = x * (Real.goldenRatio * r) ^ n := by generalize Real.goldenRatio = φ at hprod ⊢; ring
      _ = x := by rw [hprod, one_pow, mul_one]
  rw [Subset.antisymm hsub2 hsub3]
  exact measureReal_Icc_of_continuousAt_left
    (le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n))) ha

private lemma measureReal_inter_preimage_of_inv_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n)
    (ha : ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J))
    (hb : ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J + blockLength n hn J))
    {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x) (hx1 : x < 1) :
    μ.real (blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) =
      ProbabilityTheory.cdf μ
          (blockEndpoint n J +
            (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * x * Real.goldenRatio⁻¹ ^ n +
            (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1)) -
        ProbabilityTheory.cdf μ (blockEndpoint n J) := by
  set a : ℝ := blockEndpoint n J
  set r : ℝ := Real.goldenRatio⁻¹
  rcases (mem_omegaFinset_iff.mp hJ).1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ with h0 | h1
  · have hx_lt : x * r ^ n < r ^ n := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos n)
    have hmin : min (x * r ^ n) (blockLength n hn J) = x * r ^ n := by
      rw [blockLength_of_last_zero hn h0]; exact min_eq_left hx_lt.le
    have hsub1 : blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x ⊆
        Icc a (a + x * r ^ n) := by
      have h := inter_preimage_iterate_betaMap_Iic_subset_Icc hn hJ x
      change blockInterval n J ∩ _ ⊆ Icc a (a + min (x * r ^ n) (blockLength n hn J)) at h
      rwa [hmin] at h
    have hsub2 : Icc a (a + x * r ^ n) ⊆
        blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x := by
      intro y ⟨hy0, hy1⟩
      have hyI : y ∈ blockInterval n J := by
        rw [blockInterval_eq_Ico_of_last_zero hn h0]; exact ⟨hy0, hy1.trans_lt (by linarith)⟩
      refine ⟨hyI, ?_⟩
      rw [mem_preimage, mem_Iic, iterate_betaMap_eq_on_blockInterval hJ y hyI]
      have hprod : Real.goldenRatio * r = 1 := mul_inv_cancel₀ Real.goldenRatio_ne_zero
      calc Real.goldenRatio ^ n * (y - a)
          ≤ Real.goldenRatio ^ n * (x * r ^ n) :=
            mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg Real.goldenRatio_pos.le n)
        _ = x * (Real.goldenRatio * r) ^ n := by generalize Real.goldenRatio = φ at hprod ⊢; ring
        _ = x := by rw [hprod, one_pow, mul_one]
    rw [Subset.antisymm hsub1 hsub2, h0]
    simp only [Nat.cast_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact measureReal_Icc_of_continuousAt_left
      (le_add_of_nonneg_right
        (mul_nonneg (goldenRatio_inv_pos.le.trans hx0) (pow_nonneg goldenRatio_inv_pos.le n))) ha
  · have hle_x : r ^ (n + 1) ≤ x * r ^ n := by
      calc r ^ (n + 1) = r * r ^ n := by rw [pow_succ']
        _ ≤ x * r ^ n := mul_le_mul_of_nonneg_right hx0 (pow_nonneg goldenRatio_inv_pos.le n)
    have hmin : min (x * r ^ n) (blockLength n hn J) = r ^ (n + 1) := by
      rw [blockLength_of_last_one hn h1]; exact min_eq_right hle_x
    have hsub1 : Ico a (a + r ^ (n + 1)) ⊆
        blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x := by
      have h := Ico_subset_inter_preimage_iterate_betaMap_Iic hn hJ x
      change Ico a (a + min (x * r ^ n) (blockLength n hn J)) ⊆ _ at h
      rwa [hmin] at h
    have hsub2 : blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x ⊆
        Ico a (a + r ^ (n + 1)) := by
      rw [blockInterval_eq_Ico_of_last_one hn h1]; exact inter_subset_left
    have hb' : ContinuousAt (ProbabilityTheory.cdf μ) (a + r ^ (n + 1)) := by
      rwa [blockLength_of_last_one hn h1] at hb
    rw [Subset.antisymm hsub2 hsub1, h1]
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
    exact measureReal_Ico_of_continuousAt
      (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1))) ha hb'

/-- Equation `\eqref{e:Fn-beta1}` of Lemma `\ref{l:2}` (`main.tex:203`): for a probability measure
$\mu$ on $[0, 1)$ whose CDF is continuous at every left endpoint $L_{n, J}$ ($J \in \Omega_n$),
the CDF $F_n$ of the pushforward under $T_\varphi^n$ satisfies
$F_n(x) = \sum_{J \in \Omega_n} (F(L_{n, J} + x \varphi^{-n}) - F(L_{n, J}))$ for
$x \in [0, \varphi^{-1})$. -/
theorem cdf_map_iterate_betaMap_of_lt_inv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Ico 0 1)ᶜ = 0) {n : ℕ} (hn : 1 ≤ n)
    (hcont : ∀ J ∈ omegaFinset n, ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.goldenRatio⁻¹) :
    ProbabilityTheory.cdf (μ.map ((Dynamics.betaMap Real.goldenRatio)^[n])) x =
      ∑ J ∈ omegaFinset n,
        (ProbabilityTheory.cdf μ (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
          ProbabilityTheory.cdf μ (blockEndpoint n J)) := by
  have hmeas_iter : Measurable ((Dynamics.betaMap Real.goldenRatio)^[n]) :=
    (Dynamics.measurable_betaMap Real.goldenRatio).iterate n
  have hprob : IsProbabilityMeasure (μ.map ((Dynamics.betaMap Real.goldenRatio)^[n])) :=
    isProbabilityMeasure_map_of_measurable hmeas_iter
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply hmeas_iter measurableSet_Iic,
    ← measureReal_def, measureReal_eq_measureReal_inter_Ico hμ (hmeas_iter measurableSet_Iic),
    ← biUnion_blockInterval_eq_Ico n, iUnion₂_inter]
  have hdisj : (omegaFinset n : Set (Fin n → ℕ)).PairwiseDisjoint
      (fun J ↦ blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) :=
    fun J hJ J' hJ' hne ↦
      (pairwiseDisjoint_blockInterval n hJ hJ' hne).mono inter_subset_left inter_subset_left
  have hmeas_pieces : ∀ J ∈ omegaFinset n,
      MeasurableSet (blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) :=
    fun J _ ↦ (measurableSet_blockInterval n J).inter (hmeas_iter measurableSet_Iic)
  rw [measureReal_biUnion_finset hdisj hmeas_pieces (fun _ _ ↦ measure_ne_top μ _)]
  exact Finset.sum_congr rfl fun J hJ ↦
    measureReal_inter_preimage_of_lt_inv hn hJ (hcont J hJ) hx0 hx1

/-- Equation `\eqref{e:Fn-beta2}` of Lemma `\ref{l:2}` (`main.tex:207`): for a probability measure
$\mu$ on $[0, 1)$ whose CDF has no jump at either endpoint of $I_{n, J}$ for every
$J \in \Omega_n$, the CDF $F_n$ of the pushforward under $T_\varphi^n$ satisfies
$F_n(x) = \sum_{J \in \Omega_n} (F(L_{n, J} + (1 - j_n) x \varphi^{-n} + j_n \varphi^{-n-1}) -
F(L_{n, J}))$ for $x \in [\varphi^{-1}, 1)$. -/
theorem cdf_map_iterate_betaMap_of_inv_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Ico 0 1)ᶜ = 0) {n : ℕ} (hn : 1 ≤ n)
    (hcont_left : ∀ J ∈ omegaFinset n,
      ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J))
    (hcont_right : ∀ J ∈ omegaFinset n,
      ContinuousAt (ProbabilityTheory.cdf μ)
        (blockEndpoint n J +
          (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
          (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n))
    {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x) (hx1 : x < 1) :
    ProbabilityTheory.cdf (μ.map ((Dynamics.betaMap Real.goldenRatio)^[n])) x =
      ∑ J ∈ omegaFinset n,
        (ProbabilityTheory.cdf μ
            (blockEndpoint n J +
              (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * x * Real.goldenRatio⁻¹ ^ n +
              (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1)) -
          ProbabilityTheory.cdf μ (blockEndpoint n J)) := by
  have hmeas_iter : Measurable ((Dynamics.betaMap Real.goldenRatio)^[n]) :=
    (Dynamics.measurable_betaMap Real.goldenRatio).iterate n
  have hprob : IsProbabilityMeasure (μ.map ((Dynamics.betaMap Real.goldenRatio)^[n])) :=
    isProbabilityMeasure_map_of_measurable hmeas_iter
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply hmeas_iter measurableSet_Iic,
    ← measureReal_def, measureReal_eq_measureReal_inter_Ico hμ (hmeas_iter measurableSet_Iic),
    ← biUnion_blockInterval_eq_Ico n, iUnion₂_inter]
  have hdisj : (omegaFinset n : Set (Fin n → ℕ)).PairwiseDisjoint
      (fun J ↦ blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) :=
    fun J hJ J' hJ' hne ↦
      (pairwiseDisjoint_blockInterval n hJ hJ' hne).mono inter_subset_left inter_subset_left
  have hmeas_pieces : ∀ J ∈ omegaFinset n,
      MeasurableSet (blockInterval n J ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x) :=
    fun J _ ↦ (measurableSet_blockInterval n J).inter (hmeas_iter measurableSet_Iic)
  rw [measureReal_biUnion_finset hdisj hmeas_pieces (fun _ _ ↦ measure_ne_top μ _)]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  have hbr : ContinuousAt (ProbabilityTheory.cdf μ) (blockEndpoint n J + blockLength n hn J) := by
    have heq : blockEndpoint n J + blockLength n hn J =
        blockEndpoint n J +
          (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
          (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n := by
      rw [blockLength]; ring
    rw [heq]; exact hcont_right J hJ
  exact measureReal_inter_preimage_of_inv_le hn hJ (hcont_left J hJ) hbr hx0 hx1

/-- Random-variable form of equation `\eqref{e:Fn-beta1}` of Lemma `\ref{l:2}` (`main.tex:203`). -/
theorem cdf_rv_iterate_betaMap_of_lt_inv {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ Ico 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hcont : ∀ J ∈ omegaFinset n,
      ContinuousAt (ProbabilityTheory.cdf (ℙ.map X)) (blockEndpoint n J))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < Real.goldenRatio⁻¹) :
    ProbabilityTheory.cdf (ℙ.map fun ω ↦ (Dynamics.betaMap Real.goldenRatio)^[n] (X ω)) x =
      ∑ J ∈ omegaFinset n,
        (ProbabilityTheory.cdf (ℙ.map X) (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n) -
          ProbabilityTheory.cdf (ℙ.map X) (blockEndpoint n J)) := by
  have hprob : IsProbabilityMeasure (ℙ.map X) := isProbabilityMeasure_map_of_measurable hX_meas
  have hsupp : (ℙ.map X) (Ico 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hX_meas measurableSet_Ico.compl]
    have hemp : X ⁻¹' (Ico 0 1)ᶜ = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ hω (hX_mem ω)
    simp [hemp]
  change ProbabilityTheory.cdf (ℙ.map ((Dynamics.betaMap Real.goldenRatio)^[n] ∘ X)) x = _
  rw [← Measure.map_map ((Dynamics.measurable_betaMap Real.goldenRatio).iterate n) hX_meas]
  exact cdf_map_iterate_betaMap_of_lt_inv hsupp hn hcont hx0 hx1

/-- Random-variable form of equation `\eqref{e:Fn-beta2}` of Lemma `\ref{l:2}` (`main.tex:207`). -/
theorem cdf_rv_iterate_betaMap_of_inv_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {X : Ω → ℝ} (hX_meas : Measurable X)
    (hX_mem : ∀ ω, X ω ∈ Ico 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hcont_left : ∀ J ∈ omegaFinset n,
      ContinuousAt (ProbabilityTheory.cdf (ℙ.map X)) (blockEndpoint n J))
    (hcont_right : ∀ J ∈ omegaFinset n,
      ContinuousAt (ProbabilityTheory.cdf (ℙ.map X))
        (blockEndpoint n J +
          (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1) +
          (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * Real.goldenRatio⁻¹ ^ n))
    {x : ℝ} (hx0 : Real.goldenRatio⁻¹ ≤ x) (hx1 : x < 1) :
    ProbabilityTheory.cdf (ℙ.map fun ω ↦ (Dynamics.betaMap Real.goldenRatio)^[n] (X ω)) x =
      ∑ J ∈ omegaFinset n,
        (ProbabilityTheory.cdf (ℙ.map X)
            (blockEndpoint n J +
              (1 - (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ)) * x * Real.goldenRatio⁻¹ ^ n +
              (J ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ) * Real.goldenRatio⁻¹ ^ (n + 1)) -
          ProbabilityTheory.cdf (ℙ.map X) (blockEndpoint n J)) := by
  have hprob : IsProbabilityMeasure (ℙ.map X) := isProbabilityMeasure_map_of_measurable hX_meas
  have hsupp : (ℙ.map X) (Ico 0 1)ᶜ = 0 := by
    rw [Measure.map_apply hX_meas measurableSet_Ico.compl]
    have hemp : X ⁻¹' (Ico 0 1)ᶜ = ∅ := eq_empty_of_forall_notMem fun ω hω ↦ hω (hX_mem ω)
    simp [hemp]
  change ProbabilityTheory.cdf (ℙ.map ((Dynamics.betaMap Real.goldenRatio)^[n] ∘ X)) x = _
  rw [← Measure.map_map ((Dynamics.measurable_betaMap Real.goldenRatio).iterate n) hX_meas]
  exact cdf_map_iterate_betaMap_of_inv_le hsupp hn hcont_left hcont_right hx0 hx1

end Lemma31Cdf

section RemainderDensity

private lemma integrableOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : EqOn (fun x ↦ ∑ i ∈ insert a s, f i x) (fun x ↦ f a x + ∑ i ∈ s, f i x) S :=
      fun x _ ↦ Finset.sum_insert ha
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr_fun hcongr.symm hS

private lemma integral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {S : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    (∫ x in S, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, IntegrableOn (f i) S volume) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) (volume.restrict S) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hcongr : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hcongr]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hsum_int s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    IntegrableOn f (⋃ i ∈ s, T i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_biUnion_finset {ι : Type*} (s : Finset ι) {T : ι → Set ℝ}
    (hT : ∀ i ∈ s, MeasurableSet (T i))
    (hdisj : (s : Set ι).PairwiseDisjoint T)
    {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    (∫ x in ⋃ i ∈ s, T i, f x) = ∑ i ∈ s, ∫ x in T i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (T a) (⋃ i ∈ s, T i) :=
      disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
          (fun h ↦ ha (h ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, T i) :=
      s.measurableSet_biUnion fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
    rw [setIntegral_union hdisj_a hmeas_rest (hf a (Finset.mem_insert_self a s))
      (integrableOn_biUnion_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma integrableOn_shifted_scale {f : ℝ → ℝ} (hf : IntegrableOn f (Ico 0 1) volume)
    {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ} (hJ : J ∈ omegaFinset n) {a b : ℝ}
    (ha0 : 0 ≤ a) (hb1 : b * Real.goldenRatio⁻¹ ^ n ≤ blockLength n hn J) :
    IntegrableOn
      (fun x ↦ Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n))
      (Ico a b) volume := by
  set r : ℝ := Real.goldenRatio⁻¹
  have hrn_pos : 0 < r ^ n := pow_pos goldenRatio_inv_pos n
  have hsub : Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n) ⊆ Ico 0 1 := by
    refine Subset.trans ?_ (blockInterval_subset_Ico hJ)
    rw [blockInterval_eq_Ico_add_blockLength hn]
    exact Ico_subset_Ico
      (le_add_of_nonneg_right (mul_nonneg ha0 hrn_pos.le))
      (add_le_add_right hb1 _)
  have hf_sub : IntegrableOn f
      (Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n)) volume :=
    hf.mono_set hsub
  have hf_shift : IntegrableOn (fun y ↦ f (blockEndpoint n J + y))
      (Ico (a * r ^ n) (b * r ^ n)) volume := by
    have hmp := MeasureTheory.measurePreserving_add_left volume (blockEndpoint n J)
    have hcomp : IntegrableOn (fun y ↦ f (blockEndpoint n J + y))
        ((fun y ↦ blockEndpoint n J + y) ⁻¹'
          Ico (blockEndpoint n J + a * r ^ n) (blockEndpoint n J + b * r ^ n)) volume :=
      (hmp.integrableOn_comp_preimage
        (Homeomorph.measurableEmbedding (Homeomorph.addLeft (blockEndpoint n J)))).mpr hf_sub
    simpa [preimage_add_const_Ico, add_sub_cancel_left] using hcomp
  have hf_scale : IntegrableOn (fun x ↦ f (blockEndpoint n J + x * r ^ n)) (Ico a b) volume := by
    rw [← integrable_indicator_iff measurableSet_Ico] at hf_shift ⊢
    have hcomp := MeasureTheory.Integrable.comp_mul_right' hf_shift hrn_pos.ne'
    refine hcomp.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem : x * r ^ n ∈ Ico (a * r ^ n) (b * r ^ n) ↔ x ∈ Ico a b := by
      simp only [mem_Ico]
      exact ⟨fun h ↦ ⟨le_of_mul_le_mul_right h.1 hrn_pos, lt_of_mul_lt_mul_right h.2 hrn_pos.le⟩,
        fun h ↦ ⟨mul_le_mul_of_nonneg_right h.1 hrn_pos.le, mul_lt_mul_of_pos_right h.2 hrn_pos⟩⟩
    by_cases hx : x ∈ Ico a b
    · have hx' := hmem.mpr hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · have hx' : x * r ^ n ∉ Ico (a * r ^ n) (b * r ^ n) := fun h ↦ hx (hmem.mp h)
      simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  exact hf_scale.const_mul (r ^ n)

private lemma setIntegral_shifted_scale {f : ℝ → ℝ}
    {n : ℕ} (J : Fin n → ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Ico a b, Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n)) =
      ∫ u in Ico (blockEndpoint n J + a * Real.goldenRatio⁻¹ ^ n)
        (blockEndpoint n J + b * Real.goldenRatio⁻¹ ^ n), f u := by
  set r : ℝ := Real.goldenRatio⁻¹
  have hrn_pos : 0 < r ^ n := pow_pos goldenRatio_inv_pos n
  rw [integral_const_mul, setIntegral_congr_set Ico_ae_eq_Ioc, setIntegral_congr_set Ico_ae_eq_Ioc]
  simp_rw [mul_comm _ (r ^ n)]
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le
    (by linarith [mul_le_mul_of_nonneg_right hab hrn_pos.le])]
  simpa only [smul_eq_mul] using
    intervalIntegral.smul_integral_comp_add_mul (r ^ n) (blockEndpoint n J)
      (f := f) (a := a) (b := b)

private lemma inv_mul_pow_le_blockLength {n : ℕ} (hn : 1 ≤ n) {J : Fin n → ℕ}
    (hJ : J ∈ omegaFinset n) :
    Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ n ≤ blockLength n hn J := by
  rw [← pow_succ']
  exact blockLength_ge hn hJ

/-- If `f` is integrable on $[0, 1)$, then `remainderPdf f n` is integrable on $[0, 1)$ for every
$n \ge 1$. -/
theorem integrableOn_remainderPdf {f : ℝ → ℝ} (hf : IntegrableOn f (Ico 0 1) volume)
    {n : ℕ} (hn : 1 ≤ n) : IntegrableOn (remainderPdf f n) (Ico 0 1) volume := by
  have hunion : Ico (0 : ℝ) Real.goldenRatio⁻¹ ∪ Ico Real.goldenRatio⁻¹ 1 = Ico 0 1 :=
    Ico_union_Ico_eq_Ico goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
  rw [← hunion]
  refine IntegrableOn.union ?_ ?_
  · have hcongr : EqOn (remainderPdf f n)
        (fun x ↦ ∑ J ∈ omegaFinset n,
          Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n))
        (Ico 0 Real.goldenRatio⁻¹) :=
      fun x hx ↦ remainderPdf_of_lt_inv f n hx.1 hx.2
    exact (integrableOn_finset_sum (omegaFinset n) measurableSet_Ico fun J hJ ↦
      integrableOn_shifted_scale hf hn hJ le_rfl (inv_mul_pow_le_blockLength hn hJ)).congr_fun
      (fun x hx ↦ (hcongr hx).symm) measurableSet_Ico
  · have hcongr : EqOn (remainderPdf f n)
        (fun x ↦ ∑ J ∈ omegaSubFinset n 0,
          Real.goldenRatio⁻¹ ^ n * f (blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n))
        (Ico Real.goldenRatio⁻¹ 1) :=
      fun x hx ↦ remainderPdf_of_inv_le f n hx.1 hx.2
    refine (integrableOn_finset_sum (omegaSubFinset n 0) measurableSet_Ico fun J hJ ↦ ?_).congr_fun
      (fun x hx ↦ (hcongr hx).symm) measurableSet_Ico
    rw [mem_omegaSubFinset_iff hn] at hJ
    refine integrableOn_shifted_scale hf hn hJ.1 goldenRatio_inv_pos.le ?_
    rw [blockLength_of_last_zero hn hJ.2, one_mul]

/-- For any unit pdf $f$ on $[0, 1)$ and any $n \ge 1$, the $n$-th remainder density $f_n$
(`main.tex:223-227`) is again a unit pdf on $[0, 1)$. -/
theorem isUnitPdf_remainderPdf {f : ℝ → ℝ} (hf : IsUnitPdf f) {n : ℕ} (hn : 1 ≤ n) :
    IsUnitPdf (remainderPdf f n) := by
  refine ⟨fun x hx ↦ ?_, integrableOn_remainderPdf hf.2.1 hn, ?_⟩
  · rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
    · rw [remainderPdf_of_lt_inv f n hx.1 hlt]
      refine Finset.sum_nonneg fun J hJ ↦ mul_nonneg (pow_nonneg goldenRatio_inv_pos.le n) ?_
      apply hf.1
      refine blockInterval_subset_Ico hJ ?_
      rw [blockInterval_eq_Ico_add_blockLength hn]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hx.1 (pow_nonneg goldenRatio_inv_pos.le n)), ?_⟩
      have hmul : x * Real.goldenRatio⁻¹ ^ n < Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ n :=
        mul_lt_mul_of_pos_right hlt (pow_pos goldenRatio_inv_pos n)
      linarith [inv_mul_pow_le_blockLength hn hJ]
    · rw [remainderPdf_of_inv_le f n hge hx.2]
      refine Finset.sum_nonneg fun J hJ ↦ mul_nonneg (pow_nonneg goldenRatio_inv_pos.le n) ?_
      rw [mem_omegaSubFinset_iff hn] at hJ
      apply hf.1
      refine blockInterval_subset_Ico hJ.1 ?_
      rw [blockInterval_eq_Ico_of_last_zero hn hJ.2]
      refine ⟨le_add_of_nonneg_right
        (mul_nonneg (goldenRatio_inv_pos.le.trans hge) (pow_nonneg goldenRatio_inv_pos.le n)), ?_⟩
      linarith [mul_lt_mul_of_pos_right hx.2 (pow_pos goldenRatio_inv_pos n)]
  · have hunion : Ico (0 : ℝ) Real.goldenRatio⁻¹ ∪ Ico Real.goldenRatio⁻¹ 1 = Ico 0 1 :=
      Ico_union_Ico_eq_Ico goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le
    have hdisj : Disjoint (Ico (0 : ℝ) Real.goldenRatio⁻¹) (Ico Real.goldenRatio⁻¹ 1) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have hint := integrableOn_remainderPdf hf.2.1 hn
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Ico_subset_Ico_right goldenRatio_inv_lt_one.le))
      (hint.mono_set (Ico_subset_Ico_left goldenRatio_inv_pos.le))]
    have h1 : (∫ x in Ico (0 : ℝ) Real.goldenRatio⁻¹, remainderPdf f n x) =
        ∑ J ∈ omegaFinset n,
          ∫ u in Ico (blockEndpoint n J)
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)), f u := by
      rw [setIntegral_congr_fun measurableSet_Ico
        (fun x hx ↦ remainderPdf_of_lt_inv f n hx.1 hx.2),
        integral_finset_sum (omegaFinset n) (S := Ico 0 Real.goldenRatio⁻¹) fun J hJ ↦
          integrableOn_shifted_scale hf.2.1 hn hJ le_rfl (inv_mul_pow_le_blockLength hn hJ)]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [setIntegral_shifted_scale J goldenRatio_inv_pos.le, zero_mul, add_zero, ← pow_succ']
    have h2 : (∫ x in Ico Real.goldenRatio⁻¹ 1, remainderPdf f n x) =
        ∑ J ∈ omegaSubFinset n 0,
          ∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), f u := by
      rw [setIntegral_congr_fun measurableSet_Ico
        (fun x hx ↦ remainderPdf_of_inv_le f n hx.1 hx.2),
        integral_finset_sum (omegaSubFinset n 0) (S := Ico Real.goldenRatio⁻¹ 1) fun J hJ ↦ ?_]
      · refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [setIntegral_shifted_scale J goldenRatio_inv_lt_one.le, ← pow_succ', one_mul]
      · rw [mem_omegaSubFinset_iff hn] at hJ
        exact integrableOn_shifted_scale hf.2.1 hn hJ.1 goldenRatio_inv_pos.le
          (by rw [blockLength_of_last_zero hn hJ.2, one_mul])
    rw [h1, h2, ← omegaSubFinset_zero_union_one hn,
      Finset.sum_union (disjoint_omegaSubFinset_zero_one n), add_comm, ← add_assoc,
      ← Finset.sum_add_distrib]
    have hsum0 : (∑ J ∈ omegaSubFinset n 0,
        ((∫ u in Ico (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1))
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ n), f u) +
          (∫ u in Ico (blockEndpoint n J)
            (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)), f u))) =
        ∑ J ∈ omegaSubFinset n 0, ∫ u in blockInterval n J, f u := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [mem_omegaSubFinset_iff hn] at hJ
      have hsub_all : blockInterval n J ⊆ Ico 0 1 := blockInterval_subset_Ico hJ.1
      rw [blockInterval_eq_Ico_of_last_zero hn hJ.2] at hsub_all ⊢
      have hpow : Real.goldenRatio⁻¹ ^ (n + 1) ≤ Real.goldenRatio⁻¹ ^ n :=
        pow_le_pow_of_le_one goldenRatio_inv_pos.le goldenRatio_inv_lt_one.le (Nat.le_succ n)
      have hle_mid : blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) ≤
          blockEndpoint n J + Real.goldenRatio⁻¹ ^ n := by linarith
      rw [add_comm, ← setIntegral_union
        (disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt.mpr (Set.mem_Ico.mp hz2).1 (Set.mem_Ico.mp hz1).2)
        measurableSet_Ico
        (hf.2.1.mono_set ((Ico_subset_Ico_right hle_mid).trans hsub_all))
        (hf.2.1.mono_set ((Ico_subset_Ico_left
          (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1)))).trans hsub_all)),
        Ico_union_Ico_eq_Ico
          (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1))) hle_mid]
    have hsum1 : (∑ J ∈ omegaSubFinset n 1,
        ∫ u in Ico (blockEndpoint n J) (blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1)), f u) =
        ∑ J ∈ omegaSubFinset n 1, ∫ u in blockInterval n J, f u := by
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [mem_omegaSubFinset_iff hn] at hJ
      rw [← blockInterval_eq_Ico_of_last_one hn hJ.2]
    rw [hsum0, hsum1, ← Finset.sum_union (disjoint_omegaSubFinset_zero_one n),
      omegaSubFinset_zero_union_one hn,
      ← setIntegral_biUnion_finset (omegaFinset n)
        (fun J _ ↦ measurableSet_blockInterval n J) (pairwiseDisjoint_blockInterval n)
        (fun J hJ ↦ hf.2.1.mono_set (blockInterval_subset_Ico hJ)),
      biUnion_blockInterval_eq_Ico, hf.2.2]

private lemma cdf_pdfMeasure_eq_integral {f : ℝ → ℝ} (hf : IsUnitPdf f) {x : ℝ}
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ProbabilityTheory.cdf (pdfMeasure f) x = ∫ u in Ico 0 x, f u := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, pdfMeasure_def,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · have hinter : Iic x ∩ Ico 0 1 = Icc 0 x := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hlt⟩⟩
    rw [hinter, ← ofReal_integral_eq_lintegral_ofReal (hf.2.1.mono_set (Icc_subset_Ico_right hlt))
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ hf.1 u (Icc_subset_Ico_right hlt hu)),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
        fun u hu ↦ hf.1 u (Icc_subset_Ico_right hlt hu)),
      setIntegral_congr_set Ico_ae_eq_Icc.symm]
  · have hinter : Iic (1 : ℝ) ∩ Ico 0 1 = Ico 0 1 := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ico]
      exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h ↦ ⟨h.2.le, h⟩⟩
    rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hf.2.1
      ((ae_restrict_mem measurableSet_Ico).mono fun u hu ↦ hf.1 u hu),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun u hu ↦ hf.1 u hu)]

private lemma continuous_cdf_pdfMeasure {f : ℝ → ℝ} (hf : IsUnitPdf f) :
    Continuous (ProbabilityTheory.cdf (pdfMeasure f)) := by
  have hprob : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hsingle : (pdfMeasure f) {x} = 0 := by
    rw [pdfMeasure_def, withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_restrict (measurableSet_singleton x)]
    have hvol : volume ({x} ∩ Ico (0 : ℝ) 1) = 0 :=
      measure_mono_null inter_subset_left Real.volume_singleton
    rw [Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
  rw [← ProbabilityTheory.measure_cdf (pdfMeasure f), StieltjesFunction.measure_singleton,
    ENNReal.ofReal_eq_zero, sub_nonpos] at hsingle
  have hleft : Function.leftLim (ProbabilityTheory.cdf (pdfMeasure f)) x =
      ProbabilityTheory.cdf (pdfMeasure f) x :=
    le_antisymm ((ProbabilityTheory.cdf (pdfMeasure f)).mono.leftLim_le le_rfl) hsingle
  have hleft_lim : ContinuousWithinAt (ProbabilityTheory.cdf (pdfMeasure f)) (Iio x) x := by
    rw [ContinuousWithinAt, ← hleft]
    exact (ProbabilityTheory.cdf (pdfMeasure f)).mono.tendsto_leftLim x
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨hleft_lim, ((ProbabilityTheory.cdf (pdfMeasure f)).right_continuous x).mono
      (Ioi_subset_Ici le_rfl)⟩

private lemma setIntegral_Ico_sub_left {f : ℝ → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hf : IntegrableOn f (Ico 0 b) volume) :
    (∫ u in Ico 0 b, f u) - (∫ u in Ico 0 a, f u) = ∫ u in Ico a b, f u := by
  have hunion : Ico 0 a ∪ Ico a b = Ico 0 b := Ico_union_Ico_eq_Ico ha0 hab
  have hdisj : Disjoint (Ico 0 a) (Ico a b) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  rw [← hunion, setIntegral_union hdisj measurableSet_Ico
    (hf.mono_set (Ico_subset_Ico_right hab)) (hf.mono_set (Ico_subset_Ico_left ha0))]
  ring

/-- Equation `\eqref{e:newfn}` (`main.tex:223-227`): for any unit pdf $f$ on $[0, 1)$ and $n \ge 1$,
the pushforward law of $T_\varphi^n$ under `pdfMeasure f` equals `pdfMeasure (remainderPdf f n)`. -/
theorem map_iterate_betaMap_pdfMeasure {f : ℝ → ℝ} (hf : IsUnitPdf f) {n : ℕ} (hn : 1 ≤ n) :
    (pdfMeasure f).map ((Dynamics.betaMap Real.goldenRatio)^[n]) =
      pdfMeasure (remainderPdf f n) := by
  have hmeas_iter : Measurable ((Dynamics.betaMap Real.goldenRatio)^[n]) :=
    (Dynamics.measurable_betaMap Real.goldenRatio).iterate n
  have hprob1 : IsProbabilityMeasure (pdfMeasure f) := isProbabilityMeasure_pdfMeasure hf
  have hprob2 :
      IsProbabilityMeasure ((pdfMeasure f).map ((Dynamics.betaMap Real.goldenRatio)^[n])) :=
    isProbabilityMeasure_map_of_measurable hmeas_iter
  have hprob3 : IsProbabilityMeasure (pdfMeasure (remainderPdf f n)) :=
    isProbabilityMeasure_pdfMeasure (isUnitPdf_remainderPdf hf hn)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rcases lt_or_ge x 0 with hx0 | hx0
  · have h1 :
        ProbabilityTheory.cdf ((pdfMeasure f).map ((Dynamics.betaMap Real.goldenRatio)^[n])) x =
          0 := by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
        Measure.map_apply hmeas_iter measurableSet_Iic, ← measureReal_def,
        measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero f)
          (hmeas_iter measurableSet_Iic)]
      have hemp : Ico (0 : ℝ) 1 ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ by
          have hmem : (Dynamics.betaMap Real.goldenRatio)^[n] y ∈ Ico 0 1 :=
            ((Dynamics.mapsTo_betaMap_Ico Real.goldenRatio).iterate n) hy.1
          have hle : (Dynamics.betaMap Real.goldenRatio)^[n] y ≤ x := hy.2
          linarith [hmem.1]
      simp [hemp]
    have h2 : ProbabilityTheory.cdf (pdfMeasure (remainderPdf f n)) x = 0 := by
      rw [ProbabilityTheory.cdf_eq_real,
        measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero _) measurableSet_Iic]
      have hemp : Ico (0 : ℝ) 1 ∩ Iic x = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ by
          have hy0 : 0 ≤ y := hy.1.1
          have hyx : y ≤ x := hy.2
          linarith
      simp [hemp]
    rw [h1, h2]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have huniv : Ico (0 : ℝ) 1 = Ico 0 1 ∩ univ := (inter_univ _).symm
      have h1 : ProbabilityTheory.cdf
          ((pdfMeasure f).map ((Dynamics.betaMap Real.goldenRatio)^[n])) x = 1 := by
        rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
          Measure.map_apply hmeas_iter measurableSet_Iic, ← measureReal_def,
          measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero f)
            (hmeas_iter measurableSet_Iic)]
        have hsub : Ico (0 : ℝ) 1 ∩ ((Dynamics.betaMap Real.goldenRatio)^[n]) ⁻¹' Iic x = Ico 0 1 :=
          inter_eq_left.mpr fun y hy ↦
            (((Dynamics.mapsTo_betaMap_Ico Real.goldenRatio).iterate n) hy).2.le.trans hx1
        rw [hsub, huniv, ← measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero f)
          MeasurableSet.univ, measureReal_def, measure_univ, ENNReal.toReal_one]
      have h2 : ProbabilityTheory.cdf (pdfMeasure (remainderPdf f n)) x = 1 := by
        rw [ProbabilityTheory.cdf_eq_real,
          measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero _) measurableSet_Iic]
        have hsub : Ico (0 : ℝ) 1 ∩ Iic x = Ico 0 1 :=
          inter_eq_left.mpr fun y hy ↦ hy.2.le.trans hx1
        rw [hsub, huniv, ← measureReal_eq_measureReal_inter_Ico (pdfMeasure_compl_Ico_eq_zero _)
          MeasurableSet.univ, measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [h1, h2]
    · rw [cdf_pdfMeasure_eq_integral (isUnitPdf_remainderPdf hf hn) hx0 hx1.le]
      rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
      · rw [cdf_map_iterate_betaMap_of_lt_inv (pdfMeasure_compl_Ico_eq_zero f) hn
          (fun _ _ ↦ (continuous_cdf_pdfMeasure hf).continuousAt) hx0 hlt]
        have hsub : Ico 0 x ⊆ Ico 0 Real.goldenRatio⁻¹ := Ico_subset_Ico_right hlt.le
        rw [setIntegral_congr_fun measurableSet_Ico
            (fun t ht ↦ remainderPdf_of_lt_inv f n ht.1 (hsub ht).2),
          integral_finset_sum (omegaFinset n) (S := Ico 0 x) fun J hJ ↦
            integrableOn_shifted_scale hf.2.1 hn hJ le_rfl
              ((mul_le_mul_of_nonneg_right hlt.le (pow_nonneg goldenRatio_inv_pos.le n)).trans
                (inv_mul_pow_le_blockLength hn hJ))]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [setIntegral_shifted_scale J hx0]
        have hb_lt1 : blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n < 1 := by
          have hsubI := blockInterval_subset_Ico hJ
          rw [blockInterval_eq_Ico_add_blockLength hn] at hsubI
          have hlt_len : x * Real.goldenRatio⁻¹ ^ n < blockLength n hn J :=
            (mul_lt_mul_of_pos_right hlt (pow_pos goldenRatio_inv_pos n)).trans_le
              (inv_mul_pow_le_blockLength hn hJ)
          exact (hsubI ⟨le_add_of_nonneg_right
            (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)), by linarith⟩).2
        have ha_lt1 : blockEndpoint n J < 1 :=
          lt_of_le_of_lt (le_add_of_nonneg_right
            (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n))) hb_lt1
        have h_nonneg : 0 ≤ blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n :=
          le_trans (blockEndpoint_nonneg n J)
            (le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)))
        rw [cdf_pdfMeasure_eq_integral hf h_nonneg hb_lt1.le,
          cdf_pdfMeasure_eq_integral hf (blockEndpoint_nonneg n J) ha_lt1.le,
          setIntegral_Ico_sub_left (blockEndpoint_nonneg n J)
            (le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)))
            (hf.2.1.mono_set (Ico_subset_Ico_right hb_lt1.le)),
          zero_mul, add_zero]
      · rw [cdf_map_iterate_betaMap_of_inv_le (pdfMeasure_compl_Ico_eq_zero f) hn
          (fun _ _ ↦ (continuous_cdf_pdfMeasure hf).continuousAt)
          (fun _ _ ↦ (continuous_cdf_pdfMeasure hf).continuousAt) hge hx1]
        have hunion : Ico (0 : ℝ) Real.goldenRatio⁻¹ ∪ Ico Real.goldenRatio⁻¹ x = Ico 0 x :=
          Ico_union_Ico_eq_Ico goldenRatio_inv_pos.le hge
        have hdisj : Disjoint (Ico (0 : ℝ) Real.goldenRatio⁻¹) (Ico Real.goldenRatio⁻¹ x) :=
          disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico
            ((integrableOn_remainderPdf hf.2.1 hn).mono_set
              (Ico_subset_Ico_right goldenRatio_inv_lt_one.le))
            ((integrableOn_remainderPdf hf.2.1 hn).mono_set
              (Ico_subset_Ico goldenRatio_inv_pos.le hx1.le)),
          setIntegral_congr_fun measurableSet_Ico
            (fun t ht ↦ remainderPdf_of_lt_inv f n ht.1 ht.2),
          setIntegral_congr_fun measurableSet_Ico
            (fun t ht ↦ remainderPdf_of_inv_le f n ht.1 (ht.2.trans hx1)),
          integral_finset_sum (omegaFinset n) (S := Ico 0 Real.goldenRatio⁻¹) (fun J hJ ↦
            integrableOn_shifted_scale hf.2.1 hn hJ le_rfl (inv_mul_pow_le_blockLength hn hJ)),
          integral_finset_sum (omegaSubFinset n 0) (S := Ico Real.goldenRatio⁻¹ x) (fun J hJ ↦ by
            rw [mem_omegaSubFinset_iff hn] at hJ
            exact integrableOn_shifted_scale hf.2.1 hn hJ.1 goldenRatio_inv_pos.le
              (by rw [blockLength_of_last_zero hn hJ.2]
                  nlinarith [pow_pos goldenRatio_inv_pos n])),
          ← omegaSubFinset_zero_union_one hn,
          Finset.sum_union (disjoint_omegaSubFinset_zero_one n),
          Finset.sum_union (disjoint_omegaSubFinset_zero_one n),
          add_right_comm (∑ J ∈ omegaSubFinset n 0, _), ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [mem_omegaSubFinset_iff hn] at hJ
          have hsubI : blockInterval n J ⊆ Ico 0 1 := blockInterval_subset_Ico hJ.1
          rw [blockInterval_eq_Ico_of_last_zero hn hJ.2] at hsubI
          have hb_lt1 : blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n < 1 :=
            (hsubI ⟨le_add_of_nonneg_right
              (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)),
              by linarith [mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos n)]⟩).2
          have ha_lt1 : blockEndpoint n J < 1 :=
            lt_of_le_of_lt (le_add_of_nonneg_right
              (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n))) hb_lt1
          have hmid_le : blockEndpoint n J + Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ n ≤
              blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n := by
            linarith [mul_le_mul_of_nonneg_right hge (pow_nonneg goldenRatio_inv_pos.le n)]
          have h_nonneg : 0 ≤ blockEndpoint n J + x * Real.goldenRatio⁻¹ ^ n :=
            le_trans (blockEndpoint_nonneg n J)
              (le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)))
          have ha_le_mid : blockEndpoint n J ≤
              blockEndpoint n J + Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ n :=
            le_add_of_nonneg_right
              (mul_nonneg goldenRatio_inv_pos.le (pow_nonneg goldenRatio_inv_pos.le n))
          rw [setIntegral_shifted_scale J hge, setIntegral_shifted_scale J goldenRatio_inv_pos.le,
            zero_mul, add_zero, add_comm, ← setIntegral_union
              (disjoint_left.mpr fun _ h1 h2 ↦
                not_lt.mpr (Set.mem_Ico.mp h2).1 (Set.mem_Ico.mp h1).2)
              measurableSet_Ico
              (hf.2.1.mono_set
                (Ico_subset_Ico (blockEndpoint_nonneg n J) (hmid_le.trans hb_lt1.le)))
              (hf.2.1.mono_set
                (Ico_subset_Ico ((blockEndpoint_nonneg n J).trans ha_le_mid) hb_lt1.le)),
            Ico_union_Ico_eq_Ico ha_le_mid hmid_le,
            hJ.2]
          simp only [Nat.cast_zero, sub_zero, one_mul, zero_mul, zero_add]
          rw [cdf_pdfMeasure_eq_integral hf h_nonneg hb_lt1.le,
            cdf_pdfMeasure_eq_integral hf (blockEndpoint_nonneg n J) ha_lt1.le,
            setIntegral_Ico_sub_left (blockEndpoint_nonneg n J)
              (le_add_of_nonneg_right (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le n)))
              (hf.2.1.mono_set (Ico_subset_Ico_right hb_lt1.le))]
        · refine Finset.sum_congr rfl fun J hJ ↦ ?_
          rw [mem_omegaSubFinset_iff hn] at hJ
          have hsubI : blockInterval n J ⊆ Ico 0 1 := blockInterval_subset_Ico hJ.1
          rw [blockInterval_eq_Ico_of_last_one hn hJ.2] at hsubI
          have hlt_len : blockEndpoint n J < blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) :=
            lt_add_of_pos_right (blockEndpoint n J) (pow_pos goldenRatio_inv_pos (n + 1))
          have hb_le1 : blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) ≤ 1 :=
            ((Ico_subset_Ico_iff hlt_len).mp hsubI).2
          have ha_le1 : blockEndpoint n J ≤ 1 := le_trans hlt_len.le hb_le1
          have h_nonneg : 0 ≤ blockEndpoint n J + Real.goldenRatio⁻¹ ^ (n + 1) :=
            le_trans (blockEndpoint_nonneg n J)
              (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1)))
          rw [setIntegral_shifted_scale J goldenRatio_inv_pos.le, hJ.2]
          simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
          rw [cdf_pdfMeasure_eq_integral hf h_nonneg hb_le1,
            cdf_pdfMeasure_eq_integral hf (blockEndpoint_nonneg n J) ha_le1,
            setIntegral_Ico_sub_left (blockEndpoint_nonneg n J)
              (le_add_of_nonneg_right (pow_nonneg goldenRatio_inv_pos.le (n + 1)))
              (hf.2.1.mono_set (Ico_subset_Ico_right hb_le1)),
            ← pow_succ']

private lemma remainderPdf_one_goldenDensity : remainderPdf goldenDensity 1 = goldenDensity := by
  ext x
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.1 hx0
    rw [remainderPdf_of_not_mem_Ico _ _ hnot, goldenDensity_of_not_mem_Ico hnot]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_le.mpr h.2 hx1
      rw [remainderPdf_of_not_mem_Ico _ _ hnot, goldenDensity_of_not_mem_Ico hnot]
    · have hprod : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 :=
        inv_mul_cancel₀ Real.goldenRatio_ne_zero
      have hsq : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
        linarith [goldenRatio_inv_pow_add_succ 0]
      have hne01 : (fun _ : Fin 1 ↦ (0 : ℕ)) ≠ (fun _ : Fin 1 ↦ (1 : ℕ)) := fun h ↦
        absurd (congrFun h 0) (by decide)
      rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
      · rw [remainderPdf_of_lt_inv _ _ hx0 hlt, goldenDensity_of_lt_inv hx0 hlt,
          omegaFinset_one_eq, Finset.sum_pair hne01]
        have hend0 : blockEndpoint 1 (fun _ ↦ 0) = 0 := by simp [blockEndpoint_def]
        have hend1 : blockEndpoint 1 (fun _ ↦ 1) = Real.goldenRatio⁻¹ := by simp [blockEndpoint_def]
        rw [hend0, hend1, pow_one, zero_add]
        have hlt_prod : x * Real.goldenRatio⁻¹ < Real.goldenRatio⁻¹ := by
          simpa using mul_lt_mul_of_pos_right (hlt.trans goldenRatio_inv_lt_one) goldenRatio_inv_pos
        have hsum_lt1 : Real.goldenRatio⁻¹ + x * Real.goldenRatio⁻¹ < 1 := by
          have := mul_lt_mul_of_pos_right hlt goldenRatio_inv_pos
          rw [← sq] at this; linarith
        rw [goldenDensity_of_lt_inv (mul_nonneg hx0 goldenRatio_inv_pos.le) hlt_prod,
          goldenDensity_of_inv_le (le_add_of_nonneg_right (mul_nonneg hx0 goldenRatio_inv_pos.le))
            hsum_lt1]
        calc Real.goldenRatio⁻¹ * ((1 + Real.goldenRatio) / √5) +
              Real.goldenRatio⁻¹ * (Real.goldenRatio / √5)
            = (Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ * Real.goldenRatio * 2) / √5 := by ring
          _ = (Real.goldenRatio⁻¹ + 2) / √5 := by rw [hprod]; ring
          _ = (1 + Real.goldenRatio) / √5 := by rw [goldenRatio_inv_eq_sub_one]; ring
      · rw [remainderPdf_of_inv_le _ _ hge hx1, goldenDensity_of_inv_le hge hx1,
          omegaSubFinset_one_zero_eq, Finset.sum_singleton]
        have hend0 : blockEndpoint 1 (fun _ ↦ 0) = 0 := by simp [blockEndpoint_def]
        rw [hend0, pow_one, zero_add]
        have hlt_prod : x * Real.goldenRatio⁻¹ < Real.goldenRatio⁻¹ := by
          simpa using mul_lt_mul_of_pos_right hx1 goldenRatio_inv_pos
        rw [goldenDensity_of_lt_inv
          (mul_nonneg (goldenRatio_inv_pos.le.trans hge) goldenRatio_inv_pos.le) hlt_prod]
        calc Real.goldenRatio⁻¹ * ((1 + Real.goldenRatio) / √5)
            = (Real.goldenRatio⁻¹ + Real.goldenRatio⁻¹ * Real.goldenRatio) / √5 := by ring
          _ = (Real.goldenRatio⁻¹ + 1) / √5 := by rw [hprod]
          _ = Real.goldenRatio / √5 := by rw [goldenRatio_inv_eq_sub_one]; ring

/-- Semigroup property of the remainder pdf operator: for every $k \ge 1$ and $f : \mathbb{R} \to
\mathbb{R}$, `remainderPdf f (k + 1) = remainderPdf (remainderPdf f k) 1`. -/
theorem remainderPdf_succ_eq_one (f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    remainderPdf f (k + 1) = remainderPdf (remainderPdf f k) 1 := by
  ext x
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.1 hx0
    rw [remainderPdf_of_not_mem_Ico _ _ hnot, remainderPdf_of_not_mem_Ico _ _ hnot]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_le.mpr h.2 hx1
      rw [remainderPdf_of_not_mem_Ico _ _ hnot, remainderPdf_of_not_mem_Ico _ _ hnot]
    · have hfl : (⟨k + 1 - 1, Nat.sub_lt (Nat.zero_lt_succ k) zero_lt_one⟩ : Fin (k + 1)) =
          Fin.last k := Fin.ext (Nat.add_sub_cancel k 1)
      have h_split_sub0 :
          (∑ J' ∈ omegaSubFinset (k + 1) 0,
              Real.goldenRatio⁻¹ ^ (k + 1) *
                f (blockEndpoint (k + 1) J' + x * Real.goldenRatio⁻¹ ^ (k + 1))) =
          Real.goldenRatio⁻¹ *
            (∑ J ∈ omegaFinset k,
              Real.goldenRatio⁻¹ ^ k *
                f (blockEndpoint k J + (x * Real.goldenRatio⁻¹) * Real.goldenRatio⁻¹ ^ k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun J' _ i ↦ J' i.castSucc)
          (fun J' hJ' ↦ ?_)
          (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)
          (fun J hJ ↦ ?_)
          (fun J' hJ' ↦ ?_)
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k), mem_omegaFinset_iff,
            isGoldenBlock_iff] at hJ'
          rw [mem_omegaFinset_iff, isGoldenBlock_iff]
          exact ⟨fun i ↦ hJ'.1.1 i.castSucc, fun i j hij ↦
            hJ'.1.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k)] at hJ₁ hJ₂
          ext i; refine Fin.lastCases ?_ (fun i' ↦ congrFun heq i') i; exact hJ₁.2.trans hJ₂.2.symm
        · refine ⟨Fin.snoc J 0, ?_, by ext i; simp⟩
          rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k), mem_omegaFinset_iff, isGoldenBlock_iff]
          refine ⟨⟨fun i ↦ Fin.lastCases (by simp)
              (fun i' ↦ by simpa using (mem_omegaFinset_iff.mp hJ).1 i') i,
            fun i j hij ↦ ?_⟩, ?_⟩
          · have hi : i.1 < k := by omega
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
            · have hi_eq : i = (⟨i.1, hi⟩ : Fin k).castSucc := Fin.ext rfl
              have hj_eq : j = (⟨j.1, hj⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact (mem_omegaFinset_iff.mp hJ).2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
            · have hj_eq : j = Fin.last k := Fin.ext hj
              rw [hj_eq, Fin.snoc_last, mul_zero]
          · rw [hfl, Fin.snoc_last]
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k)] at hJ'
          have hJ'_eq : J' = Fin.snoc (fun i : Fin k ↦ J' i.castSucc) 0 := by
            ext i; refine Fin.lastCases ?_ (fun i' ↦ by simp) i
            rw [Fin.snoc_last, ← hfl]; exact hJ'.2
          rw [hJ'_eq, blockEndpoint_succ]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_zero, zero_mul, add_zero]
          have hpow1 : Real.goldenRatio⁻¹ ^ (k + 1) =
              Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ k := pow_succ' _ k
          rw [hpow1, mul_assoc, ← mul_assoc x]
      have h_split_sub1 :
          (∑ J' ∈ omegaSubFinset (k + 1) 1,
              Real.goldenRatio⁻¹ ^ (k + 1) *
                f (blockEndpoint (k + 1) J' + x * Real.goldenRatio⁻¹ ^ (k + 1))) =
          Real.goldenRatio⁻¹ *
            (∑ J ∈ omegaSubFinset k 0,
              Real.goldenRatio⁻¹ ^ k *
                f (blockEndpoint k J +
                  (Real.goldenRatio⁻¹ + x * Real.goldenRatio⁻¹) * Real.goldenRatio⁻¹ ^ k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun J' _ i ↦ J' i.castSucc)
          (fun J' hJ' ↦ ?_)
          (fun J₁ hJ₁ J₂ hJ₂ heq ↦ ?_)
          (fun J hJ ↦ ?_)
          (fun J' hJ' ↦ ?_)
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k), mem_omegaFinset_iff,
            isGoldenBlock_iff] at hJ'
          rw [mem_omegaSubFinset_iff hk, mem_omegaFinset_iff, isGoldenBlock_iff]
          refine ⟨⟨fun i ↦ hJ'.1.1 i.castSucc, fun i j hij ↦
            hJ'.1.2 i.castSucc j.castSucc (congrArg Nat.succ hij |> Nat.succ.inj)⟩, ?_⟩
          have hadj := hJ'.1.2 ⟨k - 1, by omega⟩ (Fin.last k) (by dsimp; omega)
          have hlast : J' (Fin.last k) = 1 := hfl ▸ hJ'.2
          rw [hlast, mul_one] at hadj; exact hadj
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k)] at hJ₁ hJ₂
          ext i; refine Fin.lastCases ?_ (fun i' ↦ congrFun heq i') i; exact hJ₁.2.trans hJ₂.2.symm
        · rw [mem_omegaSubFinset_iff hk] at hJ
          refine ⟨Fin.snoc J 1, ?_, by ext i; simp⟩
          rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k), mem_omegaFinset_iff, isGoldenBlock_iff]
          refine ⟨⟨fun i ↦ Fin.lastCases (by simp)
              (fun i' ↦ by simpa using (mem_omegaFinset_iff.mp hJ.1).1 i') i,
            fun i j hij ↦ ?_⟩, ?_⟩
          · have hi : i.1 < k := by omega
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hj | hj
            · have hi_eq : i = (⟨i.1, hi⟩ : Fin k).castSucc := Fin.ext rfl
              have hj_eq : j = (⟨j.1, hj⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact (mem_omegaFinset_iff.mp hJ.1).2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
            · have hi_eq : i = (⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ : Fin k).castSucc :=
                Fin.ext (by dsimp; omega)
              have hj_eq : j = Fin.last k := Fin.ext hj
              rw [hi_eq, hj_eq, Fin.snoc_castSucc, Fin.snoc_last, hJ.2, zero_mul]
          · rw [hfl, Fin.snoc_last]
        · rw [mem_omegaSubFinset_iff (Nat.zero_lt_succ k)] at hJ'
          have hJ'_eq : J' = Fin.snoc (fun i : Fin k ↦ J' i.castSucc) 1 := by
            ext i; refine Fin.lastCases ?_ (fun i' ↦ by simp) i
            rw [Fin.snoc_last, ← hfl]; exact hJ'.2
          rw [hJ'_eq, blockEndpoint_succ]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul]
          have hpow1 : Real.goldenRatio⁻¹ ^ (k + 1) =
              Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ k := pow_succ' _ k
          rw [hpow1, mul_assoc]
          congr 2
          rw [add_assoc, add_mul, ← mul_assoc x]
      have hlt_prod : x * Real.goldenRatio⁻¹ < Real.goldenRatio⁻¹ := by
        simpa using mul_lt_mul_of_pos_right hx1 goldenRatio_inv_pos
      have hne01 : (fun _ : Fin 1 ↦ (0 : ℕ)) ≠ (fun _ : Fin 1 ↦ (1 : ℕ)) := fun h ↦
        absurd (congrFun h 0) (by decide)
      rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
      · rw [remainderPdf_of_lt_inv f (k + 1) hx0 hlt,
          remainderPdf_of_lt_inv (remainderPdf f k) 1 hx0 hlt,
          ← omegaSubFinset_zero_union_one (Nat.le_add_left 1 k),
          Finset.sum_union (disjoint_omegaSubFinset_zero_one (k + 1)),
          h_split_sub0, h_split_sub1, omegaFinset_one_eq, Finset.sum_pair hne01]
        have hend0 : blockEndpoint 1 (fun _ ↦ 0) = 0 := by simp [blockEndpoint_def]
        have hend1 : blockEndpoint 1 (fun _ ↦ 1) = Real.goldenRatio⁻¹ := by simp [blockEndpoint_def]
        rw [hend0, hend1, pow_one, zero_add]
        have hsum_lt1 : Real.goldenRatio⁻¹ + x * Real.goldenRatio⁻¹ < 1 := by
          have := mul_lt_mul_of_pos_right hlt goldenRatio_inv_pos
          have hsq : Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
            linarith [goldenRatio_inv_pow_add_succ 0]
          rw [← sq] at this; linarith
        rw [remainderPdf_of_lt_inv f k (mul_nonneg hx0 goldenRatio_inv_pos.le) hlt_prod,
          remainderPdf_of_inv_le f k
            (le_add_of_nonneg_right (mul_nonneg hx0 goldenRatio_inv_pos.le)) hsum_lt1]
      · rw [remainderPdf_of_inv_le f (k + 1) hge hx1,
          remainderPdf_of_inv_le (remainderPdf f k) 1 hge hx1,
          h_split_sub0, omegaSubFinset_one_zero_eq, Finset.sum_singleton]
        have hend0 : blockEndpoint 1 (fun _ ↦ 0) = 0 := by simp [blockEndpoint_def]
        rw [hend0, pow_one, zero_add,
          remainderPdf_of_lt_inv f k
            (mul_nonneg (goldenRatio_inv_pos.le.trans hge) goldenRatio_inv_pos.le) hlt_prod]

end RemainderDensity

section Proposition32

/-- Proposition 3.2 (`main.tex:232-239`, pointwise form): if for some $m \ge 1$, $f$ equals
constants $C_J \ge 0$ on each interval $I_{m, J}$ ($J \in \Omega_m$) satisfying the corrected mass
equations $\sum_{J \in \Omega_m} C_J = \varphi^m (1 + \varphi) / \sqrt{5}$ and
$\sum_{J \in \Omega_{m, 0}} C_J = \varphi^m \varphi / \sqrt{5}$, then $f_n = f_\varphi$ for all
$n \ge m$. -/
theorem remainderPdf_eq_goldenDensity_of_piecewiseConst {f : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {C : (Fin m → ℕ) → ℝ}
    (hf_const : ∀ J ∈ omegaFinset m, ∀ x ∈ blockInterval m J, f x = C J)
    (hsum_all : ∑ J ∈ omegaFinset m, C J =
      Real.goldenRatio ^ m * ((1 + Real.goldenRatio) / √5))
    (hsum_zero : ∑ J ∈ omegaSubFinset m 0, C J =
      Real.goldenRatio ^ m * (Real.goldenRatio / √5)) :
    ∀ n ≥ m, remainderPdf f n = goldenDensity := by
  have hm_eq : remainderPdf f m = goldenDensity := by
    ext x
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.1 hx0
      rw [remainderPdf_of_not_mem_Ico _ _ hnot, goldenDensity_of_not_mem_Ico hnot]
    · rcases le_or_gt 1 x with hx1 | hx1
      · have hnot : x ∉ Ico (0 : ℝ) 1 := fun h ↦ not_le.mpr h.2 hx1
        rw [remainderPdf_of_not_mem_Ico _ _ hnot, goldenDensity_of_not_mem_Ico hnot]
      · have hprod : Real.goldenRatio⁻¹ ^ m * Real.goldenRatio ^ m = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
        rcases lt_or_ge x Real.goldenRatio⁻¹ with hlt | hge
        · rw [remainderPdf_of_lt_inv f m hx0 hlt, goldenDensity_of_lt_inv hx0 hlt,
            ← Finset.mul_sum]
          have hsum_f : (∑ J ∈ omegaFinset m, f (blockEndpoint m J + x * Real.goldenRatio⁻¹ ^ m)) =
              ∑ J ∈ omegaFinset m, C J := by
            refine Finset.sum_congr rfl fun J hJ ↦ hf_const J hJ _ ?_
            rw [blockInterval_eq_Ico_add_blockLength hm]
            refine ⟨le_add_of_nonneg_right
              (mul_nonneg hx0 (pow_nonneg goldenRatio_inv_pos.le m)), ?_⟩
            have hmul : x * Real.goldenRatio⁻¹ ^ m < Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ ^ m :=
              mul_lt_mul_of_pos_right hlt (pow_pos goldenRatio_inv_pos m)
            linarith [inv_mul_pow_le_blockLength hm hJ]
          rw [hsum_f, hsum_all, ← mul_assoc, hprod, one_mul]
        · rw [remainderPdf_of_inv_le f m hge hx1, goldenDensity_of_inv_le hge hx1,
            ← Finset.mul_sum]
          have hsum_f : (∑ J ∈ omegaSubFinset m 0,
              f (blockEndpoint m J + x * Real.goldenRatio⁻¹ ^ m)) =
              ∑ J ∈ omegaSubFinset m 0, C J := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            rw [mem_omegaSubFinset_iff hm] at hJ
            refine hf_const J hJ.1 _ ?_
            rw [blockInterval_eq_Ico_of_last_zero hm hJ.2]
            refine ⟨le_add_of_nonneg_right
              (mul_nonneg (goldenRatio_inv_pos.le.trans hge) (pow_nonneg goldenRatio_inv_pos.le m)),
              ?_⟩
            linarith [mul_lt_mul_of_pos_right hx1 (pow_pos goldenRatio_inv_pos m)]
          rw [hsum_f, hsum_zero, ← mul_assoc, hprod, one_mul]
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hm_eq
  | succ k ih =>
    rw [← Nat.add_assoc, remainderPdf_succ_eq_one f (by omega), ih (by omega),
      remainderPdf_one_goldenDensity]

/-- Proposition 3.2 (`main.tex:232-239`, Lebesgue almost-everywhere form): for a unit pdf $f$ on
$[0, 1)$ that is Lebesgue almost everywhere equal to constants $C_J \ge 0$ on each $I_{m, J}$
($J \in \Omega_m$) satisfying the corrected sum constraints, $f_n = f_\varphi$ Lebesgue almost
everywhere and `pdfMeasure (remainderPdf f n) = goldenParryMeasure` for all $n \ge m$. -/
theorem remainderPdf_ae_eq_goldenDensity_of_piecewiseConst {f : ℝ → ℝ} (hf : IsUnitPdf f)
    {m : ℕ} (hm : 1 ≤ m) {C : (Fin m → ℕ) → ℝ} (hC : ∀ J ∈ omegaFinset m, 0 ≤ C J)
    (hf_ae : ∀ J ∈ omegaFinset m, ∀ᵐ x ∂volume.restrict (blockInterval m J), f x = C J)
    (hsum_all : ∑ J ∈ omegaFinset m, C J =
      Real.goldenRatio ^ m * ((1 + Real.goldenRatio) / √5))
    (hsum_zero : ∑ J ∈ omegaSubFinset m 0, C J =
      Real.goldenRatio ^ m * (Real.goldenRatio / √5)) :
    ∀ n ≥ m, remainderPdf f n =ᵐ[volume] goldenDensity ∧
      pdfMeasure (remainderPdf f n) = goldenParryMeasure := by
  classical
  let f₀ : ℝ → ℝ := fun x ↦
    if hx : x ∈ Ico (0 : ℝ) 1 then
      let J := Classical.choose (Set.mem_iUnion₂.mp ((biUnion_blockInterval_eq_Ico m).symm ▸ hx))
      C J
    else 0
  have hf₀_const : ∀ J ∈ omegaFinset m, ∀ x ∈ blockInterval m J, f₀ x = C J := by
    intro J hJ x hx
    have hxI : x ∈ Ico (0 : ℝ) 1 := blockInterval_subset_Ico hJ hx
    dsimp only [f₀]; rw [dite_eq_left hxI]
    set J' := Classical.choose (Set.mem_iUnion₂.mp ((biUnion_blockInterval_eq_Ico m).symm ▸ hxI))
    have hJ'_spec : ∃ (_ : J' ∈ omegaFinset m), x ∈ blockInterval m J' :=
      Classical.choose_spec (Set.mem_iUnion₂.mp ((biUnion_blockInterval_eq_Ico m).symm ▸ hxI))
    obtain ⟨hJ'_mem, hxJ'⟩ := hJ'_spec
    by_cases hJJ' : J' = J
    · rw [hJJ']
    · exfalso
      exact Set.disjoint_left.mp (pairwiseDisjoint_blockInterval m hJ'_mem hJ hJJ') hxJ' hx
  have hf₀_pdf : IsUnitPdf f₀ := by
    refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
    · dsimp only [f₀]; rw [dite_eq_left hx]
      obtain ⟨hJ_mem, _⟩ :=
        Classical.choose_spec (Set.mem_iUnion₂.mp ((biUnion_blockInterval_eq_Ico m).symm ▸ hx))
      exact hC _ hJ_mem
    · rw [← biUnion_blockInterval_eq_Ico m]
      refine integrableOn_biUnion_finset (omegaFinset m) fun J hJ ↦ ?_
      exact (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
        (measure_mono (blockInterval_subset_Ico hJ)))).congr_fun
        (fun x hx ↦ (hf₀_const J hJ x hx).symm) (measurableSet_blockInterval m J)
    · rw [← biUnion_blockInterval_eq_Ico m,
        setIntegral_biUnion_finset (omegaFinset m) (fun J _ ↦ measurableSet_blockInterval m J)
          (pairwiseDisjoint_blockInterval m) fun J hJ ↦
          (integrableOn_const (hs := ne_top_of_le_ne_top measure_Ico_lt_top.ne
            (measure_mono (blockInterval_subset_Ico hJ)))).congr_fun
            (fun x hx ↦ (hf₀_const J hJ x hx).symm) (measurableSet_blockInterval m J)]
      have hpiece : ∀ J ∈ omegaFinset m, (∫ x in blockInterval m J, f₀ x) =
          volume.real (blockInterval m J) * C J := by
        intro J hJ
        rw [setIntegral_congr_fun (measurableSet_blockInterval m J) (hf₀_const J hJ),
          setIntegral_const, smul_eq_mul]
      rw [Finset.sum_congr rfl hpiece, ← omegaSubFinset_zero_union_one hm,
        Finset.sum_union (disjoint_omegaSubFinset_zero_one m)]
      have hs0 : (∑ J ∈ omegaSubFinset m 0, volume.real (blockInterval m J) * C J) =
          Real.goldenRatio⁻¹ ^ m * ∑ J ∈ omegaSubFinset m 0, C J := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [mem_omegaSubFinset_iff hm] at hJ
        rw [volume_real_blockInterval_of_last_zero hm hJ.2]
      have hs1 : (∑ J ∈ omegaSubFinset m 1, volume.real (blockInterval m J) * C J) =
          Real.goldenRatio⁻¹ ^ (m + 1) * ∑ J ∈ omegaSubFinset m 1, C J := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J hJ ↦ ?_
        rw [mem_omegaSubFinset_iff hm] at hJ
        rw [volume_real_blockInterval_of_last_one hm hJ.2]
      have hsum1 : ∑ J ∈ omegaSubFinset m 1, C J =
          Real.goldenRatio ^ m * (1 / √5) := by
        have htot := hsum_all
        rw [← omegaSubFinset_zero_union_one hm,
          Finset.sum_union (disjoint_omegaSubFinset_zero_one m), hsum_zero] at htot
        linarith [show Real.goldenRatio ^ m * ((1 + Real.goldenRatio) / √5) =
          Real.goldenRatio ^ m * (Real.goldenRatio / √5) + Real.goldenRatio ^ m * (1 / √5) by ring]
      rw [hs0, hs1, hsum_zero, hsum1]
      have hprod : Real.goldenRatio⁻¹ ^ m * Real.goldenRatio ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
      have hprod' : Real.goldenRatio⁻¹ ^ (m + 1) * Real.goldenRatio ^ m = Real.goldenRatio⁻¹ := by
        rw [pow_succ', mul_assoc, hprod, mul_one]
      calc Real.goldenRatio⁻¹ ^ m * (Real.goldenRatio ^ m * (Real.goldenRatio / √5)) +
            Real.goldenRatio⁻¹ ^ (m + 1) * (Real.goldenRatio ^ m * (1 / √5))
          = (Real.goldenRatio⁻¹ ^ m * Real.goldenRatio ^ m) * (Real.goldenRatio / √5) +
              (Real.goldenRatio⁻¹ ^ (m + 1) * Real.goldenRatio ^ m) * (1 / √5) := by ring
        _ = (Real.goldenRatio + Real.goldenRatio⁻¹) / √5 := by rw [hprod, hprod']; ring
        _ = 1 := by
            rw [goldenRatio_add_inv_eq_sqrt_five]
            exact div_self (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hff₀_ico : f =ᵐ[volume.restrict (Ico 0 1)] f₀ := by
    rw [← biUnion_blockInterval_eq_Ico m]
    refine (ae_restrict_biUnion_iff (blockInterval m) (omegaFinset m).countable_toSet
      (fun x ↦ f x = f₀ x)).mpr fun J hJ ↦ ?_
    filter_upwards [hf_ae J hJ, ae_restrict_mem (measurableSet_blockInterval m J)] with x hx hxJ
    rw [hx, hf₀_const J hJ x hxJ]
  have hpdf_eq : pdfMeasure f = pdfMeasure f₀ := by
    rw [pdfMeasure_def, pdfMeasure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hff₀_ico] with x hx
    rw [hx]
  intro n hn
  have hmeas_n : pdfMeasure (remainderPdf f n) = goldenParryMeasure := by
    rw [← map_iterate_betaMap_pdfMeasure hf (by omega), hpdf_eq,
      map_iterate_betaMap_pdfMeasure hf₀_pdf (by omega),
      remainderPdf_eq_goldenDensity_of_piecewiseConst hm hf₀_const hsum_all hsum_zero n hn,
      pdfMeasure_goldenDensity]
  refine ⟨?_, hmeas_n⟩
  have hwd : (volume.restrict (Ico 0 1)).withDensity
      (fun x ↦ ENNReal.ofReal (remainderPdf f n x)) =
      (volume.restrict (Ico 0 1)).withDensity (fun x ↦ ENNReal.ofReal (goldenDensity x)) := by
    rw [← pdfMeasure_def, hmeas_n, goldenParryMeasure_eq_withDensity]
  have hae_ico : ∀ᵐ x ∂volume.restrict (Ico 0 1),
      ENNReal.ofReal (remainderPdf f n x) = ENNReal.ofReal (goldenDensity x) :=
    (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (isUnitPdf_remainderPdf hf (by omega)).2.1.aemeasurable)
      (ENNReal.measurable_ofReal.comp_aemeasurable
        integrableOn_goldenDensity.aemeasurable)).mp hwd
  rw [Filter.EventuallyEq, ae_iff]
  have hnull_ico : volume ({x | remainderPdf f n x ≠ goldenDensity x} ∩ Ico 0 1) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ico]
    have hsub : {x | remainderPdf f n x ≠ goldenDensity x} ⊆
        {x | ENNReal.ofReal (remainderPdf f n x) ≠ ENNReal.ofReal (goldenDensity x)} ∪
          (Ico 0 1)ᶜ := by
      intro x hx
      by_cases hxI : x ∈ Ico (0 : ℝ) 1
      · refine .inl fun heq ↦ hx ?_
        exact (ENNReal.ofReal_eq_ofReal_iff
          ((isUnitPdf_remainderPdf hf (by omega)).1 x hxI)
          (goldenDensity_nonneg x)).mp heq
      · exact .inr hxI
    refine measure_mono_null hsub (measure_union_null hae_ico ?_)
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have hnull_compl : volume ({x | remainderPdf f n x ≠ goldenDensity x} \ Ico 0 1) = 0 := by
    have hemp : {x | remainderPdf f n x ≠ goldenDensity x} \ Ico 0 1 = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hne, hxI⟩ ↦ hne <| by
        rw [remainderPdf_of_not_mem_Ico _ _ hxI, goldenDensity_of_not_mem_Ico hxI]
    rw [hemp, measure_empty]
  rw [← inter_union_sdiff {x | remainderPdf f n x ≠ goldenDensity x} (Ico 0 1)]
  exact measure_union_null hnull_ico hnull_compl

/-- Counterexample for `main.tex:236`: for every $m \ge 1$ and every
nonnegative family $C : (\mathrm{Fin}\, m \to \mathbb{N}) \to \mathbb{R}$, the printed equations
$\sum_{J \in \Omega_{m, 0}} C_J = \varphi^m (1 + \varphi) / \sqrt{5}$ and
$\sum_{J \in \Omega_m} C_J = \varphi^m \varphi / \sqrt{5}$ cannot simultaneously hold, because
$\Omega_{m, 0} \subseteq \Omega_m$ implies $\sum_{J \in \Omega_{m, 0}} C_J \le
\sum_{J \in \Omega_m} C_J$ while $\varphi^m \varphi / \sqrt{5} <
\varphi^m (1 + \varphi) / \sqrt{5}$. -/
theorem errata_eq_con_unsatisfiable (m : ℕ) (C : (Fin m → ℕ) → ℝ)
    (hC : ∀ J ∈ omegaFinset m, 0 ≤ C J) :
    ¬ (∑ J ∈ omegaSubFinset m 0, C J = Real.goldenRatio ^ m * ((1 + Real.goldenRatio) / √5) ∧
      ∑ J ∈ omegaFinset m, C J = Real.goldenRatio ^ m * (Real.goldenRatio / √5)) := by
  rintro ⟨h0, hall⟩
  have hle : ∑ J ∈ omegaSubFinset m 0, C J ≤ ∑ J ∈ omegaFinset m, C J :=
    Finset.sum_le_sum_of_subset_of_nonneg (omegaSubFinset_subset m 0) (fun J hJ _ ↦ hC J hJ)
  have hpos : 0 < Real.goldenRatio ^ m / √5 :=
    div_pos (pow_pos Real.goldenRatio_pos m) (Real.sqrt_pos.mpr (by norm_num))
  linarith [show Real.goldenRatio ^ m * ((1 + Real.goldenRatio) / √5) -
    Real.goldenRatio ^ m * (Real.goldenRatio / √5) = Real.goldenRatio ^ m / √5 by ring]

end Proposition32

end Papers.arxiv_2312_09652
