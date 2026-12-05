module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.PsiMixingBlocking
public import Papers.arxiv_2309_12649.PsiMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `IsPsiMixing` Bridges and Quantitative Decay Corollaries (`Corollary \ref{cor.4.3}`)

Bridges from `renyiPsiMixing` / `renyiExtPsiMixing` to the canonical `ProbabilityTheory.IsPsiMixing`
predicate on $(I, \rho_N)$, $(I, \rho^t_N)$, and $(I^2, \overline{\rho}_N)$, together with the
quantitative bounds and closed-form evaluations of `Corollary \ref{cor.4.3}`:

1. **Canonical `IsPsiMixing` bridges**:
   - `isPsiMixing_renyiDigit_renyiMeasure`, `isPsiMixing_renyiDigit_renyiCondMeasure`
   - `isPsiMixing_renyiExtDigit_shift`, `isPsiMixing_renyiExtDigit`
2. **Convergence $\psi(n) \to 0$ and `Corollary \ref{cor.4.3}` formulas**:
   - `tendsto_renyiFutureError`, `tendsto_renyiPsiMixing_renyiMeasure`,
     `tendsto_renyiPsiMixing_renyiCondMeasure`, `tendsto_renyiExtPsiMixing`
    - `renyiPsiMixing_renyiCondMeasure_one_le`, `renyiPsiMixing_renyiCondMeasure_two_one_le`,
      `renyiPsiMixing_renyiCondMeasure_le_universal`,
      `renyiPsiMixing_renyiCondMeasure_le_of_two_le`
    - `renyiPsiMixing_renyiMeasure_one_eq`, `renyiPsiMixing_renyiMeasure_two_eq`,
      `renyiPsiMixing_renyiMeasure_le`, `renyiPsiMixing_renyiMeasure_two_one_eq`,
      `renyiPsiMixing_renyiMeasure_two_two_eq`

## Main declarations

- `Papers.arxiv_2309_12649.isPsiMixing_renyiDigit`,
  `Papers.arxiv_2309_12649.isPsiMixing_renyiDigit_renyiMeasure`,
  `Papers.arxiv_2309_12649.isPsiMixing_renyiDigit_renyiCondMeasure`,
  `Papers.arxiv_2309_12649.isPsiMixing_renyiExtDigit_shift`,
  `Papers.arxiv_2309_12649.isPsiMixing_renyiExtDigit`
- `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_nonneg`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_nonneg`,
  `Papers.arxiv_2309_12649.tendsto_renyiFutureError`,
  `Papers.arxiv_2309_12649.tendsto_renyiPsiMixing_renyiMeasure`,
  `Papers.arxiv_2309_12649.tendsto_renyiPsiMixing_renyiCondMeasure`,
  `Papers.arxiv_2309_12649.tendsto_renyiExtPsiMixing`
- `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_one_le`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_two_one_le`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_le_universal`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiCondMeasure_le_of_two_le`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_one_eq`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_two_eq`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_le`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_two_one_eq`,
  `Papers.arxiv_2309_12649.renyiPsiMixing_renyiMeasure_two_two_eq`

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, `Corollary \ref{cor.4.3}` (lines 1153–1196).

## Formalization Notes

In `arXiv:2309.12649v1`, Section 4, `Corollary \ref{cor.4.3}` (lines 1157–1192):
1. Lines 1157 and 1161 write `=` rather than `\le` for the upper bounds on $\psi_{\rho^t_N}(1)$
   and $\psi_{\rho^t_N}(n)$ ($n \ge 2$) from `Theorem \ref{th.4.2}` (`(4.7)`).
2. `renyiPsiMixing_renyiCondMeasure_le_universal` and `renyiPsiMixing_renyiMeasure_le` use the
   uniform factor $\frac{1}{N - 1}\tilde{c}_N^{n - 2}$ from `LevyContraction.lean` for all
   $N \ge 2$, $n \ge 2$; `renyiPsiMixing_renyiCondMeasure_le_of_two_le` keeps the `Corollary
   \ref{cor.4.3}` denominator $1 - \log(N / (N - 1)) K_N \frac{1}{N - 1}\tilde{c}_N^{n - 1} > 0$
   for $N \ge 3$, $n \ge 2$ and for $N = 2$, $n \ge 6$ (since for $N = 2$ and $2 \le n \le 5$,
   $\log 2 \cdot K_2 \tilde{c}_2^{n - 1} > 1$).
3. For $N = 2$, exact symbolic values (`renyiPsiMixing_renyiCondMeasure_two_one_le`,
   `renyiPsiMixing_renyiMeasure_two_one_eq`, `renyiPsiMixing_renyiMeasure_two_two_eq`) are
   strictly greater than the 5-digit decimal truncations printed in the preprint.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2309_12649

/-! ### 1. Bridges to Canonical `ProbabilityTheory.IsPsiMixing` -/

/-- General bridge from bounded `renyiPsiMixing` coefficients to `ProbabilityTheory.IsPsiMixing`
for the 1-indexed digit sequence `k ↦ renyiDigit N (k + 1)` under any finite measure $\mu$. -/
theorem isPsiMixing_renyiDigit {N : ℕ} {μ : Measure I} [IsFiniteMeasure μ]
    (hbdd : ∀ n ≥ 1,
      BddAbove { r : ℝ | ∃ (k : ℕ) (A B : Set I), 1 ≤ k ∧
        MeasurableSet[renyiPastSigma N k] A ∧
        MeasurableSet[renyiFutureSigma N (k + n)] B ∧
        0 < μ.real A ∧ 0 < μ.real B ∧
        r = |μ.real (A ∩ B) / (μ.real A * μ.real B) - 1| }) :
    ProbabilityTheory.IsPsiMixing (fun k : ℕ ↦ renyiDigit N (k + 1)) μ (renyiPsiMixing N μ) := by
  rw [ProbabilityTheory.isPsiMixing_iff]
  intro a b c d hab hbc hcd A B hA hB
  let k : ℕ := b + 1
  let n : ℕ := c - b
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hkn : k + n = c + 1 := by omega
  have hA_past : MeasurableSet[renyiPastSigma N k] A := by
    have hle : TauCeti.Probability.blockSigma (fun j : ℕ ↦ renyiDigit N (j + 1)) (Set.Icc a b) ≤
        renyiPastSigma N k := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro j hj
      have hj_le_b : j ≤ b := hj.2
      rw [renyiPastSigma_def]
      exact @Measurable.of_comap_le I ℕ∞
        (⨆ i : Fin k, MeasurableSpace.comap (renyiDigit N (i.1 + 1)) inferInstance) _
        (renyiDigit N (j + 1))
        (le_iSup (fun i : Fin k ↦
          MeasurableSpace.comap (renyiDigit N (i.1 + 1)) inferInstance)
          ⟨j, by omega⟩)
    exact hle A hA
  have hB_fut : MeasurableSet[renyiFutureSigma N (k + n)] B := by
    have hle : TauCeti.Probability.blockSigma (fun j : ℕ ↦ renyiDigit N (j + 1)) (Set.Icc c d) ≤
        renyiFutureSigma N (k + n) := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro j hj
      have hcj : c ≤ j := hj.1
      rw [renyiFutureSigma_def, hkn]
      have hidx : (c + 1) + (j - c) = j + 1 := by omega
      exact @Measurable.of_comap_le I ℕ∞
        (⨆ m : ℕ, MeasurableSpace.comap (renyiDigit N (c + 1 + m)) inferInstance) _
        (renyiDigit N (j + 1))
        (hidx ▸ le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (renyiDigit N (c + 1 + m)) inferInstance) (j - c))
    exact hle B hB
  by_cases hA0 : μ.real A = 0
  · have hAB0 : μ.real (A ∩ B) = 0 := by
      rw [measureReal_def] at hA0 ⊢
      have h0 : μ A = 0 := (ENNReal.toReal_eq_zero_iff _).1 hA0 |>.resolve_right
        (measure_ne_top μ A)
      simp [measure_mono_null Set.inter_subset_left h0]
    simp [hA0, hAB0]
  · by_cases hB0 : μ.real B = 0
    · have hAB0 : μ.real (A ∩ B) = 0 := by
        rw [measureReal_def] at hB0 ⊢
        have h0 : μ B = 0 := (ENNReal.toReal_eq_zero_iff _).1 hB0 |>.resolve_right
          (measure_ne_top μ B)
        simp [measure_mono_null Set.inter_subset_right h0]
      simp [hB0, hAB0]
    · have hA_pos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
      have hB_pos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
      have hmem := le_csSup (hbdd n hn1)
        ⟨k, A, B, hk1, hA_past, hB_fut, hA_pos, hB_pos, rfl⟩
      rw [← renyiPsiMixing_def] at hmem
      have hprod_pos : 0 < μ.real A * μ.real B := mul_pos hA_pos hB_pos
      rw [div_sub_one hprod_pos.ne', abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos] at hmem
      simpa only [mul_assoc, n] using hmem

/-- `Corollary \ref{cor.4.3}`: $(a_{k+1})_{k \in \mathbb{N}}$ satisfies
`ProbabilityTheory.IsPsiMixing` under $\rho_N$ with rate `renyiPsiMixing N (renyiMeasure N)`. -/
theorem isPsiMixing_renyiDigit_renyiMeasure {N : ℕ} (hN : 2 ≤ N) :
    ProbabilityTheory.IsPsiMixing (fun k : ℕ ↦ renyiDigit N (k + 1)) (renyiMeasure N)
      (renyiPsiMixing N (renyiMeasure N)) := by
  have := isProbabilityMeasure_renyiMeasure hN
  exact isPsiMixing_renyiDigit fun _ hn ↦ bddAbove_renyiPsiMixing_inv hN hn

/-- `Corollary \ref{cor.4.3}`: $(a_{k+1})_{k \in \mathbb{N}}$ satisfies
`ProbabilityTheory.IsPsiMixing` under $\rho^t_N$ with rate `renyiPsiMixing N (renyiCondMeasure N t)`
for every $t \in I$. -/
theorem isPsiMixing_renyiDigit_renyiCondMeasure {N : ℕ} (hN : 2 ≤ N) (t : I) :
    ProbabilityTheory.IsPsiMixing (fun k : ℕ ↦ renyiDigit N (k + 1)) (renyiCondMeasure N t)
      (renyiPsiMixing N (renyiCondMeasure N t)) := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  exact isPsiMixing_renyiDigit fun _ hn ↦ bddAbove_renyiPsiMixing_cond hN hn t

/-- `Corollary \ref{cor.4.3}`: for every $l \in \mathbb{Z}$, the shifted extended incomplete
quotient sequence $(\overline{a}_{l + k})_{k \in \mathbb{N}}$ satisfies
`ProbabilityTheory.IsPsiMixing` under $\overline{\rho}_N$ with rate `renyiExtPsiMixing N`. -/
theorem isPsiMixing_renyiExtDigit_shift {N : ℕ} (hN : 2 ≤ N) (l : ℤ) :
    ProbabilityTheory.IsPsiMixing (fun k : ℕ ↦ renyiExtDigit N (l + (k : ℤ)))
      (renyiExtMeasure N) (renyiExtPsiMixing N) := by
  have := isProbabilityMeasure_renyiExtMeasure hN
  rw [ProbabilityTheory.isPsiMixing_iff]
  intro a b c d hab hbc hcd A B hA hB
  let k : ℤ := l + (b : ℤ)
  let n : ℕ := c - b
  have hn1 : 1 ≤ n := by omega
  have hkn : k + (n : ℤ) = l + (c : ℤ) := by omega
  have hA_past : MeasurableSet[renyiExtPastSigma N k] A := by
    have hle : TauCeti.Probability.blockSigma
        (fun j : ℕ ↦ renyiExtDigit N (l + (j : ℤ))) (Set.Icc a b) ≤
        renyiExtPastSigma N k := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro j hj
      have hjb : j ≤ b := hj.2
      rw [renyiExtPastSigma_def]
      have hidx : k - ((b - j : ℕ) : ℤ) = l + (j : ℤ) := by omega
      exact @Measurable.of_comap_le (I × I) ℕ∞
        (⨆ r : ℕ, MeasurableSpace.comap (renyiExtDigit N (k - (r : ℤ))) inferInstance) _
        (renyiExtDigit N (l + (j : ℤ)))
        (hidx ▸ le_iSup (fun r : ℕ ↦
          MeasurableSpace.comap (renyiExtDigit N (k - (r : ℤ))) inferInstance) (b - j))
    exact hle A hA
  have hB_fut : MeasurableSet[renyiExtFutureSigma N (k + (n : ℤ))] B := by
    have hle : TauCeti.Probability.blockSigma
        (fun j : ℕ ↦ renyiExtDigit N (l + (j : ℤ))) (Set.Icc c d) ≤
        renyiExtFutureSigma N (k + (n : ℤ)) := by
      rw [TauCeti.Probability.blockSigma_le_iff]
      intro j hj
      have hcj : c ≤ j := hj.1
      rw [renyiExtFutureSigma_def, hkn]
      have hidx : (l + (c : ℤ)) + ((j - c : ℕ) : ℤ) = l + (j : ℤ) := by omega
      exact @Measurable.of_comap_le (I × I) ℕ∞
        (⨆ m : ℕ, MeasurableSpace.comap
          (renyiExtDigit N ((l + (c : ℤ)) + (m : ℤ))) inferInstance) _
        (renyiExtDigit N (l + (j : ℤ)))
        (hidx ▸ le_iSup (fun m : ℕ ↦
          MeasurableSpace.comap (renyiExtDigit N ((l + (c : ℤ)) + (m : ℤ))) inferInstance)
          (j - c))
    exact hle B hB
  by_cases hA0 : (renyiExtMeasure N).real A = 0
  · have hAB0 : (renyiExtMeasure N).real (A ∩ B) = 0 := by
      rw [measureReal_def] at hA0 ⊢
      have h0 : renyiExtMeasure N A = 0 := (ENNReal.toReal_eq_zero_iff _).1 hA0 |>.resolve_right
        (measure_ne_top _ A)
      simp [measure_mono_null Set.inter_subset_left h0]
    simp [hA0, hAB0]
  · by_cases hB0 : (renyiExtMeasure N).real B = 0
    · have hAB0 : (renyiExtMeasure N).real (A ∩ B) = 0 := by
        rw [measureReal_def] at hB0 ⊢
        have h0 : renyiExtMeasure N B = 0 := (ENNReal.toReal_eq_zero_iff _).1 hB0 |>.resolve_right
          (measure_ne_top _ B)
        simp [measure_mono_null Set.inter_subset_right h0]
      simp [hB0, hAB0]
    · have hA_pos : 0 < (renyiExtMeasure N).real A :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
      have hB_pos : 0 < (renyiExtMeasure N).real B :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
      have hmem := le_csSup (bddAbove_renyiExtPsiMixing hN hn1)
        ⟨k, A, B, hA_past, hB_fut, hA_pos, hB_pos, rfl⟩
      rw [← renyiExtPsiMixing_def] at hmem
      have hprod_pos : 0 < (renyiExtMeasure N).real A * (renyiExtMeasure N).real B :=
        mul_pos hA_pos hB_pos
      rw [div_sub_one hprod_pos.ne', abs_div, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos] at hmem
      simpa only [mul_assoc, n] using hmem

/-- `Corollary \ref{cor.4.3}`: the positive-index extended sequence
`k ↦ renyiExtDigit N (k + 1)` satisfies `ProbabilityTheory.IsPsiMixing` under $\overline{\rho}_N$
with rate `renyiExtPsiMixing N`. -/
theorem isPsiMixing_renyiExtDigit {N : ℕ} (hN : 2 ≤ N) :
    ProbabilityTheory.IsPsiMixing (fun k : ℕ ↦ renyiExtDigit N ((k : ℤ) + 1))
      (renyiExtMeasure N) (renyiExtPsiMixing N) := by
  simpa only [add_comm (1 : ℤ)] using isPsiMixing_renyiExtDigit_shift hN 1

/-! ### 2. Decay to Zero and Quantitative Formulas (`Corollary \ref{cor.4.3}`) -/

theorem renyiPsiMixing_renyiMeasure_nonneg {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) :
    0 ≤ renyiPsiMixing N (renyiMeasure N) n := by
  rw [renyiPsiMixing_renyiMeasure_eq hN hn]
  exact renyiFutureError_nonneg hN hn

theorem renyiPsiMixing_renyiCondMeasure_nonneg {N n : ℕ} (hN : 2 ≤ N) (hn : 1 ≤ n) (t : I) :
    0 ≤ renyiPsiMixing N (renyiCondMeasure N t) n := by
  have := isProbabilityMeasure_renyiCondMeasure hN t
  rw [renyiPsiMixing_def]
  exact (abs_nonneg _).trans (le_csSup (bddAbove_renyiPsiMixing_cond hN hn t)
    ⟨1, Set.univ, Set.univ, le_rfl, MeasurableSet.univ, MeasurableSet.univ,
      by simp [probReal_univ], by simp [probReal_univ], rfl⟩)

/-- Exponential decay $\varepsilon_{N, n} \to 0$ as $n \to \infty$ (`Corollary \ref{cor.4.3}`). -/
theorem tendsto_renyiFutureError {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun n : ℕ ↦ renyiFutureError N n) atTop (𝓝 0) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  let C : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
    (1 / ((N : ℝ) - 1))
  have hc_ge : 0 ≤ renyiUniformContractionRate N := (renyiUniformContractionRate_pos hN).le
  have hc_lt : |renyiUniformContractionRate N| < 1 := by
    rw [abs_of_nonneg hc_ge]; exact renyiUniformContractionRate_lt_one hN
  have hpow : Tendsto (fun n : ℕ ↦ (renyiUniformContractionRate N) ^ (n - 2)) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc_lt).comp (tendsto_sub_atTop_nat 2)
  have hupper : Tendsto (fun n : ℕ ↦ C * (renyiUniformContractionRate N) ^ (n - 2))
      atTop (𝓝 0) := by
    simpa using hpow.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact renyiFutureError_nonneg hN (by omega)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hle := renyiFutureError_le hN hn
    simpa only [C, mul_assoc] using hle

/-- `Corollary \ref{cor.4.3}`: $\psi_{\rho_N}(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_renyiPsiMixing_renyiMeasure {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun n : ℕ ↦ renyiPsiMixing N (renyiMeasure N) n) atTop (𝓝 0) :=
  (tendsto_renyiFutureError hN).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (renyiPsiMixing_renyiMeasure_eq hN hn).symm)

/-- `Corollary \ref{cor.4.3}`: $\psi_{\rho^t_N}(n) \to 0$ as $n \to \infty$ for every $t \in I$. -/
theorem tendsto_renyiPsiMixing_renyiCondMeasure {N : ℕ} (hN : 2 ≤ N) (t : I) :
    Tendsto (fun n : ℕ ↦ renyiPsiMixing N (renyiCondMeasure N t) n) atTop (𝓝 0) := by
  have hnum : Tendsto (fun n : ℕ ↦ renyiFutureError N n + renyiFutureError N (n + 1))
      atTop (𝓝 (0 + 0)) :=
    (tendsto_renyiFutureError hN).add ((tendsto_renyiFutureError hN).comp (tendsto_add_atTop_nat 1))
  have hden : Tendsto (fun n : ℕ ↦ 1 - renyiFutureError N (n + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_renyiFutureError hN).comp (tendsto_add_atTop_nat 1))
  have hquot : Tendsto (fun n : ℕ ↦ (renyiFutureError N n + renyiFutureError N (n + 1)) /
      (1 - renyiFutureError N (n + 1))) atTop (𝓝 ((0 + 0) / (1 - 0))) :=
    hnum.div hden (by norm_num)
  rw [zero_add, sub_zero, zero_div] at hquot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact renyiPsiMixing_renyiCondMeasure_nonneg hN hn t
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact renyiPsiMixing_renyiCondMeasure_le hN hn t

/-- `Corollary \ref{cor.4.3}`: $\psi_{\overline{\rho}_N}(n) \to 0$ as $n \to \infty$. -/
theorem tendsto_renyiExtPsiMixing {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun n : ℕ ↦ renyiExtPsiMixing N n) atTop (𝓝 0) :=
  (tendsto_renyiFutureError hN).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (renyiExtPsiMixing_eq_renyiFutureError hN hn).symm)

/-- `Corollary \ref{cor.4.3}` (line 1157): for every $2 \le N$ and $t \in I$,
$\psi_{\rho^t_N}(1) \le \frac{\varepsilon_{N, 1} + \varepsilon_{N, 2}}{1 - \varepsilon_{N, 2}}$. -/
theorem renyiPsiMixing_renyiCondMeasure_one_le {N : ℕ} (hN : 2 ≤ N) (t : I) :
    renyiPsiMixing N (renyiCondMeasure N t) 1 ≤
      (renyiFutureError N 1 + renyiFutureError N 2) / (1 - renyiFutureError N 2) :=
  renyiPsiMixing_renyiCondMeasure_le hN le_rfl t

/-- `Corollary \ref{cor.4.3}` (line 1167): exact symbolic bound for $N = 2$ and $n = 1$,
$$\psi_{\rho^t_2}(1) \le \frac{(2 + \pi^2 / 6)\log 2 - 2}{2 - (\pi^2 / 6)\log 2}.$$ -/
theorem renyiPsiMixing_renyiCondMeasure_two_one_le (t : I) :
    renyiPsiMixing 2 (renyiCondMeasure 2 t) 1 ≤
      ((2 + Real.pi ^ 2 / 6) * Real.log 2 - 2) / (2 - Real.pi ^ 2 / 6 * Real.log 2) := by
  have h1 := renyiPsiMixing_renyiCondMeasure_one_le le_rfl t
  have he1 : renyiFutureError 2 1 = 2 * Real.log 2 - 1 := by
    rw [renyiFutureError_one_eq le_rfl]; norm_num
  have he2 : renyiFutureError 2 2 = Real.pi ^ 2 / 6 * Real.log 2 - 1 := renyiFutureError_two_two_eq
  rw [he1, he2] at h1
  refine h1.trans_eq ?_
  ring

/-- Universal exponential upper bound on $\psi_{\rho^t_N}(n)$ valid for every $2 \le N$,
$2 \le n$, and $t \in I$ (using $1 - \varepsilon_{N, n + 1} \ge 1 - \varepsilon_{N, 2} > 0$ so the
denominator remains strictly positive even for $N = 2$ and $2 \le n \le 5$). -/
theorem renyiPsiMixing_renyiCondMeasure_le_universal {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (t : I) :
    renyiPsiMixing N (renyiCondMeasure N t) n ≤
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) /
        (1 - renyiFutureError N 2) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have h_num1 : renyiFutureError N n ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2)) :=
    renyiFutureError_le hN hn
  have h_num2 : renyiFutureError N (n + 1) ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) := by
    have h := renyiFutureError_le hN (by omega : 2 ≤ n + 1)
    rwa [show n + 1 - 2 = n - 1 by omega] at h
  have h_pow_id : (renyiUniformContractionRate N) ^ (n - 1) =
      (renyiUniformContractionRate N) ^ (n - 2) * renyiUniformContractionRate N := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have hden1_pos : 0 < 1 - renyiFutureError N (n + 1) :=
    sub_pos.2 (renyiFutureError_succ_lt_one hN (by omega))
  have hden2_pos : 0 < 1 - renyiFutureError N 2 :=
    sub_pos.2 (renyiFutureError_two_lt_one hN)
  have hstep1 := renyiPsiMixing_renyiCondMeasure_le hN (by omega : 1 ≤ n) t
  have hnum_le : renyiFutureError N n + renyiFutureError N (n + 1) ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
        (1 + renyiUniformContractionRate N) := by
    have hsum : Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2)) +
        Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) =
        Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N) := by
      rw [h_pow_id]; ring
    linarith
  have hden_le : 1 - renyiFutureError N 2 ≤ 1 - renyiFutureError N (n + 1) :=
    sub_le_sub_left (renyiFutureError_antitone hN (by norm_num) (by omega)) 1
  have hnum_nn : 0 ≤ renyiFutureError N n + renyiFutureError N (n + 1) :=
    add_nonneg (renyiFutureError_nonneg hN (by omega)) (renyiFutureError_nonneg hN (by omega))
  refine hstep1.trans ?_
  calc
    (renyiFutureError N n + renyiFutureError N (n + 1)) / (1 - renyiFutureError N (n + 1))
      ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) / (1 - renyiFutureError N (n + 1)) :=
        div_le_div_of_nonneg_right hnum_le hden1_pos.le
    _ ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) / (1 - renyiFutureError N 2) :=
        div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hden2_pos hden_le

/-- `Corollary \ref{cor.4.3}` (line 1161): exponential upper bound on $\psi_{\rho^t_N}(n)$ with
the `Corollary \ref{cor.4.3}` denominator, valid for all $3 \le N$, $2 \le n$ (and for $N = 2$,
$6 \le n$, where $\log 2 \cdot K_2 \tilde{c}_2^{n - 1} < 1$):
$$\psi_{\rho^t_N}(n) \le \frac{\log(N / (N - 1)) K_N \frac{1}{N - 1} \tilde{c}_N^{n - 2}
(1 + \tilde{c}_N)}{1 - \log(N / (N - 1)) K_N \frac{1}{N - 1} \tilde{c}_N^{n - 1}}.$$ -/
theorem renyiPsiMixing_renyiCondMeasure_le_of_two_le {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n)
    (hreg : 3 ≤ N ∨ 6 ≤ n) (t : I) :
    renyiPsiMixing N (renyiCondMeasure N t) n ≤
      (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) /
        (1 - Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) / ((N : ℝ) - 1)) :=
    Real.log_pos ((one_lt_div hN1_pos).2 (by linarith))
  have hc_pos : 0 < renyiUniformContractionRate N := renyiUniformContractionRate_pos hN
  have h_num1 : renyiFutureError N n ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2)) :=
    renyiFutureError_le hN hn
  have h_num2 : renyiFutureError N (n + 1) ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) := by
    have h := renyiFutureError_le hN (by omega : 2 ≤ n + 1)
    rwa [show n + 1 - 2 = n - 1 by omega] at h
  let M : ℝ := Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
    ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1))
  have h_pow_id : (renyiUniformContractionRate N) ^ (n - 1) =
      (renyiUniformContractionRate N) ^ (n - 2) * renyiUniformContractionRate N := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have hKN_pos : 0 < renyiKernelVariationSup N := by
    by_contra hle; push Not at hle
    have h1 := renyiFutureError_one_le_const hN
    have hpos := renyiFutureError_one_eq hN
    have hlog_ge : 1 / (N : ℝ) < Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
      have hne : (N : ℝ) / ((N : ℝ) - 1) ≠ 1 := by
        rw [ne_eq, div_eq_one_iff_eq hN1_pos.ne']; linarith
      have hlt : 1 - ((N : ℝ) / ((N : ℝ) - 1))⁻¹ < Real.log ((N : ℝ) / ((N : ℝ) - 1)) := by
        have := Real.log_lt_sub_one_of_pos (x := ((N : ℝ) / ((N : ℝ) - 1))⁻¹)
          (inv_pos.2 (div_pos (by linarith) hN1_pos))
          (fun heq ↦ hne (inv_eq_one.1 heq))
        rw [Real.log_inv] at this
        linarith
      have hid : 1 - ((N : ℝ) / ((N : ℝ) - 1))⁻¹ = 1 / (N : ℝ) := by field_simp; ring
      linarith
    have he_pos : 0 < renyiFutureError N 1 := by
      rw [hpos, sub_pos]; exact (div_lt_iff₀' (by linarith : (0 : ℝ) < N)).1 hlog_ge |>.trans_eq
        (by field_simp)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hlog_pos.le hle]
  have hM_lt_one : M < 1 := by
    rcases eq_or_lt_of_le hN with rfl | hN3
    · have hn6 : 6 ≤ n := by omega
      have hsq2 : 1.4142 < Real.sqrt 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hc2 : renyiUniformContractionRate 2 < 68 / 100 := by
        rw [renyiUniformContractionRate_def, renyiKernelSup_def]
        norm_num; linarith
      have hpow2 : (renyiUniformContractionRate 2) ^ (n - 1) ≤ (68 / 100 : ℝ) ^ 5 := by
        have h1 : (renyiUniformContractionRate 2) ^ (n - 1) ≤ (renyiUniformContractionRate 2) ^ 5 :=
          pow_le_pow_of_le_one (renyiUniformContractionRate_pos le_rfl).le
            (renyiUniformContractionRate_lt_one le_rfl).le (by omega)
        exact h1.trans (pow_le_pow_left₀ (renyiUniformContractionRate_pos le_rfl).le hc2.le 5)
      have hl2 : Real.log ((2 : ℝ) / ((2 : ℝ) - 1)) < 0.7 := by
        norm_num; exact Real.log_two_lt_d9.trans (by norm_num)
      dsimp [M]
      rw [renyiKernelVariationSup_two]
      have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
      rw [h1, one_mul]
      have hprod_le : Real.log ((2 : ℝ) / ((2 : ℝ) - 1)) * (151 / 20 : ℝ) *
          (renyiUniformContractionRate 2) ^ (n - 1) ≤ 0.7 * (151 / 20) * (68 / 100) ^ 5 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hl2.le (by norm_num)) hpow2
          (pow_nonneg (renyiUniformContractionRate_pos le_rfl).le _) (by norm_num)
      linarith
    · have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      have hlog_le3 : Real.log ((N : ℝ) / ((N : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
        have h1 := Real.log_le_sub_one_of_pos
          (x := (N : ℝ) / ((N : ℝ) - 1)) (div_pos (by linarith) hN1_pos)
        have h2 : (N : ℝ) / ((N : ℝ) - 1) - 1 = 1 / ((N : ℝ) - 1) := by field_simp; ring
        linarith
      have hKN_le : renyiKernelVariationSup N ≤ 6 := by
        rw [renyiKernelVariationSup_def, ← sub_nonneg]
        have hq_pos : 0 < ((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2 := by positivity
        let DEN : ℝ := 2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2)
        have hid : 6 - ((N : ℝ) + (N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2 -
            ((N : ℝ) - 1) * (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) +
              (2 * (N : ℝ) + 1) / (2 * (N : ℝ)))) =
            (278 + 936 * ((N : ℝ) - 3) + 1040 * ((N : ℝ) - 3) ^ 2 + 529 * ((N : ℝ) - 3) ^ 3 +
              128 * ((N : ℝ) - 3) ^ 4 + 12 * ((N : ℝ) - 3) ^ 5) / DEN := by
          have hD : DEN ≠ 0 := by dsimp [DEN]; positivity
          have hc1 : ((N : ℝ) ^ 3 / ((N : ℝ) - 1) ^ 2) * ((N : ℝ) - 1) ^ 2 = (N : ℝ) ^ 3 :=
            div_mul_cancel₀ _ (pow_ne_zero 2 hN1_pos.ne')
          have hc2 : (((2 * (N : ℝ) - 1) * (N : ℝ)) / (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2)) *
              (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) = (2 * (N : ℝ) - 1) * (N : ℝ) :=
            div_mul_cancel₀ _ hq_pos.ne'
          have hc3 : ((2 * (N : ℝ) + 1) / (2 * (N : ℝ))) * (2 * (N : ℝ)) = 2 * (N : ℝ) + 1 :=
            div_mul_cancel₀ _ (by positivity)
          rw [eq_div_iff hD]
          dsimp [DEN]
          linear_combination -2 * (N : ℝ) * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * hc1 +
            ((N : ℝ) - 1) * 2 * (N : ℝ) * ((N : ℝ) - 1) ^ 2 * hc2 +
            ((N : ℝ) - 1) * ((N : ℝ) - 1) ^ 2 * (((N : ℝ) - 1) ^ 2 + (N : ℝ) ^ 2) * hc3
        rw [hid]
        have hd0 : 0 ≤ (N : ℝ) - 3 := sub_nonneg.2 hN3R
        refine div_nonneg (by positivity) (by dsimp [DEN]; positivity)
      have hinv_le : 1 / ((N : ℝ) - 1) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hlogKN_lt : Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N ≤ 3 := by
        calc
          Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N
            ≤ (1 / ((N : ℝ) - 1)) * 6 := mul_le_mul hlog_le3 hKN_le hKN_pos.le (by positivity)
          _ ≤ (1 / 2) * 6 := mul_le_mul_of_nonneg_right hinv_le (by norm_num)
          _ = 3 := by norm_num
      have hβ_lt : renyiKernelSup N < 1 / 6 := by
        rw [renyiKernelSup_def]
        have hsq : 2 * (N : ℝ) - 7 / 6 < 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by
          have hpos : 0 ≤ 2 * (N : ℝ) - 7 / 6 := by linarith
          rw [← Real.sqrt_sq hpos]
          have h4 : 2 * Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) =
              Real.sqrt (4 * ((N : ℝ) * ((N : ℝ) - 1))) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          rw [h4, Real.sqrt_lt_sqrt_iff (sq_nonneg _)]
          nlinarith
        linarith
      have hc_ub : renyiUniformContractionRate N < 1 / 2 := by
        rw [renyiUniformContractionRate_def]
        have hinv_N : 1 / (N : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hN3R
        linarith
      have hpow_le : (renyiUniformContractionRate N) ^ (n - 1) ≤ (1 / 2 : ℝ) := by
        have h1 : (renyiUniformContractionRate N) ^ (n - 1) ≤ (renyiUniformContractionRate N) ^ 1 :=
          pow_le_pow_of_le_one hc_pos.le (renyiUniformContractionRate_lt_one hN).le (by omega)
        rw [pow_one] at h1
        linarith
      dsimp [M]
      have h1 : (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1) ≤
          (1 / 2) * (1 / 2) :=
        mul_le_mul hinv_le hpow_le (pow_nonneg hc_pos.le _) (by norm_num)
      have hmul := mul_le_mul hlogKN_lt h1 (mul_nonneg (by positivity) (pow_nonneg hc_pos.le _))
        (by norm_num)
      linarith
  have hden1_pos : 0 < 1 - renyiFutureError N (n + 1) :=
    sub_pos.2 (renyiFutureError_succ_lt_one hN (by omega))
  have hden2_pos : 0 < 1 - M := sub_pos.2 hM_lt_one
  have hstep1 := renyiPsiMixing_renyiCondMeasure_le hN (by omega : 1 ≤ n) t
  have hnum_le : renyiFutureError N n + renyiFutureError N (n + 1) ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
        (1 + renyiUniformContractionRate N) := by
    have hsum : Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2)) +
        Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) =
        Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N) := by
      rw [h_pow_id]; ring
    linarith
  have hden_le : 1 - M ≤ 1 - renyiFutureError N (n + 1) := by dsimp [M]; linarith
  have hnum_nn : 0 ≤ renyiFutureError N n + renyiFutureError N (n + 1) :=
    add_nonneg (renyiFutureError_nonneg hN (by omega)) (renyiFutureError_nonneg hN (by omega))
  refine hstep1.trans ?_
  calc
    (renyiFutureError N n + renyiFutureError N (n + 1)) / (1 - renyiFutureError N (n + 1))
      ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) / (1 - renyiFutureError N (n + 1)) :=
        div_le_div_of_nonneg_right hnum_le hden1_pos.le
    _ ≤ (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) / (1 - M) :=
        div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hden2_pos hden_le
    _ = (Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
          (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2) *
          (1 + renyiUniformContractionRate N)) /
          (1 - Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
            (1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 1)) := by
        dsimp [M]; ring_nf

/-- `Corollary \ref{cor.4.3}` (line 1169): $\psi_{\rho_N}(1) = N \log(N / (N - 1)) - 1$. -/
theorem renyiPsiMixing_renyiMeasure_one_eq {N : ℕ} (hN : 2 ≤ N) :
    renyiPsiMixing N (renyiMeasure N) 1 = (N : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1 := by
  rw [renyiPsiMixing_renyiMeasure_eq hN le_rfl, renyiFutureError_one_eq hN]

/-- `Corollary \ref{cor.4.3}` (lines 1171–1181): exact Hurwitz-zeta formula for
$\psi_{\rho_N}(2)$. -/
theorem renyiPsiMixing_renyiMeasure_two_eq {N : ℕ} (hN : 2 ≤ N) :
    renyiPsiMixing N (renyiMeasure N) 2 =
      max
        (|(1 + ((N : ℝ) - 1) ^ 2 * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
            Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|)
        (|(1 + (N : ℝ) ^ 2 * (∑' i : ℕ, if N + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) -
              (N : ℝ) * (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0)) *
            Real.log ((N : ℝ) / ((N : ℝ) - 1)) - 1|) := by
  rw [renyiPsiMixing_renyiMeasure_eq hN (by norm_num), renyiFutureError_two_eq hN]

/-- `Corollary \ref{cor.4.3}` (line 1186): exponential upper bound for $n \ge 2$ under $\rho_N$,
$$\psi_{\rho_N}(n) \le \log\left(\frac{N}{N - 1}\right) K_N \frac{1}{N - 1} \tilde{c}_N^{n - 2}.$$
-/
theorem renyiPsiMixing_renyiMeasure_le {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) :
    renyiPsiMixing N (renyiMeasure N) n ≤
      Real.log ((N : ℝ) / ((N : ℝ) - 1)) * renyiKernelVariationSup N *
        ((1 / ((N : ℝ) - 1)) * (renyiUniformContractionRate N) ^ (n - 2)) := by
  rw [renyiPsiMixing_renyiMeasure_eq hN (by omega)]
  exact renyiFutureError_le hN hn

/-- `Corollary \ref{cor.4.3}` (line 1191): $\psi_{\rho_2}(1) = 2 \log 2 - 1$. -/
theorem renyiPsiMixing_renyiMeasure_two_one_eq :
    renyiPsiMixing 2 (renyiMeasure 2) 1 = 2 * Real.log 2 - 1 := by
  rw [renyiPsiMixing_renyiMeasure_one_eq le_rfl]; norm_num

/-- `Corollary \ref{cor.4.3}` (line 1191): $\psi_{\rho_2}(2) = \frac{\pi^2}{6} \log 2 - 1$. -/
theorem renyiPsiMixing_renyiMeasure_two_two_eq :
    renyiPsiMixing 2 (renyiMeasure 2) 2 = Real.pi ^ 2 / 6 * Real.log 2 - 1 := by
  rw [renyiPsiMixing_renyiMeasure_eq le_rfl (by norm_num), renyiFutureError_two_two_eq]

end Papers.arxiv_2309_12649
end
