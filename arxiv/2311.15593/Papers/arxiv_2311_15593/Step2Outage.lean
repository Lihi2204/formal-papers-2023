module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Teng, Wannian An, Chen Dong, Xiaoqi
   Qin, Xiaodong Xu, "Performance Analysis of MDMA-Based Cooperative MRC Networks with Relays in
   Dissimilar Rayleigh Fading Channels", arXiv:2311.15593 (v1),
   https://arxiv.org/abs/2311.15593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2311_15593.CascadedRelayCDF

/-!
# Step-2 MRC Conditional Outage Probability and Discrete Convolution Limit

Formalizes the causal discrete convolution `conv(A, B)`, the uniform-grid discretization
`p_{γ_{overall1}}`, `p_{γ_{S1D}}`, and `p_{γ_{combined1}}` of Section III of Teng, An, Dong, Qin,
and Xu, *Performance Analysis of MDMA-Based Cooperative MRC Networks with Relays in Dissimilar
Rayleigh Fading Channels* (`arXiv:2311.15593v1`), together with the exact analytical step-2
conditional MRC outage probabilities `OP_{pIS1s2}` and `OP_{pIIS2s2}`, their product-measure
probabilistic equivalence, and Riemann-Stieltjes convergence of the discrete-convolution
approximation as the grid granularity `N → ∞`.

## Main declarations

- `Papers.arxiv_2311_15593.discreteConv`, `Papers.arxiv_2311_15593.discreteConv_comm`, and
  `Papers.arxiv_2311_15593.sum_range_discreteConv_eq_triangular`: Causal discrete convolution on
  `ℕ`, commutativity, and triangular sum factorization.
- `Papers.arxiv_2311_15593.relaySumBinProb`, `Papers.arxiv_2311_15593.directCondBinProb`,
  `Papers.arxiv_2311_15593.combinedBinProb`, and
  `Papers.arxiv_2311_15593.outageStep2S1Approx`: Uniform-grid discretization of the cascaded relay
  sum CDF and conditional direct-link SNR distribution.
- `Papers.arxiv_2311_15593.CooperativeRelayNetwork.outageStep2S1` and
  `Papers.arxiv_2311_15593.CooperativeRelayNetwork.outageStep2S2`: Exact analytical Phase I and
  Phase II step-2 conditional MRC outage probabilities.
- `Papers.arxiv_2311_15593.tendsto_outageStep2S1Approx`: Convergence of the discrete-convolution
  approximation `outageStep2S1Approx P N` to `P.outageStep2S1` as `N → ∞`.
- `Papers.arxiv_2311_15593.condOutageStep2_eq_outageStep2S1`: Equivalence between the conditional
  step-2 outage probability `ℙ(γ_{S1D} + ∑_{R_i ∈ C} γ_{R_i D} < Γ_th | γ_{S1D} < Γ_th, C ≠ ∅)`
  and `P.outageStep2S1`.

## Source correspondence

- `conference_101719.tex`: Table I (`conv(A, B)`), Section III
  (Eqs. 13, 23–27).

## Formalization Notes

- In Eqs. (25)–(26) (`conference_101719.tex`, lines 253 and 259),
  `p_{γ_{combined1}} = conv(p_{γ_{overall1}}, p_{γ_{S1D}})` is summed over `j = 1, ..., N`. With
  1-based indexing `A(i) = B(i) = 0` for `i ≤ 0`, Table I's convolution formula gives
  `(A * B)(1) = 0`, shifting all bin indices by `+1` and losing the `(i = 1, j - i = 1)` bin mass.
  Formalizing zero-indexed bins `k ∈ {0, ..., N - 1}` restores exact convergence to `OP_{pIS1s2}`
  (`tendsto_outageStep2S1Approx`); see `literalOneBasedConv_eq_zero_at_one` and
  `README.md#formalization-notes`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators Interval

namespace Papers.arxiv_2311_15593

public section

noncomputable section

/-- Causal discrete convolution `(f * g)(k) = ∑_{i=0}^{k} f(i) * g(k - i)` on `ℕ`. -/
def discreteConv (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

lemma discreteConv_def (f g : ℕ → ℝ) (k : ℕ) :
    discreteConv f g k = ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := (rfl)

/-- Commutativity of causal discrete convolution on `ℕ`. -/
theorem discreteConv_comm (f g : ℕ → ℝ) (k : ℕ) :
    discreteConv f g k = discreteConv g f k := by
  rw [discreteConv_def, discreteConv_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : k + 1 - 1 - i = k - i := rfl
  rw [h1, Nat.sub_sub_self hik, mul_comm]

/-- Triangular summation identity for causal discrete convolution:
`∑_{k < N} (f * g)(k) = ∑_{i < N} f(i) * ∑_{j < N - i} g(j)`. -/
theorem sum_range_discreteConv_eq_triangular (f g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, discreteConv f g k =
      ∑ i ∈ Finset.range N, f i * ∑ j ∈ Finset.range (N - i), g j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, discreteConv_def, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : N + 1 - N = 1 := by omega
    rw [h0, Finset.sum_range_one, Nat.sub_self, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < N := Finset.mem_range.mp hi
    have h_sub : N + 1 - i = (N - i) + 1 := by omega
    rw [h_sub, Finset.sum_range_succ, mul_add]

/-- Discretized probability mass `p_{γ_{overall1}}(k + 1)` of the cascaded relay sum on the `k`-th
uniform subinterval `[(k / N) Γ_th, ((k + 1) / N) Γ_th)`. -/
def relaySumBinProb {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) : ℝ :=
  cascadedSumCDF P.relayFailProbS1 P.rateRD (((k + 1 : ℝ) / N) * P.snrThreshold) -
    cascadedSumCDF P.relayFailProbS1 P.rateRD (((k : ℝ) / N) * P.snrThreshold)

lemma relaySumBinProb_def {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) :
    relaySumBinProb P N k =
      cascadedSumCDF P.relayFailProbS1 P.rateRD (((k + 1 : ℝ) / N) * P.snrThreshold) -
        cascadedSumCDF P.relayFailProbS1 P.rateRD (((k : ℝ) / N) * P.snrThreshold) := (rfl)

/-- Discretized conditional probability mass `p_{γ_{S1D}}(k + 1)` of the direct-link SNR on
`[(k / N) Γ_th, ((k + 1) / N) Γ_th)` given `γ_{S1D} < Γ_th`. -/
def directCondBinProb {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) : ℝ :=
  (Real.exp (-(P.rateS1D * ((k : ℝ) / N) * P.snrThreshold)) -
      Real.exp (-(P.rateS1D * ((k + 1 : ℝ) / N) * P.snrThreshold))) /
    P.outageStep1S1

lemma directCondBinProb_def {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) :
    directCondBinProb P N k =
      (Real.exp (-(P.rateS1D * ((k : ℝ) / N) * P.snrThreshold)) -
          Real.exp (-(P.rateS1D * ((k + 1 : ℝ) / N) * P.snrThreshold))) /
        P.outageStep1S1 := (rfl)

/-- Discretized convolution mass `p_{γ_{combined1}}(k)` of the combined MRC SNR. -/
def combinedBinProb {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) : ℝ :=
  discreteConv (relaySumBinProb P N) (directCondBinProb P N) k

lemma combinedBinProb_def {m : ℕ} (P : CooperativeRelayNetwork m) (N k : ℕ) :
    combinedBinProb P N k =
      discreteConv (relaySumBinProb P N) (directCondBinProb P N) k := (rfl)

/-- Discrete-convolution approximation to the Phase I step-2 conditional outage probability
`OP_{pIS1s2}` at grid granularity `N`. -/
def outageStep2S1Approx {m : ℕ} (P : CooperativeRelayNetwork m) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, combinedBinProb P N k) /
    (1 - ∏ i : Fin m, P.relayFailProbS1 i)

lemma outageStep2S1Approx_def {m : ℕ} (P : CooperativeRelayNetwork m) (N : ℕ) :
    outageStep2S1Approx P N =
      (∑ k ∈ Finset.range N, combinedBinProb P N k) /
        (1 - ∏ i : Fin m, P.relayFailProbS1 i) := (rfl)

/-- Discrete-convolution approximation to the Phase II source-2 step-2 conditional outage
probability `OP_{pIIS2s2}` at grid granularity `N`. -/
def outageStep2S2Approx {m : ℕ} (P : CooperativeRelayNetwork m) (N : ℕ) : ℝ :=
  outageStep2S1Approx P.swapSources N

lemma outageStep2S2Approx_def {m : ℕ} (P : CooperativeRelayNetwork m) (N : ℕ) :
    outageStep2S2Approx P N = outageStep2S1Approx P.swapSources N := (rfl)

/-- Telescoping partial sum of `directCondBinProb` over `0 .. M - 1`. -/
lemma sum_range_directCondBinProb {m : ℕ} (P : CooperativeRelayNetwork m) (N M : ℕ) :
    ∑ j ∈ Finset.range M, directCondBinProb P N j =
      (1 - Real.exp (-(P.rateS1D * ((M : ℝ) / N) * P.snrThreshold))) / P.outageStep1S1 := by
  induction M with
  | zero => simp [directCondBinProb_def]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, directCondBinProb_def, ← add_div]
    congr 1
    push_cast
    ring

/-- The conditional direct-link bin probabilities sum to `1` over `0 .. N - 1` for `0 < N`. -/
theorem sum_directCondBinProb_eq_one {m : ℕ} (P : CooperativeRelayNetwork m) {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, directCondBinProb P N k = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sum_range_directCondBinProb, div_self hN_ne, mul_one,
    ← CooperativeRelayNetwork.outageStep1S1_def]
  exact div_self P.outageStep1S1_mem_Ioo.1.ne'

/-- Telescoping sum of `relaySumBinProb` over `0 .. N - 1` equals `F_{sum}(Γ_th)` for `0 < N`. -/
theorem sum_relaySumBinProb_eq {m : ℕ} (P : CooperativeRelayNetwork m) {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ Finset.range N, relaySumBinProb P N i =
      cascadedSumCDF P.relayFailProbS1 P.rateRD P.snrThreshold := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_tel : ∀ M : ℕ, ∑ i ∈ Finset.range M, relaySumBinProb P N i =
      cascadedSumCDF P.relayFailProbS1 P.rateRD (((M : ℝ) / N) * P.snrThreshold) := by
    intro M
    induction M with
    | zero => simp [relaySumBinProb_def]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, relaySumBinProb_def]
      push_cast
      ring
  rw [h_tel N, div_self hN_ne, one_mul]

/-- Exact triangular expansion of the discrete convolution sum over `0 .. N - 1`. -/
theorem sum_range_combinedBinProb_eq {m : ℕ} (P : CooperativeRelayNetwork m) (N : ℕ) :
    ∑ k ∈ Finset.range N, combinedBinProb P N k =
      ∑ i ∈ Finset.range N, relaySumBinProb P N i *
        ((1 - Real.exp (-(P.rateS1D * (((N - i : ℕ) : ℝ) / N) * P.snrThreshold))) /
          P.outageStep1S1) := by
  simp_rw [combinedBinProb_def]
  rw [sum_range_discreteConv_eq_triangular]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_range_directCondBinProb]

namespace CooperativeRelayNetwork

variable {m : ℕ} (P : CooperativeRelayNetwork m)

/-- Analytical Phase I step-2 conditional MRC outage probability
`OP_{pIS1s2} = ℙ(γ_{S1D} + ∑_{R_i ∈ C} γ_{R_i D} < Γ_th | γ_{S1D} < Γ_th, C ≠ ∅)`. -/
def outageStep2S1 : ℝ :=
  (∫ x in Set.Ioc 0 P.snrThreshold,
    P.rateS1D * Real.exp (-(P.rateS1D * x)) *
      cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x)) /
    (P.outageStep1S1 * (1 - ∏ i : Fin m, P.relayFailProbS1 i))

lemma outageStep2S1_def :
    P.outageStep2S1 =
      (∫ x in Set.Ioc 0 P.snrThreshold,
        P.rateS1D * Real.exp (-(P.rateS1D * x)) *
          cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x)) /
        (P.outageStep1S1 * (1 - ∏ i : Fin m, P.relayFailProbS1 i)) := (rfl)

/-- Analytical Phase II source-2 step-2 conditional MRC outage probability `OP_{pIIS2s2}`. -/
def outageStep2S2 : ℝ :=
  P.swapSources.outageStep2S1

lemma outageStep2S2_def : P.outageStep2S2 = P.swapSources.outageStep2S1 := (rfl)

/-- Helper lemma: for `0 < m`, `1 - ∏ i : Fin m, P.relayFailProbS1 i` is strictly positive. -/
lemma one_sub_prod_relayFailProbS1_pos (hm : 0 < m) :
    0 < 1 - ∏ i : Fin m, P.relayFailProbS1 i := by
  classical
  let i₀ : Fin m := ⟨0, hm⟩
  have h_split : (∏ i : Fin m, P.relayFailProbS1 i) =
      P.relayFailProbS1 i₀ * ∏ i ∈ Finset.univ.erase i₀, P.relayFailProbS1 i :=
    (Finset.mul_prod_erase Finset.univ P.relayFailProbS1 (Finset.mem_univ i₀)).symm
  have h_rest_le : ∏ i ∈ Finset.univ.erase i₀, P.relayFailProbS1 i ≤ 1 := by
    have h_aux : ∀ s : Finset (Fin m), ∏ i ∈ s, P.relayFailProbS1 i ≤ 1 := by
      refine Finset.cons_induction (by simp) fun a s _ ih ↦ ?_
      rw [Finset.prod_cons]
      exact (mul_le_of_le_one_right (P.relayFailProbS1_mem_Ioo a).1.le ih).trans
        (P.relayFailProbS1_mem_Ioo a).2.le
    exact h_aux _
  have h_lt : P.relayFailProbS1 i₀ * ∏ i ∈ Finset.univ.erase i₀, P.relayFailProbS1 i < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (P.relayFailProbS1_mem_Ioo i₀).1.le h_rest_le)
      (P.relayFailProbS1_mem_Ioo i₀).2
  linarith

end CooperativeRelayNetwork

/-- Helper lemma: grid point `((i : ℝ) / N) * Γ_th` lies in `[0, Γ_th]` for `i ≤ N` and `0 < N`. -/
private lemma gridPoint_mem_Icc {m : ℕ} (P : CooperativeRelayNetwork m) {N i : ℕ}
    (hN : 0 < N) (hi : i ≤ N) :
    ((i : ℝ) / N) * P.snrThreshold ∈ Set.Icc (0 : ℝ) P.snrThreshold := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hi_le : (i : ℝ) ≤ N := Nat.cast_le.mpr hi
  refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg i) hN_pos.le) P.snrThreshold_pos.le, ?_⟩
  exact mul_le_of_le_one_left P.snrThreshold_pos.le ((div_le_one hN_pos).mpr hi_le)

/-- Helper lemma: Abel summation-by-parts for the discrete convolution numerator when `0 < N`. -/
private lemma discreteConv_numerator_abel {m : ℕ} (P : CooperativeRelayNetwork m)
    {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N, combinedBinProb P N k =
      (∑ i ∈ Finset.range N,
        cascadedSumCDF P.relayFailProbS1 P.rateRD (((i + 1 : ℝ) / N) * P.snrThreshold) *
          (Real.exp (-(P.rateS1D * (P.snrThreshold - ((i + 1 : ℝ) / N) * P.snrThreshold))) -
            Real.exp (-(P.rateS1D * (P.snrThreshold - ((i : ℝ) / N) * P.snrThreshold))))) /
        P.outageStep1S1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sum_range_combinedBinProb_eq]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  let F : ℕ → ℝ := fun i ↦
    cascadedSumCDF P.relayFailProbS1 P.rateRD (((i : ℝ) / N) * P.snrThreshold)
  let G : ℕ → ℝ := fun i ↦
    1 - Real.exp (-(P.rateS1D * (P.snrThreshold - ((i : ℝ) / N) * P.snrThreshold)))
  have hF0 : F 0 = 0 := by simp [F]
  have hGN : G N = 0 := by
    simp [G, div_self hN_ne]
  calc ∑ i ∈ Finset.range N,
        relaySumBinProb P N i *
          (1 - Real.exp (-(P.rateS1D * (N - i : ℕ) / N * P.snrThreshold)))
      = ∑ i ∈ Finset.range N, (F (i + 1) - F i) * G i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ N := le_of_lt (Finset.mem_range.mp hi)
          have hF_eq : relaySumBinProb P N i = F (i + 1) - F i := by
            simp [relaySumBinProb_def, F]
          rw [hF_eq]
          congr 1
          simp only [G]
          congr 2
          rw [Nat.cast_sub hi_le]
          field_simp [hN_ne]
    _ = ∑ i ∈ Finset.range N, F (i + 1) * (G i - G (i + 1)) := by
          have h_split1 :
              (∑ i ∈ Finset.range N, (F (i + 1) - F i) * G i) =
              (∑ i ∈ Finset.range N, F (i + 1) * G i) - ∑ i ∈ Finset.range N, F i * G i := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
          have h_split2 :
              (∑ i ∈ Finset.range N, F (i + 1) * (G i - G (i + 1))) =
              (∑ i ∈ Finset.range N, F (i + 1) * G i) -
                ∑ i ∈ Finset.range N, F (i + 1) * G (i + 1) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          rw [h_split1, h_split2]
          congr 1
          have h_shift : ∀ M : ℕ,
              (∑ i ∈ Finset.range M, F (i + 1) * G (i + 1)) + F 0 * G 0 =
              (∑ i ∈ Finset.range M, F i * G i) + F M * G M := by
            intro M
            induction M with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              linarith
          have h_shiftN := h_shift N
          rw [hF0, hGN, zero_mul, mul_zero, add_zero, add_zero] at h_shiftN
          exact h_shiftN.symm
    _ = ∑ i ∈ Finset.range N,
          cascadedSumCDF P.relayFailProbS1 P.rateRD (((i + 1 : ℝ) / N) * P.snrThreshold) *
            (Real.exp (-(P.rateS1D * (P.snrThreshold - ((i + 1 : ℝ) / N) * P.snrThreshold))) -
              Real.exp (-(P.rateS1D * (P.snrThreshold - ((i : ℝ) / N) * P.snrThreshold)))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [F, G]
          push_cast
          ring

/-- Helper lemma: integral representation of each exponential difference in the Abel sum. -/
private lemma exp_diff_eq_intervalIntegral {m : ℕ} (P : CooperativeRelayNetwork m) (a b : ℝ) :
    Real.exp (-(P.rateS1D * (P.snrThreshold - b))) -
        Real.exp (-(P.rateS1D * (P.snrThreshold - a))) =
      ∫ u in a..b, P.rateS1D * Real.exp (-(P.rateS1D * (P.snrThreshold - u))) := by
  have h_deriv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ Real.exp (-(P.rateS1D * (P.snrThreshold - t))))
        (P.rateS1D * Real.exp (-(P.rateS1D * (P.snrThreshold - u)))) u := by
    intro u _
    have h1 : HasDerivAt (fun t ↦ -(P.rateS1D * (P.snrThreshold - t))) P.rateS1D u := by
      have h0 : HasDerivAt (fun t ↦ P.snrThreshold - t) (-1) u := (hasDerivAt_id u).const_sub _
      simpa using (h0.const_mul (-P.rateS1D))
    simpa [mul_comm] using h1.exp
  have h_int : IntervalIntegrable
      (fun u ↦ P.rateS1D * Real.exp (-(P.rateS1D * (P.snrThreshold - u)))) volume a b := by
    exact (Continuous.intervalIntegrable (by fun_prop) a b)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int).symm

/-- Helper lemma: splitting `∫ u in 0..((M : ℝ) / N) * Γ_th` across `M` uniform subintervals. -/
private lemma intervalIntegral_split_grid {m : ℕ} (P : CooperativeRelayNetwork m) (N M : ℕ)
    (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ u in (0 : ℝ)..(((M : ℝ) / N) * P.snrThreshold), g u) =
      ∑ i ∈ Finset.range M,
        ∫ u in (((i : ℝ) / N) * P.snrThreshold)..(((i + 1 : ℝ) / N) * P.snrThreshold), g u := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h_eq : (((M + 1 : ℕ) : ℝ) / N) * P.snrThreshold = ((M + 1 : ℝ) / N) * P.snrThreshold := by
      push_cast
      rfl
    rw [h_eq]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm

/-- Convergence of the discrete-convolution step-2 outage approximation `outageStep2S1Approx P N`
to the exact analytical integral `P.outageStep2S1` as the grid granularity `N → ∞`. -/
theorem tendsto_outageStep2S1Approx {m : ℕ} (P : CooperativeRelayNetwork m) (hm : 0 < m) :
    Tendsto (outageStep2S1Approx P) atTop (nhds P.outageStep2S1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let F : ℝ → ℝ := cascadedSumCDF P.relayFailProbS1 P.rateRD
  let r : ℝ := P.rateS1D
  let Γ : ℝ := P.snrThreshold
  let D : ℝ := P.outageStep1S1
  let Q : ℝ := 1 - ∏ i : Fin m, P.relayFailProbS1 i
  have hD_pos : 0 < D := P.outageStep1S1_mem_Ioo.1
  have hQ_pos : 0 < Q := P.one_sub_prod_relayFailProbS1_pos hm
  have hF_cont : Continuous F := continuous_cascadedSumCDF _ _
  have hF_ucont : UniformContinuousOn F (Set.Icc 0 Γ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn
  have hε'_pos : 0 < ε * Q / 2 := by positivity
  rcases Metric.uniformContinuousOn_iff.mp hF_ucont (ε * Q / 2) hε'_pos with
    ⟨δ, hδ_pos, hδ⟩
  rcases exists_nat_gt (Γ / δ) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun N hN_ge ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN_ge)
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_real_pos.ne'
  have h_step_lt : Γ / N < δ := by
    have hN₀_lt : Γ / δ < N := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hN_ge))
    exact (div_lt_iff₀ hN_real_pos).mpr
      ((div_lt_iff₀ hδ_pos).mp hN₀_lt |> fun h ↦ by linarith [mul_comm δ (N : ℝ)])
  have h_int_refl :
      (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) =
      ∫ u in (0 : ℝ)..Γ, F u * (r * Real.exp (-(r * (Γ - u)))) := by
    rw [← intervalIntegral.integral_of_le P.snrThreshold_pos.le]
    have h_sub := intervalIntegral.integral_comp_sub_left (a := 0) (b := Γ)
      (fun x ↦ r * Real.exp (-(r * x)) * F (Γ - x)) Γ
    simp only [sub_zero, sub_self, sub_sub_cancel] at h_sub
    rw [← h_sub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have h_grid_split :
      (∫ u in (0 : ℝ)..Γ, F u * (r * Real.exp (-(r * (Γ - u))))) =
      ∑ i ∈ Finset.range N,
        ∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
          F u * (r * Real.exp (-(r * (Γ - u)))) := by
    have h_split := intervalIntegral_split_grid P N N
      (fun u ↦ F u * (r * Real.exp (-(r * (Γ - u)))))
      (hF_cont.mul (continuous_const.mul (by fun_prop)))
    rw [div_self hN_ne, one_mul] at h_split
    exact h_split
  have h_num_diff :
      (∑ k ∈ Finset.range N, combinedBinProb P N k) -
        (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / D =
      (∑ i ∈ Finset.range N,
        ∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
          (F (((i + 1 : ℝ) / N) * Γ) - F u) * (r * Real.exp (-(r * (Γ - u))))) / D := by
    rw [discreteConv_numerator_abel P hN_pos, h_int_refl, h_grid_split, ← sub_div]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let a : ℝ := ((i : ℝ) / N) * Γ
    let b : ℝ := ((i + 1 : ℝ) / N) * Γ
    have h_cont_left : Continuous (fun u ↦ F b * (r * Real.exp (-(r * (Γ - u))))) :=
      continuous_const.mul (continuous_const.mul (by fun_prop))
    have h_cont_right : Continuous (fun u ↦ F u * (r * Real.exp (-(r * (Γ - u))))) :=
      hF_cont.mul (continuous_const.mul (by fun_prop))
    rw [exp_diff_eq_intervalIntegral P a b, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (h_cont_left.intervalIntegrable a b)
        (h_cont_right.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  have h_bound_num :
      |∑ i ∈ Finset.range N,
        ∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
          (F (((i + 1 : ℝ) / N) * Γ) - F u) * (r * Real.exp (-(r * (Γ - u))))| ≤
      (ε * Q / 2) * D := by
    calc |∑ i ∈ Finset.range N,
          ∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
            (F (((i + 1 : ℝ) / N) * Γ) - F u) * (r * Real.exp (-(r * (Γ - u))))|
        ≤ ∑ i ∈ Finset.range N,
          |∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
            (F (((i + 1 : ℝ) / N) * Γ) - F u) * (r * Real.exp (-(r * (Γ - u))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N,
          (ε * Q / 2) *
            (Real.exp (-(r * (Γ - ((i + 1 : ℝ) / N) * Γ))) -
              Real.exp (-(r * (Γ - ((i : ℝ) / N) * Γ)))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < N := Finset.mem_range.mp hi
          let a : ℝ := ((i : ℝ) / N) * Γ
          let b : ℝ := ((i + 1 : ℝ) / N) * Γ
          have hab : a ≤ b := by
            dsimp [a, b]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hN_real_pos.le) P.snrThreshold_pos.le
          have ha_mem : a ∈ Set.Icc 0 Γ := gridPoint_mem_Icc P hN_pos (le_of_lt hi_lt)
          have hb_mem : b ∈ Set.Icc 0 Γ := by
            have h := gridPoint_mem_Icc P hN_pos (Nat.succ_le_of_lt hi_lt)
            simpa [b] using h
          rw [exp_diff_eq_intervalIntegral P a b, ← intervalIntegral.integral_const_mul,
            ← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hab
            (ae_of_all _ fun u hu ↦ ?_)
            (Continuous.intervalIntegrable (by fun_prop) a b)
          have hu_mem : u ∈ Set.Icc 0 Γ := ⟨ha_mem.1.trans hu.1.le, hu.2.trans hb_mem.2⟩
          have h_dist : dist b u < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
            have h_ba : b - a = Γ / N := by
              dsimp [a, b]
              ring
            linarith [hu.1]
          have hF_diff : |F b - F u| ≤ ε * Q / 2 := by
            rw [← Real.dist_eq]
            exact (hδ b hb_mem u hu_mem h_dist).le
          have h_kern_nonneg : 0 ≤ r * Real.exp (-(r * (Γ - u))) :=
            mul_nonneg P.rateS1D_pos.le (Real.exp_pos _).le
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h_kern_nonneg]
          exact mul_le_mul_of_nonneg_right hF_diff h_kern_nonneg
      _ = (ε * Q / 2) * D := by
          rw [← Finset.mul_sum]
          congr 1
          have h_tel : ∀ M : ℕ,
              (∑ i ∈ Finset.range M,
                (Real.exp (-(r * (Γ - ((i + 1 : ℝ) / N) * Γ))) -
                  Real.exp (-(r * (Γ - ((i : ℝ) / N) * Γ))))) =
              Real.exp (-(r * (Γ - ((M : ℝ) / N) * Γ))) - Real.exp (-(r * Γ)) := by
            intro M
            induction M with
            | zero => simp
            | succ M ih =>
              rw [Finset.sum_range_succ, ih]
              push_cast
              ring
          rw [h_tel N, div_self hN_ne, one_mul, sub_self, mul_zero, neg_zero, Real.exp_zero]
          exact (CooperativeRelayNetwork.outageStep1S1_def P).symm
  rw [Real.dist_eq, outageStep2S1Approx_def, CooperativeRelayNetwork.outageStep2S1_def]
  change |((∑ k ∈ Finset.range N, combinedBinProb P N k) / Q) -
    ((∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / (D * Q))| < ε
  have h_rewrite :
      (∑ k ∈ Finset.range N, combinedBinProb P N k) / Q -
        (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / (D * Q) =
      ((∑ k ∈ Finset.range N, combinedBinProb P N k) -
        (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / D) / Q := by
    rw [sub_div, div_div]
  rw [h_rewrite, h_num_diff, abs_div, abs_div, abs_of_pos hD_pos, abs_of_pos hQ_pos]
  calc |∑ i ∈ Finset.range N,
        ∫ u in (((i : ℝ) / N) * Γ)..(((i + 1 : ℝ) / N) * Γ),
          (F (((i + 1 : ℝ) / N) * Γ) - F u) * (r * Real.exp (-(r * (Γ - u))))| / D / Q
      ≤ ((ε * Q / 2) * D) / D / Q := by gcongr
    _ = ε / 2 := by
        rw [mul_div_cancel_right₀ _ hD_pos.ne', div_right_comm,
          mul_div_cancel_right₀ _ hQ_pos.ne']
    _ < ε := half_lt_self hε

/-- Strict `(0, 1)` bounds for the analytical step-2 conditional outage probability
`P.outageStep2S1` when `0 < m` and relay-to-destination rates are pairwise distinct. -/
theorem outageStep2S1_mem_Ioo {m : ℕ} (P : CooperativeRelayNetwork m) (hm : 0 < m)
    (hinj : Function.Injective P.rateRD) :
    P.outageStep2S1 ∈ Set.Ioo (0 : ℝ) 1 := by
  let F : ℝ → ℝ := cascadedSumCDF P.relayFailProbS1 P.rateRD
  let r : ℝ := P.rateS1D
  let Γ : ℝ := P.snrThreshold
  let D : ℝ := P.outageStep1S1
  let Q : ℝ := 1 - ∏ i : Fin m, P.relayFailProbS1 i
  have hD_pos : 0 < D := P.outageStep1S1_mem_Ioo.1
  have hQ_pos : 0 < Q := P.one_sub_prod_relayFailProbS1_pos hm
  have hDQ_pos : 0 < D * Q := mul_pos hD_pos hQ_pos
  have hF_cont : Continuous F := continuous_cascadedSumCDF _ _
  have hA_mem : ∀ i, P.relayFailProbS1 i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Set.Ioo_subset_Icc_self (P.relayFailProbS1_mem_Ioo i)
  have hF_nonneg : ∀ x ∈ Set.Ioc 0 Γ, 0 ≤ F (Γ - x) := fun x hx ↦
    cascadedSumCDF_nonneg hA_mem P.rateRD_pos hinj (Γ - x) (sub_nonneg.mpr hx.2)
  have hF_lt_Q : ∀ x ∈ Set.Ioc 0 Γ, F (Γ - x) < Q := by
    intro x hx
    dsimp only [F]
    rw [cascadedSumCDF_eq_sum_hypoexponential _ _ P.rateRD_pos hinj (sub_nonneg.mpr hx.2)]
    have h_sum_weights :
        (∑ S ∈ Finset.univ.powerset.erase ∅,
          (∏ j ∈ S, (1 - P.relayFailProbS1 j)) * (∏ k ∈ Finset.univ \ S, P.relayFailProbS1 k)) =
        Q := by
      have h_all :
          (∑ S ∈ Finset.univ.powerset,
            (∏ j ∈ S, (1 - P.relayFailProbS1 j)) * (∏ k ∈ Finset.univ \ S, P.relayFailProbS1 k)) =
          ∏ i : Fin m, ((1 - P.relayFailProbS1 i) + P.relayFailProbS1 i) :=
        (Finset.prod_add (fun i ↦ 1 - P.relayFailProbS1 i) P.relayFailProbS1 Finset.univ).symm
      simp only [sub_add_cancel, Finset.prod_const_one] at h_all
      have h_empty : ∅ ∈ (Finset.univ : Finset (Fin m)).powerset :=
        Finset.mem_powerset.mpr (Finset.empty_subset _)
      rw [← Finset.add_sum_erase _ _ h_empty] at h_all
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at h_all
      linarith
    rw [← h_sum_weights]
    refine Finset.sum_lt_sum ?_ ?_
    · intro S _
      have h_w_nonneg :
          0 ≤ (∏ j ∈ S, (1 - P.relayFailProbS1 j)) * (∏ k ∈ Finset.univ \ S, P.relayFailProbS1 k) :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hA_mem j).2)
          (Finset.prod_nonneg fun k _ ↦ (hA_mem k).1)
      exact mul_le_of_le_one_right h_w_nonneg (cdf_le_one _ _)
    · let S₀ : Finset (Fin m) := {⟨0, hm⟩}
      have hS₀ : S₀ ∈ Finset.univ.powerset.erase ∅ := by
        simp [S₀]
      refine ⟨S₀, hS₀, ?_⟩
      have h_w_pos :
          0 < (∏ j ∈ S₀, (1 - P.relayFailProbS1 j)) *
            (∏ k ∈ Finset.univ \ S₀, P.relayFailProbS1 k) :=
        mul_pos (Finset.prod_pos fun j _ ↦ sub_pos.mpr (P.relayFailProbS1_mem_Ioo j).2)
          (Finset.prod_pos fun k _ ↦ (P.relayFailProbS1_mem_Ioo k).1)
      refine mul_lt_of_lt_one_right h_w_pos ?_
      let y₀ : S₀ := ⟨⟨0, hm⟩, Finset.mem_singleton_self _⟩
      have _ : Nonempty S₀ := ⟨y₀⟩
      let rS₀ : S₀ → ℝ := fun y ↦ P.rateRD y.1
      have hrS₀_pos : ∀ y : S₀, 0 < rS₀ y := fun y ↦ P.rateRD_pos y.1
      have hrS₀_inj : Function.Injective rS₀ := fun y z hyz ↦ Subtype.ext (hinj hyz)
      rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hrS₀_pos hrS₀_inj
        (sub_nonneg.mpr hx.2)]
      have h_univ_S₀ : (Finset.univ : Finset S₀) = {y₀} := by
        ext z
        rcases z with ⟨z_val, hz⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        exact Finset.mem_singleton.mp hz
      have h_singleton_sum :
          (∑ i : S₀, Real.exp (-(rS₀ i * (Γ - x))) *
            ∏ j ∈ Finset.univ.erase i, rS₀ j / (rS₀ j - rS₀ i)) =
          Real.exp (-(P.rateRD ⟨0, hm⟩ * (Γ - x))) := by
        rw [h_univ_S₀, Finset.sum_singleton]
        have h_er : ({y₀} : Finset S₀).erase y₀ = ∅ := Finset.erase_singleton y₀
        rw [h_er, Finset.prod_empty, mul_one]
      rw [h_singleton_sum, sub_lt_self_iff]
      exact Real.exp_pos _
  have h_kern_int : IntegrableOn (fun x ↦ r * Real.exp (-(r * x))) (Set.Ioc 0 Γ) :=
    (exp_neg_integrableOn_Ioc P.rateS1D_pos).const_mul r
  have h_kern_val : (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x))) = D := by
    rw [← intervalIntegral.integral_of_le P.snrThreshold_pos.le]
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a ↦ -Real.exp (-(r * a)))
      (f' := fun a ↦ r * Real.exp (-(r * a)))
      (a := 0) (b := Γ)
      (fun u _ ↦ hasDerivAt_neg_exp_mul_exp)
      (Continuous.intervalIntegrable (by fun_prop) 0 Γ)
    rw [h_ftc]
    simp only [mul_zero, neg_zero, Real.exp_zero, sub_neg_eq_add]
    have h_def : D = 1 - Real.exp (-(r * Γ)) := CooperativeRelayNetwork.outageStep1S1_def P
    linarith
  have h_prod_cont : Continuous (fun x ↦ r * Real.exp (-(r * x)) * F (Γ - x)) :=
    (continuous_const.mul (by fun_prop)).mul (hF_cont.comp (continuous_const.sub continuous_id))
  have h_prod_int : IntegrableOn (fun x ↦ r * Real.exp (-(r * x)) * F (Γ - x)) (Set.Ioc 0 Γ) :=
    h_prod_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [CooperativeRelayNetwork.outageStep2S1_def, Set.mem_Ioo]
  change 0 < (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / (D * Q) ∧
    (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x)) / (D * Q) < 1
  refine ⟨div_pos ?_ hDQ_pos, (div_lt_one hDQ_pos).mpr ?_⟩
  · have h_pos_on : ∀ x ∈ Set.Ioo 0 Γ, 0 < r * Real.exp (-(r * x)) * F (Γ - x) := by
      intro x hx
      refine mul_pos (mul_pos P.rateS1D_pos (Real.exp_pos _)) ?_
      have h_sub_pos : 0 < Γ - x := sub_pos.mpr hx.2
      dsimp only [F]
      rw [cascadedSumCDF_eq_sum_hypoexponential _ _ P.rateRD_pos hinj h_sub_pos.le]
      let S₀ : Finset (Fin m) := {⟨0, hm⟩}
      have hS₀ : S₀ ∈ Finset.univ.powerset.erase ∅ := by simp [S₀]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun S _ ↦ mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hA_mem j).2)
          (Finset.prod_nonneg fun k _ ↦ (hA_mem k).1)) (cdf_nonneg _ _)) hS₀)
      have h_w_pos :
          0 < (∏ j ∈ S₀, (1 - P.relayFailProbS1 j)) *
            (∏ k ∈ Finset.univ \ S₀, P.relayFailProbS1 k) :=
        mul_pos (Finset.prod_pos fun j _ ↦ sub_pos.mpr (P.relayFailProbS1_mem_Ioo j).2)
          (Finset.prod_pos fun k _ ↦ (P.relayFailProbS1_mem_Ioo k).1)
      refine mul_pos h_w_pos ?_
      let y₀ : S₀ := ⟨⟨0, hm⟩, Finset.mem_singleton_self _⟩
      have _ : Nonempty S₀ := ⟨y₀⟩
      let rS₀ : S₀ → ℝ := fun y ↦ P.rateRD y.1
      have hrS₀_pos : ∀ y : S₀, 0 < rS₀ y := fun y ↦ P.rateRD_pos y.1
      have hrS₀_inj : Function.Injective rS₀ := fun y z hyz ↦ Subtype.ext (hinj hyz)
      rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hrS₀_pos hrS₀_inj
        h_sub_pos.le]
      have h_univ_S₀ : (Finset.univ : Finset S₀) = {y₀} := by
        ext z
        rcases z with ⟨z_val, hz⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, true_iff]
        exact Finset.mem_singleton.mp hz
      have h_singleton_sum :
          (∑ i : S₀, Real.exp (-(rS₀ i * (Γ - x))) *
            ∏ j ∈ Finset.univ.erase i, rS₀ j / (rS₀ j - rS₀ i)) =
          Real.exp (-(P.rateRD ⟨0, hm⟩ * (Γ - x))) := by
        rw [h_univ_S₀, Finset.sum_singleton]
        have h_er : ({y₀} : Finset S₀).erase y₀ = ∅ := Finset.erase_singleton y₀
        rw [h_er, Finset.prod_empty, mul_one]
      rw [h_singleton_sum, sub_pos]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (P.rateRD_pos ⟨0, hm⟩) h_sub_pos))
    rw [integral_Ioc_eq_integral_Ioo]
    refine (integral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun x hx ↦ (h_pos_on x hx).le
    · exact h_prod_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    · have h_supp : Function.support (fun x ↦ r * Real.exp (-(r * x)) * F (Γ - x)) ∩
          Set.Ioo 0 Γ = Set.Ioo 0 Γ := by
        ext x
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
        intro hx
        exact (h_pos_on x hx).ne'
      have h_supp_meas :
          MeasurableSet (Function.support fun x ↦ r * Real.exp (-(r * x)) * F (Γ - x)) :=
        h_prod_cont.measurable (measurableSet_singleton 0).compl
      rw [Measure.restrict_apply h_supp_meas, h_supp, Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr P.snrThreshold_pos
  · have h_diff_cont : Continuous (fun x ↦ r * Real.exp (-(r * x)) * (Q - F (Γ - x))) :=
      (continuous_const.mul (by fun_prop)).mul
        (continuous_const.sub (hF_cont.comp (continuous_const.sub continuous_id)))
    have h_diff_pos :
        0 < ∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * (Q - F (Γ - x)) := by
      have h_diff_int :
          IntegrableOn (fun x ↦ r * Real.exp (-(r * x)) * (Q - F (Γ - x))) (Set.Ioc 0 Γ) :=
        h_diff_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      refine (integral_pos_iff_support_of_nonneg_ae ?_ h_diff_int).mpr ?_
      · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact ae_of_all _ fun x hx ↦
          mul_nonneg (mul_nonneg P.rateS1D_pos.le (Real.exp_pos _).le)
            (sub_nonneg.mpr (hF_lt_Q x hx).le)
      · have h_supp : Function.support (fun x ↦ r * Real.exp (-(r * x)) * (Q - F (Γ - x))) ∩
            Set.Ioc 0 Γ = Set.Ioc 0 Γ := by
          ext x
          simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
          intro hx
          exact (mul_pos (mul_pos P.rateS1D_pos (Real.exp_pos _))
            (sub_pos.mpr (hF_lt_Q x hx))).ne'
        have h_supp_meas :
            MeasurableSet (Function.support fun x ↦ r * Real.exp (-(r * x)) * (Q - F (Γ - x))) :=
          h_diff_cont.measurable (measurableSet_singleton 0).compl
        rw [Measure.restrict_apply h_supp_meas, h_supp, Real.volume_Ioc, ENNReal.ofReal_pos]
        exact sub_pos.mpr P.snrThreshold_pos
    have h_int_sub :
        (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * (Q - F (Γ - x))) =
        (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * Q) -
          ∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * F (Γ - x) := by
      rw [← integral_sub (h_kern_int.mul_const Q) h_prod_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      ring
    have h_kern_Q : (∫ x in Set.Ioc 0 Γ, r * Real.exp (-(r * x)) * Q) = D * Q := by
      rw [integral_mul_const, h_kern_val]
    linarith

/-- Exact probabilistic equivalence of the Phase I step-2 conditional MRC outage probability:
when `γ_{S1D} ~ Exp(rateS1D)`, `γ_{SR,i} ~ Exp(rateS1R i)`, `γ_{RD,i} ~ Exp(rateRD i)` are
mutually independent with pairwise distinct `rateRD`, the conditional step-2 outage probability
equals `P.outageStep2S1`. -/
theorem condOutageStep2_eq_outageStep2S1 {Ω : Type*} [MeasurableSpace Ω] {Prob : Measure Ω}
    [IsProbabilityMeasure Prob] {m : ℕ} (P : CooperativeRelayNetwork m)
    {γS1D : Ω → ℝ} {γSR γRD : Fin m → Ω → ℝ}
    (hinj : Function.Injective P.rateRD)
    (hindep_S1D : IndepFun γS1D (fun ω ↦ (fun i ↦ γSR i ω, fun i ↦ γRD i ω)) Prob)
    (hindep_pair : IndepFun (fun ω i ↦ γSR i ω) (fun ω i ↦ γRD i ω) Prob)
    (hindep_SR : iIndepFun γSR Prob) (hindep_RD : iIndepFun γRD Prob)
    (hlawS1D : HasLaw γS1D (expMeasure P.rateS1D) Prob)
    (hlawSR : ∀ i, HasLaw (γSR i) (expMeasure (P.rateS1R i)) Prob)
    (hlawRD : ∀ i, HasLaw (γRD i) (expMeasure (P.rateRD i)) Prob) :
    Prob.real ({ω | γS1D ω + ∑ i ∈ decodingSet γSR P.snrThreshold ω, γRD i ω < P.snrThreshold} ∩
        {ω | γS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) /
      Prob.real ({ω | γS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) =
      P.outageStep2S1 := by
  classical
  let gS1D : Ω → ℝ := hlawS1D.aemeasurable.mk γS1D
  let gSR : Fin m → Ω → ℝ := fun i ↦ (hlawSR i).aemeasurable.mk (γSR i)
  let gRD : Fin m → Ω → ℝ := fun i ↦ (hlawRD i).aemeasurable.mk (γRD i)
  have hgS1D_meas : Measurable gS1D := hlawS1D.aemeasurable.measurable_mk
  have hgSR_meas : ∀ i, Measurable (gSR i) := fun i ↦ (hlawSR i).aemeasurable.measurable_mk
  have hgRD_meas : ∀ i, Measurable (gRD i) := fun i ↦ (hlawRD i).aemeasurable.measurable_mk
  have hgS1D_ae : γS1D =ᵐ[Prob] gS1D := hlawS1D.aemeasurable.ae_eq_mk
  have hgSR_ae : ∀ i, γSR i =ᵐ[Prob] gSR i := fun i ↦ (hlawSR i).aemeasurable.ae_eq_mk
  have hgRD_ae : ∀ i, γRD i =ᵐ[Prob] gRD i := fun i ↦ (hlawRD i).aemeasurable.ae_eq_mk
  have hgS1D_law : HasLaw gS1D (expMeasure P.rateS1D) Prob := hlawS1D.congr hgS1D_ae.symm
  have hgSR_law : ∀ i, HasLaw (gSR i) (expMeasure (P.rateS1R i)) Prob :=
    fun i ↦ (hlawSR i).congr (hgSR_ae i).symm
  have hgRD_law : ∀ i, HasLaw (gRD i) (expMeasure (P.rateRD i)) Prob :=
    fun i ↦ (hlawRD i).congr (hgRD_ae i).symm
  have hgSR_indep : iIndepFun gSR Prob := hindep_SR.congr hgSR_ae
  have hgRD_indep : iIndepFun gRD Prob := hindep_RD.congr hgRD_ae
  have hg_indep_pair : IndepFun (fun ω i ↦ gSR i ω) (fun ω i ↦ gRD i ω) Prob := by
    refine hindep_pair.congr ?_ ?_
    · filter_upwards [ae_all_iff.mpr hgSR_ae] with ω hω
      ext i
      exact hω i
    · filter_upwards [ae_all_iff.mpr hgRD_ae] with ω hω
      ext i
      exact hω i
  have hg_indep_S1D :
      IndepFun gS1D (fun ω ↦ (fun i ↦ gSR i ω, fun i ↦ gRD i ω)) Prob := by
    refine hindep_S1D.congr hgS1D_ae ?_
    filter_upwards [ae_all_iff.mpr hgSR_ae, ae_all_iff.mpr hgRD_ae] with ω h1 h2
    ext i <;> [exact h1 i; exact h2 i]
  have h_ae_num :
      ({ω | γS1D ω + ∑ i ∈ decodingSet γSR P.snrThreshold ω, γRD i ω < P.snrThreshold} ∩
          {ω | γS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) =ᵐ[Prob]
        ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
          {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) := by
    filter_upwards [hgS1D_ae, ae_all_iff.mpr hgSR_ae, ae_all_iff.mpr hgRD_ae] with ω h0 h1 h2
    have hC : decodingSet γSR P.snrThreshold ω = decodingSet gSR P.snrThreshold ω := by
      ext i
      simp [mem_decodingSet_iff, h1 i]
    simp [h0, hC, h2]
  have h_ae_den :
      ({ω | γS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) =ᵐ[Prob]
        ({ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) := by
    filter_upwards [hgS1D_ae, ae_all_iff.mpr hgSR_ae] with ω h0 h1
    have hC : decodingSet γSR P.snrThreshold ω = decodingSet gSR P.snrThreshold ω := by
      ext i
      simp [mem_decodingSet_iff, h1 i]
    simp [h0, hC]
  rw [measureReal_congr h_ae_num, measureReal_congr h_ae_den]
  let Γ : ℝ := P.snrThreshold
  let r : ℝ := P.rateS1D
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin m, cascadedSnr (gSR i) (gRD i) Γ ω
  let C : Ω → Finset (Fin m) := decodingSet gSR Γ
  have hC_meas : Measurable C := measurable_decodingSet hgSR_meas Γ
  have hY_meas : Measurable Y := by
    refine Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
    have h_eq : cascadedSnr (gSR i) (gRD i) Γ = fun ω ↦ if Γ ≤ gSR i ω then gRD i ω else 0 := by
      ext ω
      exact cascadedSnr_apply _ _ _ _
    rw [h_eq]
    exact Measurable.ite (measurableSet_le measurable_const (hgSR_meas i))
      (hgRD_meas i) measurable_const
  let Z : Ω → (Fin m → ℝ) × (Fin m → ℝ) := fun ω ↦ (fun i ↦ gSR i ω, fun i ↦ gRD i ω)
  have hZ_meas : Measurable Z :=
    (Measurable.of_eval hgSR_meas).prodMk (Measurable.of_eval hgRD_meas)
  let ν : Measure ((Fin m → ℝ) × (Fin m → ℝ)) := Prob.map Z
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure P.rateS1D_pos
  have h_prod_law : Prob.map (fun ω ↦ (gS1D ω, Z ω)) = (expMeasure r).prod ν := by
    rw [← hgS1D_law.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hgS1D_meas.aemeasurable hZ_meas.aemeasurable).mp
      hg_indep_S1D
  let C' : (Fin m → ℝ) × (Fin m → ℝ) → Finset (Fin m) :=
    fun z ↦ Finset.univ.filter fun i ↦ Γ ≤ z.1 i
  let Y' : (Fin m → ℝ) × (Fin m → ℝ) → ℝ :=
    fun z ↦ ∑ i : Fin m, if Γ ≤ z.1 i then z.2 i else 0
  have hC'_meas : Measurable C' := by
    refine measurable_to_countable fun z₀ ↦ ?_
    set S₀ : Finset (Fin m) := C' z₀
    have h_eq : C' ⁻¹' {S₀} =
        (⋂ i ∈ S₀, {z : (Fin m → ℝ) × (Fin m → ℝ) | Γ ≤ z.1 i}) ∩
          (⋂ i ∈ Finset.univ \ S₀, {z : (Fin m → ℝ) × (Fin m → ℝ) | ¬ Γ ≤ z.1 i}) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Set.mem_ofPred_eq, C']
      constructor
      · intro h
        exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi hle ↦ hi ((h i).mp hle)⟩
      · intro h i
        exact ⟨fun hle ↦ by_contra fun hi ↦ h.2 i hi hle, h.1 i⟩
    rw [h_eq]
    exact MeasurableSet.inter
      (Finset.measurableSet_biInter S₀ fun i _ ↦
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst))
      (Finset.measurableSet_biInter _ fun i _ ↦
        (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst)).compl)
  have hY'_meas : Measurable Y' :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦
      Measurable.ite
        (measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply i).comp measurable_snd) measurable_const
  let E : Set (ℝ × ((Fin m → ℝ) × (Fin m → ℝ))) :=
    {p | p.1 + Y' p.2 < Γ ∧ p.1 < Γ ∧ C' p.2 ≠ ∅}
  have hE_meas : MeasurableSet E := by
    have h_eq : E = ({p : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) | p.1 + Y' p.2 < Γ} ∩
        {p : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) | p.1 < Γ}) ∩
        (fun p : ℝ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦ C' p.2) ⁻¹' ({∅} : Set (Finset (Fin m)))ᶜ := by
      ext p
      simp [E, and_assoc]
    rw [h_eq]
    exact ((measurableSet_lt (measurable_fst.add (hY'_meas.comp measurable_snd))
      measurable_const).inter (measurableSet_lt measurable_fst measurable_const)).inter
      ((hC'_meas.comp measurable_snd) (measurableSet_singleton ∅).compl)
  have h_pre_E :
      (fun ω ↦ (gS1D ω, Z ω)) ⁻¹' E =
        {ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
          {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, E, Y', C', Z]
    have h_sum_eq : (∑ i : Fin m, if Γ ≤ gSR i ω then gRD i ω else 0) =
        ∑ i ∈ decodingSet gSR Γ ω, gRD i ω := by
      rw [← sum_cascadedSnr_eq_sum_decodingSet]
      exact Finset.sum_congr rfl fun i _ ↦ (cascadedSnr_apply _ _ _ _).symm
    have hC_eq : (Finset.univ.filter fun i ↦ Γ ≤ gSR i ω) = decodingSet gSR Γ ω := by
      ext i
      simp [mem_decodingSet_iff]
    rw [h_sum_eq, hC_eq]
    tauto
  have h_num_prod :
      Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
          {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) =
      ((expMeasure r).prod ν).real E := by
    have h_c :
        Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
            {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) =
        Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
            {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) := by
      refine measureReal_congr ?_
      filter_upwards [ae_all_iff.mpr hgSR_ae] with ω h1
      have hC : decodingSet γSR P.snrThreshold ω = decodingSet gSR P.snrThreshold ω := by
        ext i
        simp [mem_decodingSet_iff, h1 i]
      simp [hC]
    rw [h_c, ← h_pre_E, measureReal_def,
      ← Measure.map_apply (hgS1D_meas.prodMk hZ_meas) hE_meas, h_prod_law]
    rfl
  have h_slice : ∀ x ∈ Set.Ioo 0 Γ,
      (ν (Prod.mk x ⁻¹' E)).toReal = cascadedSumCDF P.relayFailProbS1 P.rateRD (Γ - x) := by
    intro x hx
    have h_pre_slice : Prod.mk x ⁻¹' E =
        {z : (Fin m → ℝ) × (Fin m → ℝ) | C' z ≠ ∅} ∩
          {z : (Fin m → ℝ) × (Fin m → ℝ) | Y' z < Γ - x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, E]
      constructor
      · rintro ⟨hlt, _, hne⟩
        exact ⟨hne, by linarith⟩
      · rintro ⟨hne, hlt⟩
        exact ⟨by linarith, hx.2, hne⟩
    rw [h_pre_slice]
    have h_slice_meas : MeasurableSet ({z : (Fin m → ℝ) × (Fin m → ℝ) | C' z ≠ ∅} ∩
        {z : (Fin m → ℝ) × (Fin m → ℝ) | Y' z < Γ - x}) :=
      (hC'_meas (measurableSet_singleton ∅).compl).inter
        (measurableSet_lt hY'_meas measurable_const)
    have h_z_pull :
        (ν ({z | C' z ≠ ∅} ∩ {z | Y' z < Γ - x})).toReal =
        Prob.real ({ω | C ω ≠ ∅} ∩ {ω | Y ω < Γ - x}) := by
      rw [measureReal_def]
      congr 1
      dsimp [ν]
      rw [Measure.map_apply hZ_meas h_slice_meas]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, C, Y, C', Y', Z]
      have hC_eq : (Finset.univ.filter fun i ↦ Γ ≤ gSR i ω) = decodingSet gSR Γ ω := by
        ext i
        simp [mem_decodingSet_iff]
      simp [hC_eq, cascadedSnr_apply]
    rw [h_z_pull]
    let γ : ℝ := Γ - x
    have hγ_pos : 0 < γ := sub_pos.mpr hx.2
    let S_seq : ℕ → Set Ω := fun n ↦
      {ω | C ω ≠ ∅} ∩ {ω | Y ω ≤ γ - (γ / (n + 2 : ℝ))}
    have h_union : {ω | C ω ≠ ∅} ∩ {ω | Y ω < γ} = ⋃ n : ℕ, S_seq n := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, S_seq]
      constructor
      · rintro ⟨hne, hlt⟩
        have h_diff_pos : 0 < γ - Y ω := sub_pos.mpr hlt
        rcases exists_nat_gt (γ / (γ - Y ω)) with ⟨n, hn⟩
        refine ⟨n, hne, ?_⟩
        have hn_pos : (0 : ℝ) < n + 2 := by positivity
        have h_lt_sub : γ / (n + 2 : ℝ) < γ - Y ω := by
          rw [div_lt_iff₀ hn_pos]
          have h1 : γ < (n : ℝ) * (γ - Y ω) := (div_lt_iff₀ h_diff_pos).mp hn
          nlinarith
        linarith
      · rintro ⟨n, hne, hle⟩
        refine ⟨hne, ?_⟩
        have h_pos_step : 0 < γ / (n + 2 : ℝ) := by positivity
        linarith
    have h_mono : Monotone S_seq := by
      intro a b hab ω hω
      refine ⟨hω.1, ?_⟩
      have ha_pos : (0 : ℝ) < a + 2 := by positivity
      have hab' : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by
        exact_mod_cast Nat.add_le_add_right hab 2
      have h_div_le : γ / ((b : ℝ) + 2) ≤ γ / ((a : ℝ) + 2) :=
        div_le_div_of_nonneg_left hγ_pos.le ha_pos hab'
      have h1 : Y ω ≤ γ - γ / ((a : ℝ) + 2) := hω.2
      change Y ω ≤ γ - γ / ((b : ℝ) + 2)
      linarith
    have h_tendsto_enn :
        Tendsto (fun n ↦ Prob (S_seq n)) atTop
          (nhds (Prob ({ω | C ω ≠ ∅} ∩ {ω | Y ω < γ}))) := by
      rw [h_union]
      exact tendsto_measure_iUnion_atTop h_mono
    have h_tendsto_prob :
        Tendsto (fun n ↦ Prob.real (S_seq n)) atTop
          (nhds (Prob.real ({ω | C ω ≠ ∅} ∩ {ω | Y ω < γ}))) :=
      (ENNReal.tendsto_toReal (measure_ne_top Prob _)).comp h_tendsto_enn
    have h_seq_val : ∀ n : ℕ,
        Prob.real (S_seq n) =
          cascadedSumCDF P.relayFailProbS1 P.rateRD (γ - γ / (n + 2 : ℝ)) := by
      intro n
      have h_sub_nonneg : 0 ≤ γ - γ / (n + 2 : ℝ) := by
        have h_le : γ / (n + 2 : ℝ) ≤ γ :=
          div_le_self hγ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have h_cdf := measureReal_nonempty_sum_cascadedSnr_le_eq P.rateS1R_pos P.rateRD_pos hinj
        P.snrThreshold_pos.le h_sub_nonneg hg_indep_pair hgSR_indep hgRD_indep hgSR_law hgRD_law
      have h_fn_eq : (fun i ↦ 1 - Real.exp (-(P.rateS1R i * P.snrThreshold))) =
          P.relayFailProbS1 := by
        ext i
        rw [← CooperativeRelayNetwork.relayFailProbS1_def]
      rw [h_fn_eq] at h_cdf
      exact h_cdf
    have h_tendsto_cdf :
        Tendsto (fun n : ℕ ↦ cascadedSumCDF P.relayFailProbS1 P.rateRD (γ - γ / (n + 2 : ℝ)))
          atTop (nhds (cascadedSumCDF P.relayFailProbS1 P.rateRD γ)) := by
      refine ((continuous_cascadedSumCDF P.relayFailProbS1 P.rateRD).tendsto γ).comp ?_
      have h_zero : Tendsto (fun n : ℕ ↦ γ / ((n : ℝ) + 2)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h_zero
    simp_rw [h_seq_val] at h_tendsto_prob
    exact tendsto_nhds_unique h_tendsto_prob h_tendsto_cdf
  have h_prod_eval :
      ((expMeasure r).prod ν).real E =
        ∫ x in Set.Ioc 0 Γ,
          P.rateS1D * Real.exp (-(P.rateS1D * x)) *
            cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x) := by
    rw [measureReal_def, Measure.prod_apply hE_meas]
    change (∫⁻ (x : ℝ), ν (Prod.mk x ⁻¹' E)
      ∂volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)).toReal = _
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_exponentialPDFReal r).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_ae_eq_ind :
        ((fun x ↦ ENNReal.ofReal (exponentialPDFReal r x)) * fun y ↦ ν (Prod.mk y ⁻¹' E)) =ᵐ[volume]
          (Set.Ioo 0 Γ).indicator fun x ↦
            ENNReal.ofReal (P.rateS1D * Real.exp (-(P.rateS1D * x)) *
              cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x)) := by
      have h_ne_zero : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [h_ne_zero] with x hx0
      simp only [Pi.mul_apply]
      change exponentialPDF r x * ν (Prod.mk x ⁻¹' E) = _
      by_cases hx : x ∈ Set.Ioo 0 Γ
      · rw [Set.indicator_of_mem hx, exponentialPDF_of_nonneg hx.1.le,
          ENNReal.ofReal_mul (mul_nonneg P.rateS1D_pos.le (Real.exp_pos _).le)]
        congr 1
        have h_fin : ν (Prod.mk x ⁻¹' E) ≠ ∞ := measure_ne_top _ _
        rw [← ENNReal.ofReal_toReal h_fin, h_slice x hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with hx_le | hx_ge
        · have hx_lt : x < 0 := lt_of_le_of_ne hx_le hx0
          rw [exponentialPDF_of_neg hx_lt, zero_mul]
        · have h_empty : Prod.mk x ⁻¹' E = ∅ := by
            ext z
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and, E]
            intro _ hlt
            linarith
          rw [h_empty, measure_empty, mul_zero]
    have h_cont_int : Continuous (fun x ↦ P.rateS1D * Real.exp (-(P.rateS1D * x)) *
        cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x)) :=
      (continuous_const.mul (by fun_prop)).mul
        ((continuous_cascadedSumCDF _ _).comp (continuous_const.sub continuous_id))
    rw [lintegral_congr_ae h_ae_eq_ind, lintegral_indicator measurableSet_Ioo,
      ← integral_eq_lintegral_of_nonneg_ae, integral_Ioc_eq_integral_Ioo]
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun x hx ↦ ?_
      have h_cdf_nonneg : 0 ≤ cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x) := by
        by_cases h_eq : P.snrThreshold - x = 0
        · simp [h_eq]
        · have h_x_mem : x ∈ Set.Ioo 0 Γ := hx
          rw [← h_slice x h_x_mem]
          exact ENNReal.toReal_nonneg
      exact mul_nonneg (mul_nonneg P.rateS1D_pos.le (Real.exp_pos _).le) h_cdf_nonneg
    · exact (h_cont_int.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).aestronglyMeasurable
  have h_denom_eq :
      Prob.real ({ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) =
        P.outageStep1S1 * (1 - ∏ i : Fin m, P.relayFailProbS1 i) := by
    have h_f_meas : Measurable (fun v : Fin m → ℝ ↦ Finset.univ.filter (fun i ↦ Γ ≤ v i)) := by
      let f : (Fin m → ℝ) → Finset (Fin m) := fun v ↦ Finset.univ.filter (fun i ↦ Γ ≤ v i)
      refine measurable_to_countable fun v₀ ↦ ?_
      set S₀ : Finset (Fin m) := f v₀
      have h_eq : f ⁻¹' {S₀} =
          (⋂ i ∈ S₀, {v : Fin m → ℝ | Γ ≤ v i}) ∩
            (⋂ i ∈ Finset.univ \ S₀, {v : Fin m → ℝ | ¬ Γ ≤ v i}) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
          Set.mem_ofPred_eq, f]
        constructor
        · intro h
          exact ⟨fun i hi ↦ (h i).mpr hi, fun i hi hle ↦ hi ((h i).mp hle)⟩
        · intro h i
          exact ⟨fun hle ↦ by_contra fun hi ↦ h.2 i hi hle, h.1 i⟩
      rw [h_eq]
      exact MeasurableSet.inter
        (Finset.measurableSet_biInter S₀ fun i _ ↦
          measurableSet_le measurable_const (measurable_pi_apply i))
        (Finset.measurableSet_biInter _ fun i _ ↦
          (measurableSet_le measurable_const (measurable_pi_apply i)).compl)
    have h_s1 : MeasurableSet[(borel ℝ).comap gS1D] {ω | gS1D ω < P.snrThreshold} :=
      ⟨Set.Iio P.snrThreshold, measurableSet_Iio, rfl⟩
    have h_s2 :
        MeasurableSet[(inferInstance : MeasurableSpace ((Fin m → ℝ) × (Fin m → ℝ))).comap
          (fun ω ↦ (fun i ↦ gSR i ω, fun i ↦ gRD i ω))]
          {ω | decodingSet gSR P.snrThreshold ω ≠ ∅} := by
      refine ⟨{z : (Fin m → ℝ) × (Fin m → ℝ) |
          Finset.univ.filter (fun i ↦ Γ ≤ z.1 i) ≠ ∅},
        (h_f_meas.comp measurable_fst) (measurableSet_singleton ∅).compl, ?_⟩
      ext ω
      simp [decodingSet_def, Γ]
    have h_m := hg_indep_S1D.meas_inter h_s1 h_s2
    simp only [measureReal_def, h_m, ENNReal.toReal_mul]
    rw [← measureReal_def, ← measureReal_def,
      outageProbStep1_eq P hgS1D_law,
      measureReal_decodingSet_nonempty_eq P.rateS1R_pos P.snrThreshold_pos.le hgSR_indep hgSR_law]
    simp_rw [← CooperativeRelayNetwork.relayFailProbS1_def]
  have h_num_eq :
      Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
          {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) =
        ∫ x in Set.Ioc 0 P.snrThreshold,
          P.rateS1D * Real.exp (-(P.rateS1D * x)) *
            cascadedSumCDF P.relayFailProbS1 P.rateRD (P.snrThreshold - x) := by
    have h_c :
        Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
            {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet gSR P.snrThreshold ω ≠ ∅}) =
        Prob.real ({ω | gS1D ω + ∑ i ∈ decodingSet gSR P.snrThreshold ω, gRD i ω < P.snrThreshold} ∩
            {ω | gS1D ω < P.snrThreshold} ∩ {ω | decodingSet γSR P.snrThreshold ω ≠ ∅}) := by
      refine measureReal_congr ?_
      filter_upwards [ae_all_iff.mpr hgSR_ae] with ω h1
      have hC : decodingSet γSR P.snrThreshold ω = decodingSet gSR P.snrThreshold ω := by
        ext i
        simp [mem_decodingSet_iff, h1 i]
      simp [hC]
    rw [h_c, h_num_prod, h_prod_eval]
  rw [h_num_eq, h_denom_eq, CooperativeRelayNetwork.outageStep2S1_def]

/-- Boundary-indexing counterexample for two-sided discrete convolution at index `1`: if two
1-indexed sequences `A, B : ℤ → ℝ` vanish on `(-∞, 0]`, then the Table I discrete convolution
`∑_{i ∈ Finset.Icc (-M) M} A i * B (1 - i)` vanishes identically at `j = 1`, dropping the
`(i = 1, j - i = 1)` bin mass. -/
theorem literalOneBasedConv_eq_zero_at_one (A B : ℤ → ℝ)
    (hA : ∀ i : ℤ, i ≤ 0 → A i = 0) (hB : ∀ i : ℤ, i ≤ 0 → B i = 0) (M : ℕ) :
    ∑ i ∈ Finset.Icc (-(M : ℤ)) M, A i * B (1 - i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ≤ 0
  · simp [hA i hi]
  · have h1i : 1 - i ≤ 0 := by omega
    simp [hB (1 - i) h1i]

end

end

end Papers.arxiv_2311_15593
