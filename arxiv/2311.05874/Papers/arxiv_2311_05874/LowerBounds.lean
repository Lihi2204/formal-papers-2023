module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.ModelAndRisk
public import Papers.arxiv_2311_05874.KernelSpectrum
public import Papers.arxiv_2311_05874.SecondMomentFormula
public import Papers.arxiv_2311_05874.AsymptoticCycleMoments

/-!
# Detection Lower Bounds for Unlabeled Database Testing (arXiv:2311.05874)

Formalization of the second-moment bridge and main impossibility theorems from Section 3
(`\label{th:LB}`, lines 234--273) and Sections 4.3--4.4 (lines 882--925) of
Vered Paslev and Wasim Huleihel, *Testing Dependency of Unlabeled Databases* (arXiv:2311.05874v1),
together with concrete correlated Bernoulli witnesses.

## Main declarations

- **Second-moment bridge**:
  `Papers.arxiv_2311_05874.integral_sq_rnDeriv_avgAlt_eq_permCycleMoment`.
- **Weak detection lower bound (Theorem 1)**:
  `Papers.arxiv_2311_05874.th_LB` (covers all asymptotic regimes unconditionally),
  `Papers.arxiv_2311_05874.th_LB_operatorTrace`.
- **Strong detection lower bounds (Theorem 2)**:
  - Part 1 (constant `d ≥ 1`, `n → ∞`): `Papers.arxiv_2311_05874.th_LB2_part1`,
    `Papers.arxiv_2311_05874.th_LB2_part1_operatorTrace`,
    `Papers.arxiv_2311_05874.th_LB2_part1_of_kernelSingVals_one_eq_zero`.
  - Part 2 (`n, d → ∞`, `d_k * spectralRatioSum ≤ 1 - ε`):
    `Papers.arxiv_2311_05874.th_LB2_part2`, `Papers.arxiv_2311_05874.th_LB2_part2_le`,
    `Papers.arxiv_2311_05874.th_LB2_part2_operatorTrace`.
  - Part 3 (constant `n₀`, `d_k * spectralRatioSum = O(1)`):
    `Papers.arxiv_2311_05874.th_LB2_part3`,
    `Papers.arxiv_2311_05874.th_LB2_part3_operatorTrace`,
    `Papers.arxiv_2311_05874.th_LB2_part3_tailSq`.
- **Concrete Bernoulli witnesses**:
  `Papers.arxiv_2311_05874.witness_th_LB2_part1_bernoulli`,
  `Papers.arxiv_2311_05874.witness_th_LB_symmetric_bernoulli`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Section 3 (`\label{th:LB}`, lines 234--245) & Section 4.3 (lines 882--891): `th_LB`,
  `th_LB_operatorTrace`.
- Section 3 (`\eqref{eqn:weakdetectlowerCond}`, lines 267--269): `th_LB_operatorTrace`,
  `th_LB2_part2_operatorTrace`, `th_LB2_part3_operatorTrace`.
- Section 3 (`\label{th:LB2}`, lines 247--273) & Section 4.4 (lines 893--924): `th_LB2_part1`,
  `th_LB2_part1_operatorTrace`, `th_LB2_part1_of_kernelSingVals_one_eq_zero`, `th_LB2_part2`,
  `th_LB2_part2_le`, `th_LB2_part3`, `th_LB2_part3_tailSq`.

## Formalization Notes

In Section 3 (line 268), the paper writes $\mathrm{trace}(\mathcal{L}^2(\mathbf{I} -
\mathcal{L}^2)^{-1})$ on the full space, where $\mathbf{I} - \mathcal{L}^2$ annihilates the
constant-one eigenfunction $\mathbf{1}$ ($\lambda_0 = 1$); the trace-form theorems
`th_LB_operatorTrace`, `th_LB2_part2_operatorTrace`, and `th_LB2_part3_operatorTrace` formulate
the resolvent on the invariant orthogonal complement `(ℝ ∙ constOneLp μ)ᗮ` via
`likelihoodOrthCLM`.
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Second-moment bridge -/

section Bridge

private lemma map_snd_eq_of_swap_fst {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : Measure (α × α)} (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ) :
    P.map Prod.snd = μ := by
  have hcomp : Prod.snd = (Prod.fst : α × α → α) ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_swap, hswap, hfst]

/-- Exact second-moment identity bridging the database likelihood ratio under `nullDbMeasure`
and the cycle-count expectation `permCycleMoment`:
$\mathbb{E}_{\mathcal{H}_0}[\mathsf{L}_n^2] = \mathbb{E}_{\sigma}[\prod_{k=1}^n g_k^{d N_k}]$. -/
theorem integral_sq_rnDeriv_avgAlt_eq_permCycleMoment {α : Type*} [MeasurableSpace α]
    (n d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ] {P : Measure (α × α)}
    [IsProbabilityMeasure P] (hPQ : P ≪ μ.prod μ) (hswap : P.map Prod.swap = P)
    (hfst : P.map Prod.fst = μ) (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) :
    ∫ z, ((avgAltDbMeasure n d P).rnDeriv (nullDbMeasure n d (μ.prod μ)) z).toReal ^ 2
        ∂(nullDbMeasure n d (μ.prod μ)) =
      permCycleMoment n d (kernelSingVals hmem) := by
  rw [integral_sq_rnDeriv_avgAlt_eq_perm_sum n d hPQ hswap hfst hmem, permCycleMoment_eq_avg]

end Bridge

/-! ### 2. Theorem 1: Weak detection lower bound -/

section TheoremOne

/-- **Theorem 1 (`\label{th:LB}`, Weak detection lower bound)**: if every non-trivial singular
value satisfies `kernelSingVals (hmem k) (i + 1) ^ 2 < 1` eventually and
`(d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) → 0`, then
`E_{H_0}[L_n^2] → 1`, `minimaxRisk → 1`, and weak detection is impossible. -/
theorem th_LB {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (n d : ℕ → ℕ)
    {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)]
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (htend : Tendsto (fun k ↦ (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦
        ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
          (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
          ∂(nullDbMeasure (n k) (d k) (Q k))) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) atTop (𝓝 1) ∧
      ¬ IsWeakDetectionAdmissible n d Q P := by
  have : ∀ k, IsProbabilityMeasure (Q k) := fun k ↦ hQ k ▸ inferInstance
  let lam_seq : ℕ → ℕ → ℝ := fun k ↦ kernelSingVals (hmem k)
  have h0 : ∀ᶠ k in atTop, lam_seq k 0 = 1 :=
    Eventually.of_forall fun k ↦ kernelSingVals_zero (hmem k)
  have hle : ∀ᶠ k in atTop, ∀ i : ℕ, |lam_seq k i| ≤ 1 := by
    filter_upwards [hPQ, hswap, hfst] with k hPQk hswapk hfstk i
    exact abs_kernelSingVals_le_one (hQ k ▸ hPQk) hfstk
      (map_snd_eq_of_swap_fst hswapk hfstk) (hmem k) i
  have hsum : ∀ᶠ k in atTop, Summable fun i : ℕ ↦ lam_seq k i ^ 2 :=
    Eventually.of_forall fun k ↦ summable_sq_kernelSingVals (hmem k)
  obtain ⟨ε, hε_lim, hε_le⟩ :=
    eventually_permCycleMoment_le_one_add_of_tendsto_zero n d h0 hle hlt hsum htend
  have hreg : ∀ᶠ k in atTop,
      avgAltDbMeasure (n k) (d k) (P k) ≪ nullDbMeasure (n k) (d k) (Q k) ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
          (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2)
        (nullDbMeasure (n k) (d k) (Q k)) := by
    filter_upwards [hPQ] with k hPQk
    have hPQ' : P k ≪ (μ k).prod (μ k) := hQ k ▸ hPQk
    refine ⟨?_, ?_⟩
    · rw [hQ k]
      exact avgAltDbMeasure_absolutelyContinuous (n k) (d k) hPQ'
    · rw [hQ k]
      exact integrable_sq_rnDeriv_avgAltDbMeasure (n k) (d k) hPQ' (hmem k)
  have hlo : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k)) := by
    filter_upwards [hreg] with k ⟨hac, hint⟩
    exact one_le_integral_sq_rnDeriv_avgAlt (n k) (d k) (Q k) (P k) hac hint
  have hhi : ∀ᶠ k in atTop,
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k)) ≤ 1 + ε k := by
    filter_upwards [hPQ, hswap, hfst, hε_le] with k hPQk hswapk hfstk hεk
    have heq := integral_sq_rnDeriv_avgAlt_eq_permCycleMoment (n k) (d k)
      (hQ k ▸ hPQk) hswapk hfstk (hmem k)
    rw [hQ k]; exact heq.le.trans hεk
  have hL2 : Tendsto (fun k ↦
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hε_lim) hlo hhi
  have hsub : Tendsto (fun k ↦
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k)) - 1) atTop (𝓝 0) := by
    simpa using hL2.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hbd : Tendsto (fun k ↦
      (1 / 2 : ℝ) * √(∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k)) - 1)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsub.sqrt
  have htv : Tendsto (fun k ↦
      probTvDist (nullDbMeasure (n k) (d k) (Q k)) (avgAltDbMeasure (n k) (d k) (P k)))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
      (Eventually.of_forall fun k ↦ probTvDist_nonneg _ _)
      (hreg.mono fun k ⟨hac, hint⟩ ↦
        probTvDist_le_half_sqrt_integral_sq_rnDeriv_sub_one (n k) (d k) (Q k) (P k) hac hint)
  exact ⟨hL2, tendsto_minimaxRisk_one_of_tendsto_probTvDist_zero htv,
    not_isWeakDetectionAdmissible_of_tendsto_integral_sq_rnDeriv_one hreg hL2⟩

/-- **Theorem 1, operator-resolvent trace form**: replaces `spectralRatioSum`
by the trace of
`(likelihoodOrthCLM (hmem k) ^ 2) ∘L Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)`
on `(ℝ ∙ constOneLp (μ k))ᗮ`. -/
theorem th_LB_operatorTrace {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (n d : ℕ → ℕ)
    {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)]
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (htend : Tendsto (fun k ↦ (d k : ℝ) *
      ((likelihoodOrthCLM (hmem k) ^ 2) ∘L
        Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)).operatorTrace) atTop (𝓝 0)) :
    Tendsto (fun k ↦
        ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
          (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
          ∂(nullDbMeasure (n k) (d k) (Q k))) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) atTop (𝓝 1) ∧
      ¬ IsWeakDetectionAdmissible n d Q P := by
  have htend_sum : Tendsto (fun k ↦ (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)))
      atTop (𝓝 0) := by
    refine htend.congr' ?_
    filter_upwards [hswap, hlt] with k hswapk hltk
    rw [spectralRatioSum_kernelSingVals_eq_operatorTrace_ringInverse hswapk (hmem k) hltk]
  exact th_LB n d hQ hPQ hswap hfst hmem hlt htend_sum

end TheoremOne

/-! ### 3. Theorem 2: Strong detection lower bounds -/

section TheoremTwo

/-- **Theorem 2, Part 1**: for fixed `1 ≤ d` and fixed `(μ, P)`, if `n → ∞`
and `(d : ℝ) < -Real.log (kernelSingVals hmem 1 ^ 2) /
Real.log (eigPowSum (kernelSingVals hmem) 1)`,
then `0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem th_LB2_part1 {α : Type*} [MeasurableSpace α] {n : ℕ → ℕ} {d : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {Q P : Measure (α × α)}
    [IsProbabilityMeasure P] (hd : 1 ≤ d) (hQ : Q = μ.prod μ) (hPQ : P ≪ Q)
    (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (hn : Tendsto n atTop atTop)
    (hcond : (d : ℝ) < -Real.log (kernelSingVals hmem 1 ^ 2) /
      Real.log (eigPowSum (kernelSingVals hmem) 1)) :
    0 < liminf (fun k ↦ minimaxRisk (n k) d Q P) atTop ∧
      ¬ IsStrongDetectionAdmissible n (fun _ ↦ d) (fun _ ↦ Q) (fun _ ↦ P) := by
  have : IsProbabilityMeasure Q := hQ ▸ inferInstance
  have hPQ' : P ≪ μ.prod μ := hQ ▸ hPQ
  have hsnd : P.map Prod.snd = μ := map_snd_eq_of_swap_fst hswap hfst
  have h0 : kernelSingVals hmem 0 = 1 := kernelSingVals_zero hmem
  have hle : ∀ i : ℕ, |kernelSingVals hmem i| ≤ 1 :=
    abs_kernelSingVals_le_one hPQ' hfst hsnd hmem
  have hsum : Summable fun i : ℕ ↦ kernelSingVals hmem i ^ 2 := summable_sq_kernelSingVals hmem
  have hne1 : kernelSingVals hmem 1 ≠ 0 := by
    intro h1
    rw [h1, zero_pow two_ne_zero, Real.log_zero, neg_zero, zero_div] at hcond
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos1 : 0 < kernelSingVals hmem 1 ^ 2 := sq_pos_of_ne_zero hne1
  have hG_gt1 : 1 < eigPowSum (kernelSingVals hmem) 1 := by
    have hs1 : Summable fun i : ℕ ↦ kernelSingVals hmem i ^ (2 * 1) := by simpa using hsum
    have htail_ge : kernelSingVals hmem 1 ^ 2 ≤ ∑' i : ℕ, kernelSingVals hmem (i + 1) ^ 2 :=
      (hsum.comp_injective Nat.succ_injective).le_tsum 0 fun _ _ ↦ sq_nonneg _
    have heig := eigPowSum_eq_one_add_tsum h0 hs1
    simp only [mul_one] at heig
    linarith
  have hlogG_pos : 0 < Real.log (eigPowSum (kernelSingVals hmem) 1) := Real.log_pos hG_gt1
  have hlt1 : kernelSingVals hmem 1 ^ 2 < 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hneg_log : 0 < -Real.log (kernelSingVals hmem 1 ^ 2) :=
      (mul_pos hd_pos hlogG_pos).trans ((lt_div_iff₀ hlogG_pos).mp hcond)
    by_contra hge
    have h1_le : 1 ≤ kernelSingVals hmem 1 ^ 2 := not_lt.mp hge
    linarith [Real.log_nonneg h1_le]
  have hlt : ∀ i : ℕ, kernelSingVals hmem (i + 1) ^ 2 < 1 := fun i ↦ by
    have hle_i : kernelSingVals hmem (i + 1) ≤ kernelSingVals hmem 1 :=
      antitone_kernelSingVals_succ hmem (Nat.zero_le i)
    have hsq_i : kernelSingVals hmem (i + 1) ^ 2 ≤ kernelSingVals hmem 1 ^ 2 :=
      pow_le_pow_left₀ (kernelSingVals_nonneg hmem (i + 1)) hle_i 2
    exact hsq_i.trans_lt hlt1
  have hmax : ∀ i : ℕ, |kernelSingVals hmem (i + 1)| ≤ |kernelSingVals hmem 1| := fun i ↦ by
    rw [abs_of_nonneg (kernelSingVals_nonneg hmem (i + 1)),
      abs_of_nonneg (kernelSingVals_nonneg hmem 1)]
    exact antitone_kernelSingVals_succ hmem (Nat.zero_le i)
  obtain ⟨δ, hδ_lim, hδ_le⟩ :=
    eventually_permCycleMoment_le_one_add_mul_poissonMomentBound_const hd h0 hle hlt hsum hmax
      hne1 hcond hn
  have hδ_one : ∀ᶠ k in atTop, δ k ≤ 1 :=
    (hδ_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  let M : ℝ := 2 * poissonMomentBound d (kernelSingVals hmem)
  have hB_nn : 0 ≤ poissonMomentBound d (kernelSingVals hmem) := (Real.exp_pos _).le
  have hbound : ∀ᶠ k in atTop,
      avgAltDbMeasure (n k) d P ≪ nullDbMeasure (n k) d Q ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) d P).rnDeriv (nullDbMeasure (n k) d Q) z).toReal ^ 2)
        (nullDbMeasure (n k) d Q) ∧
      ∫ z, ((avgAltDbMeasure (n k) d P).rnDeriv (nullDbMeasure (n k) d Q) z).toReal ^ 2
        ∂(nullDbMeasure (n k) d Q) ≤ M := by
    filter_upwards [hδ_le, hδ_one] with k hperm hδ1
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ]; exact avgAltDbMeasure_absolutelyContinuous (n k) d hPQ'
    · rw [hQ]; exact integrable_sq_rnDeriv_avgAltDbMeasure (n k) d hPQ' hmem
    · rw [hQ, integral_sq_rnDeriv_avgAlt_eq_permCycleMoment (n k) d hPQ' hswap hfst hmem]
      exact hperm.trans (mul_le_mul_of_nonneg_right (by linarith) hB_nn)
  exact not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le hbound

/-- **Theorem 2, Part 1, operator-trace form**: uses
`((likelihoodIntegralCLM hmem) ^ 2).operatorTrace` in the logarithmic denominator. -/
theorem th_LB2_part1_operatorTrace {α : Type*} [MeasurableSpace α] {n : ℕ → ℕ} {d : ℕ}
    {μ : Measure α} [IsProbabilityMeasure μ] {Q P : Measure (α × α)}
    [IsProbabilityMeasure P] (hd : 1 ≤ d) (hQ : Q = μ.prod μ) (hPQ : P ≪ Q)
    (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (hn : Tendsto n atTop atTop)
    (hcond : (d : ℝ) < -Real.log (kernelSingVals hmem 1 ^ 2) /
      Real.log (((likelihoodIntegralCLM hmem) ^ 2).operatorTrace)) :
    0 < liminf (fun k ↦ minimaxRisk (n k) d Q P) atTop ∧
      ¬ IsStrongDetectionAdmissible n (fun _ ↦ d) (fun _ ↦ Q) (fun _ ↦ P) := by
  have htr : ((likelihoodIntegralCLM hmem) ^ 2).operatorTrace =
      eigPowSum (kernelSingVals hmem) 1 := by
    simpa only [mul_one] using
      operatorTrace_pow_two_mul_eq_eigPowSum hswap (hQ ▸ hPQ) hfst hmem (k := 1) le_rfl
  rw [htr] at hcond
  exact th_LB2_part1 hd hQ hPQ hswap hfst hmem hn hcond

/-- **Theorem 2, Part 1 degenerate case (`kernelSingVals hmem 1 = 0`)**: when the first
non-trivial singular value vanishes, all higher singular values vanish, `E_{H_0}[L_n^2] = 1`,
and strong detection is impossible for every `(d, n)`. -/
theorem th_LB2_part1_of_kernelSingVals_one_eq_zero {α : Type*} [MeasurableSpace α]
    (n : ℕ → ℕ) (d : ℕ) {μ : Measure α} [IsProbabilityMeasure μ] {Q P : Measure (α × α)}
    [IsProbabilityMeasure P] (hQ : Q = μ.prod μ) (hPQ : P ≪ Q)
    (hswap : P.map Prod.swap = P) (hfst : P.map Prod.fst = μ)
    (hmem : MemLp (likelihoodKernel μ P) 2 (μ.prod μ)) (h1 : kernelSingVals hmem 1 = 0) :
    0 < liminf (fun k ↦ minimaxRisk (n k) d Q P) atTop ∧
      ¬ IsStrongDetectionAdmissible n (fun _ ↦ d) (fun _ ↦ Q) (fun _ ↦ P) := by
  have : IsProbabilityMeasure Q := hQ ▸ inferInstance
  have hPQ' : P ≪ μ.prod μ := hQ ▸ hPQ
  have htail : ∀ i : ℕ, kernelSingVals hmem (i + 1) = 0 := fun i ↦
    le_antisymm ((antitone_kernelSingVals_succ hmem (Nat.zero_le i)).trans_eq h1)
      (kernelSingVals_nonneg hmem (i + 1))
  have hbound : ∀ᶠ k in atTop,
      avgAltDbMeasure (n k) d P ≪ nullDbMeasure (n k) d Q ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) d P).rnDeriv (nullDbMeasure (n k) d Q) z).toReal ^ 2)
        (nullDbMeasure (n k) d Q) ∧
      ∫ z, ((avgAltDbMeasure (n k) d P).rnDeriv (nullDbMeasure (n k) d Q) z).toReal ^ 2
        ∂(nullDbMeasure (n k) d Q) ≤ (1 : ℝ) := by
    refine Eventually.of_forall fun k ↦ ⟨?_, ?_, ?_⟩
    · rw [hQ]; exact avgAltDbMeasure_absolutelyContinuous (n k) d hPQ'
    · rw [hQ]; exact integrable_sq_rnDeriv_avgAltDbMeasure (n k) d hPQ' hmem
    · rw [hQ, integral_sq_rnDeriv_avgAlt_eq_permCycleMoment (n k) d hPQ' hswap hfst hmem,
        permCycleMoment_eq_one_of_tail_zero (n k) d (kernelSingVals_zero hmem) htail]
  exact not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le hbound

private lemma poissonMomentBound_le_exp_one_add_exp_one {d : ℕ} {lam : ℕ → ℝ}
    (h0 : lam 0 = 1) (hlt : ∀ i : ℕ, lam (i + 1) ^ 2 < 1)
    (hsum : Summable fun i : ℕ ↦ lam i ^ 2) (hdu : (d : ℝ) * spectralRatioSum lam ≤ 1) :
    poissonMomentBound d lam ≤ Real.exp (1 + Real.exp 1) := by
  let u : ℝ := (d : ℝ) * spectralRatioSum lam
  let S : ℝ := ∑' i : ℕ, lam (i + 1) ^ 2
  have hu_nn : 0 ≤ u := mul_nonneg (Nat.cast_nonneg d) (spectralRatioSum_nonneg hlt)
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hs1 : Summable fun i : ℕ ↦ lam i ^ (2 * 1) := by simpa using hsum
  have hG1 : 1 ≤ eigPowSum lam 1 := one_le_eigPowSum h0 hs1
  have hpow_le_d : (eigPowSum lam 1) ^ ((d : ℝ) - 2) ≤ (eigPowSum lam 1) ^ (d : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hG1 (sub_le_self _ (by norm_num))
  have hG_eq : eigPowSum lam 1 = 1 + S := by
    simpa [S] using eigPowSum_eq_one_add_tsum h0 hs1
  have hbase : 1 + S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have hS_nn : 0 ≤ S := tsum_nonneg fun i ↦ sq_nonneg (lam (i + 1))
  have hpow_exp : (1 + S) ^ d ≤ (Real.exp S) ^ d :=
    pow_le_pow_left₀ (by linarith) hbase d
  rw [← Real.exp_nat_mul] at hpow_exp
  have hdS_le : (d : ℝ) * S ≤ 1 :=
    (mul_le_mul_of_nonneg_left (tsum_tail_sq_le_spectralRatioSum hsum hlt)
      (Nat.cast_nonneg d)).trans hdu
  have hGd_le : (eigPowSum lam 1) ^ (d : ℝ) ≤ Real.exp 1 := by
    rw [Real.rpow_natCast, hG_eq]
    exact hpow_exp.trans (Real.exp_le_exp.mpr hdS_le)
  have hc_le : (eigPowSum lam 1) ^ ((d : ℝ) - 2) ≤ Real.exp 1 := hpow_le_d.trans hGd_le
  have hc_nn : 0 ≤ (eigPowSum lam 1) ^ ((d : ℝ) - 2) :=
    Real.rpow_nonneg (eigPowSum_nonneg lam 1) _
  rw [poissonMomentBound_def]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- **Theorem 2, Part 2 (`\label{th:LB2}`, `≤` form)**: when `n → ∞`, `d → ∞`, and
`(d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ 1 - eps` eventually for some `0 < eps`,
then `0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem th_LB2_part2_le {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {n d : ℕ → ℕ}
    {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {eps : ℝ}
    (heps : 0 < eps) (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (hcond : ∀ᶠ k in atTop, (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ 1 - eps) :
    0 < liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible n d Q P := by
  have : ∀ k, IsProbabilityMeasure (Q k) := fun k ↦ hQ k ▸ inferInstance
  let lam_seq : ℕ → ℕ → ℝ := fun k ↦ kernelSingVals (hmem k)
  have h0 : ∀ᶠ k in atTop, lam_seq k 0 = 1 :=
    Eventually.of_forall fun k ↦ kernelSingVals_zero (hmem k)
  have hle : ∀ᶠ k in atTop, ∀ i : ℕ, |lam_seq k i| ≤ 1 := by
    filter_upwards [hPQ, hswap, hfst] with k hPQk hswapk hfstk i
    exact abs_kernelSingVals_le_one (hQ k ▸ hPQk) hfstk
      (map_snd_eq_of_swap_fst hswapk hfstk) (hmem k) i
  have hsum : ∀ᶠ k in atTop, Summable fun i : ℕ ↦ lam_seq k i ^ 2 :=
    Eventually.of_forall fun k ↦ summable_sq_kernelSingVals (hmem k)
  obtain ⟨δ, hδ_lim, hδ_le⟩ :=
    eventually_permCycleMoment_le_one_add_mul_poissonMomentBound heps hn hd h0 hle hlt hsum hcond
  have hδ_one : ∀ᶠ k in atTop, δ k ≤ 1 :=
    (hδ_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hk ↦ hk.le
  let M : ℝ := 2 * Real.exp (1 + Real.exp 1)
  have hbound : ∀ᶠ k in atTop,
      avgAltDbMeasure (n k) (d k) (P k) ≪ nullDbMeasure (n k) (d k) (Q k) ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
          (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2)
        (nullDbMeasure (n k) (d k) (Q k)) ∧
      ∫ z, ((avgAltDbMeasure (n k) (d k) (P k)).rnDeriv
        (nullDbMeasure (n k) (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure (n k) (d k) (Q k)) ≤ M := by
    filter_upwards [hPQ, hswap, hfst, hlt, hcond, hδ_le, hδ_one] with
      k hPQk hswapk hfstk hltk hcondk hpermk hδ1
    have hPQ' : P k ≪ (μ k).prod (μ k) := hQ k ▸ hPQk
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ k]; exact avgAltDbMeasure_absolutelyContinuous (n k) (d k) hPQ'
    · rw [hQ k]; exact integrable_sq_rnDeriv_avgAltDbMeasure (n k) (d k) hPQ' (hmem k)
    · rw [hQ k, integral_sq_rnDeriv_avgAlt_eq_permCycleMoment (n k) (d k)
        hPQ' hswapk hfstk (hmem k)]
      have hB_le := poissonMomentBound_le_exp_one_add_exp_one
        (kernelSingVals_zero (hmem k)) hltk (summable_sq_kernelSingVals (hmem k)) (by linarith)
      have h1δ_nn : 0 ≤ 1 + δ k := by
        have := permCycleMoment_nonneg (n k) (d k) (lam_seq k)
        have hB_pos : 0 < poissonMomentBound (d k) (lam_seq k) := Real.exp_pos _
        by_contra hneg
        have : (1 + δ k) * poissonMomentBound (d k) (lam_seq k) < 0 :=
          mul_neg_of_neg_of_pos (not_le.mp hneg) hB_pos
        linarith
      exact hpermk.trans ((mul_le_mul_of_nonneg_left hB_le h1δ_nn).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  exact not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le hbound

/-- **Theorem 2, Part 2**: when `n → ∞`, `d → ∞`, and
`spectralRatioSum (kernelSingVals (hmem k)) < (1 - eps) * (d k : ℝ)⁻¹` eventually for some
`0 < eps`, then `0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem th_LB2_part2 {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {n d : ℕ → ℕ}
    {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {eps : ℝ}
    (heps : 0 < eps) (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (hcond : ∀ᶠ k in atTop,
      spectralRatioSum (kernelSingVals (hmem k)) < (1 - eps) * (d k : ℝ)⁻¹) :
    0 < liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible n d Q P := by
  have hcond_le : ∀ᶠ k in atTop,
      (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ 1 - eps := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1), hcond] with k hdk hck
    have hd_pos : (0 : ℝ) < (d k : ℝ) := by positivity
    calc (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k))
        ≤ (d k : ℝ) * ((1 - eps) * (d k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hck.le hd_pos.le
      _ = 1 - eps := by field_simp [hd_pos.ne']
  exact th_LB2_part2_le heps hn hd hQ hPQ hswap hfst hmem hlt hcond_le

/-- **Theorem 2, Part 2, operator-resolvent trace form**: replaces
`spectralRatioSum` by the trace of
`(likelihoodOrthCLM (hmem k) ^ 2) ∘L Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)`. -/
theorem th_LB2_part2_operatorTrace {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] {n d : ℕ → ℕ}
    {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {eps : ℝ}
    (heps : 0 < eps) (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (hcond : ∀ᶠ k in atTop,
      ((likelihoodOrthCLM (hmem k) ^ 2) ∘L
        Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)).operatorTrace <
        (1 - eps) * (d k : ℝ)⁻¹) :
    0 < liminf (fun k ↦ minimaxRisk (n k) (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible n d Q P := by
  have hcond_sum : ∀ᶠ k in atTop,
      spectralRatioSum (kernelSingVals (hmem k)) < (1 - eps) * (d k : ℝ)⁻¹ := by
    filter_upwards [hswap, hlt, hcond] with k hswapk hltk hck
    rwa [spectralRatioSum_kernelSingVals_eq_operatorTrace_ringInverse hswapk (hmem k) hltk]
  exact th_LB2_part2 heps hn hd hQ hPQ hswap hfst hmem hlt hcond_sum

/-- **Theorem 2, Part 3 (`\label{th:LB2}`, tail-square form without `< 1` guard)**: for constant
`n₀` and `(d k : ℝ) * ∑' i, kernelSingVals (hmem k) (i + 1) ^ 2 ≤ C` eventually,
`E_{H_0}[L_{n₀}^2] ≤ exp(n₀ * max C 0)` eventually and strong detection is impossible. -/
theorem th_LB2_part3_tailSq {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (n₀ : ℕ)
    {d : ℕ → ℕ} {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {C : ℝ}
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hcond : ∀ᶠ k in atTop, (d k : ℝ) * ∑' i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 ≤ C) :
    0 < liminf (fun k ↦ minimaxRisk n₀ (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible (fun _ ↦ n₀) d Q P := by
  have : ∀ k, IsProbabilityMeasure (Q k) := fun k ↦ hQ k ▸ inferInstance
  let M : ℝ := Real.exp ((n₀ : ℝ) * max C 0)
  have hbound : ∀ᶠ k in atTop,
      avgAltDbMeasure n₀ (d k) (P k) ≪ nullDbMeasure n₀ (d k) (Q k) ∧
      Integrable (fun z ↦
        ((avgAltDbMeasure n₀ (d k) (P k)).rnDeriv
          (nullDbMeasure n₀ (d k) (Q k)) z).toReal ^ 2)
        (nullDbMeasure n₀ (d k) (Q k)) ∧
      ∫ z, ((avgAltDbMeasure n₀ (d k) (P k)).rnDeriv
        (nullDbMeasure n₀ (d k) (Q k)) z).toReal ^ 2
        ∂(nullDbMeasure n₀ (d k) (Q k)) ≤ M := by
    filter_upwards [hPQ, hswap, hfst, hcond] with k hPQk hswapk hfstk hck
    have hPQ' : P k ≪ (μ k).prod (μ k) := hQ k ▸ hPQk
    have hle : ∀ i : ℕ, |kernelSingVals (hmem k) i| ≤ 1 :=
      abs_kernelSingVals_le_one hPQ' hfstk (map_snd_eq_of_swap_fst hswapk hfstk) (hmem k)
    refine ⟨?_, ?_, ?_⟩
    · rw [hQ k]; exact avgAltDbMeasure_absolutelyContinuous n₀ (d k) hPQ'
    · rw [hQ k]; exact integrable_sq_rnDeriv_avgAltDbMeasure n₀ (d k) hPQ' (hmem k)
    · rw [hQ k, integral_sq_rnDeriv_avgAlt_eq_permCycleMoment n₀ (d k)
        hPQ' hswapk hfstk (hmem k)]
      have hexp := permCycleMoment_le_exp n₀ (d k) (summable_sq_kernelSingVals (hmem k)) hle
      have harg : (d k : ℝ) * (n₀ : ℝ) * ∑' i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 ≤
          (n₀ : ℝ) * max C 0 := by
        calc (d k : ℝ) * (n₀ : ℝ) * ∑' i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2
            = (n₀ : ℝ) * ((d k : ℝ) * ∑' i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2) := by
              ring
          _ ≤ (n₀ : ℝ) * C := mul_le_mul_of_nonneg_left hck (Nat.cast_nonneg n₀)
          _ ≤ (n₀ : ℝ) * max C 0 := mul_le_mul_of_nonneg_left (le_max_left C 0) (Nat.cast_nonneg n₀)
      exact hexp.trans (Real.exp_le_exp.mpr harg)
  exact not_isStrongDetectionAdmissible_of_eventually_integral_sq_rnDeriv_le hbound

/-- **Theorem 2, Part 3**: for constant `n₀` and
`(d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ C` eventually,
`0 < liminf minimaxRisk` and strong detection is impossible. -/
theorem th_LB2_part3 {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (n₀ : ℕ)
    {d : ℕ → ℕ} {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {C : ℝ}
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (hcond : ∀ᶠ k in atTop, (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ C) :
    0 < liminf (fun k ↦ minimaxRisk n₀ (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible (fun _ ↦ n₀) d Q P := by
  have hcond_sq : ∀ᶠ k in atTop,
      (d k : ℝ) * ∑' i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 ≤ C := by
    filter_upwards [hlt, hcond] with k hltk hck
    have hts := tsum_tail_sq_le_spectralRatioSum (summable_sq_kernelSingVals (hmem k)) hltk
    exact (mul_le_mul_of_nonneg_left hts (Nat.cast_nonneg (d k))).trans hck
  exact th_LB2_part3_tailSq n₀ hQ hPQ hswap hfst hmem hcond_sq

/-- **Theorem 2, Part 3, operator-resolvent trace form**: replaces
`spectralRatioSum` by the trace of
`(likelihoodOrthCLM (hmem k) ^ 2) ∘L Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)`. -/
theorem th_LB2_part3_operatorTrace {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)] (n₀ : ℕ)
    {d : ℕ → ℕ} {μ : ∀ k, Measure (α k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q P : ∀ k, Measure (α k × α k)} [∀ k, IsProbabilityMeasure (P k)] {C : ℝ}
    (hQ : ∀ k, Q k = (μ k).prod (μ k))
    (hPQ : ∀ᶠ k in atTop, P k ≪ Q k)
    (hswap : ∀ᶠ k in atTop, (P k).map Prod.swap = P k)
    (hfst : ∀ᶠ k in atTop, (P k).map Prod.fst = μ k)
    (hmem : ∀ k, MemLp (likelihoodKernel (μ k) (P k)) 2 ((μ k).prod (μ k)))
    (hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1)
    (hcond : ∀ᶠ k in atTop, (d k : ℝ) *
      ((likelihoodOrthCLM (hmem k) ^ 2) ∘L
        Ring.inverse (1 - likelihoodOrthCLM (hmem k) ^ 2)).operatorTrace ≤ C) :
    0 < liminf (fun k ↦ minimaxRisk n₀ (d k) (Q k) (P k)) atTop ∧
      ¬ IsStrongDetectionAdmissible (fun _ ↦ n₀) d Q P := by
  have hcond_sum : ∀ᶠ k in atTop,
      (d k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)) ≤ C := by
    filter_upwards [hswap, hlt, hcond] with k hswapk hltk hck
    rwa [spectralRatioSum_kernelSingVals_eq_operatorTrace_ringInverse hswapk (hmem k) hltk]
  exact th_LB2_part3 n₀ hQ hPQ hswap hfst hmem hlt hcond_sum

end TheoremTwo

/-! ### 4. Concrete correlated Bernoulli witnesses -/

section Witnesses

/-- Concrete intended-domain witness for Theorem 2 Part 1 (`th_LB2_part1`) on `Bool`:
correlated Bernoulli joint law with correlation `1 / 2`, `d = 1`, and `n k = k` satisfies
`0 < liminf minimaxRisk` and is not admissible for strong detection. -/
theorem witness_th_LB2_part1_bernoulli :
    ∃ (μB : Measure Bool) (PB : Measure (Bool × Bool)),
      IsProbabilityMeasure μB ∧ IsProbabilityMeasure PB ∧
      PB ≪ μB.prod μB ∧ PB.map Prod.swap = PB ∧ PB.map Prod.fst = μB ∧
      0 < liminf (fun k ↦ minimaxRisk k 1 (μB.prod μB) PB) atTop ∧
      ¬ IsStrongDetectionAdmissible id (fun _ ↦ 1) (fun _ ↦ μB.prod μB) (fun _ ↦ PB) := by
  obtain ⟨μB, PB, hμB, hmem, hswap, hPQ, hfst, _, _, hsing, heig1, _⟩ :=
    witness_bernoulli_kernel_spectrum
  have hPB : IsProbabilityMeasure PB :=
    ⟨by rw [← Set.preimage_univ (f := Prod.fst),
      ← Measure.map_apply measurable_fst MeasurableSet.univ, hfst, measure_univ]⟩
  have hlam1 : kernelSingVals hmem 1 = 1 / 2 := by rw [hsing]; rfl
  have hcond : ((1 : ℕ) : ℝ) < -Real.log (kernelSingVals hmem 1 ^ 2) /
      Real.log (eigPowSum (kernelSingVals hmem) 1) := by
    rw [heig1, hlam1]
    have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
    have hlog54_le : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    have h14_sub : Real.log ((1 / 2 : ℝ) ^ 2) ≤ -3 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) ^ 2)]
    rw [lt_div_iff₀ hlog54]; norm_num; linarith
  have hres := th_LB2_part1 (d := 1) (n := id) le_rfl rfl hPQ hswap hfst hmem tendsto_id hcond
  exact ⟨μB, PB, hμB, hPB, hPQ, hswap, hfst, hres.1, hres.2⟩

private noncomputable def fairBoolLaw : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

private lemma isProbabilityMeasure_fairBoolLaw : IsProbabilityMeasure fairBoolLaw := by
  refine ⟨?_⟩
  simp only [fairBoolLaw, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one, ← ENNReal.coe_add]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private lemma fairBoolLaw_singleton (a : Bool) :
    fairBoolLaw {a} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  cases a <;> simp [fairBoolLaw, ENNReal.smul_def,
    Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma prod_fairBoolLaw_singleton (a b : Bool) :
    (fairBoolLaw.prod fairBoolLaw) {(a, b)} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, fairBoolLaw_singleton,
    fairBoolLaw_singleton]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) * (1 / 2) = 1 / 4)

private noncomputable def symBernoulliJoint (ρ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac (true, true) +
  ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac (true, false) +
  ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac (false, true) +
  ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac (false, false)

private lemma isProbabilityMeasure_symBernoulliJoint {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (symBernoulliJoint ρ) := by
  refine ⟨?_⟩
  simp only [symBernoulliJoint, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have h1 : (1 + ρ) / 4 + (1 - ρ) / 4 + (1 - ρ) / 4 + (1 + ρ) / 4 = 1 := by ring
  rw [h1, ENNReal.ofReal_one]

private lemma symBernoulliJoint_singleton (ρ : ℝ) (a b : Bool) :
    symBernoulliJoint ρ {(a, b)} =
      if a = b then ENNReal.ofReal ((1 + ρ) / 4) else ENNReal.ofReal ((1 - ρ) / 4) := by
  cases a <;> cases b <;>
    simp [symBernoulliJoint, Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma symBernoulliJoint_map_swap (ρ : ℝ) :
    (symBernoulliJoint ρ).map Prod.swap = symBernoulliJoint ρ := by
  rw [symBernoulliJoint]
  simp only [Measure.map_add _ _ measurable_swap,
    Measure.map_smul _ measurable_swap.aemeasurable,
    Measure.map_dirac' measurable_swap, Prod.swap_prod_mk]
  ac_rfl

private lemma symBernoulliJoint_map_fst {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (symBernoulliJoint ρ).map Prod.fst = fairBoolLaw := by
  rw [symBernoulliJoint, fairBoolLaw]
  simp only [Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_dirac' measurable_fst]
  rw [add_assoc (ENNReal.ofReal ((1 + ρ) / 4) • _ + ENNReal.ofReal ((1 - ρ) / 4) • _),
    ← add_smul, ← add_smul,
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show (1 + ρ) / 4 + (1 - ρ) / 4 = ((1 / 2 : ℝ≥0) : ℝ) by norm_num; ring,
    show (1 - ρ) / 4 + (1 + ρ) / 4 = ((1 / 2 : ℝ≥0) : ℝ) by norm_num; ring,
    ENNReal.ofReal_coe_nnreal]
  simp [ENNReal.smul_def]

private lemma symBernoulliJoint_ac (ρ : ℝ) :
    symBernoulliJoint ρ ≪ fairBoolLaw.prod fairBoolLaw := by
  intro s hs0
  suffices h : s = ∅ by simp [h]
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx0 := measure_mono_null (Set.singleton_subset_iff.mpr hx) hs0
  rw [prod_fairBoolLaw_singleton] at hx0
  simp at hx0

private lemma likelihoodKernel_symBernoulliJoint {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (a b : Bool) :
    likelihoodKernel fairBoolLaw (symBernoulliJoint ρ) (a, b) =
      if a = b then 1 + ρ else 1 - ρ := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  have : IsProbabilityMeasure (symBernoulliJoint ρ) :=
    isProbabilityMeasure_symBernoulliJoint hρ0 hρ1
  have hset := Measure.setLIntegral_rnDeriv (symBernoulliJoint_ac ρ) {(a, b)}
  rw [Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' (a, b) (Measure.measurable_rnDeriv _ _), smul_eq_mul] at hset
  have htoReal := congrArg ENNReal.toReal hset
  rw [ENNReal.toReal_mul, prod_fairBoolLaw_singleton, symBernoulliJoint_singleton,
    ← likelihoodKernel_apply fairBoolLaw (symBernoulliJoint ρ) (a, b),
    show (((1 / 4 : ℝ≥0) : ℝ≥0∞)).toReal = 1 / 4 by norm_num] at htoReal
  split_ifs at htoReal ⊢
  · rw [ENNReal.toReal_ofReal (by linarith)] at htoReal; linarith
  · rw [ENNReal.toReal_ofReal (by linarith)] at htoReal; linarith

private lemma memLp_likelihoodKernel_symBernoulliJoint {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    MemLp (likelihoodKernel fairBoolLaw (symBernoulliJoint ρ)) 2
      (fairBoolLaw.prod fairBoolLaw) := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  refine MemLp.of_bound (aestronglyMeasurable_likelihoodKernel _ _) 2 ?_
  refine Eventually.of_forall fun ⟨a, b⟩ ↦ ?_
  rw [likelihoodKernel_symBernoulliJoint hρ0 hρ1, Real.norm_eq_abs]
  split_ifs <;> rw [abs_of_nonneg (by linarith)] <;> linarith

private lemma integral_fairBoolLaw (f : Bool → ℝ) :
    ∫ x, f x ∂fairBoolLaw = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  rw [fairBoolLaw, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def, smul_eq_mul]

private lemma eq_of_ae_eq_fairBoolLaw {f g : Bool → ℝ}
    (h : f =ᵐ[fairBoolLaw] g) (b : Bool) : f b = g b := by
  by_contra hne
  have hb0 := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rw [fairBoolLaw_singleton] at hb0
  simp at hb0

private lemma kernelSingVals_symBernoulliJoint {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    let _ : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
    let hmem := memLp_likelihoodKernel_symBernoulliJoint hρ0 hρ1
    kernelSingVals hmem 0 = 1 ∧ kernelSingVals hmem 1 = ρ ∧
      ∀ i : ℕ, kernelSingVals hmem (i + 2) = 0 := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  let hmem := memLp_likelihoodKernel_symBernoulliJoint hρ0 hρ1
  have hswap := symBernoulliJoint_map_swap ρ
  have hPQ := symBernoulliJoint_ac ρ
  have hfst := symBernoulliJoint_map_fst hρ0 hρ1
  let signBool : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hsign_mem : MemLp signBool 2 fairBoolLaw :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [signBool])
  let v : Lp ℝ 2 fairBoolLaw := hsign_mem.toLp signBool
  have hv_eval : ∀ b : Bool, v b = signBool b :=
    fun b ↦ eq_of_ae_eq_fairBoolLaw hsign_mem.coeFn_toLp b
  have hv_mem : v ∈ orthSubmodule fairBoolLaw := by
    rw [mem_orthSubmodule_iff_integral, integral_fairBoolLaw, hv_eval true, hv_eval false]
    norm_num [signBool]
  let v' : ↥(orthSubmodule fairBoolLaw) := ⟨v, hv_mem⟩
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hv0 : v = 0 := congrArg Subtype.val h0
    have h1 := eq_of_ae_eq_fairBoolLaw (Lp.coeFn_zero ℝ 2 fairBoolLaw) true
    rw [← hv0, hv_eval true] at h1
    norm_num [signBool] at h1
  have hspan_all : ∀ u : ↥(orthSubmodule fairBoolLaw),
      ((u : Lp ℝ 2 fairBoolLaw) true) • v' = u := by
    intro u
    have hu_int : ∫ x, (u : Lp ℝ 2 fairBoolLaw) x ∂fairBoolLaw = 0 :=
      mem_orthSubmodule_iff_integral.mp u.2
    rw [integral_fairBoolLaw] at hu_int
    have hu_false : (u : Lp ℝ 2 fairBoolLaw) false = -(u : Lp ℝ 2 fairBoolLaw) true := by
      linarith
    apply Subtype.ext; apply Lp.ext
    refine Eventually.of_forall fun b ↦ ?_
    have hcoe : (((((u : Lp ℝ 2 fairBoolLaw) true) • v' :
        ↥(orthSubmodule fairBoolLaw)) : Lp ℝ 2 fairBoolLaw) : Bool → ℝ) =ᵐ[fairBoolLaw]
        fun x ↦ ((u : Lp ℝ 2 fairBoolLaw) true) * v x :=
      Lp.coeFn_smul ((u : Lp ℝ 2 fairBoolLaw) true) v
    rw [eq_of_ae_eq_fairBoolLaw hcoe b]
    cases b <;> simp [hv_eval, signBool, hu_false]
  have hTv' : likelihoodOrthCLM hmem v' = ρ • v' := by
    apply Subtype.ext
    rw [coe_likelihoodOrthCLM_apply hswap hPQ hfst hmem v']
    change likelihoodIntegralCLM hmem v = ρ • v
    apply Lp.ext
    refine Eventually.of_forall fun a ↦ ?_
    rw [eq_of_ae_eq_fairBoolLaw (coeFn_likelihoodIntegralCLM hmem v) a,
      eq_of_ae_eq_fairBoolLaw (Lp.coeFn_smul ρ v) a, Pi.smul_apply, smul_eq_mul,
      integral_fairBoolLaw, likelihoodKernel_symBernoulliJoint hρ0 hρ1,
      likelihoodKernel_symBernoulliJoint hρ0 hρ1, hv_eval true, hv_eval false, hv_eval a]
    cases a <;> simp [signBool] <;> ring
  have hT_eq : likelihoodOrthCLM hmem =
      ρ • ContinuousLinearMap.id ℝ ↥(orthSubmodule fairBoolLaw) := by
    ext u
    rw [← hspan_all u]
    simp only [map_smul, smul_apply, ContinuousLinearMap.id_apply, hTv']
    rfl
  have hrank : Module.rank ℝ ↥(orthSubmodule fairBoolLaw) ≤ 1 :=
    rank_le_one_iff.mpr ⟨v', fun u ↦ ⟨(u : Lp ℝ 2 fairBoolLaw) true, hspan_all u⟩⟩
  have : Nontrivial ↥(orthSubmodule fairBoolLaw) := ⟨⟨v', 0, hv'_ne⟩⟩
  have hT_norm : ‖likelihoodOrthCLM hmem‖ = ρ := by
    rw [hT_eq, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg hρ0, mul_one]
  refine ⟨kernelSingVals_zero hmem, ?_, fun i ↦ ?_⟩
  · rw [kernelSingVals_one, hT_norm]
  · rw [kernelSingVals_succ]
    have hle : Module.rank ℝ ↥(orthSubmodule fairBoolLaw) ≤ ((i + 1 : ℕ) : Cardinal) :=
      hrank.trans (by exact_mod_cast (by omega : 1 ≤ i + 1))
    rw [(likelihoodOrthCLM hmem).singularValue_eq_zero_of_rank_domain_le hle, NNReal.coe_zero]

/-- Concrete intended-domain witness for Theorem 1 (`th_LB`) on `Bool`:
symmetric correlated Bernoulli joint laws `P k` with vanishing correlation `ρ k = 1 / (k + 2)`,
dimension `d k = k`, and rows `n k = k + 1` satisfy `kernelSingVals (hmem k) = (1, ρ k, 0, ...)`,
`minimaxRisk (k + 1) k (μB.prod μB) (P k) → 1`, and weak detection is impossible. -/
theorem witness_th_LB_symmetric_bernoulli :
    ∃ (μB : Measure Bool) (P : ℕ → Measure (Bool × Bool))
      (_ : IsProbabilityMeasure μB) (_ : ∀ k, IsProbabilityMeasure (P k)),
      (∀ k, P k ≪ μB.prod μB) ∧ (∀ k, (P k).map Prod.swap = P k) ∧
      (∀ k, (P k).map Prod.fst = μB) ∧
      (∃ hmem : ∀ k, MemLp (likelihoodKernel μB (P k)) 2 (μB.prod μB),
        ∀ k, kernelSingVals (hmem k) 0 = 1 ∧
          kernelSingVals (hmem k) 1 = 1 / ((k : ℝ) + 2) ∧
          ∀ i : ℕ, kernelSingVals (hmem k) (i + 2) = 0) ∧
      Tendsto (fun k ↦ minimaxRisk (k + 1) k (μB.prod μB) (P k)) atTop (𝓝 1) ∧
      ¬ IsWeakDetectionAdmissible (fun k ↦ k + 1) (fun k ↦ k)
        (fun _ ↦ μB.prod μB) P := by
  have : IsProbabilityMeasure fairBoolLaw := isProbabilityMeasure_fairBoolLaw
  let ρ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k ↦ by dsimp [ρ]; positivity
  have hρ_half : ∀ k, ρ k ≤ 1 / 2 := fun k ↦ by
    dsimp [ρ]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hρ1 : ∀ k, ρ k ≤ 1 := fun k ↦ (hρ_half k).trans (by norm_num)
  let P : ℕ → Measure (Bool × Bool) := fun k ↦ symBernoulliJoint (ρ k)
  have : ∀ k, IsProbabilityMeasure (P k) :=
    fun k ↦ isProbabilityMeasure_symBernoulliJoint (hρ0 k) (hρ1 k)
  let hmem : ∀ k, MemLp (likelihoodKernel fairBoolLaw (P k)) 2
      (fairBoolLaw.prod fairBoolLaw) :=
    fun k ↦ memLp_likelihoodKernel_symBernoulliJoint (hρ0 k) (hρ1 k)
  have hspec : ∀ k, kernelSingVals (hmem k) 0 = 1 ∧
      kernelSingVals (hmem k) 1 = ρ k ∧ ∀ i : ℕ, kernelSingVals (hmem k) (i + 2) = 0 :=
    fun k ↦ kernelSingVals_symBernoulliJoint (hρ0 k) (hρ1 k)
  have hlt : ∀ᶠ k in atTop, ∀ i : ℕ, kernelSingVals (hmem k) (i + 1) ^ 2 < 1 := by
    refine Eventually.of_forall fun k i ↦ ?_
    rcases i with _ | i
    · rw [zero_add, (hspec k).2.1]
      have hsq : ρ k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (hρ0 k) (hρ_half k) 2
      linarith
    · rw [(hspec k).2.2 i]; norm_num
  have hratio : ∀ k, spectralRatioSum (kernelSingVals (hmem k)) =
      ρ k ^ 2 / (1 - ρ k ^ 2) := fun k ↦ by
    rw [spectralRatioSum_def, tsum_eq_single 0]
    · rw [zero_add, (hspec k).2.1]
    · intro i hi
      rcases i with _ | i
      · contradiction
      · rw [(hspec k).2.2 i]; norm_num
  have htend : Tendsto (fun k : ℕ ↦ (k : ℝ) * spectralRatioSum (kernelSingVals (hmem k)))
      atTop (𝓝 0) := by
    have hhi : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun k ↦ ?_)
      (fun k ↦ ?_)
    · rw [hratio k]
      have hsq : ρ k ^ 2 < 1 := by
        have := pow_le_pow_left₀ (hρ0 k) (hρ_half k) 2
        linarith
      exact mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sq_nonneg _) (sub_pos.mpr hsq).le)
    · rw [hratio k]
      have hden : 3 / 4 ≤ 1 - ρ k ^ 2 := by
        have := pow_le_pow_left₀ (hρ0 k) (hρ_half k) 2
        linarith
      have hdiv : ρ k ^ 2 / (1 - ρ k ^ 2) ≤ (4 / 3 : ℝ) * ρ k ^ 2 := by
        calc ρ k ^ 2 / (1 - ρ k ^ 2)
            ≤ ρ k ^ 2 / (3 / 4) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
          _ = (4 / 3 : ℝ) * ρ k ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 2 := by linarith
      have hnum : (4 / 3 : ℝ) * ((k : ℝ) / ((k : ℝ) + 2) ^ 2) ≤
          (4 / 3 : ℝ) / ((k : ℝ) + 2) := by
        calc (4 / 3 : ℝ) * ((k : ℝ) / ((k : ℝ) + 2) ^ 2)
            ≤ (4 / 3 : ℝ) * (((k : ℝ) + 2) / ((k : ℝ) + 2) ^ 2) := by gcongr
          _ = (4 / 3 : ℝ) / ((k : ℝ) + 2) := by
              have hne : (k : ℝ) + 2 ≠ 0 := by positivity
              field_simp
      refine hmul.trans (le_trans ?_ hnum)
      dsimp [ρ]; rw [div_pow, one_pow]
      exact le_of_eq (by ring)
  have hres := th_LB (fun k ↦ k + 1) (fun k ↦ k) (fun _ ↦ rfl)
    (Eventually.of_forall fun k ↦ symBernoulliJoint_ac (ρ k))
    (Eventually.of_forall fun k ↦ symBernoulliJoint_map_swap (ρ k))
    (Eventually.of_forall fun k ↦ symBernoulliJoint_map_fst (hρ0 k) (hρ1 k))
    hmem hlt htend
  exact ⟨fairBoolLaw, P, isProbabilityMeasure_fairBoolLaw,
    fun k ↦ isProbabilityMeasure_symBernoulliJoint (hρ0 k) (hρ1 k),
    fun k ↦ symBernoulliJoint_ac (ρ k),
    fun k ↦ symBernoulliJoint_map_swap (ρ k),
    fun k ↦ symBernoulliJoint_map_fst (hρ0 k) (hρ1 k),
    ⟨hmem, hspec⟩, hres.2.1, hres.2.2⟩

end Witnesses

end Papers.arxiv_2311_05874
