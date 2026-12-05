module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2303_04752.MartingaleLaws

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection

/-!
# Explicit Limit Degree Laws (Lemma 2.1, Adam–Eve Symmetry, and Lemma 3.1)

Formalization of the exact limiting degree distributions of Peköz, Röllin, and Ross used in
*Eve, Adam and the Preferential Attachment Tree* (`arXiv:2303.04752`):

1. **Lemma 2.1 (`\label{lem:limit_degree_distribution}`) & symmetry**:
   - `lem_limit_degree_distribution`: conditionally on `ω 2 = 2` (vertex `3` attaches to vertex
     `2`), the joint law of `(baLimitDegree 1, baLimitDegree 2)` equals the law of
     `(B₁ * B₂ * Z₃, (1 - B₁) * B₂ * Z₃)` under `adamEveLimitMeasure`.
   - `baMeasure_adam_eve_not_in_limit_packet_eq`: by symmetry between `ω 2 = 1` and `ω 2 = 2`,
     `baMeasure.real {ω | baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ ε ∧
     baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ ε}` equals
     `adamEveLimitMeasure.real {p | adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
     eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε}`.
2. **Lemma 3.1 (`\label{lem:lawdi}`)**:
   - `lem_lawdi`: for `k ≥ 2`, `1 ≤ i ≤ k`, and `1 ≤ m < 2 * (k - 1)` with
     `0 < baMeasure.real {ω | baDegree ω i k = m}`, the conditional law of `baLimitDegree i` given
     `baDegree ω i k = m` equals the law of `(1 - B_{(m, k)}) * Z_k` where
     `B_{(m, k)} ~ β(2(k - 1) - m, m)` and `Z_k ~ GG(2k - 1, 2)` are independent.
   - `law_baLimitDegree_eq`: marginal limit law for `i ≥ 2` (`k = i, m = 1`) and `i = 1`
     (`k = 2, m = 1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped ENNReal NNReal Topology

/-! ### 1. Moment-transfer exponential integrability on nonnegative supports -/

section MomentTransfer

private lemma integrable_finset_sum' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a s))
          (integrable_finset_sum' μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_exp_abs_of_forall_integral_pow_eq {μ ν : Measure ℝ}
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) ν)
    (hν_pos : ∀ n : ℕ, 0 < ∫ x, x ^ n ∂ν)
    (hmom : ∀ n : ℕ, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun x ↦ Real.exp (a * |x|)) μ := by
  obtain ⟨a, ha, hint_ν⟩ := hν_exp
  refine ⟨a, ha, ?_⟩
  have hpow_int_μ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ := by
    intro n
    by_contra hnot
    have h0 : ∫ x, x ^ n ∂μ = 0 := integral_undef hnot
    linarith [hmom n, hν_pos n]
  have hpow_int_ν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν := by
    intro n
    by_contra hnot
    have h0 : ∫ x, x ^ n ∂ν = 0 := integral_undef hnot
    linarith [hν_pos n]
  let S : ℕ → ℝ → ℝ := fun N x ↦
    ∑ n ∈ Finset.range N, (a * x) ^ n / (n.factorial : ℝ)
  let Spos : ℕ → ℝ → ℝ := fun N x ↦
    ∑ n ∈ Finset.range N, (a * max x 0) ^ n / (n.factorial : ℝ)
  have hS_int_μ : ∀ N, Integrable (S N) μ := fun N ↦
    integrable_finset_sum' μ (Finset.range N)
      (fun n x ↦ (a * x) ^ n / (n.factorial : ℝ)) fun n _ ↦ by
        have hrew : (fun x : ℝ ↦ (a * x) ^ n / (n.factorial : ℝ)) =
            fun x ↦ a ^ n * x ^ n / (n.factorial : ℝ) := by ext x; rw [mul_pow]
        rw [hrew]
        exact ((hpow_int_μ n).const_mul _).div_const _
  have hS_int_ν : ∀ N, Integrable (S N) ν := fun N ↦
    integrable_finset_sum' ν (Finset.range N)
      (fun n x ↦ (a * x) ^ n / (n.factorial : ℝ)) fun n _ ↦ by
        have hrew : (fun x : ℝ ↦ (a * x) ^ n / (n.factorial : ℝ)) =
            fun x ↦ a ^ n * x ^ n / (n.factorial : ℝ) := by ext x; rw [mul_pow]
        rw [hrew]
        exact ((hpow_int_ν n).const_mul _).div_const _
  have hS_eq : ∀ N, ∫ x, S N x ∂μ = ∫ x, S N x ∂ν := by
    intro N
    dsimp [S]
    rw [integral_finset_sum' μ (Finset.range N) (fun n x ↦ (a * x) ^ n / (n.factorial : ℝ))
        (fun n _ ↦ by
          have hrew : (fun x : ℝ ↦ (a * x) ^ n / (n.factorial : ℝ)) =
              fun x ↦ a ^ n * x ^ n / (n.factorial : ℝ) := by ext x; rw [mul_pow]
          rw [hrew]
          exact ((hpow_int_μ n).const_mul _).div_const _),
      integral_finset_sum' ν (Finset.range N) (fun n x ↦ (a * x) ^ n / (n.factorial : ℝ))
        (fun n _ ↦ by
          have hrew : (fun x : ℝ ↦ (a * x) ^ n / (n.factorial : ℝ)) =
              fun x ↦ a ^ n * x ^ n / (n.factorial : ℝ) := by ext x; rw [mul_pow]
          rw [hrew]
          exact ((hpow_int_ν n).const_mul _).div_const _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp_rw [mul_pow, mul_div_assoc]
    rw [integral_const_mul, integral_const_mul, integral_div, integral_div, hmom n]
  have hS_le : ∀ N, ∫ x, S N x ∂μ ≤ ∫ x, Real.exp (a * |x|) ∂ν := by
    intro N
    rw [hS_eq N]
    refine integral_mono (hS_int_ν N) hint_ν fun x ↦ ?_
    calc
      S N x ≤ |S N x| := le_abs_self _
      _ = ‖S N x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑ n ∈ Finset.range N, ‖(a * x) ^ n / (n.factorial : ℝ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, (a * |x|) ^ n / (n.factorial : ℝ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos ha, Nat.abs_cast]
      _ ≤ Real.exp (a * |x|) :=
            Real.sum_le_exp_of_nonneg (mul_nonneg ha.le (abs_nonneg x)) N
  have hSpos_ae_eq : ∀ N, Spos N =ᵐ[μ] S N := fun N ↦ by
    filter_upwards [hμ_nn] with x hx
    dsimp [Spos, S]
    rw [max_eq_left hx]
  have hSpos_int_μ : ∀ N, Integrable (Spos N) μ := fun N ↦
    (hS_int_μ N).congr (hSpos_ae_eq N).symm
  have hlint_exp : ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂μ ≤
      ENNReal.ofReal (∫ x, Real.exp (a * |x|) ∂ν) := by
    have hae_sup : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (a * |x|))) =ᵐ[μ]
        ⨆ N : ℕ, fun x : ℝ ↦ ENNReal.ofReal (Spos N x) := by
      filter_upwards [hμ_nn] with x hx
      rw [abs_of_nonneg hx, iSup_apply]
      have hmax : max x 0 = x := max_eq_left hx
      have ht : Tendsto (fun N ↦ Spos N x) atTop (nhds (Real.exp (a * x))) := by
        simpa [Spos, hmax, Real.exp_eq_exp_ℝ] using
          (NormedSpace.expSeries_div_hasSum_exp (a * x)).tendsto_sum_nat
      have ht_enn : Tendsto (fun N ↦ ENNReal.ofReal (Spos N x)) atTop
          (nhds (ENNReal.ofReal (Real.exp (a * x)))) :=
        ENNReal.continuous_ofReal.tendsto _ |>.comp ht
      have hmono : Monotone fun N ↦ ENNReal.ofReal (Spos N x) := fun m n hmn ↦
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hmn) fun k _ _ ↦ by positivity)
      exact tendsto_nhds_unique ht_enn (tendsto_atTop_iSup hmono)
    have hmeas_S : ∀ N : ℕ, Measurable (fun x : ℝ ↦ ENNReal.ofReal (Spos N x)) := fun N ↦
      ENNReal.measurable_ofReal.comp (by dsimp [Spos]; fun_prop)
    have hmono_S : Monotone (fun N (x : ℝ) ↦ ENNReal.ofReal (Spos N x)) := fun m n hmn x ↦
      ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hmn) fun k _ _ ↦ by positivity)
    rw [lintegral_congr_ae hae_sup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hmeas_S hmono_S]
    refine iSup_le fun N ↦ ?_
    have hSpos_nn : 0 ≤ᵐ[μ] Spos N := Eventually.of_forall fun x ↦
      Finset.sum_nonneg fun n _ ↦ by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hSpos_int_μ N) hSpos_nn,
      integral_congr_ae (hSpos_ae_eq N)]
    exact ENNReal.ofReal_le_ofReal (hS_le N)
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (∫⁻ x, ‖Real.exp (a * |x|)‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂μ := by
    congr 1; ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm]
  exact lt_of_le_of_lt hlint_exp ENNReal.ofReal_lt_top

private lemma integrable_exp_abs_prod_of_forall_integral_pow_eq {μ ν : Measure (ℝ × ℝ)}
    (hμ_nn : ∀ᵐ q : ℝ × ℝ ∂μ, 0 ≤ q.1 ∧ 0 ≤ q.2)
    (hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun q : ℝ × ℝ ↦ Real.exp (a * (|q.1| + |q.2|))) ν)
    (hν_pos : ∀ r s : ℕ, 0 < ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂ν)
    (hmom : ∀ r s : ℕ, ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂μ = ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂ν) :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun q : ℝ × ℝ ↦ Real.exp (a * (|q.1| + |q.2|))) μ := by
  let μsum : Measure ℝ := μ.map (fun q : ℝ × ℝ ↦ q.1 + q.2)
  let νsum : Measure ℝ := ν.map (fun q : ℝ × ℝ ↦ q.1 + q.2)
  have hμsum_nn : ∀ᵐ x ∂μsum, 0 ≤ x := by
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hμ_nn] with q hq
    exact add_nonneg hq.1 hq.2
  have hνsum_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) νsum := by
    obtain ⟨a, ha, hint_ν⟩ := hν_exp
    refine ⟨a, ha, ?_⟩
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine hint_ν.mono' (by fun_prop) (Eventually.of_forall fun q ↦ ?_)
    simp only [Function.comp_def, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha.le)
  have hmon_int_μ : ∀ r s : ℕ, Integrable (fun q : ℝ × ℝ ↦ q.1 ^ r * q.2 ^ s) μ := by
    intro r s
    by_contra hnot
    have h0 : ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂μ = 0 := integral_undef hnot
    linarith [hmom r s, hν_pos r s]
  have hmon_int_ν : ∀ r s : ℕ, Integrable (fun q : ℝ × ℝ ↦ q.1 ^ r * q.2 ^ s) ν := by
    intro r s
    by_contra hnot
    have h0 : ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂ν = 0 := integral_undef hnot
    linarith [hν_pos r s]
  have hsum_mom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μsum = ∫ x : ℝ, x ^ n ∂νsum := by
    intro n
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    have hbin : ∀ q : ℝ × ℝ, (q.1 + q.2) ^ n =
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (q.1 ^ r * q.2 ^ (n - r)) := fun q ↦ by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [hbin]
    rw [integral_finset_sum' μ _ _ fun r _ ↦ (hmon_int_μ r (n - r)).const_mul _,
      integral_finset_sum' ν _ _ fun r _ ↦ (hmon_int_ν r (n - r)).const_mul _]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hmom r (n - r)]
  have hνsum_pos : ∀ n : ℕ, 0 < ∫ x : ℝ, x ^ n ∂νsum := by
    intro n
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hbin : ∀ q : ℝ × ℝ, (q.1 + q.2) ^ n =
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (q.1 ^ r * q.2 ^ (n - r)) := fun q ↦ by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [hbin]
    rw [integral_finset_sum' ν _ _ fun r _ ↦ (hmon_int_ν r (n - r)).const_mul _]
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.succ_pos n)
    have h0_pos : 0 < ∫ q : ℝ × ℝ, (n.choose 0 : ℝ) * (q.1 ^ 0 * q.2 ^ (n - 0)) ∂ν := by
      rw [integral_const_mul]
      simpa using hν_pos 0 n
    refine lt_of_lt_of_le h0_pos (Finset.single_le_sum
      (f := fun r ↦ ∫ q : ℝ × ℝ, (n.choose r : ℝ) * (q.1 ^ r * q.2 ^ (n - r)) ∂ν)
      (fun r _ ↦ ?_) h0_mem)
    rw [integral_const_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hν_pos r (n - r)).le
  obtain ⟨a, ha, hint_sum⟩ :=
    integrable_exp_abs_of_forall_integral_pow_eq hμsum_nn hνsum_exp hνsum_pos hsum_mom
  refine ⟨a, ha, ?_⟩
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hint_sum
  refine hint_sum.mono' (by fun_prop) ?_
  filter_upwards [hμ_nn] with q hq
  simp only [Function.comp_def, Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [abs_of_nonneg hq.1, abs_of_nonneg hq.2, abs_of_nonneg (add_nonneg hq.1 hq.2)]

end MomentTransfer

/-! ### 2. Lemma 2.1 (`\label{lem:limit_degree_distribution}`) and Adam–Eve symmetry -/

section Lemma21

private instance instIsProbabilityMeasureBetaOneTwo : IsProbabilityMeasure (betaMeasure 1 2) :=
  isProbabilityMeasureBeta zero_lt_one zero_lt_two

private instance instIsProbabilityMeasureBetaThreeOne : IsProbabilityMeasure (betaMeasure 3 1) :=
  isProbabilityMeasureBeta (by norm_num) zero_lt_one

private instance instIsProbabilityMeasureGGFiveTwo : IsProbabilityMeasure (ggMeasure 5 2) :=
  isProbabilityMeasure_ggMeasure (by norm_num) zero_lt_two

private lemma integral_adamEve_pow (r s : ℕ) :
    ∫ p : ℝ × ℝ × ℝ, (adamLimitDegreeFun p) ^ r * (eveLimitDegreeFun p) ^ s ∂adamEveLimitMeasure =
      (r.factorial : ℝ) * ((s + 1).factorial : ℝ) *
        (1 / (1 + ((r : ℝ) + (s : ℝ)) / 2)) *
        ((1 / ((r + s).factorial : ℝ)) *
          (Real.Gamma ((1 + ((r + s : ℕ) : ℝ)) / 2) / Real.Gamma (1 / 2))) := by
  have hrew : (fun p : ℝ × ℝ × ℝ ↦ (adamLimitDegreeFun p) ^ r * (eveLimitDegreeFun p) ^ s) =
      fun p : ℝ × ℝ × ℝ ↦ (p.1 ^ r * (1 - p.1) ^ s) * (p.2.1 ^ (r + s) * p.2.2 ^ (r + s)) := by
    ext p
    simp only [adamLimitDegreeFun_def, eveLimitDegreeFun_def]
    rw [pow_add, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  rw [hrew, adamEveLimitMeasure_def,
    integral_prod_mul (f := fun x : ℝ ↦ x ^ r * (1 - x) ^ s)
      (g := fun q : ℝ × ℝ ↦ q.1 ^ (r + s) * q.2 ^ (r + s)),
    integral_prod_mul (f := fun y : ℝ ↦ y ^ (r + s)) (g := fun z : ℝ ↦ z ^ (r + s)),
    integral_pow_mul_one_sub_pow_betaMeasure_one_two r s,
    TauCeti.Probability.integral_pow_betaMeasure (by norm_num) zero_lt_one (r + s),
    integral_pow_ggMeasure_two (by norm_num) (r + s)]
  have hg4 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
    rw [Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  have hg31 : Real.Gamma ((3 : ℝ) + 1 + ((r + s : ℕ) : ℝ)) =
      ((3 : ℝ) + ((r + s : ℕ) : ℝ)) * Real.Gamma ((3 : ℝ) + ((r + s : ℕ) : ℝ)) := by
    rw [show (3 : ℝ) + 1 + ((r + s : ℕ) : ℝ) = ((3 : ℝ) + ((r + s : ℕ) : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  have hg52 : Real.Gamma ((5 : ℝ) / 2) = (3 / 4 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (5 : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hg5M : Real.Gamma ((5 + ((r + s : ℕ) : ℝ)) / 2) =
      (((3 + ((r + s : ℕ) : ℝ)) / 2) * ((1 + ((r + s : ℕ) : ℝ)) / 2)) *
        Real.Gamma ((1 + ((r + s : ℕ) : ℝ)) / 2) := by
    have ha1 : (5 + ((r + s : ℕ) : ℝ)) / 2 = ((3 + ((r + s : ℕ) : ℝ)) / 2) + 1 := by ring
    have ha2 : (3 + ((r + s : ℕ) : ℝ)) / 2 = ((1 + ((r + s : ℕ) : ℝ)) / 2) + 1 := by ring
    rw [ha1, Real.Gamma_add_one (by positivity), ha2, Real.Gamma_add_one (by positivity)]
    ring
  have hfac2 : ((r + s + 2).factorial : ℝ) =
      (((r + s : ℕ) : ℝ) + 2) * (((r + s : ℕ) : ℝ) + 1) * ((r + s).factorial : ℝ) := by
    have h1 : (r + s + 2).factorial = (r + s + 2) * ((r + s + 1) * (r + s).factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [h1]
    push_cast
    ring
  rw [hg4, hg31, hg3, hg52, hg5M, hfac2]
  have hne1 : ((r + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne2 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hne3 : (3 : ℝ) + ((r + s : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : ((r + s : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  have hne5 : ((r + s : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hne6 : 1 + ((r : ℝ) + (s : ℝ)) / 2 ≠ 0 := by positivity
  have hγ3rs : Real.Gamma ((3 : ℝ) + ((r + s : ℕ) : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast
  field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hγ3rs]
  ring

private lemma baDegree_three_of_eval_two {ω : BAHistory} (hvalid : baHistoryValid ω) :
    (ω 2 = 2 → baDegree ω 1 3 = 1 ∧ baDegree ω 2 3 = 2) ∧
    (ω 2 = 1 → baDegree ω 1 3 = 2 ∧ baDegree ω 2 3 = 1) := by
  have htwo := baDegree_two_two hvalid.one_eq
  constructor
  · intro h2
    rw [baDegree_succ (i := 1) (n := 2) ω le_rfl (by omega),
      baDegree_succ (i := 2) (n := 2) ω (by omega) le_rfl, htwo.1, htwo.2, h2]
    simp
  · intro h1
    rw [baDegree_succ (i := 1) (n := 2) ω le_rfl (by omega),
      baDegree_succ (i := 2) (n := 2) ω (by omega) le_rfl, htwo.1, htwo.2, h1]
    simp

private lemma hexp_adamEve_prod :
    ∃ a : ℝ, 0 < a ∧
      Integrable (fun q : ℝ × ℝ ↦ Real.exp (a * (|q.1| + |q.2|)))
        (adamEveLimitMeasure.map (fun p ↦ (adamLimitDegreeFun p, eveLimitDegreeFun p))) := by
  obtain ⟨a₀, ha₀, hint₀⟩ := exists_pos_integrable_exp_abs_adamEve_lincomb 1 1
  refine ⟨a₀, ha₀, ?_⟩
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine hint₀.mono' (by fun_prop) ?_
  have hae1 : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, p.1 ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 2)
  have hae2 : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, p.2.1 ∈ Set.Icc (0 : ℝ) 1 :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
      (TauCeti.Probability.ae_mem_Icc_betaMeasure 3 1)
  have haez : ∀ᵐ p : ℝ × ℝ × ℝ ∂adamEveLimitMeasure, 0 < p.2.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
      (ae_pos_ggMeasure 5 2)
  filter_upwards [hae1, hae2, haez] with p hp1 hp2 hpz
  simp only [Function.comp_def, Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ha₀.le)
  have hnn1 : 0 ≤ adamLimitDegreeFun p := by
    rw [adamLimitDegreeFun_def]
    exact mul_nonneg (mul_nonneg hp1.1 hp2.1) hpz.le
  have hnn2 : 0 ≤ eveLimitDegreeFun p := by
    rw [eveLimitDegreeFun_def]
    exact mul_nonneg (mul_nonneg (by linarith [hp1.2]) hp2.1) hpz.le
  have hp1_nn : 0 ≤ p.1 := hp1.1
  have hp2_nn : 0 ≤ p.2.1 := hp2.1
  have hpz_nn : 0 ≤ p.2.2 := hpz.le
  have h1p : 0 ≤ 1 - p.1 := by linarith [hp1.2]
  rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
  simp only [adamLimitDegreeFun_def, eveLimitDegreeFun_def]
  rw [abs_of_nonneg (by positivity)]
  ring_nf
  exact le_rfl

/-- **Lemma 2.1 (`\label{lem:limit_degree_distribution}`)**: conditionally on `ω 2 = 2` (vertex `3`
attaches to vertex `2`), the joint law of `(baLimitDegree 1, baLimitDegree 2)` equals the law of
`(B₁ * B₂ * Z₃, (1 - B₁) * B₂ * Z₃)` under `adamEveLimitMeasure`. -/
theorem lem_limit_degree_distribution :
    ((baMeasure.restrict {ω : BAHistory | ω 2 = 2})[| {ω : BAHistory | ω 2 = 2}]).map
        (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω)) =
      adamEveLimitMeasure.map (fun p ↦ (adamLimitDegreeFun p, eveLimitDegreeFun p)) := by
  let E₂ : Set BAHistory := {ω : BAHistory | ω 2 = 2}
  have hE₂_meas : MeasurableSet E₂ := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω 2) ⁻¹' ({2} : Set ℕ))
    exact measurable_pi_apply 2 (measurableSet_singleton 2)
  have hE₂_fil : MeasurableSet[baFiltration 2] E₂ := by
    rw [baFiltration_apply]
    refine ⟨{x : (i : ↥(Finset.Iic 2)) → ℕ | x ⟨2, Finset.mem_Iic.2 le_rfl⟩ = 2}, ?_, ?_⟩
    · change MeasurableSet ((fun x : (i : ↥(Finset.Iic 2)) → ℕ ↦
        x ⟨2, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' ({2} : Set ℕ))
      exact measurable_pi_apply _ (measurableSet_singleton 2)
    · ext ω; simp [E₂]
  have hE₂_real : baMeasure.real E₂ = 1 / 2 := baMeasure_real_eval_two_eq 2 (Or.inr rfl)
  have hcond_eq : (baMeasure.restrict E₂)[| E₂] = (2 : ℝ≥0∞) • (baMeasure.restrict E₂) := by
    rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE₂_meas,
      Set.inter_self]
    have hmeas_E₂ : baMeasure E₂ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure E₂), ← measureReal_def, hE₂_real]
    rw [hmeas_E₂, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div, inv_inv]
  have hmap_meas : Measurable (fun ω : BAHistory ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω)) :=
    (measurable_baLimitDegree 1).prodMk (measurable_baLimitDegree 2)
  have hae_nonneg : ∀ᵐ q : ℝ × ℝ ∂(((baMeasure.restrict E₂)[| E₂]).map
      (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))), 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    have hset_nn : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    rw [ae_map_iff hmap_meas.aemeasurable hset_nn, hcond_eq, ae_iff, smul_apply,
      Measure.restrict_apply' hE₂_meas]
    have hnull :
        baMeasure ({ω : BAHistory | ¬ (0 ≤ baLimitDegree 1 ω ∧ 0 ≤ baLimitDegree 2 ω)} ∩ E₂) =
          0 := by
      refine measure_mono_null Set.inter_subset_left (ae_iff.1 ?_)
      filter_upwards [ae_baLimitDegree_nonneg] with ω hω
      exact ⟨hω 1 le_rfl, hω 2 (by omega)⟩
    have hnull' :
        baMeasure ({a : BAHistory | 0 ≤ baLimitDegree 1 a → baLimitDegree 2 a < 0} ∩ E₂) =
          0 := by
      simpa only [not_and, not_le] using hnull
    simp [hnull']
  have hmom : ∀ r s : ℕ,
      ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
          (((baMeasure.restrict E₂)[| E₂]).map
            (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))) =
        ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
          (adamEveLimitMeasure.map (fun p ↦ (adamLimitDegreeFun p, eveLimitDegreeFun p))) := by
    intro r s
    rw [integral_map hmap_meas.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      hcond_eq, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat]
    have hlim_int := tendsto_setIntegral_jointRisingFact_div_alpha_pow (i := 1) (j := 2)
      le_rfl (by omega) (by omega) r s hE₂_meas
    have hexact : ∀ n ≥ 3,
        (∫ ω in E₂,
            risingFact (baDegree ω 1 n : ℝ) r * risingFact (baDegree ω 2 n : ℝ) s ∂baMeasure) /
          (baAlpha n * Real.sqrt Real.pi) ^ (r + s) =
          (1 / 2 : ℝ) * (r.factorial : ℝ) * ((s + 1).factorial : ℝ) *
            (1 / (1 + ((r : ℝ) + (s : ℝ)) / 2)) *
            (baPochhammerSeq n (r + s) / (baAlpha n * Real.sqrt Real.pi) ^ (r + s)) := by
      intro n hn
      have hrec := setIntegral_jointRisingFact_eq_of_le (k := 3) (n := n) (i := 1) (j := 2)
        (r := r) (s := s) (by omega) hn le_rfl (by omega) (by omega) (by omega) (by omega) hE₂_fil
      have hae3 : (fun ω : BAHistory ↦
          risingFact (baDegree ω 1 3 : ℝ) r * risingFact (baDegree ω 2 3 : ℝ) s) =ᵐ[
            baMeasure.restrict E₂]
            fun _ ↦ (r.factorial : ℝ) * ((s + 1).factorial : ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hE₂_meas]
        filter_upwards [ae_baHistoryValid] with ω hvalid hωE
        obtain ⟨hd1, hd2⟩ := (baDegree_three_of_eval_two hvalid).1 hωE
        rw [hd1, hd2, Nat.cast_one, Nat.cast_ofNat, risingFact_natCast_eq_factorial,
          risingFact_two_eq_factorial]
      rw [integral_congr_ae hae3, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, ← measureReal_def, hE₂_real] at hrec
      rw [hrec]
      have hp3 : baPochhammerSeq 3 (r + s) = 1 + ((r : ℝ) + (s : ℝ)) / 2 := by
        rw [baPochhammerSeq_succ (by omega), baPochhammerSeq_two, mul_one]
        push_cast
        ring
      rw [hp3]
      have hne_p3 : 1 + ((r : ℝ) + (s : ℝ)) / 2 ≠ 0 := by positivity
      have hne_a : (baAlpha n * Real.sqrt Real.pi) ^ (r + s) ≠ 0 :=
        pow_ne_zero _ (mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)).ne'
      field_simp [hne_p3, hne_a]
    have hlim_val :
        ∫ ω in E₂, (baLimitDegree 1 ω) ^ r * (baLimitDegree 2 ω) ^ s ∂baMeasure =
          (1 / 2 : ℝ) * (r.factorial : ℝ) * ((s + 1).factorial : ℝ) *
            (1 / (1 + ((r : ℝ) + (s : ℝ)) / 2)) *
            ((1 / ((r + s).factorial : ℝ)) *
              (Real.Gamma ((1 + ((r + s : ℕ) : ℝ)) / 2) / Real.Gamma (1 / 2))) := by
      refine tendsto_nhds_unique hlim_int ?_
      refine Tendsto.congr' (EventuallyEq.symm ?_)
        ((tendsto_baPochhammerSeq_div_alpha_pow (r + s)).const_mul
          ((1 / 2 : ℝ) * (r.factorial : ℝ) * ((s + 1).factorial : ℝ) *
            (1 / (1 + ((r : ℝ) + (s : ℝ)) / 2))))
      filter_upwards [eventually_ge_atTop 3] with n hn using hexact n hn
    rw [hlim_val, integral_adamEve_pow]
    ring
  have hmom_pos : ∀ r s : ℕ,
      0 < ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
        (adamEveLimitMeasure.map (fun p ↦ (adamLimitDegreeFun p, eveLimitDegreeFun p))) := by
    intro r s
    rw [integral_map (by fun_prop) (by fun_prop), integral_adamEve_pow]
    have hfac1 : (0 : ℝ) < r.factorial := Nat.cast_pos.2 (Nat.factorial_pos r)
    have hfac2 : (0 : ℝ) < (s + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hfac3 : (0 : ℝ) < (r + s).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hg1 : 0 < Real.Gamma ((1 + ((r + s : ℕ) : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hfin_lhs : IsFiniteMeasure (((baMeasure.restrict E₂)[| E₂]).map
      (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))) := inferInstance
  have hexp_lhs := integrable_exp_abs_prod_of_forall_integral_pow_eq hae_nonneg
    hexp_adamEve_prod hmom_pos hmom
  exact measure_prod_eq_of_forall_integral_pow_eq hexp_lhs hexp_adamEve_prod hmom

private theorem lem_limit_degree_distribution_one :
    ((baMeasure.restrict {ω : BAHistory | ω 2 = 1})[| {ω : BAHistory | ω 2 = 1}]).map
        (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω)) =
      adamEveLimitMeasure.map (fun p ↦ (eveLimitDegreeFun p, adamLimitDegreeFun p)) := by
  let E₁ : Set BAHistory := {ω : BAHistory | ω 2 = 1}
  have hE₁_meas : MeasurableSet E₁ := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω 2) ⁻¹' ({1} : Set ℕ))
    exact measurable_pi_apply 2 (measurableSet_singleton 1)
  have hE₁_fil : MeasurableSet[baFiltration 2] E₁ := by
    rw [baFiltration_apply]
    refine ⟨{x : (i : ↥(Finset.Iic 2)) → ℕ | x ⟨2, Finset.mem_Iic.2 le_rfl⟩ = 1}, ?_, ?_⟩
    · change MeasurableSet ((fun x : (i : ↥(Finset.Iic 2)) → ℕ ↦
        x ⟨2, Finset.mem_Iic.2 le_rfl⟩) ⁻¹' ({1} : Set ℕ))
      exact measurable_pi_apply _ (measurableSet_singleton 1)
    · ext ω; simp [E₁]
  have hE₁_real : baMeasure.real E₁ = 1 / 2 := baMeasure_real_eval_two_eq 1 (Or.inl rfl)
  have hcond_eq : (baMeasure.restrict E₁)[| E₁] = (2 : ℝ≥0∞) • (baMeasure.restrict E₁) := by
    rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE₁_meas,
      Set.inter_self]
    have hmeas_E₁ : baMeasure E₁ = ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure E₁), ← measureReal_def, hE₁_real]
    rw [hmeas_E₁, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      one_div, inv_inv]
  have hmap_meas : Measurable (fun ω : BAHistory ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω)) :=
    (measurable_baLimitDegree 1).prodMk (measurable_baLimitDegree 2)
  have hae_nonneg : ∀ᵐ q : ℝ × ℝ ∂(((baMeasure.restrict E₁)[| E₁]).map
      (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))), 0 ≤ q.1 ∧ 0 ≤ q.2 := by
    have hset_nn : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd)
    rw [ae_map_iff hmap_meas.aemeasurable hset_nn, hcond_eq, ae_iff, smul_apply,
      Measure.restrict_apply' hE₁_meas]
    have hnull :
        baMeasure ({ω : BAHistory | ¬ (0 ≤ baLimitDegree 1 ω ∧ 0 ≤ baLimitDegree 2 ω)} ∩ E₁) =
          0 := by
      refine measure_mono_null Set.inter_subset_left (ae_iff.1 ?_)
      filter_upwards [ae_baLimitDegree_nonneg] with ω hω
      exact ⟨hω 1 le_rfl, hω 2 (by omega)⟩
    have hnull' :
        baMeasure ({a : BAHistory | 0 ≤ baLimitDegree 1 a → baLimitDegree 2 a < 0} ∩ E₁) =
          0 := by
      simpa only [not_and, not_le] using hnull
    simp [hnull']
  have hmom : ∀ r s : ℕ,
      ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
          (((baMeasure.restrict E₁)[| E₁]).map
            (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))) =
        ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
          (adamEveLimitMeasure.map (fun p ↦ (eveLimitDegreeFun p, adamLimitDegreeFun p))) := by
    intro r s
    rw [integral_map hmap_meas.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop),
      hcond_eq, integral_smul_measure]
    simp only [ENNReal.toReal_ofNat]
    have hlim_int := tendsto_setIntegral_jointRisingFact_div_alpha_pow (i := 1) (j := 2)
      le_rfl (by omega) (by omega) r s hE₁_meas
    have hexact : ∀ n ≥ 3,
        (∫ ω in E₁,
            risingFact (baDegree ω 1 n : ℝ) r * risingFact (baDegree ω 2 n : ℝ) s ∂baMeasure) /
          (baAlpha n * Real.sqrt Real.pi) ^ (r + s) =
          (1 / 2 : ℝ) * (s.factorial : ℝ) * ((r + 1).factorial : ℝ) *
            (1 / (1 + ((s : ℝ) + (r : ℝ)) / 2)) *
            (baPochhammerSeq n (r + s) / (baAlpha n * Real.sqrt Real.pi) ^ (r + s)) := by
      intro n hn
      have hrec := setIntegral_jointRisingFact_eq_of_le (k := 3) (n := n) (i := 1) (j := 2)
        (r := r) (s := s) (by omega) hn le_rfl (by omega) (by omega) (by omega) (by omega) hE₁_fil
      have hae3 : (fun ω : BAHistory ↦
          risingFact (baDegree ω 1 3 : ℝ) r * risingFact (baDegree ω 2 3 : ℝ) s) =ᵐ[
            baMeasure.restrict E₁]
            fun _ ↦ ((r + 1).factorial : ℝ) * (s.factorial : ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hE₁_meas]
        filter_upwards [ae_baHistoryValid] with ω hvalid hωE
        obtain ⟨hd1, hd2⟩ := (baDegree_three_of_eval_two hvalid).2 hωE
        rw [hd1, hd2, Nat.cast_one, Nat.cast_ofNat, risingFact_natCast_eq_factorial,
          risingFact_two_eq_factorial]
      rw [integral_congr_ae hae3, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, ← measureReal_def, hE₁_real] at hrec
      rw [hrec]
      have hp3 : baPochhammerSeq 3 (r + s) = 1 + ((s : ℝ) + (r : ℝ)) / 2 := by
        rw [baPochhammerSeq_succ (by omega), baPochhammerSeq_two, mul_one]
        push_cast
        ring
      rw [hp3]
      have hne_p3 : 1 + ((s : ℝ) + (r : ℝ)) / 2 ≠ 0 := by positivity
      have hne_a : (baAlpha n * Real.sqrt Real.pi) ^ (r + s) ≠ 0 :=
        pow_ne_zero _ (mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)).ne'
      field_simp [hne_p3, hne_a]
    have hlim_val :
        ∫ ω in E₁, (baLimitDegree 1 ω) ^ r * (baLimitDegree 2 ω) ^ s ∂baMeasure =
          (1 / 2 : ℝ) * (s.factorial : ℝ) * ((r + 1).factorial : ℝ) *
            (1 / (1 + ((s : ℝ) + (r : ℝ)) / 2)) *
            ((1 / ((r + s).factorial : ℝ)) *
              (Real.Gamma ((1 + ((r + s : ℕ) : ℝ)) / 2) / Real.Gamma (1 / 2))) := by
      refine tendsto_nhds_unique hlim_int ?_
      refine Tendsto.congr' (EventuallyEq.symm ?_)
        ((tendsto_baPochhammerSeq_div_alpha_pow (r + s)).const_mul
          ((1 / 2 : ℝ) * (s.factorial : ℝ) * ((r + 1).factorial : ℝ) *
            (1 / (1 + ((s : ℝ) + (r : ℝ)) / 2))))
      filter_upwards [eventually_ge_atTop 3] with n hn using hexact n hn
    have hswap_int :
        ∫ p : ℝ × ℝ × ℝ,
            (eveLimitDegreeFun p) ^ r * (adamLimitDegreeFun p) ^ s ∂adamEveLimitMeasure =
          ∫ p : ℝ × ℝ × ℝ,
            (adamLimitDegreeFun p) ^ s * (eveLimitDegreeFun p) ^ r ∂adamEveLimitMeasure := by
      congr 1; ext p; ring
    rw [hlim_val, hswap_int, integral_adamEve_pow, Nat.add_comm r s]
    ring
  have hexp_rhs : ∃ a : ℝ, 0 < a ∧
      Integrable (fun q : ℝ × ℝ ↦ Real.exp (a * (|q.1| + |q.2|)))
        (adamEveLimitMeasure.map (fun p ↦ (eveLimitDegreeFun p, adamLimitDegreeFun p))) := by
    obtain ⟨a, ha, hint⟩ := hexp_adamEve_prod
    refine ⟨a, ha, ?_⟩
    rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hint ⊢
    simpa only [Function.comp_def, add_comm] using hint
  have hmom_pos : ∀ r s : ℕ,
      0 < ∫ q : ℝ × ℝ, q.1 ^ r * q.2 ^ s ∂
        (adamEveLimitMeasure.map (fun p ↦ (eveLimitDegreeFun p, adamLimitDegreeFun p))) := by
    intro r s
    rw [integral_map (by fun_prop) (by fun_prop)]
    have hswap :
        ∫ p : ℝ × ℝ × ℝ,
            (eveLimitDegreeFun p) ^ r * (adamLimitDegreeFun p) ^ s ∂adamEveLimitMeasure =
          ∫ p : ℝ × ℝ × ℝ,
            (adamLimitDegreeFun p) ^ s * (eveLimitDegreeFun p) ^ r ∂adamEveLimitMeasure := by
      congr 1; ext p; ring
    rw [hswap, integral_adamEve_pow]
    have hfac1 : (0 : ℝ) < s.factorial := Nat.cast_pos.2 (Nat.factorial_pos s)
    have hfac2 : (0 : ℝ) < (r + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hfac3 : (0 : ℝ) < (s + r).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    have hg1 : 0 < Real.Gamma ((1 + ((s + r : ℕ) : ℝ)) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hfin_lhs : IsFiniteMeasure (((baMeasure.restrict E₁)[| E₁]).map
      (fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω))) := inferInstance
  have hexp_lhs :=
    integrable_exp_abs_prod_of_forall_integral_pow_eq hae_nonneg hexp_rhs hmom_pos hmom
  exact measure_prod_eq_of_forall_integral_pow_eq hexp_lhs hexp_rhs hmom

/-- **Exchangeability of Adam and Eve (`\label{eq:degreelimite}` / Section 2.2, lines 379–380)**:
for every `ε : ℝ`, the unconditional probability under `baMeasure` that
`D₁ * D₂² ≤ ε ∧ D₂ * D₁² ≤ ε` equals the corresponding probability under `adamEveLimitMeasure`. -/
theorem baMeasure_adam_eve_not_in_limit_packet_eq (ε : ℝ) :
    baMeasure.real
        {ω : BAHistory |
          baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ ε ∧
          baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ ε} =
      adamEveLimitMeasure.real
        {p : ℝ × ℝ × ℝ |
          adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
          eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε} := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 * q.2 ^ 2 ≤ ε ∧ q.2 * q.1 ^ 2 ≤ ε}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le (measurable_fst.mul (measurable_snd.pow_const 2)) measurable_const).inter
      (measurableSet_le (measurable_snd.mul (measurable_fst.pow_const 2)) measurable_const)
  let Φ : BAHistory → ℝ × ℝ := fun ω ↦ (baLimitDegree 1 ω, baLimitDegree 2 ω)
  have hΦ_meas : Measurable Φ := (measurable_baLimitDegree 1).prodMk (measurable_baLimitDegree 2)
  let E₁ : Set BAHistory := {ω : BAHistory | ω 2 = 1}
  let E₂ : Set BAHistory := {ω : BAHistory | ω 2 = 2}
  have hE₁_meas : MeasurableSet E₁ := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω 2) ⁻¹' ({1} : Set ℕ))
    exact measurable_pi_apply 2 (measurableSet_singleton 1)
  have hE₂_meas : MeasurableSet E₂ := by
    change MeasurableSet ((fun ω : BAHistory ↦ ω 2) ⁻¹' ({2} : Set ℕ))
    exact measurable_pi_apply 2 (measurableSet_singleton 2)
  have hdisj : Disjoint (Φ ⁻¹' S ∩ E₁) (Φ ⁻¹' S ∩ E₂) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hv1 : ω 2 = 1 := h1.2
    have hv2 : ω 2 = 2 := h2.2
    omega
  have hae_part : Φ ⁻¹' S =ᵐ[baMeasure] (Φ ⁻¹' S ∩ E₁) ∪ (Φ ⁻¹' S ∩ E₂) := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    have hpos := hvalid.pos (by omega : 1 ≤ 2)
    have hle := hvalid.le (by omega : 1 ≤ 2)
    constructor
    · intro hS
      have h12 : ω 2 = 1 ∨ ω 2 = 2 := by omega
      rcases h12 with h1 | h2
      · exact Or.inl ⟨hS, h1⟩
      · exact Or.inr ⟨hS, h2⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hsplit : baMeasure.real (Φ ⁻¹' S) =
      baMeasure.real (Φ ⁻¹' S ∩ E₁) + baMeasure.real (Φ ⁻¹' S ∩ E₂) := by
    rw [measureReal_congr hae_part,
      measureReal_union hdisj ((hΦ_meas hS_meas).inter hE₂_meas)]
  let ψ₂ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (adamLimitDegreeFun p, eveLimitDegreeFun p)
  let ψ₁ : ℝ × ℝ × ℝ → ℝ × ℝ := fun p ↦ (eveLimitDegreeFun p, adamLimitDegreeFun p)
  have hψ₂_meas : Measurable ψ₂ := by dsimp [ψ₂]; fun_prop
  have hψ₁_meas : Measurable ψ₁ := by dsimp [ψ₁]; fun_prop
  have hterm2 : baMeasure.real (Φ ⁻¹' S ∩ E₂) =
      (1 / 2 : ℝ) * adamEveLimitMeasure.real (ψ₂ ⁻¹' S) := by
    have hE₂_real : baMeasure.real E₂ = 1 / 2 := baMeasure_real_eval_two_eq 2 (Or.inr rfl)
    have hcond : (baMeasure.restrict E₂)[| E₂] = (2 : ℝ≥0∞) • (baMeasure.restrict E₂) := by
      rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE₂_meas,
        Set.inter_self]
      have hmeas_E₂ : baMeasure E₂ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure E₂), ← measureReal_def, hE₂_real]
      rw [hmeas_E₂, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div, inv_inv]
    have hlaw := lem_limit_degree_distribution
    have hev := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ.real S) hlaw
    rw [map_measureReal_apply hΦ_meas hS_meas, map_measureReal_apply hψ₂_meas hS_meas,
      hcond] at hev
    simp only [measureReal_def, smul_apply, Measure.restrict_apply' hE₂_meas, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hev
    rw [← measureReal_def, ← measureReal_def] at hev
    linarith
  have hterm1 : baMeasure.real (Φ ⁻¹' S ∩ E₁) =
      (1 / 2 : ℝ) * adamEveLimitMeasure.real (ψ₂ ⁻¹' S) := by
    have hE₁_real : baMeasure.real E₁ = 1 / 2 := baMeasure_real_eval_two_eq 1 (Or.inl rfl)
    have hcond : (baMeasure.restrict E₁)[| E₁] = (2 : ℝ≥0∞) • (baMeasure.restrict E₁) := by
      rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE₁_meas,
        Set.inter_self]
      have hmeas_E₁ : baMeasure E₁ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure E₁), ← measureReal_def, hE₁_real]
      rw [hmeas_E₁, ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        one_div, inv_inv]
    have hlaw := lem_limit_degree_distribution_one
    have hev := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ.real S) hlaw
    rw [map_measureReal_apply hΦ_meas hS_meas, map_measureReal_apply hψ₁_meas hS_meas,
      hcond] at hev
    simp only [measureReal_def, smul_apply, Measure.restrict_apply' hE₁_meas, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hev
    rw [← measureReal_def, ← measureReal_def] at hev
    have hpre_eq : ψ₁ ⁻¹' S = ψ₂ ⁻¹' S := by
      ext p
      simp only [Set.mem_preimage, S, ψ₁, ψ₂, Set.mem_ofPred_eq]
      exact and_comm
    rw [hpre_eq] at hev
    linarith
  rw [show {ω : BAHistory | baLimitDegree 1 ω * (baLimitDegree 2 ω) ^ 2 ≤ ε ∧
      baLimitDegree 2 ω * (baLimitDegree 1 ω) ^ 2 ≤ ε} = Φ ⁻¹' S by rfl,
    show {p : ℝ × ℝ × ℝ | adamLimitDegreeFun p * (eveLimitDegreeFun p) ^ 2 ≤ ε ∧
      eveLimitDegreeFun p * (adamLimitDegreeFun p) ^ 2 ≤ ε} = ψ₂ ⁻¹' S by rfl,
    hsplit, hterm1, hterm2]
  ring

end Lemma21

/-! ### 3. Lemma 3.1 (`\label{lem:lawdi}`) -/

section Lemma31

private lemma integral_beta_gg_prod_pow {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m < 2 * (k - 1))
    (r : ℕ) :
    ∫ p : ℝ × ℝ, ((1 - p.1) * p.2) ^ r ∂
      ((betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)) =
      (Real.Gamma ((m : ℝ) + (r : ℝ)) / Real.Gamma (m : ℝ)) *
        (Real.Gamma ((k : ℝ) - 1) * Real.Gamma (1 + (r : ℝ) / 2) /
          Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2)) *
        ((1 / (r.factorial : ℝ)) *
          (Real.Gamma ((1 + (r : ℝ)) / 2) / Real.Gamma (1 / 2))) := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hmk_real : (m : ℝ) < 2 * ((k : ℝ) - 1) := by
    have hlt : (m : ℝ) < ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_lt.2 hmk
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hlt
    exact hlt
  let a : ℝ := 2 * ((k : ℝ) - 1) - m
  let b : ℝ := (m : ℝ)
  let u : ℝ := 2 * (k : ℝ) - 1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := hm_pos
  have hu_pos : 0 < u := by dsimp [u]; linarith
  let _ := isProbabilityMeasureBeta ha_pos hb_pos
  let _ := isProbabilityMeasure_ggMeasure hu_pos zero_lt_two
  have hrew : (fun p : ℝ × ℝ ↦ ((1 - p.1) * p.2) ^ r) =
      fun p : ℝ × ℝ ↦ (1 - p.1) ^ r * p.2 ^ r := by
    ext p; exact mul_pow _ _ r
  rw [hrew, integral_prod_mul (f := fun x : ℝ ↦ (1 - x) ^ r) (g := fun y : ℝ ↦ y ^ r),
    integral_one_sub_pow_betaMeasure ha_pos hb_pos r,
    integral_pow_ggMeasure_two hu_pos r]
  have hab : a + b = 2 * ((k : ℝ) - 1) := by dsimp [a, b]; ring
  have hu0 : u / 2 = ((k : ℝ) - 1) + 1 / 2 := by dsimp [u]; ring
  have hur : (u + (r : ℝ)) / 2 = ((k : ℝ) - 1 + (r : ℝ) / 2) + 1 / 2 := by dsimp [u]; ring
  rw [hab, hu0, hur]
  have hdup1 := Real.Gamma_mul_Gamma_add_half ((k : ℝ) - 1)
  have hdup2 := Real.Gamma_mul_Gamma_add_half ((k : ℝ) - 1 + (r : ℝ) / 2)
  have hdup3 := Real.Gamma_mul_Gamma_add_half ((1 + (r : ℝ)) / 2)
  have harg3a : (1 + (r : ℝ)) / 2 + 1 / 2 = 1 + (r : ℝ) / 2 := by ring
  have harg3b : 2 * ((1 + (r : ℝ)) / 2) = (r : ℝ) + 1 := by ring
  have harg3c : 1 - ((r : ℝ) + 1) = -((r : ℝ)) := by ring
  rw [harg3a, harg3b, harg3c, Real.Gamma_nat_eq_factorial, ← Real.Gamma_one_half_eq] at hdup3
  have harg2a : 2 * ((k : ℝ) - 1 + (r : ℝ) / 2) = 2 * ((k : ℝ) - 1) + (r : ℝ) := by ring
  have harg2b : 1 - (2 * ((k : ℝ) - 1) + (r : ℝ)) = (1 - 2 * ((k : ℝ) - 1)) + (-((r : ℝ))) := by
    ring
  rw [harg2a, harg2b] at hdup2
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hγ_b : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb_pos).ne'
  have hγ_2k : Real.Gamma (2 * ((k : ℝ) - 1)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hγ_2kr : Real.Gamma (2 * ((k : ℝ) - 1) + (r : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hγ_k1 : Real.Gamma ((k : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
  have hγ_k1r : Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hγ_kh : Real.Gamma (((k : ℝ) - 1) + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hγ_12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  have hsqrt_eq : Real.sqrt Real.pi = Real.Gamma (1 / 2) := Real.Gamma_one_half_eq.symm
  rw [hsqrt_eq] at hdup1 hdup2
  have h2_add : (2 : ℝ) ^ ((1 - 2 * ((k : ℝ) - 1)) + (-((r : ℝ)))) =
      (2 : ℝ) ^ (1 - 2 * ((k : ℝ) - 1)) * (2 : ℝ) ^ (-((r : ℝ))) :=
    Real.rpow_add zero_lt_two _ _
  rw [h2_add] at hdup2
  dsimp [b]
  field_simp [hγ_b, hγ_2k, hγ_2kr, hγ_k1, hγ_k1r, hγ_kh, hγ_12, hfac_ne]
  have hs1 : (2 * ((k : ℝ) - 1) + (r : ℝ) + 1) / 2 = ((k : ℝ) - 1 + (r : ℝ) / 2) + 1 / 2 := by
    ring
  have hs2 : (2 * ((k : ℝ) - 1) + (r : ℝ)) / 2 = (k : ℝ) - 1 + (r : ℝ) / 2 := by ring
  have hs3 : (2 * ((k : ℝ) - 1) + 1) / 2 = ((k : ℝ) - 1) + 1 / 2 := by ring
  have hs4 : (2 + (r : ℝ)) / 2 = 1 + (r : ℝ) / 2 := by ring
  rw [hs1, hs2, hs3, hs4]
  calc
    Real.Gamma (2 * ((k : ℝ) - 1)) *
        Real.Gamma (((k : ℝ) - 1 + (r : ℝ) / 2) + 1 / 2) *
        Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2) * (r.factorial : ℝ) * Real.Gamma (1 / 2)
        = Real.Gamma (2 * ((k : ℝ) - 1)) *
            (Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2) *
              Real.Gamma (((k : ℝ) - 1 + (r : ℝ) / 2) + 1 / 2)) *
            ((r.factorial : ℝ) * Real.Gamma (1 / 2)) := by ring
    _ = Real.Gamma (2 * ((k : ℝ) - 1)) *
          (Real.Gamma (2 * ((k : ℝ) - 1) + (r : ℝ)) *
            ((2 : ℝ) ^ (1 - 2 * ((k : ℝ) - 1)) * (2 : ℝ) ^ (-((r : ℝ)))) *
            Real.Gamma (1 / 2)) *
          ((r.factorial : ℝ) * Real.Gamma (1 / 2)) := by rw [hdup2]
    _ = Real.Gamma (2 * ((k : ℝ) - 1) + (r : ℝ)) *
          (Real.Gamma (2 * ((k : ℝ) - 1)) * (2 : ℝ) ^ (1 - 2 * ((k : ℝ) - 1)) *
            Real.Gamma (1 / 2)) *
          ((r.factorial : ℝ) * (2 : ℝ) ^ (-((r : ℝ))) * Real.Gamma (1 / 2)) := by ring
    _ = Real.Gamma (2 * ((k : ℝ) - 1) + (r : ℝ)) *
          (Real.Gamma ((k : ℝ) - 1) * Real.Gamma (((k : ℝ) - 1) + 1 / 2)) *
          (Real.Gamma ((1 + (r : ℝ)) / 2) * Real.Gamma (1 + (r : ℝ) / 2)) := by
            rw [← hdup1, ← hdup3]
    _ = Real.Gamma (2 * ((k : ℝ) - 1) + (r : ℝ)) * Real.Gamma (((k : ℝ) - 1) + 1 / 2) *
          Real.Gamma ((k : ℝ) - 1) * Real.Gamma (1 + (r : ℝ) / 2) *
          Real.Gamma ((1 + (r : ℝ)) / 2) := by ring

/-- Conditional distribution of `baLimitDegree i` given any `baFiltration (k - 1)`-measurable
event `E ⊆ {ω | baDegree ω i k = m}` of positive probability (`\label{lem:lawdi}` with pre-`k`
filtration conditioning). -/
theorem cond_map_baLimitDegree_eq_of_subset {i k m : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hm1 : 1 ≤ m) (hmk : m < 2 * (k - 1)) {E : Set BAHistory}
    (hE_fil : MeasurableSet[baFiltration (k - 1)] E)
    (hE_sub : E ⊆ {ω : BAHistory | baDegree ω i k = m})
    (hpos : 0 < baMeasure.real E) :
    ((baMeasure.restrict E)[| E]).map (baLimitDegree i) =
      ((betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)).map
        (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) := by
  have hE_meas : MeasurableSet E := baFiltration.le (k - 1) E hE_fil
  have hE_ne : baMeasure.real E ≠ 0 := hpos.ne'
  have hE_top : baMeasure E ≠ ⊤ := measure_ne_top baMeasure E
  have hcond_eq : (baMeasure.restrict E)[| E] =
      (ENNReal.ofReal (baMeasure.real E))⁻¹ • (baMeasure.restrict E) := by
    rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE_meas,
      Set.inter_self, measureReal_def, ENNReal.ofReal_toReal hE_top]
  have hlim_meas : Measurable (baLimitDegree i) := measurable_baLimitDegree i
  have hae_nn : ∀ᵐ x : ℝ ∂(((baMeasure.restrict E)[| E]).map (baLimitDegree i)), 0 ≤ x := by
    rw [ae_map_iff hlim_meas.aemeasurable measurableSet_Ici, hcond_eq, ae_iff, smul_apply,
      Measure.restrict_apply' hE_meas]
    have hnull : baMeasure ({ω : BAHistory | ¬ (0 ≤ baLimitDegree i ω)} ∩ E) = 0 := by
      refine measure_mono_null Set.inter_subset_left (ae_iff.1 ?_)
      filter_upwards [ae_baLimitDegree_nonneg] with ω hω
      exact hω i hi1
    have hnull' : baMeasure ({a : BAHistory | baLimitDegree i a < 0} ∩ E) = 0 := by
      simpa only [not_le] using hnull
    simp [hnull']
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have hmk_real : (m : ℝ) < 2 * ((k : ℝ) - 1) := by
    have hlt : (m : ℝ) < ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_lt.2 hmk
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hlt
    exact hlt
  let ν0 := (betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)
  let _ := isProbabilityMeasureBeta (by linarith : (0 : ℝ) < 2 * ((k : ℝ) - 1) - m) hm_pos
  let _ := isProbabilityMeasure_ggMeasure (by linarith : (0 : ℝ) < 2 * (k : ℝ) - 1) zero_lt_two
  let ν := ν0.map (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2)
  have hmom : ∀ r : ℕ, ∫ x : ℝ, x ^ r ∂(((baMeasure.restrict E)[| E]).map (baLimitDegree i)) =
      ∫ x : ℝ, x ^ r ∂ν := by
    intro r
    rw [integral_map hlim_meas.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop), hcond_eq, integral_smul_measure]
    have hinv_toReal : ((ENNReal.ofReal (baMeasure.real E))⁻¹).toReal = (baMeasure.real E)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]
    rw [hinv_toReal, smul_eq_mul]
    have hlim_int := tendsto_setIntegral_risingFact_div_alpha_pow hi1 r hE_meas
    have hexact : ∀ n ≥ k,
        (∫ ω in E, risingFact (baDegree ω i n : ℝ) r ∂baMeasure) /
          (baAlpha n * Real.sqrt Real.pi) ^ r =
          baMeasure.real E * (risingFact (m : ℝ) r / baPochhammerSeq k r) *
            (baPochhammerSeq n r / (baAlpha n * Real.sqrt Real.pi) ^ r) := by
      intro n hn
      have hrec := setIntegral_risingFact_eq_of_le (r := r) hk hn hi1 hik hE_fil
      have haek : (fun ω : BAHistory ↦ risingFact (baDegree ω i k : ℝ) r) =ᵐ[
          baMeasure.restrict E]
          fun _ ↦ risingFact (m : ℝ) r := by
        rw [Filter.EventuallyEq, ae_restrict_iff' hE_meas]
        exact Eventually.of_forall fun ω hωE ↦ by
          have hωE' : baDegree ω i k = m := hE_sub hωE
          rw [hωE']
      rw [integral_congr_ae haek, integral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply_univ, ← measureReal_def] at hrec
      rw [hrec]
      have hpk_ne : baPochhammerSeq k r ≠ 0 := (baPochhammerSeq_pos k r).ne'
      have hα_ne : (baAlpha n * Real.sqrt Real.pi) ^ r ≠ 0 :=
        pow_ne_zero r (mul_pos (baAlpha_pos n) (Real.sqrt_pos.2 Real.pi_pos)).ne'
      field_simp [hpk_ne, hα_ne]
    have hlim_val :
        ∫ ω in E, (baLimitDegree i ω) ^ r ∂baMeasure =
          baMeasure.real E * (risingFact (m : ℝ) r / baPochhammerSeq k r) *
            ((1 / (r.factorial : ℝ)) *
              (Real.Gamma ((1 + (r : ℝ)) / 2) / Real.Gamma (1 / 2))) := by
      refine tendsto_nhds_unique hlim_int ?_
      refine Tendsto.congr' (EventuallyEq.symm ?_)
        ((tendsto_baPochhammerSeq_div_alpha_pow r).const_mul
          (baMeasure.real E * (risingFact (m : ℝ) r / baPochhammerSeq k r)))
      filter_upwards [eventually_ge_atTop k] with n hn using hexact n hn
    rw [hlim_val, risingFact_pos_eq_gamma_div hm1 r, baPochhammerSeq_eq_gamma hk r,
      integral_beta_gg_prod_pow hk hm1 hmk r]
    have hγ1 : Real.Gamma ((k : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hk1_pos).ne'
    have hγ2 : Real.Gamma (1 + (r : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hγ3 : Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hE_ne, hγ1, hγ2, hγ3]
  have hν_exp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν := by
    obtain ⟨a, ha, hint⟩ := exists_pos_integrable_exp_abs_prod_one_sub_mul
      (by linarith : (0 : ℝ) < 2 * ((k : ℝ) - 1) - m) hm_pos
      (by linarith : (0 : ℝ) < 2 * (k : ℝ) - 1)
    refine ⟨a, ha, ?_⟩
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact hint
  have hν_pos : ∀ r : ℕ, 0 < ∫ x : ℝ, x ^ r ∂ν := by
    intro r
    rw [integral_map (by fun_prop) (by fun_prop), integral_beta_gg_prod_pow hk hm1 hmk r]
    have hγ1 : 0 < Real.Gamma ((m : ℝ) + (r : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have hγ2 : 0 < Real.Gamma (m : ℝ) := Real.Gamma_pos_of_pos hm_pos
    have hγ3 : 0 < Real.Gamma ((k : ℝ) - 1) := Real.Gamma_pos_of_pos hk1_pos
    have hγ4 : 0 < Real.Gamma (1 + (r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hγ5 : 0 < Real.Gamma ((k : ℝ) - 1 + (r : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hγ6 : 0 < Real.Gamma ((1 + (r : ℝ)) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hγ7 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hfac : (0 : ℝ) < r.factorial := Nat.cast_pos.2 (Nat.factorial_pos r)
    positivity
  have hfin_lhs : IsFiniteMeasure (((baMeasure.restrict E)[| E]).map (baLimitDegree i)) :=
    inferInstance
  have hexp_lhs := integrable_exp_abs_of_forall_integral_pow_eq hae_nn hν_exp hν_pos hmom
  exact measure_eq_of_forall_integral_pow_eq hexp_lhs hν_exp hmom

/-- **Lemma 3.1 (`\label{lem:lawdi}`)**: for `k ≥ 2`, `1 ≤ i ≤ k`, and `1 ≤ m < 2 * (k - 1)` with
`0 < baMeasure.real {ω | baDegree ω i k = m}`, the conditional distribution of `baLimitDegree i`
given `baDegree ω i k = m` equals the law of `(1 - B_{(m, k)}) * Z_k` where
`B_{(m, k)} ~ β(2(k - 1) - m, m)` and `Z_k ~ GG(2k - 1, 2)` are independent. -/
theorem lem_lawdi {i k m : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) (hm1 : 1 ≤ m)
    (hmk : m < 2 * (k - 1))
    (hpos : 0 < baMeasure.real {ω : BAHistory | baDegree ω i k = m}) :
    ((baMeasure.restrict {ω : BAHistory | baDegree ω i k = m})[|
        {ω : BAHistory | baDegree ω i k = m}]).map (baLimitDegree i) =
      ((betaMeasure (2 * ((k : ℝ) - 1) - m) m).prod (ggMeasure (2 * (k : ℝ) - 1) 2)).map
        (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) := by
  have hE_fil : MeasurableSet[baFiltration (k - 1)] {ω : BAHistory | baDegree ω i k = m} := by
    have heq : {ω : BAHistory | baDegree ω i k = m} =
        (fun ω ↦ (baDegree ω i k : ℝ)) ⁻¹' {(m : ℝ)} := by
      ext ω; simp [Nat.cast_inj]
    rw [heq]
    exact (stronglyMeasurable_baDegree i k (by omega)).measurable
      (measurableSet_singleton (m : ℝ))
  exact cond_map_baLimitDegree_eq_of_subset hk hi1 hik hm1 hmk hE_fil Set.Subset.rfl hpos

/-- Unconditional marginal limit degree distribution (`\label{lem:lawdi}`, `k = i, m = 1` for
`i ≥ 2`, and `k = 2, m = 1` for `i = 1`). -/
theorem law_baLimitDegree_eq {i : ℕ} (hi : 2 ≤ i) :
    baMeasure.map (baLimitDegree i) =
      ((betaMeasure (2 * (i : ℝ) - 3) 1).prod (ggMeasure (2 * (i : ℝ) - 1) 2)).map
        (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) := by
  have huniv : {ω : BAHistory | baDegree ω i i = 1} = Set.univ := by
    ext ω
    simp [baDegree_self_of_two_le ω hi]
  have hpos : 0 < baMeasure.real {ω : BAHistory | baDegree ω i i = 1} := by
    rw [huniv, probReal_univ]
    exact zero_lt_one
  have hlem := lem_lawdi (i := i) (k := i) (m := 1) hi (by omega) le_rfl le_rfl (by omega) hpos
  rw [huniv, Measure.restrict_univ, cond_univ] at hlem
  have hpar : 2 * ((i : ℝ) - 1) - ((1 : ℕ) : ℝ) = 2 * (i : ℝ) - 3 := by push_cast; ring
  rwa [hpar, Nat.cast_one] at hlem

/-- Unconditional marginal limit degree distribution for Adam (`i = 1`, where `d_1(2) = 1` a.s.). -/
theorem law_baLimitDegree_one_eq :
    baMeasure.map (baLimitDegree 1) =
      ((betaMeasure 1 1).prod (ggMeasure 3 2)).map (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2) := by
  let E : Set BAHistory := {ω : BAHistory | baDegree ω 1 2 = 1}
  have hE_meas : MeasurableSet E := by
    have heq : E = (fun ω : BAHistory ↦ (baDegree ω 1 2 : ℝ)) ⁻¹' {(1 : ℝ)} := by
      ext ω; simp [E]
    rw [heq]
    exact baFiltration.le (2 - 1) _
      ((stronglyMeasurable_baDegree 1 2 (by omega)).measurable (measurableSet_singleton (1 : ℝ)))
  have hE_ae : E =ᵐ[baMeasure] Set.univ := by
    filter_upwards [ae_baHistoryValid] with ω hvalid
    exact iff_true_intro (baDegree_two_two hvalid.one_eq).1
  have hE_real : baMeasure.real E = 1 := by
    rw [measureReal_congr hE_ae, probReal_univ]
  have hpos : 0 < baMeasure.real E := by rw [hE_real]; exact zero_lt_one
  have hlem := lem_lawdi (i := 1) (k := 2) (m := 1) le_rfl le_rfl (by omega) le_rfl (by omega) hpos
  have hrest : (baMeasure.restrict E)[| E] = baMeasure := by
    rw [ProbabilityTheory.cond, Measure.restrict_apply_self, Measure.restrict_restrict hE_meas,
      Set.inter_self,
      show baMeasure E = 1 by rw [← ENNReal.ofReal_toReal (measure_ne_top baMeasure E),
        ← measureReal_def, hE_real, ENNReal.ofReal_one],
      inv_one, one_smul, Measure.restrict_congr_set hE_ae, Measure.restrict_univ]
  rw [hrest] at hlem
  have hpar1 : 2 * (((2 : ℕ) : ℝ) - 1) - ((1 : ℕ) : ℝ) = 1 := by norm_num
  have hpar2 : 2 * ((2 : ℕ) : ℝ) - 1 = 3 := by norm_num
  rwa [hpar1, hpar2, Nat.cast_one] at hlem

end Lemma31

end Papers.arxiv_2303_04752

end
