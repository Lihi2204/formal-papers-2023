module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halil Yigit Oksuz, Fabio Molinari, Henning
   Sprekeler, Jörg Raisch, "Federated Learning in Wireless Networks via Over-the-Air
   Computations", arXiv:2305.04630 (v1), https://arxiv.org/abs/2305.04630v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04630.Preliminaries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Integration
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Convergence Analysis of the FedCOTA Algorithm

Formalization of the scalar contraction factor `C_k = 1 - η(k) μ`, the asymptotic product and
step-size-squared decay lemmas, the one-step and unrolled mean-squared error recurrences, and the
main convergence theorem from Section III-C and the Appendix of
Halil Yigit Oksuz, Fabio Molinari, Henning Sprekeler, and Jörg Raisch,
*Federated Learning in Wireless Networks via Over-the-Air Computations* (`arXiv:2305.04630v1`).

## Main declarations

- `contractionFactor`: Scalar contraction factor `C_k = 1 - η(k) μ` with monotonicity and bounds
  `0 ≤ C_k < 1` and `0 < C_k` for `k ≥ 1`.
- `tendsto_contractionFactor_pow_self_zero`: Lemma 3, `lim_{k → ∞} (C_k)^k = 0`.
- `tendsto_prod_contractionFactor_zero`: Lemma 4, `lim_{k → ∞} ∏_{t=0}^{k-1} C_t = 0`.
- `Papers.arxiv_2305_04630.weightedStepSizeSqSum`,
  `Papers.arxiv_2305_04630.tendsto_weightedStepSizeSqSum_zero`: Lemma 5
  ( and Appendix),
  `lim_{k → ∞} (∑_{t=0}^{k-2} (∏_{l=t+1}^{k-1} C_l) η^2(t) + η^2(k-1)) = 0`.
- `Papers.arxiv_2305_04630.norm_fedCotaStep_sub_sq_le`,
  `Papers.arxiv_2305_04630.integral_norm_fedCotaIterate_succ_sub_sq_le`,
  `Papers.arxiv_2305_04630.integral_norm_fedCotaIterate_sub_sq_le_unrolled`: One-step and
  unrolled mean-squared error recurrences ( through
  ).
- `tendsto_integral_norm_fedCotaIterate_sub_sq_zero`: Theorem 1, proving `∃ θ* ∈ Θ*, lim_{k → ∞}
  E[‖θ(k) - θ*‖^2] = 0`.

## Source correspondence

- : `contractionFactor`, `contractionFactor_nonneg`, `contractionFactor_lt_one`,
  `contractionFactor_strictMono`, `contractionFactor_pos_of_pos`.
- : `tendsto_contractionFactor_pow_self_zero`.
- : `tendsto_prod_contractionFactor_zero`.
- , ,
  , , ,
  , ,
  , : `weightedStepSizeSqSum`,
  `tendsto_weightedStepSizeSqSum_zero`, `errata_lemma5_nonzero_limit_counterexample`.
- , , ,
  , , ,
  , , ,
  : `norm_fedCotaStep_sub_sq_le`,
  `integral_norm_fedCotaIterate_succ_sub_sq_le`,
  `integral_norm_fedCotaIterate_sub_sq_le_unrolled`,
  `tendsto_integral_norm_fedCotaIterate_sub_sq_zero`.

## Formalization Notes

- In  (`main.tex:438`), the statement says the sequence
  "converges to an arbitrarily small positive value `ε`", whereas the Appendix proof
  (`main.tex:609-680`) bounds the limit superior by `ε / μ` for arbitrary `ε > 0`, establishing
  convergence to `0` (`tendsto_weightedStepSizeSqSum_zero`) and refuting convergence to any
  positive `ε > 0` (`errata_lemma5_nonzero_limit_counterexample`).
- In the Appendix (`main.tex:667` and `main.tex:676`), `η^2(t)` is written with typos as
  `η^2(k)` inside the sum over `t` and as `η(t)` in the final display; the formal proof uses the
  exact expression `η^2(t)` from .
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2305_04630

section ContractionSequence

/-- Scalar contraction factor `C_k = 1 - η(k) μ`. -/
noncomputable def contractionFactor (η_c μ : ℝ) (k : ℕ) : ℝ :=
  1 - polyakStepSize η_c k * μ

/-- Definitional unfolding of `contractionFactor`. -/
theorem contractionFactor_def (η_c μ : ℝ) (k : ℕ) :
    contractionFactor η_c μ k = 1 - polyakStepSize η_c k * μ :=
  rfl

/-- Nonnegativity `0 ≤ C_k` when `0 ≤ η_c`, `0 ≤ μ`, and `η_c * μ ≤ 1`. -/
theorem contractionFactor_nonneg {η_c μ : ℝ} (hη : 0 ≤ η_c) (hμ : 0 ≤ μ) (hprod : η_c * μ ≤ 1)
    (k : ℕ) :
    0 ≤ contractionFactor η_c μ k := by
  rw [contractionFactor_def]
  have hle0 : polyakStepSize η_c k ≤ η_c := by
    have h0 := polyakStepSize_antitone hη (Nat.zero_le k)
    simpa [polyakStepSize_def] using h0
  nlinarith

/-- Strict upper bound `C_k < 1` when `0 < η_c` and `0 < μ`. -/
theorem contractionFactor_lt_one {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ) (k : ℕ) :
    contractionFactor η_c μ k < 1 := by
  rw [contractionFactor_def]
  have := polyakStepSize_pos hη k
  nlinarith

/-- Strict monotonicity of `C_k` in `k` when `0 < η_c` and `0 < μ`. -/
theorem contractionFactor_strictMono {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ) :
    StrictMono (contractionFactor η_c μ) := by
  intro a b hab
  simp only [contractionFactor_def]
  have := polyakStepSize_strictAnti hη hab
  nlinarith

/-- Strict positivity `0 < C_k` for all `k ≥ 1` when `0 < η_c`, `0 < μ`, and `η_c * μ ≤ 1`. -/
theorem contractionFactor_pos_of_pos {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ) (hprod : η_c * μ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < contractionFactor η_c μ k :=
  lt_of_le_of_lt (contractionFactor_nonneg hη.le hμ.le hprod 0)
    (contractionFactor_strictMono hη hμ hk)

private lemma tendsto_natCast_div_sqrt_add_one_atTop :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / Real.sqrt ((k : ℝ) + 1)) atTop atTop := by
  have hhalf : Tendsto (fun k : ℕ ↦ (1 / Real.sqrt 2) * Real.sqrt (k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hsq_le : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2_pos : 0 < Real.sqrt 2 * Real.sqrt (k : ℝ) := by positivity
  calc (1 / Real.sqrt 2) * Real.sqrt (k : ℝ)
      = (k : ℝ) / (Real.sqrt 2 * Real.sqrt (k : ℝ)) := by
        rw [eq_div_iff h2_pos.ne']
        calc (1 / Real.sqrt 2) * Real.sqrt (k : ℝ) * (Real.sqrt 2 * Real.sqrt (k : ℝ))
            = ((1 / Real.sqrt 2) * Real.sqrt 2) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
              ring
          _ = 1 * (k : ℝ) := by
              rw [one_div_mul_cancel (by positivity), Real.mul_self_sqrt hk_pos.le]
          _ = (k : ℝ) := one_mul _
    _ ≤ (k : ℝ) / Real.sqrt ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left hk_pos.le hsqrt_pos hsq_le

/-- Lemma 3: under Assumption 3 (`0 < η_c`, `0 < μ`, `η_c * μ ≤ 1`),
`lim_{k → ∞} (C_k)^k = 0`. -/
theorem tendsto_contractionFactor_pow_self_zero {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    (hprod : η_c * μ ≤ 1) :
    Tendsto (fun k : ℕ ↦ contractionFactor η_c μ k ^ k) atTop (nhds 0) := by
  have hexp_lim :
      Tendsto (fun k : ℕ ↦ Real.exp (-(η_c * μ) * ((k : ℝ) / Real.sqrt ((k : ℝ) + 1))))
        atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_natCast_div_sqrt_add_one_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim (fun k ↦ ?_)
    (fun k ↦ ?_)
  · exact pow_nonneg (contractionFactor_nonneg hη.le hμ.le hprod k) k
  · have hle_exp : contractionFactor η_c μ k ≤ Real.exp (-(polyakStepSize η_c k * μ)) := by
      rw [contractionFactor_def, sub_eq_add_neg, add_comm]
      exact Real.add_one_le_exp _
    calc contractionFactor η_c μ k ^ k
        ≤ Real.exp (-(polyakStepSize η_c k * μ)) ^ k :=
          pow_le_pow_left₀ (contractionFactor_nonneg hη.le hμ.le hprod k) hle_exp k
      _ = Real.exp ((k : ℝ) * -(polyakStepSize η_c k * μ)) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (-(η_c * μ) * ((k : ℝ) / Real.sqrt ((k : ℝ) + 1))) := by
          rw [polyakStepSize_def]
          congr 1
          ring

/-- Lemma 4: under Assumption 3,
`lim_{k → ∞} ∏_{t=0}^{k-1} C_t = 0`. -/
theorem tendsto_prod_contractionFactor_zero {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    (hprod : η_c * μ ≤ 1) :
    Tendsto (fun k : ℕ ↦ ∏ t ∈ Finset.range k, contractionFactor η_c μ t) atTop (nhds 0) := by
  have hexp_lim :
      Tendsto (fun k : ℕ ↦ Real.exp (-μ * ∑ t ∈ Finset.range k, polyakStepSize η_c t))
        atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_sum_polyakStepSize_atTop hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim (fun k ↦ ?_)
    (fun k ↦ ?_)
  · exact Finset.prod_nonneg fun t _ ↦ contractionFactor_nonneg hη.le hμ.le hprod t
  · calc ∏ t ∈ Finset.range k, contractionFactor η_c μ t
        ≤ ∏ t ∈ Finset.range k, Real.exp (-(polyakStepSize η_c t * μ)) := by
          gcongr with t _
          · exact fun t _ ↦ contractionFactor_nonneg hη.le hμ.le hprod t
          · rw [contractionFactor_def, sub_eq_add_neg, add_comm]
            exact Real.add_one_le_exp _
      _ = Real.exp (∑ t ∈ Finset.range k, -(polyakStepSize η_c t * μ)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-μ * ∑ t ∈ Finset.range k, polyakStepSize η_c t) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Residual step-size-squared sum
`∑_{t=0}^{k-2} (∏_{l=t+1}^{k-1} C_l) η^2(t) + η^2(k-1)` from Lemma 5. -/
noncomputable def weightedStepSizeSqSum (η_c μ : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (k - 1),
    (∏ l ∈ Finset.Ico (t + 1) k, contractionFactor η_c μ l) * polyakStepSize η_c t ^ 2 +
    polyakStepSize η_c (k - 1) ^ 2

/-- Definitional unfolding of `weightedStepSizeSqSum`. -/
theorem weightedStepSizeSqSum_def (η_c μ : ℝ) (k : ℕ) :
    weightedStepSizeSqSum η_c μ k =
      ∑ t ∈ Finset.range (k - 1),
        (∏ l ∈ Finset.Ico (t + 1) k, contractionFactor η_c μ l) * polyakStepSize η_c t ^ 2 +
        polyakStepSize η_c (k - 1) ^ 2 :=
  rfl

private theorem weightedStepSizeSqSum_eq_sum_range (η_c μ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    weightedStepSizeSqSum η_c μ k =
      ∑ t ∈ Finset.range k,
        (∏ l ∈ Finset.Ico (t + 1) k, contractionFactor η_c μ l) * polyakStepSize η_c t ^ 2 := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [weightedStepSizeSqSum_def]
  conv_rhs => rw [hk_eq, Finset.sum_range_succ]
  simp [Nat.sub_add_cancel hk]

private theorem weightedStepSizeSqSum_le_pow_sum {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    (hprod : η_c * μ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    weightedStepSizeSqSum η_c μ k ≤
      ∑ t ∈ Finset.range k, contractionFactor η_c μ (k - 1) ^ (k - t - 1) *
        polyakStepSize η_c t ^ 2 := by
  rw [weightedStepSizeSqSum_eq_sum_range η_c μ hk]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht_lt : t < k := Finset.mem_range.mp ht
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hprod_le :
      ∏ l ∈ Finset.Ico (t + 1) k, contractionFactor η_c μ l ≤
        ∏ _l ∈ Finset.Ico (t + 1) k, contractionFactor η_c μ (k - 1) := by
    gcongr with l hl
    · exact fun l _ ↦ contractionFactor_nonneg hη.le hμ.le hprod l
    · have hl_le : l ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hl).2
      exact (contractionFactor_strictMono hη hμ).monotone hl_le
  rw [Finset.prod_const, Nat.card_Ico] at hprod_le
  have hcard : k - (t + 1) = k - t - 1 := by omega
  rwa [hcard] at hprod_le

private theorem stepSize_sq_le_of_ge_half {η_c μ δ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    {t k : ℕ} (ht : k / 2 ≤ t) (hk : 2 ≤ k) (hsmall : polyakStepSize η_c t ≤ δ) :
    polyakStepSize η_c t ^ 2 ≤
      (Real.sqrt 2 * ((1 - contractionFactor η_c μ (k - 1)) / μ)) * δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq_le : Real.sqrt (k : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((t : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (k : ℝ) ≤ 2 * (t : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * t + 1)
    linarith
  have hsqrt_t : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hηt_le : polyakStepSize η_c t ≤ Real.sqrt 2 * polyakStepSize η_c (k - 1) := by
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    simp only [polyakStepSize_def, hkm1_cast]
    rw [div_le_iff₀ hsqrt_t]
    calc η_c
        = (η_c / Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) := (div_mul_cancel₀ _ hsqrt_k.ne').symm
      _ ≤ (η_c / Real.sqrt (k : ℝ)) * (Real.sqrt 2 * Real.sqrt ((t : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = Real.sqrt 2 * (η_c / Real.sqrt (k : ℝ)) * Real.sqrt ((t : ℝ) + 1) := by ring
  have hprev_eq : polyakStepSize η_c (k - 1) = (1 - contractionFactor η_c μ (k - 1)) / μ := by
    rw [contractionFactor_def]
    field_simp [hμ.ne']
    ring
  have hηt_bound1 :
      polyakStepSize η_c t ≤ Real.sqrt 2 * ((1 - contractionFactor η_c μ (k - 1)) / μ) := by
    rwa [hprev_eq] at hηt_le
  calc polyakStepSize η_c t ^ 2
      = polyakStepSize η_c t * polyakStepSize η_c t := sq _
    _ ≤ (Real.sqrt 2 * ((1 - contractionFactor η_c μ (k - 1)) / μ)) * δ :=
        mul_le_mul hηt_bound1 hsmall (polyakStepSize_nonneg hη.le t)
          (mul_nonneg (Real.sqrt_nonneg _)
            (div_nonneg (by linarith [contractionFactor_lt_one hη hμ (k - 1)]) hμ.le))

private theorem geom_sum_tail_le_one {r : ℝ} (hr0 : 0 ≤ r) (a b : ℕ) :
    (1 - r) * ∑ t ∈ Finset.Ico a b, r ^ (b - t - 1) ≤ 1 := by
  by_cases hab : a ≤ b
  · have hreindex :
        ∑ t ∈ Finset.Ico a b, r ^ (b - t - 1) = ∑ j ∈ Finset.range (b - a), r ^ j := by
      refine Finset.sum_nbij (fun t ↦ b - t - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro t ht
        simp only [Finset.mem_Ico] at ht
        exact Finset.mem_range.mpr (by omega)
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨b - 1 - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
        dsimp only
        omega
    rw [hreindex, mul_comm, geom_sum_mul_neg]
    have : 0 ≤ r ^ (b - a) := pow_nonneg hr0 _
    linarith
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hemp]

private lemma tendsto_half_mul_contractionFactor_pow_half_zero {η_c μ : ℝ} (hη : 0 < η_c)
    (hμ : 0 < μ) (hprod : η_c * μ ≤ 1) :
    Tendsto (fun k : ℕ ↦ ((k / 2 : ℕ) : ℝ) * contractionFactor η_c μ (k - 1) ^ (k / 2))
      atTop (nhds 0) := by
  let Q : ℝ := η_c * μ
  have hQ_pos : 0 < Q := mul_pos hη hμ
  let u : ℕ → ℝ := fun k ↦ Q * (((k / 2 : ℕ) : ℝ) / Real.sqrt (k : ℝ))
  have hu_atTop : Tendsto u atTop atTop := by
    have hhalf : Tendsto (fun k : ℕ ↦ (Q / 4) * Real.sqrt (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hhalf_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
      have : k ≤ 4 * (k / 2) := by omega
      have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    simp only [u]
    rw [mul_div_assoc', le_div_iff₀ hsqrt_pos]
    calc (Q / 4) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)
        = (Q / 4) * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
      _ = Q * ((k : ℝ) / 4) := by rw [Real.mul_self_sqrt hk_pos.le]; ring
      _ ≤ Q * ((k / 2 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hhalf_ge hQ_pos.le
  have hpoly_exp :
      Tendsto (fun k : ℕ ↦ (16 / Q ^ 2) * (u k ^ 2 * Real.exp (-u k))) atTop (nhds 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu_atTop
    simpa using hbase.const_mul (16 / Q ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpoly_exp ?_ ?_
  · filter_upwards with k
    exact mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (contractionFactor_nonneg hη.le hμ.le hprod (k - 1)) _)
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : (k - 1) + 1 = k := by omega
      exact_mod_cast this
    have hC_le_exp :
        contractionFactor η_c μ (k - 1) ≤ Real.exp (-(Q / Real.sqrt (k : ℝ))) := by
      rw [contractionFactor_def, polyakStepSize_def, hkm1_cast, sub_eq_add_neg, add_comm]
      have harg : -(η_c / Real.sqrt (k : ℝ) * μ) = -(Q / Real.sqrt (k : ℝ)) := by
        simp only [Q]; ring
      rw [harg]
      exact Real.add_one_le_exp _
    have hpow_le_exp :
        contractionFactor η_c μ (k - 1) ^ (k / 2) ≤ Real.exp (-u k) := by
      calc contractionFactor η_c μ (k - 1) ^ (k / 2)
          ≤ Real.exp (-(Q / Real.sqrt (k : ℝ))) ^ (k / 2) :=
            pow_le_pow_left₀ (contractionFactor_nonneg hη.le hμ.le hprod (k - 1)) hC_le_exp _
        _ = Real.exp (((k / 2 : ℕ) : ℝ) * -(Q / Real.sqrt (k : ℝ))) := by
            rw [← Real.exp_nat_mul]
        _ = Real.exp (-u k) := by
            simp only [u]; congr 1; ring
    have hhalf_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
      have : k ≤ 4 * (k / 2) := by omega
      have : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hhalf_le : ((k / 2 : ℕ) : ℝ) ≤ (16 / Q ^ 2) * u k ^ 2 := by
      have hsq : u k ^ 2 = Q ^ 2 * (((k / 2 : ℕ) : ℝ) ^ 2 / (k : ℝ)) := by
        dsimp only [u]
        rw [mul_pow, div_pow, Real.sq_sqrt hk_pos.le]
      rw [hsq]
      have hcancel : (16 / Q ^ 2) * (Q ^ 2 * (((k / 2 : ℕ) : ℝ) ^ 2 / (k : ℝ))) =
          16 * ((k / 2 : ℕ) : ℝ) ^ 2 / (k : ℝ) := by
        field_simp [hQ_pos.ne']
      rw [hcancel, le_div_iff₀ hk_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (k / 2)]
    exact (mul_le_mul hhalf_le hpow_le_exp
      (pow_nonneg (contractionFactor_nonneg hη.le hμ.le hprod _) _) (by positivity)).trans_eq
      (by ring)

/-- Lemma 5 (, Appendix): under Assumption 3,
`lim_{k → ∞} (∑_{t=0}^{k-2} (∏_{l=t+1}^{k-1} C_l) η^2(t) + η^2(k-1)) = 0`. -/
theorem tendsto_weightedStepSizeSqSum_zero {η_c μ : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    (hprod : η_c * μ ≤ 1) :
    Tendsto (weightedStepSizeSqSum η_c μ) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε_quarter : 0 < ε / 4 := by linarith
  let δ : ℝ := (ε / 4) * μ / Real.sqrt 2
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_polyakStepSize_zero η_c) δ hδ_pos
  let η0_sq : ℝ := polyakStepSize η_c 0 ^ 2
  have hη0_pos : 0 < η0_sq := sq_pos_of_pos (polyakStepSize_pos hη 0)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp
    (tendsto_half_mul_contractionFactor_pow_half_zero hη hμ hprod)
    ((ε / 4) / η0_sq) (by positivity)
  refine ⟨max (2 * K₀ + 2) (max K₁ 2), fun k hk ↦ ?_⟩
  have hk_ge_K0 : 2 * K₀ + 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ge_K1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_ge_2 : 2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : 1 ≤ k := by omega
  have hnonneg : 0 ≤ weightedStepSizeSqSum η_c μ k := by
    rw [weightedStepSizeSqSum_eq_sum_range η_c μ hk_pos]
    refine Finset.sum_nonneg fun t _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact Finset.prod_nonneg fun l _ ↦ contractionFactor_nonneg hη.le hμ.le hprod l
  have hsplit :
      weightedStepSizeSqSum η_c μ k ≤
        (∑ t ∈ Finset.range (k / 2),
          contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2) +
        (∑ t ∈ Finset.Ico (k / 2) k,
          contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2) := by
    refine (weightedStepSizeSqSum_le_pow_sum hη hμ hprod hk_pos).trans ?_
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : k / 2 ≤ k)]
  have hCkm1_nonneg : 0 ≤ contractionFactor η_c μ (k - 1) :=
    contractionFactor_nonneg hη.le hμ.le hprod (k - 1)
  have hCkm1_lt_one : contractionFactor η_c μ (k - 1) < 1 :=
    contractionFactor_lt_one hη hμ (k - 1)
  have hhead :
      ∑ t ∈ Finset.range (k / 2),
        contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2 ≤ ε / 4 := by
    have hterm : ∀ t ∈ Finset.range (k / 2),
        contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2 ≤
          contractionFactor η_c μ (k - 1) ^ (k / 2) * η0_sq := by
      intro t ht
      have ht_lt : t < k / 2 := Finset.mem_range.mp ht
      have hpow_le : contractionFactor η_c μ (k - 1) ^ (k - t - 1) ≤
          contractionFactor η_c μ (k - 1) ^ (k / 2) :=
        pow_le_pow_of_le_one hCkm1_nonneg hCkm1_lt_one.le (by omega)
      have hη_le : polyakStepSize η_c t ^ 2 ≤ η0_sq :=
        pow_le_pow_left₀ (polyakStepSize_nonneg hη.le t)
          (polyakStepSize_antitone hη.le (Nat.zero_le t)) 2
      exact mul_le_mul hpow_le hη_le (sq_nonneg _) (pow_nonneg hCkm1_nonneg _)
    have hsum_le :
        ∑ t ∈ Finset.range (k / 2),
          contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2 ≤
        (((k / 2 : ℕ) : ℝ) * contractionFactor η_c μ (k - 1) ^ (k / 2)) * η0_sq := by
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hdist_k := hK₁ k hk_ge_K1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hCkm1_nonneg _))] at hdist_k
    refine hsum_le.trans ?_
    rw [← le_div_iff₀ hη0_pos]
    exact hdist_k.le
  have htail :
      ∑ t ∈ Finset.Ico (k / 2) k,
        contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2 ≤ ε / 4 := by
    have hterm : ∀ t ∈ Finset.Ico (k / 2) k,
        contractionFactor η_c μ (k - 1) ^ (k - t - 1) * polyakStepSize η_c t ^ 2 ≤
          ((Real.sqrt 2 * ((1 - contractionFactor η_c μ (k - 1)) / μ)) * δ) *
            contractionFactor η_c μ (k - 1) ^ (k - t - 1) := by
      intro t ht
      have ht_ge : k / 2 ≤ t := (Finset.mem_Ico.mp ht).1
      have hdist_t := hK₀ t (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (polyakStepSize_nonneg hη.le t)] at hdist_t
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (stepSize_sq_le_of_ge_half hη hμ ht_ge hk_ge_2 hdist_t.le)
        (pow_nonneg hCkm1_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hfactor :
        (Real.sqrt 2 * ((1 - contractionFactor η_c μ (k - 1)) / μ)) * δ =
          (ε / 4) * (1 - contractionFactor η_c μ (k - 1)) := by
      simp only [δ]
      field_simp [hμ.ne']
    rw [hfactor, mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (geom_sum_tail_le_one hCkm1_nonneg (k / 2) k) hε_quarter.le).trans_eq ?_
    exact mul_one _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Counterexample witness for Lemma 5 (, `main.tex:438`):
under Assumption 3 (`0 < η_c`, `0 < μ`, `η_c * μ ≤ 1`), `weightedStepSizeSqSum η_c μ` converges to
`0` (`tendsto_weightedStepSizeSqSum_zero`), so it cannot converge to any positive `ε > 0`. -/
theorem errata_lemma5_nonzero_limit_counterexample {η_c μ ε : ℝ} (hη : 0 < η_c) (hμ : 0 < μ)
    (hprod : η_c * μ ≤ 1) (hε : 0 < ε) :
    ¬ Tendsto (weightedStepSizeSqSum η_c μ) atTop (nhds ε) := by
  intro hlim
  exact hε.ne' (tendsto_nhds_unique hlim (tendsto_weightedStepSizeSqSum_zero hη hμ hprod))

end ContractionSequence

section MainConvergenceTheorem

variable {m N : ℕ}

/-- Deterministic one-step squared-distance bound ( and
): for any `θ* ∈ Θ` and positive channel gains `α`,
`‖fedCotaStep ... θ - θ*‖^2 ≤ ‖θ - θ*‖^2 - 2 η ∑_i h_i ⟪∇ f_i(θ), θ - θ*⟫ + η^2 M^2`. -/
theorem norm_fedCotaStep_sub_sq_le [NeZero N]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} {α : Fin N → ℝ}
    (hα : ∀ i : Fin N, 0 < α i) {θ θ_star : EuclideanSpace ℝ (Fin m)}
    {η M : ℝ} (hM : ∀ i : Fin N, ‖gradient (f i) θ‖ ≤ M) (hstar : θ_star ∈ Θ) :
    ‖fedCotaStep Θ hne hcomp hconv f α η θ - θ_star‖ ^ 2 ≤
      ‖θ - θ_star‖ ^ 2 -
        2 * η * ∑ i : Fin N, normalizedChannel α i * inner ℝ (gradient (f i) θ) (θ - θ_star) +
        η ^ 2 * M ^ 2 := by
  have hsum_one : ∑ i : Fin N, normalizedChannel α i = 1 := sum_normalizedChannel_eq_one hα
  have hproj_le :
      ‖fedCotaStep Θ hne hcomp hconv f α η θ - θ_star‖ ≤
        ‖(∑ i : Fin N, normalizedChannel α i • fedCotaLocalUpdate f η θ i) - θ_star‖ := by
    rw [fedCotaStep_eq_weighted_sum]
    conv_lhs => rw [← GameTheory.hilbertProjection_eq_self hne hcomp hconv hstar]
    simpa [dist_eq_norm] using
      (GameTheory.lipschitzWith_one_hilbertProjection Θ hne hcomp hconv).dist_le_mul
        (∑ i : Fin N, normalizedChannel α i • fedCotaLocalUpdate f η θ i) θ_star
  have hvec_eq :
      (∑ i : Fin N, normalizedChannel α i • fedCotaLocalUpdate f η θ i) - θ_star =
        (θ - θ_star) - η • ∑ i : Fin N, normalizedChannel α i • gradient (f i) θ := by
    simp only [fedCotaLocalUpdate_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      hsum_one, one_smul, Finset.smul_sum, smul_smul, mul_comm η]
    abel
  have hsq_le :
      ‖fedCotaStep Θ hne hcomp hconv f α η θ - θ_star‖ ^ 2 ≤
        ‖(θ - θ_star) - η • ∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖ ^ 2 := by
    rw [← hvec_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
  have hexpand :
      ‖(θ - θ_star) - η • ∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖ ^ 2 =
        ‖θ - θ_star‖ ^ 2 -
          2 * η * ∑ i : Fin N, normalizedChannel α i * inner ℝ (gradient (f i) θ) (θ - θ_star) +
          η ^ 2 * ‖∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
      inner_sum]
    have hinner :
        2 * (η * ∑ i : Fin N, inner ℝ (θ - θ_star)
          (normalizedChannel α i • gradient (f i) θ)) =
        2 * η * ∑ i : Fin N, normalizedChannel α i * inner ℝ (gradient (f i) θ) (θ - θ_star) := by
      rw [← mul_assoc]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
    linarith
  have hgrad_norm :
      ‖∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖ ≤ M := by
    calc ‖∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖
        ≤ ∑ i : Fin N, ‖normalizedChannel α i • gradient (f i) θ‖ := norm_sum_le _ _
      _ = ∑ i : Fin N, normalizedChannel α i * ‖gradient (f i) θ‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (normalizedChannel_nonneg hα i)]
      _ ≤ ∑ i : Fin N, normalizedChannel α i * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hM i) (normalizedChannel_nonneg hα i)
      _ = M := by rw [← Finset.sum_mul, hsum_one, one_mul]
  have hlast_le :
      η ^ 2 * ‖∑ i : Fin N, normalizedChannel α i • gradient (f i) θ‖ ^ 2 ≤ η ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad_norm 2) (sq_nonneg η)
  linarith

private lemma integrable_norm_fedCotaIterate_sub_sq
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsComplete Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    (η_c : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin N → Ω → ℝ}
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    {θ_0 θ_star : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ_0 ∈ Θ) (hstar : θ_star ∈ Θ)
    {D_Θ : ℝ} (hdiam : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x - y‖ ≤ D_Θ) (k : ℕ) :
    Integrable (fun ω ↦ ‖fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω - θ_star‖ ^ 2) P := by
  have hm :
      Measurable (fun ω ↦ ‖fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω - θ_star‖ ^ 2) :=
    ((measurable_fedCotaIterate Θ hne hcomp hconv hf η_c hmeas θ_0 k).sub
      measurable_const).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable (max D_Θ 0 ^ 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hmem := fedCotaIterate_mem Θ hne hcomp hconv f η_c α hθ₀ k ω
  have hle : ‖fedCotaIterate Θ hne hcomp hconv f η_c α θ_0 k ω - θ_star‖ ≤ max D_Θ 0 :=
    (hdiam _ hmem _ hstar).trans (le_max_left _ _)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- One-step expected squared-error contraction:
`E[‖θ(k+1) - θ*‖^2] ≤ C_k E[‖θ(k) - θ*‖^2] + η^2(k) M^2`. -/
theorem integral_norm_fedCotaIterate_succ_sub_sq_le [NeZero N]
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsCompact Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {μ : Fin N → ℝ} (hstrong : ∀ i : Fin N, StrongConvexOn Θ (μ i) (f i))
    {M D_Θ η_c : ℝ} (hη : 0 < η_c)
    (hM : ∀ i : Fin N, ∀ θ ∈ Θ, ‖gradient (f i) θ‖ ≤ M)
    (hdiam : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x - y‖ ≤ D_Θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin N → Ω → ℝ}
    (hpos : ∀ t : ℕ, ∀ i : Fin N, ∀ ω : Ω, 0 < α t i ω)
    (hindep : iIndepFun (fun p : ℕ × Fin N ↦ α p.1 p.2) P)
    (hident : ∀ t : ℕ, ∀ i j : Fin N, IdentDistrib (α t i) (α t j) P P)
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    {θ_0 θ_star : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ_0 ∈ Θ)
    (hstar : θ_star ∈ optimalSet Θ f) (k : ℕ) :
    ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 (k + 1) ω - θ_star‖ ^ 2 ∂P ≤
      contractionFactor η_c ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) k *
        (∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω - θ_star‖ ^ 2 ∂P) +
        polyakStepSize η_c k ^ 2 * M ^ 2 := by
  let θk := fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k
  have hθk_meas : Measurable θk :=
    measurable_fedCotaIterate Θ hne hcomp.isComplete hconv hf η_c hmeas θ_0 k
  have hθk_mem : ∀ ω, θk ω ∈ Θ :=
    fun ω ↦ fedCotaIterate_mem Θ hne hcomp.isComplete hconv f η_c α hθ₀ k ω
  let Y : Fin N → Ω → ℝ := fun i ω ↦ inner ℝ (gradient (f i) (θk ω)) (θk ω - θ_star)
  let H : Fin N → Ω → ℝ := fun i ω ↦ normalizedChannel (fun j ↦ α k j ω) i
  have hY_cont : ∀ i : Fin N,
      Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ inner ℝ (gradient (f i) x) (x - θ_star)) :=
    fun i ↦ Continuous.inner
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
        ((hf i).continuous_fderiv one_ne_zero))
      (continuous_id.sub continuous_const)
  have hY_meas : ∀ i : Fin N, Measurable (Y i) := fun i ↦ (hY_cont i).measurable.comp hθk_meas
  have hH_meas : ∀ i : Fin N, Measurable (H i) := fun i ↦ measurable_normalizedChannel (hmeas k) i
  have hY_int : ∀ i : Fin N, Integrable (Y i) P := by
    intro i
    refine Integrable.of_bound (hY_meas i).aestronglyMeasurable (max M 0 * max D_Θ 0) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc |inner ℝ (gradient (f i) (θk ω)) (θk ω - θ_star)|
        ≤ ‖gradient (f i) (θk ω)‖ * ‖θk ω - θ_star‖ := abs_real_inner_le_norm _ _
      _ ≤ max M 0 * max D_Θ 0 :=
          mul_le_mul ((hM i _ (hθk_mem ω)).trans (le_max_left _ _))
            ((hdiam _ (hθk_mem ω) _ hstar.1).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
  have hHY_int : ∀ i : Fin N, Integrable (fun ω ↦ H i ω * Y i ω) P := by
    intro i
    refine Integrable.of_bound ((hH_meas i).mul (hY_meas i)).aestronglyMeasurable
      (1 * (max M 0 * max D_Θ 0)) ?_
    filter_upwards with ω
    rw [norm_mul, Real.norm_of_nonneg (normalizedChannel_nonneg (fun j ↦ hpos k j ω) i),
      Real.norm_eq_abs]
    refine mul_le_mul (normalizedChannel_le_one (fun j ↦ hpos k j ω) i) ?_ (abs_nonneg _)
      zero_le_one
    calc |inner ℝ (gradient (f i) (θk ω)) (θk ω - θ_star)|
        ≤ ‖gradient (f i) (θk ω)‖ * ‖θk ω - θ_star‖ := abs_real_inner_le_norm _ _
      _ ≤ max M 0 * max D_Θ 0 :=
          mul_le_mul ((hM i _ (hθk_mem ω)).trans (le_max_left _ _))
            ((hdiam _ (hθk_mem ω) _ hstar.1).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
  have hHY_exp : ∀ i : Fin N, ∫ ω, H i ω * Y i ω ∂P = (1 / (N : ℝ)) * ∫ ω, Y i ω ∂P := by
    intro i
    have hindep_i : IndepFun (Y i) (H i) P := by
      have hbase := fedCotaIterate_indep_normalizedChannel Θ hne hcomp.isComplete hconv hf η_c
        hindep hmeas θ_0 k i
      exact hbase.comp (hY_cont i).measurable measurable_id
    have hmul_eq := hindep_i.symm.integral_mul_eq_mul_integral
      (hH_meas i).aestronglyMeasurable (hY_meas i).aestronglyMeasurable
    have hindep_k : iIndepFun (fun j : Fin N ↦ α k j) P :=
      hindep.precomp (g := fun j : Fin N ↦ (k, j)) fun i j h ↦ (Prod.mk.inj h).2
    have hH_exp := integral_normalizedChannel_eq_inv_card (hpos k) hindep_k (hident k) (hmeas k) i
    simpa [H, hH_exp] using hmul_eq
  have hsum_HY_int : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ i ∈ s, H i ω * Y i ω) P ∧
        ∫ ω, ∑ i ∈ s, H i ω * Y i ω ∂P = ∑ i ∈ s, ∫ ω, H i ω * Y i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hHY_int a).add ih.1, by rw [integral_add (hHY_int a) ih.1, ih.2]⟩
  have hsum_Y_int : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ i ∈ s, Y i ω) P ∧
        ∫ ω, ∑ i ∈ s, Y i ω ∂P = ∑ i ∈ s, ∫ ω, Y i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ⟨(hY_int a).add ih.1, by rw [integral_add (hY_int a) ih.1, ih.2]⟩
  have hcross_eq :
      ∫ ω, ∑ i : Fin N, H i ω * Y i ω ∂P =
        ∫ ω, inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) ∂P := by
    rw [(hsum_HY_int Finset.univ).2]
    simp only [hHY_exp]
    rw [← Finset.mul_sum, ← (hsum_Y_int Finset.univ).2, ← integral_const_mul]
    congr 1
    funext ω
    rw [gradient_globalCost hf (θk ω), inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
  have hsq_int_k := integrable_norm_fedCotaIterate_sub_sq Θ hne hcomp.isComplete hconv hf η_c
    (P := P) hmeas hθ₀ hstar.1 hdiam k
  have hsq_int_k1 := integrable_norm_fedCotaIterate_sub_sq Θ hne hcomp.isComplete hconv hf η_c
    (P := P) hmeas hθ₀ hstar.1 hdiam (k + 1)
  have hstep_int :
      ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 (k + 1) ω - θ_star‖ ^ 2 ∂P ≤
        (∫ ω, ‖θk ω - θ_star‖ ^ 2 ∂P) -
          2 * polyakStepSize η_c k *
            (∫ ω, inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) ∂P) +
          polyakStepSize η_c k ^ 2 * M ^ 2 := by
    have hsq_int_k' : Integrable (fun ω ↦ ‖θk ω - θ_star‖ ^ 2) P := hsq_int_k
    have hsub_int :
        Integrable (fun ω ↦
          ‖θk ω - θ_star‖ ^ 2 - 2 * polyakStepSize η_c k * ∑ i : Fin N, H i ω * Y i ω) P :=
      hsq_int_k'.sub ((hsum_HY_int Finset.univ).1.const_mul _)
    have hrhs_int :
        Integrable (fun ω ↦
          (‖θk ω - θ_star‖ ^ 2 - 2 * polyakStepSize η_c k * ∑ i : Fin N, H i ω * Y i ω) +
            polyakStepSize η_c k ^ 2 * M ^ 2) P :=
      hsub_int.add (integrable_const _)
    have hmono := integral_mono hsq_int_k1 hrhs_int fun ω ↦
      norm_fedCotaStep_sub_sq_le Θ hne hcomp.isComplete hconv (fun i ↦ hpos k i ω)
        (fun i ↦ hM i _ (hθk_mem ω)) hstar.1
    have hrhs_eval :
        (∫ ω, ((‖θk ω - θ_star‖ ^ 2 -
            2 * polyakStepSize η_c k * ∑ i : Fin N, H i ω * Y i ω) +
            polyakStepSize η_c k ^ 2 * M ^ 2) ∂P) =
          (∫ ω, ‖θk ω - θ_star‖ ^ 2 ∂P) -
            2 * polyakStepSize η_c k *
              (∫ ω, inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) ∂P) +
            polyakStepSize η_c k ^ 2 * M ^ 2 := by
      rw [integral_add hsub_int (integrable_const _),
        integral_sub hsq_int_k' ((hsum_HY_int Finset.univ).1.const_mul _),
        integral_const_mul, hcross_eq, integral_const, (probReal_univ (μ := P)), one_smul]
    linarith
  let μ_avg : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, μ i
  have hL_strong : StrongConvexOn Θ μ_avg (globalCost f) :=
    strongConvexOn_globalCost hconv hstrong
  have hL_grad : ∀ z ∈ Θ, HasGradientAt (globalCost f) (gradient (globalCost f) z) z :=
    fun z _ ↦ ((contDiff_globalCost hf).differentiable one_ne_zero z).hasGradientAt
  have hsc_pt : ∀ ω,
      -inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) ≤
        -(μ_avg / 2) * ‖θk ω - θ_star‖ ^ 2 := by
    intro ω
    have htan := (strongConvexOn_iff_tangent_le_of_hasGradientAt hconv hL_grad).mp hL_strong
      (θk ω) (hθk_mem ω) θ_star hstar.1
    have hmin := globalCost_le_of_mem_optimalSet hcomp
      (fun i ↦ (hf i).continuous.continuousOn) hstar (hθk_mem ω)
    have hneg : inner ℝ (gradient (globalCost f) (θk ω)) (θ_star - θk ω) =
        -inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) := by
      rw [← neg_sub (θk ω) θ_star, inner_neg_right]
    have hnorm_symm : ‖θ_star - θk ω‖ ^ 2 = ‖θk ω - θ_star‖ ^ 2 := by rw [norm_sub_rev]
    rw [hneg, hnorm_symm] at htan
    linarith
  have hgrad_int :
      Integrable (fun ω ↦ inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star)) P := by
    have heq : (fun ω ↦ inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star)) =
        fun ω ↦ (1 / (N : ℝ)) * ∑ i : Fin N, Y i ω := by
      funext ω
      rw [gradient_globalCost hf (θk ω), inner_smul_left, starRingEnd_apply, star_trivial,
        sum_inner]
    rw [heq]
    exact (hsum_Y_int Finset.univ).1.const_mul _
  have hcross_bound :
      -(∫ ω, inner ℝ (gradient (globalCost f) (θk ω)) (θk ω - θ_star) ∂P) ≤
        -(μ_avg / 2) * ∫ ω, ‖θk ω - θ_star‖ ^ 2 ∂P := by
    rw [← integral_neg, ← integral_const_mul]
    exact integral_mono hgrad_int.neg (hsq_int_k.const_mul _) hsc_pt
  have hηk_pos : 0 < polyakStepSize η_c k := polyakStepSize_pos hη k
  rw [contractionFactor_def]
  change
    ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 (k + 1) ω - θ_star‖ ^ 2 ∂P ≤
      (1 - polyakStepSize η_c k * μ_avg) * (∫ ω, ‖θk ω - θ_star‖ ^ 2 ∂P) +
        polyakStepSize η_c k ^ 2 * M ^ 2
  nlinarith

/-- Unrolled mean-squared error recurrence for all `k ≥ 1`:
`E[‖θ(k) - θ*‖^2] ≤ (∏_{t=0}^{k-1} C_t) E[‖θ(0) - θ*‖^2] + M^2 weightedStepSizeSqSum(k)`. -/
theorem integral_norm_fedCotaIterate_sub_sq_le_unrolled [NeZero N]
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsCompact Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {μ : Fin N → ℝ} (hstrong : ∀ i : Fin N, StrongConvexOn Θ (μ i) (f i))
    (hμ_nonneg : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, μ i)
    {M D_Θ η_c : ℝ} (hη : 0 < η_c)
    (hprod : η_c * ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) ≤ 1)
    (hM : ∀ i : Fin N, ∀ θ ∈ Θ, ‖gradient (f i) θ‖ ≤ M)
    (hdiam : ∀ x ∈ Θ, ∀ y ∈ Θ, ‖x - y‖ ≤ D_Θ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin N → Ω → ℝ}
    (hpos : ∀ t : ℕ, ∀ i : Fin N, ∀ ω : Ω, 0 < α t i ω)
    (hindep : iIndepFun (fun p : ℕ × Fin N ↦ α p.1 p.2) P)
    (hident : ∀ t : ℕ, ∀ i j : Fin N, IdentDistrib (α t i) (α t j) P P)
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    {θ_0 θ_star : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ_0 ∈ Θ)
    (hstar : θ_star ∈ optimalSet Θ f) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω - θ_star‖ ^ 2 ∂P ≤
      (∏ t ∈ Finset.range k, contractionFactor η_c ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) t) *
        (∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 0 ω - θ_star‖ ^ 2 ∂P) +
        M ^ 2 * weightedStepSizeSqSum η_c ((1 / (N : ℝ)) * ∑ i : Fin N, μ i) k := by
  let μ_avg : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, μ i
  let C : ℕ → ℝ := contractionFactor η_c μ_avg
  let E : ℕ → ℝ := fun n ↦
    ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 n ω - θ_star‖ ^ 2 ∂P
  have hstep : ∀ n : ℕ, E (n + 1) ≤ C n * E n + polyakStepSize η_c n ^ 2 * M ^ 2 :=
    fun n ↦ integral_norm_fedCotaIterate_succ_sub_sq_le Θ hne hcomp hconv hf hstrong hη hM hdiam
      hpos hindep hident hmeas hθ₀ hstar n
  have hC_nonneg : ∀ n : ℕ, 0 ≤ C n :=
    fun n ↦ contractionFactor_nonneg hη.le hμ_nonneg hprod n
  change E k ≤ (∏ t ∈ Finset.range k, C t) * E 0 + M ^ 2 * weightedStepSizeSqSum η_c μ_avg k
  induction k, hk using Nat.le_induction with
  | base =>
      have h0 := hstep 0
      simp only [Finset.range_one, Finset.prod_singleton, weightedStepSizeSqSum_def, Nat.sub_self,
        Finset.range_zero, Finset.sum_empty, zero_add]
      linarith
  | succ k hk ih =>
      have h1 := hstep k
      have hprod_succ : C k * ∏ t ∈ Finset.range k, C t = ∏ t ∈ Finset.range (k + 1), C t := by
        rw [Finset.prod_range_succ, mul_comm]
      have h2 :
          C k * E k ≤
            (∏ t ∈ Finset.range (k + 1), C t) * E 0 +
              C k * (M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) := by
        calc C k * E k
            ≤ C k * ((∏ t ∈ Finset.range k, C t) * E 0 +
                M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) :=
              mul_le_mul_of_nonneg_left ih (hC_nonneg k)
          _ = (C k * ∏ t ∈ Finset.range k, C t) * E 0 +
                C k * (M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) := by ring
          _ = (∏ t ∈ Finset.range (k + 1), C t) * E 0 +
                C k * (M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) := by rw [hprod_succ]
      have hsum_step :
          C k * (M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) + polyakStepSize η_c k ^ 2 * M ^ 2 =
            M ^ 2 * weightedStepSizeSqSum η_c μ_avg (k + 1) := by
        rw [weightedStepSizeSqSum_eq_sum_range η_c μ_avg hk,
          weightedStepSizeSqSum_eq_sum_range η_c μ_avg (by omega : 1 ≤ k + 1),
          Finset.sum_range_succ]
        simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
        have hmul_sum :
            C k * ∑ t ∈ Finset.range k,
              (∏ l ∈ Finset.Ico (t + 1) k, C l) * polyakStepSize η_c t ^ 2 =
            ∑ t ∈ Finset.range k,
              (∏ l ∈ Finset.Ico (t + 1) (k + 1), C l) * polyakStepSize η_c t ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_lt : t < k := Finset.mem_range.mp ht
          have hIco : Finset.Ico (t + 1) (k + 1) = insert k (Finset.Ico (t + 1) k) := by
            ext l
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hIco, Finset.prod_insert (by simp)]
          ring
        calc C k * (M ^ 2 * ∑ t ∈ Finset.range k,
              (∏ l ∈ Finset.Ico (t + 1) k, C l) * polyakStepSize η_c t ^ 2) +
              polyakStepSize η_c k ^ 2 * M ^ 2
            = M ^ 2 * (C k * ∑ t ∈ Finset.range k,
                (∏ l ∈ Finset.Ico (t + 1) k, C l) * polyakStepSize η_c t ^ 2) +
              M ^ 2 * polyakStepSize η_c k ^ 2 := by ring
          _ = M ^ 2 * ((∑ t ∈ Finset.range k,
                (∏ l ∈ Finset.Ico (t + 1) (k + 1), C l) * polyakStepSize η_c t ^ 2) +
                polyakStepSize η_c k ^ 2) := by rw [hmul_sum, mul_add]
      change E (k + 1) ≤ (∏ t ∈ Finset.range (k + 1), C t) * E 0 +
        M ^ 2 * weightedStepSizeSqSum η_c μ_avg (k + 1)
      linarith

/-- Theorem 1: under Assumptions 1 (`ass:conset`), 2 (`ass:f_i`),
3 (`ass:step_size_TV`), and 4 (`ass:alphas`), there exists a constrained global minimizer
`θ* ∈ Θ*` (`optimalSet Θ f`) such that the FedCOTA iterates `θ(k)` converge to `θ*` in mean
square: `lim_{k → ∞} E[‖θ(k) - θ*‖^2] = 0`. -/
theorem tendsto_integral_norm_fedCotaIterate_sub_sq_zero [NeZero N]
    [MeasurableSpace (EuclideanSpace ℝ (Fin m))] [BorelSpace (EuclideanSpace ℝ (Fin m))]
    (Θ : Set (EuclideanSpace ℝ (Fin m))) (hne : Θ.Nonempty)
    (hcomp : IsCompact Θ) (hconv : Convex ℝ Θ)
    {f : Fin N → EuclideanSpace ℝ (Fin m) → ℝ} (hf : ∀ i : Fin N, ContDiff ℝ 1 (f i))
    {μ L : Fin N → ℝ}
    (hμ_pos : ∀ i : Fin N, 0 < μ i)
    (hstrong : ∀ i : Fin N, StrongConvexOn Θ (μ i) (f i))
    (hL_pos : ∀ i : Fin N, 0 < L i)
    (hlip : ∀ i : Fin N, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
      ‖gradient (f i) θ₁ - gradient (f i) θ₂‖ ≤ L i * ‖θ₁ - θ₂‖)
    {η_c : ℝ} (hη_pos : 0 < η_c)
    (hη_le : η_c ≤ 1 / ((1 / (N : ℝ)) * ∑ i : Fin N, L i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℕ → Fin N → Ω → ℝ}
    (hpos : ∀ t : ℕ, ∀ i : Fin N, ∀ ω : Ω, 0 < α t i ω)
    (hindep : iIndepFun (fun p : ℕ × Fin N ↦ α p.1 p.2) P)
    (hident : ∀ t : ℕ, ∀ i j : Fin N, IdentDistrib (α t i) (α t j) P P)
    (hmeas : ∀ t : ℕ, ∀ i : Fin N, Measurable (α t i))
    {θ_0 : EuclideanSpace ℝ (Fin m)} (hθ₀ : θ_0 ∈ Θ) :
    ∃ θ_star ∈ optimalSet Θ f,
      Tendsto (fun k : ℕ ↦
        ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω - θ_star‖ ^ 2 ∂P)
        atTop (nhds 0) := by
  obtain ⟨θ_star, hstar⟩ := exists_mem_optimalSet hne hcomp
    (fun i ↦ (hf i).continuous.continuousOn)
  refine ⟨θ_star, hstar, ?_⟩
  by_cases hsub : Subsingleton ↥Θ
  · have hzero : ∀ k : ℕ,
        ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω - θ_star‖ ^ 2 ∂P = 0 := by
      intro k
      have hpt : ∀ ω : Ω,
          ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω - θ_star‖ ^ 2 = 0 := by
        intro ω
        have hmem := fedCotaIterate_mem Θ hne hcomp.isComplete hconv f η_c α hθ₀ k ω
        let xSub : ↥Θ := ⟨fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω, hmem⟩
        let ySub : ↥Θ := ⟨θ_star, hstar.1⟩
        have heq : fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 k ω = θ_star :=
          Subtype.ext_iff.mp (Subsingleton.elim xSub ySub)
        simp [heq]
      simp [hpt]
    simp only [hzero]
    exact tendsto_const_nhds
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩, hne_sub⟩ := hsub.exists_pair_ne
    have hne_pts : θ₁ ≠ θ₂ := fun h ↦ hne_sub (Subtype.ext h)
    let μ_avg : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, μ i
    let L_avg : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, L i
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have hμ_avg_pos : 0 < μ_avg :=
      mul_pos (one_div_pos.mpr hN_pos) (Finset.sum_pos (fun i _ ↦ hμ_pos i) Finset.univ_nonempty)
    have hL_avg_pos : 0 < L_avg :=
      mul_pos (one_div_pos.mpr hN_pos) (Finset.sum_pos (fun i _ ↦ hL_pos i) Finset.univ_nonempty)
    have hμL : μ_avg ≤ L_avg :=
      strongConvex_le_lipschitz_gradient hconv hθ₁ hθ₂ hne_pts (contDiff_globalCost hf)
        hL_avg_pos.le (strongConvexOn_globalCost hconv hstrong)
        (lipschitzOn_gradient_globalCost hf hlip)
    have hη_le_inv_μ : η_c ≤ 1 / μ_avg :=
      stepSize_const_le_inv_strongConvex hconv hθ₁ hθ₂ hne_pts (contDiff_globalCost hf)
        hμ_avg_pos hL_avg_pos.le (strongConvexOn_globalCost hconv hstrong)
        (lipschitzOn_gradient_globalCost hf hlip) hη_le
    have hprod : η_c * μ_avg ≤ 1 := (le_div_iff₀ hμ_avg_pos).mp hη_le_inv_μ
    obtain ⟨M, _, hM⟩ := exists_gradient_bound_on_isCompact hcomp hf
    obtain ⟨D_Θ, _, hdiam⟩ := exists_diam_bound_on_isCompact hcomp
    let E0 : ℝ := ∫ ω, ‖fedCotaIterate Θ hne hcomp.isComplete hconv f η_c α θ_0 0 ω - θ_star‖ ^ 2 ∂P
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦
          (∏ t ∈ Finset.range k, contractionFactor η_c μ_avg t) * E0 +
            M ^ 2 * weightedStepSizeSqSum η_c μ_avg k) atTop (nhds 0) := by
      have h1 := (tendsto_prod_contractionFactor_zero hη_pos hμ_avg_pos hprod).mul_const E0
      have h2 := (tendsto_weightedStepSizeSqSum_zero hη_pos hμ_avg_pos hprod).const_mul (M ^ 2)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
    · filter_upwards with k
      exact integral_nonneg fun ω ↦ sq_nonneg _
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact integral_norm_fedCotaIterate_sub_sq_le_unrolled Θ hne hcomp hconv hf
        hstrong hμ_avg_pos.le hη_pos hprod hM hdiam hpos hindep hident hmeas hθ₀ hstar hk

end MainConvergenceTheorem

end Papers.arxiv_2305_04630
