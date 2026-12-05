module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2305_05565.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Deterministic Degree Bounds, LP Concentration, and Lambert W Bounds

Preliminary bounds on the fractional relaxation value `valLP` and integer optimal value `valIP` for
binary hitting-set incidence matrices, together with Hoorfar--Hassani bounds and identities for the
principal Lambert $W$ branch:
- **Deterministic degree lower bounds**: `(m : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A ≤ valIP A` and the
  real-valued ratio bound `(m : ℝ) / (dMax A : ℝ) ≤ (valLP A).toReal` on feasible instances.
- **High-probability upper bound on `valLP` and IP feasibility**: finite-sample binomial row-degree
  concentration for the uniform fractional candidate `x_j = 2 / (n p)` and stretched-exponential
  bounds under `IsBernoulliHSRegime`.
- **Lambert $W$ bounds, asymptotics, and variational identity**: the two-sided Hoorfar--Hassani
  inequality on `[exp 1, ∞)`, the asymptotic `W_0(x) = log x - log (log x) + o(1)`, and the fixed
  point identity `W_0(x) = log (x / W_0(x))` on `(0, ∞)` (in particular on `[(exp 1)⁻¹, ∞)`).

## Main declarations

- `Papers.arxiv_2305_05565.dMax_pos_of_isLPFeasible`,
  `Papers.arxiv_2305_05565.div_dMax_le_valLP`,
  `Papers.arxiv_2305_05565.div_dMax_le_toReal_valLP`,
  `Papers.arxiv_2305_05565.div_dMax_le_valIP`
- `Papers.arxiv_2305_05565.measureReal_valLP_le_two_div_p_of_two_le_mul`,
  `Papers.arxiv_2305_05565.exists_pos_measureReal_valLP_le_two_div_p`,
  `Papers.arxiv_2305_05565.exists_pos_measureReal_valLP_le_div_p`,
  `Papers.arxiv_2305_05565.exists_pos_measureReal_isIPFeasible`,
  `Papers.arxiv_2305_05565.holdsWHP_valLP_le_two_div_p`,
  `Papers.arxiv_2305_05565.holdsWHP_isIPFeasible`
- `Papers.arxiv_2305_05565.lambertW_ge_log_sub_log_log_add_div_two`,
  `Papers.arxiv_2305_05565.lambertW_hoorfar_hassani_bounds`,
  `Papers.arxiv_2305_05565.tendsto_lambertW_sub_log_add_log_log_atTop`,
  `Papers.arxiv_2305_05565.lambertW_eq_log_div`,
  `Papers.arxiv_2305_05565.lambertW_eq_log_div_of_inv_exp_le`

## Source correspondence

- `arXiv:2305.05565v1`, Section 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Deterministic Degree Lower Bounds on `valLP` and `valIP` -/

section DeterministicLowerBounds

variable {m n : ℕ}

/-- Every LP-feasible binary incidence matrix with `0 < m` rows has positive maximum column degree
`0 < dMax A`. -/
theorem dMax_pos_of_isLPFeasible {A : Matrix (Fin m) (Fin n) (Fin 2)} (hm : 0 < m)
    (hfeas : IsLPFeasible A) : 0 < dMax A := by
  have hip : IsIPFeasible A := isIPFeasible_iff_isLPFeasible.mpr hfeas
  obtain ⟨j₀, hj₀⟩ := isIPFeasible_iff_forall_row_exists_one.mp hip ⟨0, hm⟩
  have hmem : (⟨0, hm⟩ : Fin m) ∈ inclusionSet A j₀ := mem_inclusionSet_iff.mpr hj₀
  have hpos : 0 < colDeg A j₀ := by
    rw [← card_inclusionSet_eq_colDeg]
    exact Finset.card_pos.mpr ⟨⟨0, hm⟩, hmem⟩
  exact hpos.trans_le (colDeg_le_dMax A j₀)

private lemma le_dMax_mul_sum_of_mem_lpFeasibleSet {A : Matrix (Fin m) (Fin n) (Fin 2)}
    {x : Fin n → ℝ} (hx : x ∈ lpFeasibleSet A) :
    (m : ℝ) ≤ (dMax A : ℝ) * ∑ j : Fin n, x j := by
  obtain ⟨hx01, hrow⟩ := mem_lpFeasibleSet_iff.mp hx
  calc
    (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ((A i j).val : ℝ) * x j :=
      Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : Fin n, x j * (colDeg A j : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [colDeg_def, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ ≤ ∑ j : Fin n, x j * (dMax A : ℝ) :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (colDeg_le_dMax A j)) (hx01 j).1
    _ = (dMax A : ℝ) * ∑ j : Fin n, x j := by
      rw [← Finset.sum_mul, mul_comm]

/-- Deterministic degree lower bound `(m : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A` for every `m × n`
binary incidence matrix `A`. -/
theorem div_dMax_le_valLP (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    (m : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valLP A := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · by_cases hfeas : IsLPFeasible A
    · obtain ⟨x, hx, hval⟩ := exists_mem_lpFeasibleSet_eq_valLP hfeas
      have hd_pos : (0 : ℝ) < (dMax A : ℝ) :=
        Nat.cast_pos.mpr (dMax_pos_of_isLPFeasible hm hfeas)
      have hdiv : (m : ℝ) / (dMax A : ℝ) ≤ ∑ j : Fin n, x j :=
        (div_le_iff₀' hd_pos).mpr (le_dMax_mul_sum_of_mem_lpFeasibleSet hx)
      have hcast : ENNReal.ofReal ((m : ℝ) / (dMax A : ℝ)) =
          (m : ℝ≥0∞) / (dMax A : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [← hcast, ← hval]
      exact ENNReal.ofReal_le_ofReal hdiv
    · rw [valLP_eq_top_iff.mpr hfeas]
      exact le_top

/-- Real-valued deterministic degree lower bound `(m : ℝ) / (dMax A : ℝ) ≤ (valLP A).toReal` for
every LP-feasible binary incidence matrix `A`. -/
theorem div_dMax_le_toReal_valLP {A : Matrix (Fin m) (Fin n) (Fin 2)} (hfeas : IsLPFeasible A) :
    (m : ℝ) / (dMax A : ℝ) ≤ (valLP A).toReal := by
  obtain ⟨x, hx, hval⟩ := exists_mem_lpFeasibleSet_eq_valLP hfeas
  have hsum_nn : 0 ≤ ∑ j : Fin n, x j :=
    Finset.sum_nonneg fun j _ ↦ ((mem_lpFeasibleSet_iff.mp hx).1 j).1
  rw [← hval, ENNReal.toReal_ofReal hsum_nn]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hsum_nn
  · exact (div_le_iff₀' (Nat.cast_pos.mpr (dMax_pos_of_isLPFeasible hm hfeas))).mpr
      (le_dMax_mul_sum_of_mem_lpFeasibleSet hx)

/-- Deterministic degree lower bound `(m : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valIP A` for every `m × n`
binary incidence matrix `A`. -/
theorem div_dMax_le_valIP (A : Matrix (Fin m) (Fin n) (Fin 2)) :
    (m : ℝ≥0∞) / (dMax A : ℝ≥0∞) ≤ valIP A :=
  (div_dMax_le_valLP A).trans (valLP_le_valIP A)

end DeterministicLowerBounds

/-! ### Section 2: High-Probability Upper Bound on `valLP` and IP Feasibility -/

section LPUpperBoundAndFeasibility

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη, mul_comm]
  linarith

private lemma eventually_log_mul_rpow_le_rpow {A C η : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (A * (n : ℝ) ^ C) ≤ (n : ℝ) ^ η := by
  let θ : ℝ := η / 2
  have hθ : 0 < θ := half_pos hη
  have hrpow_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1,
    hrpow_top.eventually_ge_atTop (max 1 (|Real.log A| + C / θ))] with n hn1 hu
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hu1 : 1 ≤ (n : ℝ) ^ θ := (le_max_left _ _).trans hu
  have huA : |Real.log A| + C / θ ≤ (n : ℝ) ^ θ := (le_max_right _ _).trans hu
  have hsq : (n : ℝ) ^ θ * (n : ℝ) ^ θ = (n : ℝ) ^ η := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    dsimp [θ]
    ring
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hn_pos C).ne', Real.log_rpow hn_pos]
  have hlogn : C * Real.log (n : ℝ) ≤ (C / θ) * (n : ℝ) ^ θ := by
    linarith [mul_le_mul_of_nonneg_left (log_le_rpow_div hn_pos hθ) hC.le,
      show C * ((n : ℝ) ^ θ / θ) = (C / θ) * (n : ℝ) ^ θ by ring]
  have habs : Real.log A ≤ |Real.log A| := le_abs_self (Real.log A)
  nlinarith [abs_nonneg (Real.log A), div_pos hC hθ]

private lemma eventually_exp_neg_mul_rpow_le_rpow_neg {c η r : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hr : 0 < r) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-c * (n : ℝ) ^ η) ≤ (n : ℝ) ^ (-r) := by
  filter_upwards [Filter.eventually_ge_atTop 1,
    eventually_log_mul_rpow_le_rpow one_pos (div_pos hr hc) hη] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [one_mul, Real.log_rpow hn_pos, div_mul_eq_mul_div, div_le_iff₀ hc] at hlog
  rw [Real.rpow_def_of_pos hn_pos (-r)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Finite-sample concentration lower bound on the probability that `valLP A ≤ 2 / p`: whenever
`2 ≤ n * p`, the uniform fractional vector `x_j = 2 / (n p)` lies in `[0, 1]^n` and fails LP
feasibility with probability at most `m * exp (-(n * p) / 8)`. -/
theorem measureReal_valLP_le_two_div_p_of_two_le_mul {m n : ℕ} {p : unitInterval}
    (hnp : 2 ≤ (n : ℝ) * (p : ℝ)) :
    1 - (m : ℝ) * Real.exp (-((n : ℝ) * (p : ℝ)) / 8) ≤
      (bernoulliMatrixMeasure m n p).real {A | valLP A ≤ ENNReal.ofReal (2 / (p : ℝ))} := by
  have hp_nn : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := lt_of_lt_of_le two_pos hnp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rcases hn_nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, zero_mul] at hnp_pos; exact lt_irrefl 0 hnp_pos
    · exact hpos
  have hp_pos : 0 < (p : ℝ) := by
    rcases hp_nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at hnp_pos; exact lt_irrefl 0 hnp_pos
    · exact hpos
  let xHat : Fin n → ℝ := fun _ ↦ 2 / ((n : ℝ) * (p : ℝ))
  have hx01 : ∀ j : Fin n, xHat j ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨div_nonneg zero_le_two hnp_pos.le, (div_le_one hnp_pos).mpr hnp⟩
  have hsum_xHat : (∑ j : Fin n, xHat j) = 2 / (p : ℝ) := by
    simp only [xHat, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne', hp_pos.ne']
  let G : Set (Matrix (Fin m) (Fin n) (Fin 2)) := {A | valLP A ≤ ENNReal.ofReal (2 / (p : ℝ))}
  have hcompl_sub : Gᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin m)),
      {A : Matrix (Fin m) (Fin n) (Fin 2) | (rowDeg A i : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * n)} := by
    intro A hA
    rw [Set.mem_compl_iff] at hA
    have hnot_feas : xHat ∉ lpFeasibleSet A := fun hx ↦ hA (by
      change valLP A ≤ ENNReal.ofReal (2 / (p : ℝ))
      rw [← hsum_xHat]
      exact valLP_le_of_mem_lpFeasibleSet hx)
    rw [mem_lpFeasibleSet_iff, not_and_or] at hnot_feas
    rcases hnot_feas with hbad01 | hbad_row
    · exact False.elim (hbad01 hx01)
    · push Not at hbad_row
      obtain ⟨i, hi⟩ := hbad_row
      refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ?_⟩
      have hrow_eq : (∑ j : Fin n, ((A i j).val : ℝ) * xHat j) =
          (rowDeg A i : ℝ) * (2 / ((n : ℝ) * (p : ℝ))) := by
        rw [rowDeg_def, Nat.cast_sum, Finset.sum_mul]
      rw [hrow_eq, ← mul_div_assoc, div_lt_one hnp_pos] at hi
      simp only [Set.mem_ofPred_eq]
      linarith
  have hG_eq : (bernoulliMatrixMeasure m n p).real Gᶜ =
      1 - (bernoulliMatrixMeasure m n p).real G :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hcompl_le : (bernoulliMatrixMeasure m n p).real Gᶜ ≤
      (m : ℝ) * Real.exp (-((n : ℝ) * (p : ℝ)) / 8) := by
    calc
      (bernoulliMatrixMeasure m n p).real Gᶜ
        ≤ (bernoulliMatrixMeasure m n p).real (⋃ i ∈ (Finset.univ : Finset (Fin m)),
            {A | (rowDeg A i : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * n)}) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)),
            (bernoulliMatrixMeasure m n p).real
              {A | (rowDeg A i : ℝ) ≤ (1 - 1 / 2) * ((p : ℝ) * n)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)),
            Real.exp (-((p : ℝ) * n) * (1 / 2 : ℝ) ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ ↦
            measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
              (hasLaw_rowDeg m n p i) (by norm_num)
      _ = (m : ℝ) * Real.exp (-((n : ℝ) * (p : ℝ)) / 8) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          congr 2
          ring
  linarith

/-- High-probability explicit-constant upper bound `valLP A ≤ 2 / p(n)` with stretched-exponential
failure probability `≤ exp (-c * n ^ (1 - δ))` under `IsBernoulliHSRegime m p δ`. -/
theorem exists_pos_measureReal_valLP_le_two_div_p {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ) ^ (1 - δ)) ≤
        (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))} := by
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  obtain ⟨_, _, C, hC, hm⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hp_ev := (isBernoulliHSRegime_def m p δ ▸ h).2.2
  refine ⟨1 / 16, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hm, hp_ev,
    h.tendsto_np_atTop.eventually_ge_atTop 2,
    eventually_log_mul_rpow_le_rpow (pow_pos hC 16) (mul_pos (by norm_num : (0 : ℝ) < 16) hC) hδ1]
    with n hn1 hmn hpn hnp2 hlog16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hbase := measureReal_valLP_le_two_div_p_of_two_le_mul (m := m n) hnp2
  have hnp_ge : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) * (p n : ℝ) := by
    have hmul : (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    exact ((eq_div_of_mul_eq (Real.rpow_pos_of_pos hn_pos δ).ne' hmul).trans
      (mul_one_div _ _).symm).le.trans (mul_le_mul_of_nonneg_left hpn.1 hn_pos.le)
  have hCnC_le : C * (n : ℝ) ^ C ≤ Real.exp ((1 / 16 : ℝ) * (n : ℝ) ^ (1 - δ)) := by
    have hpow16 : C ^ 16 * (n : ℝ) ^ (16 * C) = (C * (n : ℝ) ^ C) ^ (16 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ C), ← Real.rpow_mul hn_pos.le]
      congr 2
      ring
    rw [hpow16, Real.log_pow] at hlog16
    have hlog_le : Real.log (C * (n : ℝ) ^ C) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ (1 - δ) := by
      push_cast at hlog16
      linarith
    rw [← Real.exp_log (mul_pos hC (Real.rpow_pos_of_pos hn_pos C))]
    exact Real.exp_le_exp.mpr hlog_le
  have htail : (m n : ℝ) * Real.exp (-((n : ℝ) * (p n : ℝ)) / 8) ≤
      Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (1 - δ)) := by
    have hexp_le : Real.exp (-((n : ℝ) * (p n : ℝ)) / 8) ≤
        Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      (m n : ℝ) * Real.exp (-((n : ℝ) * (p n : ℝ)) / 8)
        ≤ (C * (n : ℝ) ^ C) * Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - δ)) :=
          mul_le_mul hmn.2 hexp_le (Real.exp_nonneg _) (by positivity)
      _ ≤ Real.exp ((1 / 16 : ℝ) * (n : ℝ) ^ (1 - δ)) *
            Real.exp (-(1 / 8 : ℝ) * (n : ℝ) ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_right hCnC_le (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 16 : ℝ) * (n : ℝ) ^ (1 - δ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  linarith

/-- Existential-constant form (`valLP A ≲ 1 / p(n)`) of the high-probability LP upper bound under
`IsBernoulliHSRegime m p δ`. -/
theorem exists_pos_measureReal_valLP_le_div_p {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    ∃ A₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ) ^ (1 - δ)) ≤
        (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | valLP A ≤ ENNReal.ofReal (A₀ / (p n : ℝ))} :=
  ⟨2, two_pos, exists_pos_measureReal_valLP_le_two_div_p h⟩

/-- Stretched-exponential high-probability feasibility of the hitting-set integer program under
`IsBernoulliHSRegime m p δ`. -/
theorem exists_pos_measureReal_isIPFeasible {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      1 - Real.exp (-c * (n : ℝ) ^ (1 - δ)) ≤
        (bernoulliMatrixMeasure (m n) n (p n)).real {A | IsIPFeasible A} := by
  obtain ⟨c, hc, hev⟩ := exists_pos_measureReal_valLP_le_two_div_p h
  refine ⟨c, hc, hev.mono fun n hn ↦ hn.trans (measureReal_mono fun A hA ↦ ?_)⟩
  exact isIPFeasible_iff_isLPFeasible.mpr (valLP_lt_top_iff.mp (hA.trans_lt ENNReal.ofReal_lt_top))

/-- Polynomial high-probability (`HoldsWHP`) corollary for `valLP A ≤ 2 / p(n)` under
`IsBernoulliHSRegime m p δ`. -/
theorem holdsWHP_valLP_le_two_div_p {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
      (fun n ↦ {A | valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}) := by
  rw [holdsWHP_def]
  obtain ⟨c, hc, hev⟩ := exists_pos_measureReal_valLP_le_two_div_p h
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, eventually_exp_neg_mul_rpow_le_rpow_neg hc (sub_pos.mpr h.δ_lt_one) one_pos]
    with n hn hexp
  linarith

/-- Polynomial high-probability (`HoldsWHP`) corollary for `IsIPFeasible A` under
`IsBernoulliHSRegime m p δ`. -/
theorem holdsWHP_isIPFeasible {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n)) (fun _ ↦ {A | IsIPFeasible A}) := by
  rw [holdsWHP_def]
  obtain ⟨c, hc, hev⟩ := exists_pos_measureReal_isIPFeasible h
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, eventually_exp_neg_mul_rpow_le_rpow_neg hc (sub_pos.mpr h.δ_lt_one) one_pos]
    with n hn hexp
  linarith

end LPUpperBoundAndFeasibility

/-! ### Section 3: Hoorfar--Hassani Bounds and Variational Identity for `Real.lambertW` -/

section LambertWBounds

/-- Sharp Hoorfar--Hassani lower bound on the principal Lambert $W$ branch for `x ≥ exp 1`:
`log x - log (log x) + log (log x) / (2 * log x) ≤ Real.lambertW x`. -/
theorem lambertW_ge_log_sub_log_log_add_div_two {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) + Real.log (Real.log x) / (2 * Real.log x) ≤
      Real.lambertW x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hx_ge : -Real.exp (-1) ≤ x :=
    (neg_nonpos.mpr (Real.exp_nonneg (-1))).trans hx_pos.le
  set y : ℝ := Real.log x
  have hy_ge : 1 ≤ y := by
    simpa [y, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hy_pos : 0 < y := lt_of_lt_of_le one_pos hy_ge
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy_ge
  set u : ℝ := Real.log y / y
  have hu_nn : 0 ≤ u := div_nonneg hlogy_nn hy_pos.le
  set w : ℝ := y - Real.log y + Real.log y / (2 * y)
  have hw_ge : -1 ≤ w := by
    have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have h2 : 0 ≤ Real.log y / (2 * y) := div_nonneg hlogy_nn (by positivity)
    linarith
  rw [Real.le_lambertW_iff hx_ge hw_ge]
  have hu_half : Real.log y / (2 * y) = u / 2 := by
    dsimp [u]
    ring
  have hexp_w : Real.exp w = (x / y) * Real.exp (u / 2) := by
    dsimp [w]
    rw [hu_half, Real.exp_add, Real.exp_sub, Real.exp_log hx_pos, Real.exp_log hy_pos]
  have hprod : w * Real.exp w = x * (1 - u + u / (2 * y)) * Real.exp (u / 2) := by
    rw [hexp_w]
    dsimp [w, u]
    field_simp [hy_pos.ne']
  rw [hprod]
  have h1_le : 1 - u + u / (2 * y) ≤ Real.exp (-u + u / (2 * y)) := by
    have h := Real.add_one_le_exp (-u + u / (2 * y))
    linarith
  have hexp_nonpos : (-u + u / (2 * y)) + u / 2 ≤ 0 := by
    have heq : (-u + u / (2 * y)) + u / 2 = -(u * (y - 1) / (2 * y)) := by
      field_simp [hy_pos.ne']
      ring
    rw [heq]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hu_nn (sub_nonneg.mpr hy_ge)) (by positivity))
  calc
    x * (1 - u + u / (2 * y)) * Real.exp (u / 2)
      ≤ x * Real.exp (-u + u / (2 * y)) * Real.exp (u / 2) := by
        have hmul1 : x * (1 - u + u / (2 * y)) ≤ x * Real.exp (-u + u / (2 * y)) :=
          mul_le_mul_of_nonneg_left h1_le hx_pos.le
        exact mul_le_mul_of_nonneg_right hmul1 (Real.exp_nonneg _)
    _ = x * Real.exp ((-u + u / (2 * y)) + u / 2) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ x * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_nonpos) hx_pos.le
    _ = x := by rw [Real.exp_zero, mul_one]

/-- Two-sided Hoorfar--Hassani inequality for the principal Lambert $W$ branch on `[exp 1, ∞)`:
`log x - log (log x) + log (log x) / (2 * log x) ≤ Real.lambertW x ≤
  log x - log (log x) + (exp 1 / (exp 1 - 1)) * (log (log x) / log x)`. -/
theorem lambertW_hoorfar_hassani_bounds {x : ℝ} (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) + Real.log (Real.log x) / (2 * Real.log x) ≤
        Real.lambertW x ∧
      Real.lambertW x ≤ Real.log x - Real.log (Real.log x) +
        (Real.exp 1 / (Real.exp 1 - 1)) * (Real.log (Real.log x) / Real.log x) :=
  ⟨lambertW_ge_log_sub_log_log_add_div_two hx, Real.lambertW_le_log_sub_log_log_add hx⟩

/-- Logarithmic fixed-point identity `Real.lambertW x = log (x / Real.lambertW x)` for every
`x > 0`. -/
theorem lambertW_eq_log_div {x : ℝ} (hx : 0 < x) :
    Real.lambertW x = Real.log (x / Real.lambertW x) :=
  (Real.log_div_lambertW hx).symm

/-- Specialization of `lambertW_eq_log_div` to `x ≥ (exp 1)⁻¹`:
`Real.lambertW x = log (x / Real.lambertW x)`. -/
theorem lambertW_eq_log_div_of_inv_exp_le {x : ℝ} (hx : (Real.exp 1)⁻¹ ≤ x) :
    Real.lambertW x = Real.log (x / Real.lambertW x) :=
  lambertW_eq_log_div ((inv_pos.mpr (Real.exp_pos 1)).trans_le hx)

/-- Principal Lambert $W$ asymptotic `W_0(x) - (log x - log (log x)) → 0` as `x → ∞`. -/
theorem tendsto_lambertW_sub_log_add_log_log_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Real.lambertW x - (Real.log x - Real.log (Real.log x)))
      Filter.atTop (nhds 0) :=
  Real.tendsto_lambertW_sub_log_add_log_log_atTop

end LambertWBounds

end Papers.arxiv_2305_05565
