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

public import Papers.arxiv_2305_05565.ProgramBounds

/-!
# First-Moment Lower Bound on `valIP` and Dense Integrality Gap

First-moment analysis of fixed-size hitting sets in the dense regime (`m p / log n → ∞`) under
`IsBernoulliHSRegime`:
- Exact hitting-set probability `(1 - (1 - p) ^ S.card) ^ m` and expected fixed-size count
  `𝔼[Z_k] = (n.choose k) * (1 - (1 - p) ^ k) ^ m`.
- Convex exponential lower bound `exp (-2 * x) ≤ 1 - x` on `[0, 1 / 2]` and exponential upper bound
  on `𝔼[Z_k]`.
- Polynomial high-probability lower bound `valIP A ≥ (1 / (4 * p(n))) * log (m(n) * p(n) / log n)`
  for every `D ≥ 1` via Lambert $W$ inversion and Markov's inequality, matching upper-threshold
  moment bound `1 ≤ 𝔼[Z_{k^*}]`, and unbounded high-probability multiplicative integrality gap
  between `valIP` and `valLP`.

## Main declarations

- `Papers.arxiv_2305_05565.measureReal_isHittingSet`,
  `Papers.arxiv_2305_05565.integral_hittingCount`,
  `Papers.arxiv_2305_05565.exp_neg_two_mul_le_one_sub`,
  `Papers.arxiv_2305_05565.exp_neg_two_mul_le_one_sub_rpow`,
  `Papers.arxiv_2305_05565.exp_neg_two_mul_le_one_sub_pow`,
  `Papers.arxiv_2305_05565.integral_hittingCount_le_exp`
- `Papers.arxiv_2305_05565.measureReal_valIP_ge_quarter_div_p_mul_log`,
  `Papers.arxiv_2305_05565.exists_pos_measureReal_valIP_ge_div_p_mul_log`,
  `Papers.arxiv_2305_05565.eventually_one_le_integral_hittingCount_ceil`,
  `Papers.arxiv_2305_05565.holdsWHP_mul_toReal_valLP_lt_toReal_valIP`

## Source correspondence

- `arXiv:2305.05565v1`, Section 4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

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


/-! ### Section 4: First-Moment Lower Bound on `valIP` in the Dense Regime -/

section FirstMomentDenseLowerBound

/-- Exact probability `(1 - (1 - p) ^ S.card) ^ m` that a fixed subset `S : Finset (Fin n)` is a
hitting set under `bernoulliMatrixMeasure m n p`. -/
theorem measureReal_isHittingSet (m n : ℕ) (p : unitInterval) (S : Finset (Fin n)) :
    (bernoulliMatrixMeasure m n p).real {A | IsHittingSet A S} =
      (1 - (1 - (p : ℝ)) ^ S.card) ^ m := by
  let ν : Measure (Fin n → Fin 2) := Measure.pi (fun _ : Fin n ↦ Ber((1 : Fin 2), 0, p))
  let rowHit : Set (Fin n → Fin 2) := {r | ∃ j ∈ S, r j = 1}
  have hfin2_zero : ∀ a : Fin 2, a ≠ 1 → a = 0 := by intro a; fin_cases a <;> decide
  have hrow_compl : rowHitᶜ =
      Set.pi Set.univ (fun j : Fin n ↦ if j ∈ S then ({0} : Set (Fin 2)) else Set.univ) := by
    ext r
    simp only [rowHit, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and,
      Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
    · split_ifs with hj
      · exact Set.mem_singleton_iff.mpr (hfin2_zero (r j) (h j hj))
      · exact Set.mem_univ _
    · have hjS := h j
      simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hjS
      rw [hjS]
      decide
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_compl : ν.real rowHitᶜ = (1 - (p : ℝ)) ^ S.card := by
    rw [measureReal_def, hrow_compl, Measure.pi_pi, ENNReal.toReal_prod]
    have hfactor : ∀ j : Fin n,
        (Ber((1 : Fin 2), 0, p) (if j ∈ S then ({0} : Set (Fin 2)) else Set.univ)).toReal =
          if j ∈ S then 1 - (p : ℝ) else 1 := fun j ↦ by
      split_ifs with hj
      · exact bernoulliMeasure_fin_two_real_singleton_zero p
      · simp
    simp_rw [hfactor]
    simp
  have hν_rowHit : ν.real rowHit = 1 - (1 - (p : ℝ)) ^ S.card := by
    have h1 := probReal_compl_eq_one_sub (μ := ν) (MeasurableSet.of_discrete (s := rowHit))
    linarith [hν_compl]
  simp only [isHittingSet_iff]
  rw [bernoulliMatrixMeasure_def]
  let μM : Measure (Fin m → Fin n → Fin 2) := Measure.pi (fun _ : Fin m ↦ ν)
  change μM.real {A : Fin m → Fin n → Fin 2 | ∀ i : Fin m, ∃ j ∈ S, A i j = 1} = _
  have hpi_eq : {A : Fin m → Fin n → Fin 2 | ∀ i : Fin m, ∃ j ∈ S, A i j = 1} =
      Set.pi Set.univ (fun _ : Fin m ↦ rowHit) := by
    ext A
    simp [rowHit]
  rw [hpi_eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_fin]
  rw [← measureReal_def, hν_rowHit]

/-- Exact expected number of size-`k` hitting sets (`𝔼[Z_k]`) under `bernoulliMatrixMeasure m n p`:
`∫ A, (hittingCount A k : ℝ) ∂bernoulliMatrixMeasure m n p =
  (n.choose k : ℝ) * (1 - (1 - p) ^ k) ^ m`. -/
theorem integral_hittingCount (m n k : ℕ) (p : unitInterval) :
    (∫ A, (hittingCount A k : ℝ) ∂bernoulliMatrixMeasure m n p) =
      (n.choose k : ℝ) * (1 - (1 - (p : ℝ)) ^ k) ^ m := by
  let Pk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsum_eq : ∀ A : Matrix (Fin m) (Fin n) (Fin 2),
      (hittingCount A k : ℝ) =
        ∑ S ∈ Pk, ({B : Matrix (Fin m) (Fin n) (Fin 2) | IsHittingSet B S}.indicator 1 A) :=
    fun A ↦ by
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = k ∧ IsHittingSet A S) =
          Pk.filter (IsHittingSet A) := by
        ext S
        simp [Pk]
      rw [hittingCount_def, hfilt, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : A ∈ {B : Matrix (Fin m) (Fin n) (Fin 2) | IsHittingSet B S}
      · have hS' : IsHittingSet A S := hS
        simp only [hS', ↓reduceIte, Nat.cast_one, Set.indicator_of_mem hS, Pi.one_apply]
      · have hS' : ¬ IsHittingSet A S := hS
        simp only [hS', ↓reduceIte, Nat.cast_zero, Set.indicator_of_notMem hS]
  simp_rw [hsum_eq]
  rw [integral_finsetSum Pk fun _ _ ↦ Integrable.of_finite]
  have hind : ∀ S ∈ Pk,
      (∫ A, ({B : Matrix (Fin m) (Fin n) (Fin 2) | IsHittingSet B S}.indicator 1 A)
        ∂bernoulliMatrixMeasure m n p) = (1 - (1 - (p : ℝ)) ^ k) ^ m := fun S hS ↦ by
    rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_isHittingSet,
      Finset.mem_powersetCard_univ.mp hS]
  rw [Finset.sum_congr rfl hind, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
    nsmul_eq_mul]

/-- Convex chord lower bound `exp (-2 * x) ≤ 1 - x` for every `x ∈ [0, 1 / 2]`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith [hx.2] : 0 ≤ 1 - 2 * x) (by linarith [hx.1] : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : 2 * x * -1 = -2 * x := by ring
  rw [harg] at hconv
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2_inv : 2 * Real.exp (-1) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h2_le_e (Real.exp_nonneg (-1))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  nlinarith [hx.1]

/-- Real-power lower bound `exp (-2 * x * y) ≤ (1 - x) ^ y` for `x ∈ [0, 1 / 2]` and `0 ≤ y`. -/
theorem exp_neg_two_mul_le_one_sub_rpow {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hy : 0 ≤ y) : Real.exp (-2 * x * y) ≤ (1 - x) ^ y := by
  calc
    Real.exp (-2 * x * y) = (Real.exp (-2 * x)) ^ y := Real.exp_mul (-2 * x) y
    _ ≤ (1 - x) ^ y := Real.rpow_le_rpow (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub hx) hy

/-- Natural-power lower bound `exp (-2 * x * k) ≤ (1 - x) ^ k` for `x ∈ [0, 1 / 2]` and `k : ℕ`. -/
theorem exp_neg_two_mul_le_one_sub_pow {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    Real.exp (-2 * x * (k : ℝ)) ≤ (1 - x) ^ k := by
  simpa [Real.rpow_natCast] using exp_neg_two_mul_le_one_sub_rpow hx (Nat.cast_nonneg k)

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hmul : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq]
      have hstep : (n + 1) * n.choose k ≤ (n + 1) ^ (k + 1) := by
        calc
          (n + 1) * n.choose k ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left (n + 1) (ih n)
          _ ≤ (n + 1) * (n + 1) ^ k :=
            Nat.mul_le_mul_left (n + 1) (Nat.pow_le_pow_left (Nat.le_succ n) k)
          _ = (n + 1) ^ (k + 1) := by rw [pow_succ']
      have hle : (k + 1) * (n + 1).choose (k + 1) ≤ (k + 1) * (n + 1) ^ (k + 1) := by
        calc
          (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := hmul
          _ ≤ 1 * (n + 1) ^ (k + 1) := by simpa using hstep
          _ ≤ (k + 1) * (n + 1) ^ (k + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos k)
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos k)

/-- Exponential upper bound on the expected hitting-set count `𝔼[Z_k]` for `1 ≤ n` and `p ≤ 1 / 2`:
`∫ A, (hittingCount A k : ℝ) ∂bernoulliMatrixMeasure m n p ≤
  exp (k * log n - m * exp (-2 * p * k))`. -/
theorem integral_hittingCount_le_exp {m n k : ℕ} {p : unitInterval} (hn : 1 ≤ n)
    (hp : (p : ℝ) ≤ 1 / 2) :
    (∫ A, (hittingCount A k : ℝ) ∂bernoulliMatrixMeasure m n p) ≤
      Real.exp ((k : ℝ) * Real.log (n : ℝ) - (m : ℝ) * Real.exp (-2 * (p : ℝ) * (k : ℝ))) := by
  rw [integral_hittingCount]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hchoose : (n.choose k : ℝ) ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
    calc
      (n.choose k : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := Nat.cast_le.mpr (nat_choose_le_pow n k)
      _ = (n : ℝ) ^ (k : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hp_mem : (p : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨unitInterval.nonneg p, hp⟩
  have hpow_le : (1 - (p : ℝ)) ^ k ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (unitInterval.le_one p))
      (sub_le_self 1 (unitInterval.nonneg p))
  have hbase_nn : 0 ≤ 1 - (1 - (p : ℝ)) ^ k := sub_nonneg.mpr hpow_le
  have hbase_le : 1 - (1 - (p : ℝ)) ^ k ≤ Real.exp (-Real.exp (-2 * (p : ℝ) * (k : ℝ))) := by
    have h1 := exp_neg_two_mul_le_one_sub_pow hp_mem k
    have h2 := Real.add_one_le_exp (-Real.exp (-2 * (p : ℝ) * (k : ℝ)))
    linarith
  have hm_pow : (1 - (1 - (p : ℝ)) ^ k) ^ m ≤
      Real.exp (-(m : ℝ) * Real.exp (-2 * (p : ℝ) * (k : ℝ))) := by
    calc
      (1 - (1 - (p : ℝ)) ^ k) ^ m
        ≤ (Real.exp (-Real.exp (-2 * (p : ℝ) * (k : ℝ)))) ^ m :=
          pow_le_pow_left₀ hbase_nn hbase_le m
      _ = Real.exp (-(m : ℝ) * Real.exp (-2 * (p : ℝ) * (k : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  calc
    (n.choose k : ℝ) * (1 - (1 - (p : ℝ)) ^ k) ^ m
      ≤ Real.exp ((k : ℝ) * Real.log (n : ℝ)) *
          Real.exp (-(m : ℝ) * Real.exp (-2 * (p : ℝ) * (k : ℝ))) :=
        mul_le_mul hchoose hm_pow (pow_nonneg hbase_nn m) (Real.exp_nonneg _)
    _ = Real.exp ((k : ℝ) * Real.log (n : ℝ) -
          (m : ℝ) * Real.exp (-2 * (p : ℝ) * (k : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_half_le : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hhalf (Real.exp_nonneg (1 / 2))
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hmul
    linarith
  have hexp1_le : Real.exp 1 ≤ (n : ℝ) := by
    have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hexp1_le)

private lemma tendsto_lambertW_div_const_div_log_atTop {D : ℝ} (hD : 0 < D) :
    Filter.Tendsto (fun R : ℝ ↦ Real.lambertW (R / D) / Real.log R)
      Filter.atTop (nhds 1) := by
  have hRD : Filter.Tendsto (fun R : ℝ ↦ R / D) Filter.atTop Filter.atTop :=
    tendsto_id.atTop_div_const hD
  have h1 : Filter.Tendsto (fun R : ℝ ↦ Real.lambertW (R / D) / Real.log (R / D))
      Filter.atTop (nhds 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp hRD
  have h2 : Filter.Tendsto (fun R : ℝ ↦ 1 - Real.log D / Real.log R) Filter.atTop (nhds 1) := by
    have hdiv : Filter.Tendsto (fun R : ℝ ↦ Real.log D / Real.log R) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using tendsto_const_nhds.sub hdiv
  have hprod : Filter.Tendsto
      (fun R : ℝ ↦ (Real.lambertW (R / D) / Real.log (R / D)) * (1 - Real.log D / Real.log R))
      Filter.atTop (nhds 1) := by
    simpa using h1.mul h2
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 D)] with R hR
  have hR1 : 1 < R := lt_of_le_of_lt (le_max_left 1 D) hR
  have hRD1 : 1 < R / D := (one_lt_div hD).mpr (lt_of_le_of_lt (le_max_right 1 D) hR)
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hlogRD_pos : 0 < Real.log (R / D) := Real.log_pos hRD1
  have hsub : 1 - Real.log D / Real.log R = Real.log (R / D) / Real.log R := by
    rw [Real.log_div hR_pos.ne' hD.ne']
    field_simp [hlogR_pos.ne']
  rw [hsub]
  field_simp [hlogR_pos.ne', hlogRD_pos.ne']

private lemma lambertW_floor_exponent_le {m p D logn : ℝ} (hm_nn : 0 ≤ m) (hp_pos : 0 < p)
    (hp_half : p ≤ 1 / 2) (hD : 1 ≤ D) (hlogn : 0 < logn)
    (hRD_ge_e : Real.exp 1 ≤ m * p / (D * logn)) :
    let kReal := (1 / (2 * p)) * Real.lambertW (m * p / (D * logn))
    (⌊kReal⌋₊ : ℝ) * logn - m * Real.exp (-2 * p * (⌊kReal⌋₊ : ℝ)) ≤ -D * logn := by
  intro kReal
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD
  set x : ℝ := m * p / (D * logn)
  have hx_ge_neg : -Real.exp (-1) ≤ x :=
    (neg_nonpos.mpr (Real.exp_nonneg (-1))).trans ((Real.exp_pos 1).trans_le hRD_ge_e).le
  set w : ℝ := Real.lambertW x
  have hw_ge_one : 1 ≤ w := by
    rw [← Real.lambertW_exp_one]
    exact Real.lambertW_monoOn
      ((neg_nonpos.mpr (Real.exp_nonneg (-1))).trans (Real.exp_pos 1).le) hx_ge_neg hRD_ge_e
  have hkReal_nn : 0 ≤ kReal :=
    mul_nonneg (div_nonneg zero_le_one (by positivity)) (zero_le_one.trans hw_ge_one)
  have hk_le : (⌊kReal⌋₊ : ℝ) ≤ kReal := Nat.floor_le hkReal_nn
  have hw_exp : w * Real.exp w = x := Real.lambertW_mul_exp hx_ge_neg
  have h2pk_eq : 2 * p * kReal = w := by
    dsimp [kReal, w, x]
    field_simp [hp_pos.ne']
  have hm_exp_eq : m * Real.exp (-2 * p * kReal) = D * w * logn / p := by
    rw [show -2 * p * kReal = -w by linarith [h2pk_eq], Real.exp_neg]
    have hm_eq : m = D * logn * x / p := by
      dsimp [x]
      field_simp [hp_pos.ne', hD_pos.ne', hlogn.ne']
    rw [hm_eq, ← hw_exp]
    field_simp [hp_pos.ne', (Real.exp_pos w).ne']
  have hexp_mono : Real.exp (-2 * p * kReal) ≤ Real.exp (-2 * p * (⌊kReal⌋₊ : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hstep1 : (⌊kReal⌋₊ : ℝ) * logn - m * Real.exp (-2 * p * (⌊kReal⌋₊ : ℝ)) ≤
      kReal * logn - m * Real.exp (-2 * p * kReal) := by
    linarith [mul_le_mul_of_nonneg_right hk_le hlogn.le,
      mul_le_mul_of_nonneg_left hexp_mono hm_nn]
  have hkReal_log : kReal * logn = w * logn / (2 * p) := by
    dsimp [kReal, w, x]
    ring
  rw [hkReal_log, hm_exp_eq] at hstep1
  have hdiff : w * logn / (2 * p) - D * w * logn / p =
      -((2 * D - 1) * (w / (2 * p)) * logn) := by
    field_simp [hp_pos.ne']
    ring
  rw [hdiff] at hstep1
  have hw_div_ge_one : 1 ≤ w / (2 * p) :=
    (one_le_div (by positivity)).mpr ((by linarith : 2 * p ≤ 1).trans hw_ge_one)
  have h2D : D ≤ (2 * D - 1) * (w / (2 * p)) := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h2D hlogn.le]

/-- First-moment lower bound on `valIP` with explicit constant `1 / 4` in the dense regime
(`m(n) * p(n) / log n → ∞`) under `IsBernoulliHSRegime m p δ`: for every `D ≥ 1`, eventually
`1 - n ^ (-D) ≤ ℙ(ENNReal.ofReal ((1 / (4 * p(n))) * log (m(n) * p(n) / log n)) ≤ valIP A)`. -/
theorem measureReal_valIP_ge_quarter_div_p_mul_log {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop)
    {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 - (n : ℝ) ^ (-D) ≤
      (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | ENNReal.ofReal
          ((1 / (4 * (p n : ℝ))) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
          valIP A} := by
  have hD_pos : 0 < D := lt_of_lt_of_le one_pos hD
  obtain ⟨_, _, C, hC, hm⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hp_ev := (isBernoulliHSRegime_def m p δ ▸ h).2.2
  let R : ℕ → ℝ := fun n ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)
  let kReal : ℕ → ℝ := fun n ↦ (1 / (2 * (p n : ℝ))) * Real.lambertW (R n / D)
  let kInt : ℕ → ℕ := fun n ↦ ⌊kReal n⌋₊
  have hW_ratio : Filter.Tendsto
      (fun n : ℕ ↦ Real.lambertW (R n / D) / Real.log (R n) - 1 / Real.log (R n))
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_lambertW_div_const_div_log_atTop hD_pos).comp hdense
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.log (R n)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hdense)
    simpa using h1.sub h2
  filter_upwards [Filter.eventually_ge_atTop 16, hm, hp_ev,
    hdense.eventually_ge_atTop (max 2 (D * Real.exp 1)),
    hW_ratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_log_mul_rpow_le_rpow hC hC (sub_pos.mpr h.δ_lt_one)]
    with n hn16 hmn hpn hRn hW_half hlogCnC
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen hn16
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le one_pos hlogn_ge_one
  have hp_pos : 0 < (p n : ℝ) :=
    (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)).trans_le hpn.1
  have hRD_ge_e : Real.exp 1 ≤ R n / D :=
    (le_div_iff₀' hD_pos).mpr ((le_max_right _ _).trans hRn)
  have hRD_pos : 0 < R n / D := (Real.exp_pos 1).trans_le hRD_ge_e
  have hW_pos : 0 < Real.lambertW (R n / D) := Real.lambertW_pos hRD_pos
  -- Lower bound `(1 / (4 * p n)) * log (R n) ≤ kInt n`
  have hlogR_pos : 0 < Real.log (R n) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans hRn))
  have hW_sub_one : (1 / 2 : ℝ) * Real.log (R n) < Real.lambertW (R n / D) - 1 := by
    have hgt : (1 / 2 : ℝ) < Real.lambertW (R n / D) / Real.log (R n) - 1 / Real.log (R n) :=
      hW_half
    rwa [← sub_div, lt_div_iff₀ hlogR_pos] at hgt
  have htarget_le_kInt : (1 / (4 * (p n : ℝ))) * Real.log (R n) ≤ (kInt n : ℝ) := by
    have hk_sub : kReal n - 1 < (kInt n : ℝ) := by
      dsimp [kInt]; linarith [Nat.lt_floor_add_one (kReal n)]
    have hinv_ge : 1 ≤ 1 / (2 * (p n : ℝ)) :=
      (one_le_div (by positivity)).mpr (by linarith [hpn.2])
    have h1 : (1 / (2 * (p n : ℝ))) * (Real.lambertW (R n / D) - 1) ≤ kReal n - 1 := by
      dsimp [kReal]; nlinarith
    have h2 : (1 / (4 * (p n : ℝ))) * Real.log (R n) <
        (1 / (2 * (p n : ℝ))) * (Real.lambertW (R n / D) - 1) := by
      have hmul := mul_lt_mul_of_pos_left hW_sub_one
        (div_pos one_pos (by positivity : 0 < 2 * (p n : ℝ)))
      calc
        (1 / (4 * (p n : ℝ))) * Real.log (R n)
          = (1 / (2 * (p n : ℝ))) * ((1 / 2 : ℝ) * Real.log (R n)) := by ring
        _ < (1 / (2 * (p n : ℝ))) * (Real.lambertW (R n / D) - 1) := hmul
    linarith
  -- Upper bound `kInt n ≤ n`
  have hkInt_le_n : kInt n ≤ n := by
    have hRD_le_CnC : R n / D ≤ C * (n : ℝ) ^ C := by
      have hden_ge : 1 ≤ Real.log (n : ℝ) * D := one_le_mul_of_one_le_of_one_le hlogn_ge_one hD
      have hR_le_m : R n / D ≤ (m n : ℝ) := by
        dsimp [R]; rw [div_div]
        exact (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)
          one_pos hden_ge).trans (by rw [div_one]; exact (mul_le_mul_of_nonneg_left
            (hpn.2.trans (by norm_num)) (Nat.cast_nonneg _)).trans_eq (mul_one _))
      exact hR_le_m.trans hmn.2
    have hW_le : Real.lambertW (R n / D) ≤ (n : ℝ) ^ (1 - δ) :=
      ((Real.lambertW_le_log hRD_ge_e).trans (Real.log_le_log hRD_pos hRD_le_CnC)).trans hlogCnC
    have h1_div_p : 1 / (p n : ℝ) ≤ (n : ℝ) ^ δ := by
      simpa using one_div_le_one_div_of_le (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)) hpn.1
    have hinv_p : 1 / (2 * (p n : ℝ)) ≤ (n : ℝ) ^ δ :=
      (one_div_le_one_div_of_le hp_pos (by linarith)).trans h1_div_p
    have hkReal_le : kReal n ≤ (n : ℝ) := by
      calc
        kReal n ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) :=
          mul_le_mul hinv_p hW_le hW_pos.le (Real.rpow_nonneg hn_pos.le δ)
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
    exact Nat.floor_le_of_le hkReal_le
  -- Expectation bound + Markov's inequality
  have hexp_bound :
      (∫ A, (hittingCount A (kInt n) : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n)) ≤
        (n : ℝ) ^ (-D) := by
    have hRD_eq : R n / D = (m n : ℝ) * (p n : ℝ) / (D * Real.log (n : ℝ)) := by
      dsimp [R]; rw [div_div, mul_comm (Real.log _) D]
    have hexp_le := lambertW_floor_exponent_le (Nat.cast_nonneg (m n)) hp_pos hpn.2 hD hlogn_pos
      (hRD_eq ▸ hRD_ge_e)
    dsimp only at hexp_le
    have hkInt_eq : ⌊(1 / (2 * (p n : ℝ))) *
        Real.lambertW ((m n : ℝ) * (p n : ℝ) / (D * Real.log (n : ℝ)))⌋₊ = kInt n := by
      dsimp [kInt, kReal]; rw [hRD_eq]
    rw [hkInt_eq] at hexp_le
    calc
      (∫ A, (hittingCount A (kInt n) : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n))
        ≤ Real.exp ((kInt n : ℝ) * Real.log (n : ℝ) -
            (m n : ℝ) * Real.exp (-2 * (p n : ℝ) * (kInt n : ℝ))) :=
          integral_hittingCount_le_exp hn1 hpn.2
      _ ≤ Real.exp (-D * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_le
      _ = (n : ℝ) ^ (-D) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  let t : ℝ := (1 / (4 * (p n : ℝ))) * Real.log (R n)
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) := {A | ENNReal.ofReal t ≤ valIP A}
  have hcompl_sub : Gᶜ ⊆ {A | (1 : ℝ) ≤ (hittingCount A (kInt n) : ℝ)} := by
    intro A hA
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hA
    have hof : ENNReal.ofReal t ≤ (kInt n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal htarget_le_kInt
    have hpos := hittingCount_pos_of_valIP_le hkInt_le_n (hA.le.trans hof)
    exact Set.mem_ofPred_eq.mpr (by exact_mod_cast hpos)
  have hmarkov : (bernoulliMatrixMeasure (m n) n (p n)).real
      {A | (1 : ℝ) ≤ (hittingCount A (kInt n) : ℝ)} ≤
      ∫ A, (hittingCount A (kInt n) : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n) := by
    rw [← integral_indicator_one MeasurableSet.of_discrete]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun A ↦ ?_
    by_cases hA : A ∈ {B : Matrix (Fin (m n)) (Fin n) (Fin 2) |
        (1 : ℝ) ≤ (hittingCount B (kInt n) : ℝ)}
    · rw [Set.indicator_of_mem hA, Pi.one_apply]
      exact hA
    · rw [Set.indicator_of_notMem hA]
      exact Nat.cast_nonneg _
  have hG_eq : (bernoulliMatrixMeasure (m n) n (p n)).real Gᶜ =
      1 - (bernoulliMatrixMeasure (m n) n (p n)).real G :=
    probReal_compl_eq_one_sub MeasurableSet.of_discrete
  have hcompl_le : (bernoulliMatrixMeasure (m n) n (p n)).real Gᶜ ≤ (n : ℝ) ^ (-D) :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans (hmarkov.trans hexp_bound)
  change 1 - (n : ℝ) ^ (-D) ≤ (bernoulliMatrixMeasure (m n) n (p n)).real G
  linarith

/-- Existential-constant form (`valIP A ≳ (1 / p(n)) * log (m(n) * p(n) / log n)`) of the dense
first-moment lower bound under `IsBernoulliHSRegime m p δ` and `D ≥ 1`. -/
theorem exists_pos_measureReal_valIP_ge_div_p_mul_log {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop)
    {D : ℝ} (hD : 1 ≤ D) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, 1 - (n : ℝ) ^ (-D) ≤
      (bernoulliMatrixMeasure (m n) n (p n)).real
        {A | ENNReal.ofReal
          ((c / (p n : ℝ)) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))) ≤
          valIP A} := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [measureReal_valIP_ge_quarter_div_p_mul_log h hdense hD] with n hn
  have heq : ((1 / 4 : ℝ) / (p n : ℝ)) = 1 / (4 * (p n : ℝ)) := by ring
  simpa only [heq] using hn

private lemma nat_pow_le_pow_mul_choose {n k : ℕ} (hk : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hnk : (n + 1) * k ≤ n * (k + 1) := by
        calc
          (n + 1) * k = n * k + k := add_mul n 1 k |>.trans (by rw [one_mul])
          _ ≤ n * k + n := Nat.add_le_add_left hkn _
          _ = n * (k + 1) := (mul_add_one n k).symm
      have hpow : (n + 1) ^ k * k ^ k ≤ n ^ k * (k + 1) ^ k := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hnk k
      have hih : n ^ k * (k + 1) ^ k ≤ k ^ k * (n.choose k * (k + 1) ^ k) := by
        calc
          n ^ k * (k + 1) ^ k ≤ (k ^ k * n.choose k) * (k + 1) ^ k :=
            Nat.mul_le_mul_right _ (ih hkn)
          _ = k ^ k * (n.choose k * (k + 1) ^ k) := by ring
      have hkk_pos : 0 < k ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact pow_pos hkpos k
      have hcancel : (n + 1) ^ k ≤ n.choose k * (k + 1) ^ k :=
        Nat.le_of_mul_le_mul_left
          (by simpa only [mul_comm ((n + 1) ^ k) (k ^ k)] using hpow.trans hih) hkk_pos
      calc
        (n + 1) ^ (k + 1) = (n + 1) * (n + 1) ^ k := by rw [pow_succ']
        _ ≤ (n + 1) * (n.choose k * (k + 1) ^ k) := Nat.mul_le_mul_left _ hcancel
        _ = (k + 1) ^ k * ((n + 1) * n.choose k) := by ring
        _ = (k + 1) ^ k * ((n + 1).choose (k + 1) * (k + 1)) := by
          rw [Nat.add_one_mul_choose_eq]
        _ = (k + 1) ^ (k + 1) * (n + 1).choose (k + 1) := by
          rw [pow_succ']
          ring

/-- Upper-threshold first-moment lower bound (`1 ≤ 𝔼[Z_{k^*}]`): in the dense regime
`m(n) * p(n) / log n → ∞` under `IsBernoulliHSRegime m p δ`, the integer-rounded threshold
`k^*(n) = ⌈(1 / p(n)) * log ((1 / δ) * (m(n) * p(n) / log n))⌉₊` satisfies
`1 ≤ ∫ A, (hittingCount A (k^*(n)) : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n)` eventually. -/
theorem eventually_one_le_integral_hittingCount_ceil {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ ∫ A, (hittingCount A
          ⌈(1 / (p n : ℝ)) * Real.log ((1 / δ) * ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))⌉₊ :
          ℝ) ∂bernoulliMatrixMeasure (m n) n (p n) := by
  have hδ_pos : 0 < δ := h.δ_pos
  have hδ1 : 0 < 1 - δ := sub_pos.mpr h.δ_lt_one
  obtain ⟨_, _, C, hC, hm⟩ := (isBernoulliHSRegime_def m p δ ▸ h).1
  have hp_ev := (isBernoulliHSRegime_def m p δ ▸ h).2.2
  let R : ℕ → ℝ := fun n ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)
  let kStar : ℕ → ℕ := fun n ↦ ⌈(1 / (p n : ℝ)) * Real.log ((1 / δ) * R n)⌉₊
  have hlogR_top : Filter.Tendsto (fun n : ℕ ↦ Real.log ((1 / δ) * R n))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.const_mul_atTop (one_div_pos.mpr hδ_pos) hdense)
  filter_upwards [Filter.eventually_ge_atTop 16, hm, hp_ev,
    hdense.eventually_ge_atTop (max 1 (2 * δ)),
    hlogR_top.eventually_ge_atTop (max 1 (4 * δ / (1 - δ))),
    eventually_log_mul_rpow_le_rpow (div_pos (mul_pos (Real.exp_pos 1) hC) hδ_pos) hC
      (half_pos hδ1)]
    with n hn16 hmn hpn hRn hlogRn hlogEC
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen hn16
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le one_pos hlogn_ge_one
  have hp_pos : 0 < (p n : ℝ) :=
    (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)).trans_le hpn.1
  have hR_pos : 0 < R n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hRn)
  have hlogR_ge_one : 1 ≤ Real.log ((1 / δ) * R n) := (le_max_left _ _).trans hlogRn
  have hk_ge_raw : (1 / (p n : ℝ)) * Real.log ((1 / δ) * R n) ≤ (kStar n : ℝ) := Nat.le_ceil _
  have hk_pos : 0 < kStar n := by
    have hpos : 0 < (1 / (p n : ℝ)) * Real.log ((1 / δ) * R n) := by positivity
    exact_mod_cast hpos.trans_le hk_ge_raw
  have hk_real_pos : (0 : ℝ) < (kStar n : ℝ) := Nat.cast_pos.mpr hk_pos
  -- Upper bound `(kStar n : ℝ) ≤ (n : ℝ) ^ ((1 + δ) / 2)`
  have hk_le_rpow : (kStar n : ℝ) ≤ (n : ℝ) ^ ((1 + δ) / 2) := by
    have hm_le : R n ≤ (m n : ℝ) :=
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hp_pos.le)
        one_pos hlogn_ge_one).trans (by rw [div_one]; exact (mul_le_mul_of_nonneg_left
          (hpn.2.trans (by norm_num)) (Nat.cast_nonneg _)).trans_eq (mul_one _))
    have harg_le : Real.exp 1 * ((1 / δ) * R n) ≤
        (Real.exp 1 * C / δ) * (n : ℝ) ^ C := by
      have h1 := mul_le_mul_of_nonneg_left (hm_le.trans hmn.2)
        (mul_nonneg (Real.exp_nonneg 1) (one_div_pos.mpr hδ_pos).le)
      linarith [show Real.exp 1 * (1 / δ) * (C * (n : ℝ) ^ C) =
        (Real.exp 1 * C / δ) * (n : ℝ) ^ C by ring,
        show Real.exp 1 * ((1 / δ) * R n) = Real.exp 1 * (1 / δ) * R n by ring]
    have hlog_le : Real.log ((1 / δ) * R n) + 1 ≤ (n : ℝ) ^ ((1 - δ) / 2) := by
      have h1 := (Real.log_le_log (by positivity) harg_le).trans hlogEC
      rwa [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, add_comm] at h1
    have hceil : (kStar n : ℝ) ≤ (1 / (p n : ℝ)) * Real.log ((1 / δ) * R n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hinv_p : 1 / (p n : ℝ) ≤ (n : ℝ) ^ δ := by
      simpa using one_div_le_one_div_of_le (div_pos one_pos (Real.rpow_pos_of_pos hn_pos δ)) hpn.1
    have hrpow_ge_one : 1 ≤ (n : ℝ) ^ δ :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hδ_pos.le
    calc
      (kStar n : ℝ) ≤ (n : ℝ) ^ δ * (Real.log ((1 / δ) * R n) + 1) := by
        linarith [mul_le_mul_of_nonneg_right hinv_p (zero_le_one.trans hlogR_ge_one)]
      _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ ((1 - δ) / 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (n : ℝ) ^ ((1 + δ) / 2) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hk_le_n : kStar n ≤ n := Nat.cast_le.mp (hk_le_rpow.trans
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (by linarith [h.δ_lt_one])).trans_eq (Real.rpow_one _)))
  -- Lower bound `(n.choose (kStar n) : ℝ)` and `(1 - (1 - p n) ^ kStar n) ^ m n`
  have hchoose_ge : Real.exp ((kStar n : ℝ) * (((1 - δ) / 2) * Real.log (n : ℝ))) ≤
      (n.choose (kStar n) : ℝ) := by
    have hdiv_pow : ((n : ℝ) / (kStar n : ℝ)) ^ kStar n ≤ (n.choose (kStar n) : ℝ) := by
      rw [div_pow, div_le_iff₀' (pow_pos hk_real_pos _)]
      exact_mod_cast nat_pow_le_pow_mul_choose hk_le_n
    have hratio : (n : ℝ) ^ ((1 - δ) / 2) ≤ (n : ℝ) / (kStar n : ℝ) := by
      rw [le_div_iff₀ hk_real_pos]
      calc
        (n : ℝ) ^ ((1 - δ) / 2) * (kStar n : ℝ)
          ≤ (n : ℝ) ^ ((1 - δ) / 2) * (n : ℝ) ^ ((1 + δ) / 2) :=
            mul_le_mul_of_nonneg_left hk_le_rpow (by positivity)
        _ = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, show (1 - δ) / 2 + (1 + δ) / 2 = 1 by ring, Real.rpow_one]
    calc
      Real.exp ((kStar n : ℝ) * (((1 - δ) / 2) * Real.log (n : ℝ)))
        = ((n : ℝ) ^ ((1 - δ) / 2)) ^ kStar n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
          congr 1; ring
      _ ≤ ((n : ℝ) / (kStar n : ℝ)) ^ kStar n := pow_le_pow_left₀ (by positivity) hratio _
      _ ≤ (n.choose (kStar n) : ℝ) := hdiv_pow
  have hhit_ge : Real.exp (-(2 * δ * Real.log (n : ℝ) / (p n : ℝ))) ≤
      (1 - (1 - (p n : ℝ)) ^ kStar n) ^ m n := by
    have h1p_le : (1 - (p n : ℝ)) ^ kStar n ≤ δ / R n := by
      have hbase_le : 1 - (p n : ℝ) ≤ Real.exp (-(p n : ℝ)) := by
        linarith [Real.add_one_le_exp (-(p n : ℝ))]
      have hpk_ge : Real.log ((1 / δ) * R n) ≤ (p n : ℝ) * (kStar n : ℝ) :=
        (div_le_iff₀' hp_pos).mp (by simpa only [one_div_mul_eq_div] using hk_ge_raw)
      calc
        (1 - (p n : ℝ)) ^ kStar n
          ≤ (Real.exp (-(p n : ℝ))) ^ kStar n :=
            pow_le_pow_left₀ (sub_nonneg.mpr (unitInterval.le_one (p n))) hbase_le _
        _ = Real.exp (-((p n : ℝ) * (kStar n : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log ((1 / δ) * R n)) := Real.exp_le_exp.mpr (neg_le_neg hpk_ge)
        _ = δ / R n := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
            field_simp [hδ_pos.ne', hR_pos.ne']
    have hR_ge_2d : 2 * δ ≤ R n := (le_max_right _ _).trans hRn
    have h1p_half : (1 - (p n : ℝ)) ^ kStar n ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨pow_nonneg (sub_nonneg.mpr (unitInterval.le_one (p n))) _,
        h1p_le.trans ((div_le_iff₀ hR_pos).mpr (by linarith))⟩
    have hexp_pow := exp_neg_two_mul_le_one_sub_pow h1p_half (m n)
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by
      by_contra hm0; push Not at hm0
      have hm_eq : (m n : ℝ) = 0 := le_antisymm hm0 (Nat.cast_nonneg _)
      have hR0 : R n = 0 := by simp [R, hm_eq]
      linarith
    have hrew : 2 * (δ / R n) * (m n : ℝ) = 2 * δ * Real.log (n : ℝ) / (p n : ℝ) := by
      dsimp [R]; field_simp [hm_pos.ne', hp_pos.ne', hlogn_pos.ne']
    have hm_mul_le : 2 * (1 - (p n : ℝ)) ^ kStar n * (m n : ℝ) ≤
        2 * δ * Real.log (n : ℝ) / (p n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1p_le zero_le_two)
        (Nat.cast_nonneg (m n))
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans hexp_pow
  change 1 ≤ ∫ A, (hittingCount A (kStar n) : ℝ) ∂bernoulliMatrixMeasure (m n) n (p n)
  rw [integral_hittingCount]
  have hexp_sum_nn : 0 ≤ (kStar n : ℝ) * (((1 - δ) / 2) * Real.log (n : ℝ)) -
      2 * δ * Real.log (n : ℝ) / (p n : ℝ) := by
    have hprod_ge : 2 * δ ≤ (1 / 2 : ℝ) * (1 - δ) * Real.log ((1 / δ) * R n) := by
      have h' := (div_le_iff₀ hδ1).mp ((le_max_right _ _).trans hlogRn); linarith
    have hk_prod : 2 * δ / (p n : ℝ) ≤ (kStar n : ℝ) * ((1 - δ) / 2) := by
      calc
        2 * δ / (p n : ℝ)
          ≤ ((1 / 2 : ℝ) * (1 - δ) * Real.log ((1 / δ) * R n)) / (p n : ℝ) :=
            div_le_div_of_nonneg_right hprod_ge hp_pos.le
        _ = ((1 / (p n : ℝ)) * Real.log ((1 / δ) * R n)) * ((1 - δ) / 2) := by ring
        _ ≤ (kStar n : ℝ) * ((1 - δ) / 2) := mul_le_mul_of_nonneg_right hk_ge_raw (by positivity)
    have hmul_log := mul_le_mul_of_nonneg_right hk_prod hlogn_pos.le
    linarith [show (2 * δ / (p n : ℝ)) * Real.log (n : ℝ) =
      2 * δ * Real.log (n : ℝ) / (p n : ℝ) by ring]
  calc
    (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp ((kStar n : ℝ) * (((1 - δ) / 2) * Real.log (n : ℝ)) -
          2 * δ * Real.log (n : ℝ) / (p n : ℝ)) := Real.exp_le_exp.mpr hexp_sum_nn
    _ = Real.exp ((kStar n : ℝ) * (((1 - δ) / 2) * Real.log (n : ℝ))) *
          Real.exp (-(2 * δ * Real.log (n : ℝ) / (p n : ℝ))) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ (n.choose (kStar n) : ℝ) * (1 - (1 - (p n : ℝ)) ^ kStar n) ^ m n :=
        mul_le_mul hchoose_ge hhit_ge (Real.exp_nonneg _) (by positivity)

/-- Unbounded high-probability multiplicative integrality gap in the dense regime: under
`IsBernoulliHSRegime m p δ` and `m(n) * p(n) / log n → ∞`, for every multiplier `M : ℝ`, with high
probability `IsIPFeasible A` holds and `M * (valLP A).toReal < (valIP A).toReal`. -/
theorem holdsWHP_mul_toReal_valLP_lt_toReal_valIP {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop)
    (M : ℝ) :
    HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
      (fun _ ↦ {A | IsIPFeasible A ∧ M * (valLP A).toReal < (valIP A).toReal}) := by
  rw [holdsWHP_def]
  obtain ⟨c, hc, hLP⟩ := exists_pos_measureReal_valLP_le_two_div_p h
  have hIP := measureReal_valIP_ge_quarter_div_p_mul_log h hdense (D := 2) (by norm_num)
  have hlogR_top : Filter.Tendsto
      (fun n : ℕ ↦ Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hdense
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2, h.eventually_p_pos, hLP, hIP,
    eventually_exp_neg_mul_rpow_le_rpow_neg hc (sub_pos.mpr h.δ_lt_one) two_pos,
    hlogR_top.eventually_gt_atTop (max 1 (8 * max M 0))]
    with n hn2 hp_pos hLPn hIPn hexp_le hlogR
  let μ := bernoulliMatrixMeasure (m n) n (p n)
  let E₁ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | valLP A ≤ ENNReal.ofReal (2 / (p n : ℝ))}
  let t : ℝ := (1 / (4 * (p n : ℝ))) * Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ))
  let E₂ : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) := {A | ENNReal.ofReal t ≤ valIP A}
  let G : Set (Matrix (Fin (m n)) (Fin n) (Fin 2)) :=
    {A | IsIPFeasible A ∧ M * (valLP A).toReal < (valIP A).toReal}
  have hlogR_gt : 8 * max M 0 < Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
    lt_of_le_of_lt (le_max_right _ _) hlogR
  have ht_pos : 0 < t := by
    dsimp [t]
    have h1 : 1 < Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) :=
      lt_of_le_of_lt (le_max_left _ _) hlogR
    positivity
  have hsub : E₁ ∩ E₂ ⊆ G := by
    rintro A ⟨hA1, hA2⟩
    have hlp_feas : IsLPFeasible A :=
      valLP_lt_top_iff.mp (hA1.trans_lt ENNReal.ofReal_lt_top)
    have hip_feas : IsIPFeasible A := isIPFeasible_iff_isLPFeasible.mpr hlp_feas
    have hlp_toReal : (valLP A).toReal ≤ 2 / (p n : ℝ) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hip_toReal : t ≤ (valIP A).toReal := by
      have h := ENNReal.toReal_mono (valIP_lt_top_iff.mpr hip_feas).ne hA2
      rwa [ENNReal.toReal_ofReal ht_pos.le] at h
    have hM_lt : M * (valLP A).toReal < t := by
      have hM_le : M * (valLP A).toReal ≤ max M 0 * (2 / (p n : ℝ)) := by
        calc
          M * (valLP A).toReal ≤ max M 0 * (valLP A).toReal :=
            mul_le_mul_of_nonneg_right (le_max_left M 0) ENNReal.toReal_nonneg
          _ ≤ max M 0 * (2 / (p n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlp_toReal (le_max_right M 0)
      have hstrict : max M 0 * (2 / (p n : ℝ)) < t := by
        dsimp [t]
        have hmul := mul_lt_mul_of_pos_left hlogR_gt
          (div_pos one_pos (by positivity : 0 < 4 * (p n : ℝ)))
        calc
          max M 0 * (2 / (p n : ℝ)) = (1 / (4 * (p n : ℝ))) * (8 * max M 0) := by ring
          _ < (1 / (4 * (p n : ℝ))) *
                Real.log ((m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) := hmul
      exact hM_le.trans_lt hstrict
    exact ⟨hip_feas, hM_lt.trans_le hip_toReal⟩
  have hcompl_union : Gᶜ ⊆ E₁ᶜ ∪ E₂ᶜ := by
    rw [← Set.compl_inter]
    exact Set.compl_subset_compl.mpr hsub
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hE1c : μ.real E₁ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have h1 := probReal_compl_eq_one_sub (μ := μ) (MeasurableSet.of_discrete (s := E₁))
    have hLP' : 1 - Real.exp (-c * (n : ℝ) ^ (1 - δ)) ≤ μ.real E₁ := hLPn
    linarith [hexp_le]
  have hE2c : μ.real E₂ᶜ ≤ (n : ℝ) ^ (-2 : ℝ) := by
    have h2 := probReal_compl_eq_one_sub (μ := μ) (MeasurableSet.of_discrete (s := E₂))
    have hIP' : 1 - (n : ℝ) ^ (-2 : ℝ) ≤ μ.real E₂ := hIPn
    linarith
  have hGc : μ.real Gᶜ ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    calc
      μ.real Gᶜ ≤ μ.real (E₁ᶜ ∪ E₂ᶜ) := measureReal_mono hcompl_union (measure_ne_top _ _)
      _ ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := measureReal_union_le _ _
      _ ≤ (n : ℝ) ^ (-2 : ℝ) + (n : ℝ) ^ (-2 : ℝ) := add_le_add hE1c hE2c
      _ = 2 * (n : ℝ) ^ (-2 : ℝ) := (two_mul _).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_two : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h2_le_inv : 2 * (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) := by
    have h1 : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
      nth_rw 2 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc
      2 * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-2 : ℝ) * 2 := mul_comm _ _
      _ ≤ (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn_two (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-1 : ℝ) := h1
  have hG_eq := probReal_compl_eq_one_sub (μ := μ) (MeasurableSet.of_discrete (s := G))
  change 1 - (n : ℝ) ^ (-1 : ℝ) ≤ μ.real G
  linarith

end FirstMomentDenseLowerBound

end Papers.arxiv_2305_05565
