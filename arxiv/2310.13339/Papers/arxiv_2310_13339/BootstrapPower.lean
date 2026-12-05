module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13339.Defs
public import Papers.arxiv_2310_13339.TransformsAndOrders
public import Papers.arxiv_2310_13339.EmpiricalTTT

import Mathlib.Probability.Moments.Variance

/-!
# Bootstrap Test Power Consistency (`Proposition 1(2)`, `Proposition 2(2)`, `Proposition 3(2)`)

Proves asymptotic power `1` under the alternative (`H₁`) for the bootstrap TTT order test
(Proposition 1(2), `\label{ptest}`), the one-sample bootstrap NBUE goodness-of-fit test
(Proposition 2(2), `\label{NBUE test}`, under the `1`-sample `n` repair of the `L339` `r_{n,m}`
copy-paste typo), and the bootstrap excess wealth order test (Proposition 3(2), `\label{ewtest}`).
All proofs operate directly via conditional empirical-bootstrap uniform concentration and do not
depend on weak convergence in `C([0, 1], ℝ)` (`Theorem 1`, `Corollary 1`, `Corollary 2`) or
positivity of limiting quantiles (`Lemma 1(1)`).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped unitInterval ENNReal Topology

/-! ### Second-moment extraction from Assumption 1 -/

/-- A finite `(2 + ε)`-th moment (`ε > 0`) implies `x^2` is integrable. -/
theorem integrable_sq_of_finite_moment_two_add {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ}
    (hε : 0 < ε) (h : Integrable (fun x : ℝ ↦ |x| ^ (2 + ε)) μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) μ :=
  ((integrable_const (1 : ℝ)).add h).mono' (continuous_pow 2).measurable.aestronglyMeasurable <|
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      rcases le_or_gt |x| 1 with hx | hx
      · exact (pow_le_one₀ (abs_nonneg x) hx).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg x) _))
      · rw [← Real.rpow_natCast |x| 2, Nat.cast_ofNat]
        exact (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)).trans
          (le_add_of_nonneg_left zero_le_one)

private lemma integrable_sq_of_ass1HalfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1HalfLine μ f) : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  have := h.isProb
  obtain ⟨ε, hε, hmom⟩ := h.finite_moment_two_add
  exact integrable_sq_of_finite_moment_two_add hε hmom

private lemma integrable_sq_of_ass1Real {μ : Measure ℝ} {f : ℝ → ℝ}
    (h : SatisfiesAss1Real μ f) : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  have := h.isProb
  obtain ⟨ε, hε, hmom⟩ := h.finite_moment_two_add
  exact integrable_sq_of_finite_moment_two_add hε hmom

private lemma integrable_id_of_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable id μ :=
  ((integrable_const (1 : ℝ)).add h2).mono' measurable_id.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, id_eq]
      change |y| ≤ 1 + y ^ 2
      nlinarith [sq_abs y, abs_nonneg y, sq_nonneg (|y| - 1)])

/-! ### Conditional bootstrap uniform concentration -/

private lemma uniformOn_sampleMean_sub_ge_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ)
    {g : ℝ → ℝ} (hg : Measurable g) {δ : ℝ} (hδ : 0 < δ) :
    (uniformOn (Set.univ : Set (Fin n → Fin n))).real
      {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (x (ω i)) - (n : ℝ)⁻¹ * ∑ k : Fin n, g (x k)|} ≤
      ((n : ℝ)⁻¹ * ∑ k : Fin n, g (x k) ^ 2) / ((n : ℝ) * δ ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let B : Measure (Fin n → ℝ) := bootstrapSampleLaw (Fin n) x
  let S : (Fin n → ℝ) → ℝ := fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i)
  let mx : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin n, g (x k)
  let φ : (Fin n → Fin n) → (Fin n → ℝ) := fun ω i ↦ x (ω i)
  have hφ : Measurable φ := measurable_of_finite φ
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      hg.comp (measurable_pi_apply i))
  have hU_prob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin n))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  let C : ℝ := (Finset.univ : Finset (Fin n → Fin n)).sup' Finset.univ_nonempty fun ω ↦ |S (φ ω)|
  have hSφ_memLp : MemLp (S ∘ φ) 2 (uniformOn (Set.univ : Set (Fin n → Fin n))) :=
    MemLp.of_bound (measurable_of_finite (S ∘ φ)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun ω ↦ |S (φ ω)|) (Finset.mem_univ ω))
  have hS_memLp : MemLp S 2 B := by
    rw [show B = (uniformOn (Set.univ : Set (Fin n → Fin n))).map φ from
      bootstrapSampleLaw_eq_map_uniformOn (Fin n) x]
    exact (memLp_map_measure_iff hS_meas.aestronglyMeasurable hφ.aemeasurable).mpr hSφ_memLp
  have hmean : ∫ y, S y ∂B = mx := by
    simpa only [B, S, mx, Fintype.card_fin] using
      integral_sampleMean_bootstrapSampleLaw (ι := Fin n) hg x
  have hvar : Var[S; B] = ((n : ℝ) * (n : ℝ))⁻¹ * ∑ k : Fin n, (g (x k) - mx) ^ 2 := by
    simpa only [B, S, mx, Fintype.card_fin] using
      variance_sampleMean_bootstrapSampleLaw (ι := Fin n) hg x
  have hsum_sq : ∑ k : Fin n, (g (x k) - mx) ^ 2 ≤ ∑ k : Fin n, g (x k) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hmx : ∑ k : Fin n, g (x k) = (n : ℝ) * mx := by
      dsimp [mx]; field_simp [hn_pos.ne']
    have hsum_id : ∑ k : Fin n, (g (x k) - mx) ^ 2 =
        (∑ k : Fin n, g (x k) ^ 2) - (n : ℝ) * mx ^ 2 := by
      calc ∑ k : Fin n, (g (x k) - mx) ^ 2
          = ∑ k : Fin n, (g (x k) ^ 2 - 2 * mx * g (x k) + mx ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin n, g (x k) ^ 2) - 2 * mx * (∑ k : Fin n, g (x k)) +
            (n : ℝ) * mx ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ k : Fin n, g (x k) ^ 2) - (n : ℝ) * mx ^ 2 := by rw [hmx]; ring
    linarith [mul_nonneg hn_pos.le (sq_nonneg mx)]
  have hvar_bd : Var[S; B] ≤ ((n : ℝ)⁻¹ * ∑ k : Fin n, g (x k) ^ 2) / (n : ℝ) := by
    rw [hvar, mul_inv, mul_comm ((n : ℝ)⁻¹) ((n : ℝ)⁻¹), mul_assoc, div_eq_mul_inv,
      mul_comm ((n : ℝ)⁻¹ * ∑ k : Fin n, g (x k) ^ 2) ((n : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_sq (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hS_memLp hδ)
  rw [← measureReal_def, hmean,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hcheb
  have hm_set : MeasurableSet {y : Fin n → ℝ | δ ≤ |S y - mx|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hS_meas.sub_const mx))
  rw [show {ω : Fin n → Fin n | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (x (ω i)) -
      (n : ℝ)⁻¹ * ∑ k : Fin n, g (x k)|} = φ ⁻¹' {y | δ ≤ |S y - mx|} from rfl,
    ← map_measureReal_apply hφ hm_set, ← bootstrapSampleLaw_eq_map_uniformOn (Fin n) x]
  exact hcheb.trans ((div_le_div_of_nonneg_right hvar_bd (sq_nonneg _)).trans_eq (div_div _ _ _))

private lemma uniformOn_norm_empTttTransform_sub_ge_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    {ε : ℝ} (hε : 0 < ε) (M₂ : ℝ) (hM₂ : 0 ≤ M₂) :
    ∃ δ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ [NeZero n] (x : Fin n → ℝ), (∀ i, 0 ≤ x i) →
        kolmogorovSmirnovDist (empiricalMeasureOfFintype x : Measure ℝ) μ < δ / 2 →
        |(∑ i : Fin n, x i) / (n : ℝ) - ∫ y : ℝ, y ∂μ| < δ / 2 →
        (n : ℝ)⁻¹ * ∑ i : Fin n, x i ^ 2 ≤ M₂ →
          ‖empTttTransform x - tttContinuousMap h0 hint hmono hpos‖ < ε ∧
            (uniformOn (Set.univ : Set (Fin n → Fin n))).real
              {ω | ε ≤ ‖empTttTransform (x ∘ ω) - tttContinuousMap h0 hint hmono hpos‖} ≤
              C / (n : ℝ) := by
  obtain ⟨δ, hδ, N₀, hN₀, hcore⟩ :=
    exists_delta_nat_norm_empTttTransform_sub_lt h0 hint hmono hpos hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (half_pos (half_pos hδ))
  set m : ℕ := max 2 (m₀ + 1)
  let C : ℝ := 2 * (m : ℝ) / (δ / 4) ^ 2 + M₂ / (δ / 2) ^ 2
  refine ⟨δ, hδ, N₀, hN₀, C, by positivity, fun n hn _ x hx hks_x hmean_x hsq_x ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀.trans hn
  have hTx : ‖empTttTransform x - tttContinuousMap h0 hint hmono hpos‖ < ε :=
    hcore n hn x hx (hks_x.trans (half_lt_self hδ)) (hmean_x.trans (half_lt_self hδ))
  refine ⟨hTx, ?_⟩
  let U := uniformOn (Set.univ : Set (Fin n → Fin n))
  have hU_prob : IsProbabilityMeasure U :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hsub :
      {ω : Fin n → Fin n | ε ≤ ‖empTttTransform (x ∘ ω) - tttContinuousMap h0 hint hmono hpos‖} ⊆
        {ω | δ / 2 ≤ kolmogorovSmirnovDist (empiricalMeasureOfFintype (x ∘ ω) : Measure ℝ)
            (empiricalMeasureOfFintype x : Measure ℝ)} ∪
          {ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, x (ω i) - (n : ℝ)⁻¹ * ∑ k : Fin n, x k|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hks_ω : kolmogorovSmirnovDist (empiricalMeasureOfFintype (x ∘ ω) : Measure ℝ) μ < δ :=
      (kolmogorovSmirnovDist_triangle _ (empiricalMeasureOfFintype x : Measure ℝ) μ).trans_lt
        (by linarith [hnot.1, hks_x])
    have hmean_ω : |(∑ i : Fin n, x (ω i)) / (n : ℝ) - ∫ y : ℝ, y ∂μ| < δ := by
      have h1 : |(∑ i : Fin n, x (ω i)) / (n : ℝ) - (∑ k : Fin n, x k) / (n : ℝ)| < δ / 2 := by
        simpa only [div_eq_inv_mul, mul_comm _ ((n : ℝ)⁻¹)] using hnot.2
      exact (abs_sub_le _ ((∑ k : Fin n, x k) / (n : ℝ)) _).trans_lt (by linarith [h1, hmean_x])
    exact (hcore n hn (x ∘ ω) (fun i ↦ hx (ω i)) hks_ω hmean_ω).not_ge hω
  have hks_le : U.real {ω | δ / 2 ≤ kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (x ∘ ω) : Measure ℝ)
      (empiricalMeasureOfFintype x : Measure ℝ)} ≤ (2 * (m : ℝ) / (δ / 4) ^ 2) / (n : ℝ) := by
    let Phat : (Fin n → ℝ) → Measure ℝ := fun y ↦ (empiricalMeasureOfFintype y : Measure ℝ)
    let q : ℕ → ℝ := fun j ↦ (Phat x).quantile ((j : ℝ) / m)
    have hm_ge : (m₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 (m₀ + 1)
    have h1m : 1 / (m : ℝ) < δ / 4 := by
      have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m₀ : ℝ) + 1) hm_ge
      linarith [hle, hm₀]
    have hsub_ks : {ω : Fin n → Fin n | δ / 2 ≤ kolmogorovSmirnovDist (Phat (x ∘ ω)) (Phat x)} ⊆
        ⋃ j ∈ Finset.Ico 1 m,
          ({ω | δ / 4 ≤ |(Phat (x ∘ ω)).real (Set.Iic (q j)) - (Phat x).real (Set.Iic (q j))|} ∪
           {ω | δ / 4 ≤
             |(Phat (x ∘ ω)).real (Set.Iio (q j)) - (Phat x).real (Set.Iio (q j))|}) := by
      intro ω hω
      have hm2 : 2 ≤ m := le_max_left 2 (m₀ + 1)
      have hsup : δ / 4 ≤ (Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun j ↦
          max |(Phat (x ∘ ω)).real (Set.Iic (q j)) - (Phat x).real (Set.Iic (q j))|
            |(Phat (x ∘ ω)).real (Set.Iio (q j)) - (Phat x).real (Set.Iio (q j))| := by
        dsimp only [q]
        linarith [show δ / 2 ≤ kolmogorovSmirnovDist (Phat (x ∘ ω)) (Phat x) from hω,
          kolmogorovSmirnovDist_le_inv_add_sup_quantile (Phat (x ∘ ω)) (Phat x) hm2]
      obtain ⟨j, hj, hjm⟩ := (Finset.le_sup'_iff _).mp hsup
      exact Set.mem_iUnion₂.mpr ⟨j, hj, le_max_iff.mp hjm⟩
    have hterm : ∀ (B : Set ℝ), MeasurableSet B →
        U.real {ω | δ / 4 ≤ |(Phat (x ∘ ω)).real B - (Phat x).real B|} ≤
          1 / ((n : ℝ) * (δ / 4) ^ 2) := fun B hB ↦ by
      let g : ℝ → ℝ := B.indicator (1 : ℝ → ℝ)
      have h_eq : ∀ y : Fin n → ℝ, (Phat y).real B = (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i) := fun y ↦ by
        rw [measureReal_def, empiricalMeasureOfFintype_apply hB, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin,
          ENNReal.toReal_sum fun i _ ↦ by by_cases h : y i ∈ B <;> simp [h]]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : y i ∈ B <;> simp [g, h]
      simp_rw [show ∀ ω : Fin n → Fin n,
          (Phat (x ∘ ω)).real B = (n : ℝ)⁻¹ * ∑ i : Fin n, g (x (ω i)) from fun ω ↦ h_eq (x ∘ ω),
        h_eq x]
      have hg_meas : Measurable g := (measurable_const (a := (1 : ℝ))).indicator hB
      have hbd : U.real {ω | δ / 4 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, g (x (ω i)) -
            (n : ℝ)⁻¹ * ∑ k : Fin n, g (x k)|} ≤
          ((n : ℝ)⁻¹ * ∑ k : Fin n, g (x k) ^ 2) / ((n : ℝ) * (δ / 4) ^ 2) :=
        uniformOn_sampleMean_sub_ge_le hn1 x hg_meas (by positivity)
      have hsq1 : (n : ℝ)⁻¹ * ∑ k : Fin n, g (x k) ^ 2 ≤ 1 := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hsum_le : ∑ k : Fin n, g (x k) ^ 2 ≤ ∑ _ : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ by by_cases h : x k ∈ B <;> simp [g, h]
        have hsum : ∑ k : Fin n, g (x k) ^ 2 ≤ (n : ℝ) := hsum_le.trans_eq (by simp)
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hn_pos.ne')
      exact hbd.trans (div_le_div_of_nonneg_right hsq1 (by positivity))
    refine ((measureReal_mono hsub_ks (measure_ne_top U _)).trans
      ((measureReal_biUnion_finset_le _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ (measureReal_union_le _ _).trans
          (add_le_add (hterm _ measurableSet_Iic) (hterm _ measurableSet_Iio))))).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hm1 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
    exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (by ring)
  have hmean_le : U.real {ω | δ / 2 ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, x (ω i) -
      (n : ℝ)⁻¹ * ∑ k : Fin n, x k|} ≤ (M₂ / (δ / 2) ^ 2) / (n : ℝ) := by
    have hbd := uniformOn_sampleMean_sub_ge_le hn1 x measurable_id (half_pos hδ)
    refine hbd.trans ?_
    rw [div_div, mul_comm (n : ℝ) ((δ / 2) ^ 2)]
    exact div_le_div_of_nonneg_right hsq_x (by positivity)
  refine ((measureReal_mono hsub (measure_ne_top U _)).trans (measureReal_union_le _ _)).trans ?_
  calc U.real _ + U.real _ ≤ (2 * (m : ℝ) / (δ / 4) ^ 2) / (n : ℝ) +
          (M₂ / (δ / 2) ^ 2) / (n : ℝ) := add_le_add hks_le hmean_le
    _ = C / (n : ℝ) := by dsimp [C]; ring

/-! ### Population-sample goodness event and helper bounds -/

private lemma eventually_goodSample_complement_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) [∀ k, NeZero (n k)]
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    {δ : ℝ} (hδ : 0 < δ) :
    let M₂ : ℝ := (∫ y : ℝ, y ^ 2 ∂μ) + 1
    Tendsto (fun k ↦ P.real ({θ : Ω | (∀ i, 0 ≤ X k i θ) ∧
        kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ < δ / 2 ∧
        |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ| < δ / 2 ∧
        (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (X k i θ) ^ 2 ≤ M₂}ᶜ)) atTop (𝓝 0) := by
  intro M₂
  have hn1 : ∀ k, 1 ≤ n k := fun k ↦ NeZero.pos (n k)
  have hint := integrable_id_of_sq h2
  have hE0 : ∀ k, P.real (⋃ i : Fin (n k), {θ | X k i θ < 0}) = 0 := fun k ↦ by
    have hnull : P (⋃ i : Fin (n k), {θ | X k i θ < 0}) = 0 := measure_iUnion_null fun i ↦ by
      rw [show {θ | X k i θ < 0} = X k i ⁻¹' Set.Iio 0 from rfl,
        ← Measure.map_apply (hX k i) measurableSet_Iio, hmap k i, h0]
    simp [measureReal_def, hnull]
  have hks := tendsto_measureReal_kolmogorovSmirnovDist hn_top hX hmap hindep (half_pos hδ)
  have hmean := tendsto_measureReal_sampleMean_sub hint hn_top hn1 hX hmap hindep (half_pos hδ)
  have hsq : Tendsto (fun k ↦ P.real {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
      ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|}) atTop (𝓝 0) := by
    have h2m : IsProbabilityMeasure (μ.map fun x : ℝ ↦ x ^ 2) :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_pow 2).measurable.aemeasurable).mpr inferInstance
    have h2int : Integrable id (μ.map fun x : ℝ ↦ x ^ 2) :=
      (integrable_map_measure aestronglyMeasurable_id
        (continuous_pow 2).measurable.aemeasurable).mpr h2
    exact tendsto_measureReal_sampleMean_sub h2int hn_top hn1
      (fun k i ↦ (continuous_pow 2).measurable.comp (hX k i))
      (fun k i ↦ by rw [← Measure.map_map (continuous_pow 2).measurable (hX k i), hmap k i])
      (fun k i j hij ↦ (hindep k hij).comp (continuous_pow 2).measurable
        (continuous_pow 2).measurable) one_pos
  have hsum_tend : Tendsto (fun k ↦ P.real (⋃ i : Fin (n k), {θ | X k i θ < 0}) +
      (P.real {θ | δ / 2 ≤ kolmogorovSmirnovDist
          (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ} +
        (P.real {θ | δ / 2 ≤ |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ|} +
         P.real {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
            ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|}))) atTop (𝓝 0) := by
    simpa only [add_zero] using (tendsto_const_nhds.congr fun k ↦ (hE0 k).symm).add
      (hks.add (hmean.add hsq))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have h2int_eq : ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2) = ∫ y : ℝ, y ^ 2 ∂μ :=
    integral_map (continuous_pow 2).measurable.aemeasurable aestronglyMeasurable_id
  have hsub : {θ : Ω | (∀ i, 0 ≤ X k i θ) ∧
      kolmogorovSmirnovDist (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ < δ / 2 ∧
      |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ| < δ / 2 ∧
      (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (X k i θ) ^ 2 ≤ M₂}ᶜ ⊆
      (⋃ i : Fin (n k), {θ | X k i θ < 0}) ∪
        ({θ | δ / 2 ≤ kolmogorovSmirnovDist
            (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ} ∪
          ({θ | δ / 2 ≤ |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ|} ∪
           {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
              ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|})) := fun θ hθ ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt,
      not_le, Set.mem_compl_iff] at hnot hθ
    have h4 : (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (X k i θ) ^ 2 ≤ M₂ := by
      have h4' := hnot.2.2.2
      rw [h2int_eq, div_eq_inv_mul] at h4'
      linarith [(abs_lt.mp h4').2]
    exact hθ ⟨hnot.1, hnot.2.1, hnot.2.2.1, h4⟩
  have u1 := measureReal_union_le (μ := P) (⋃ i : Fin (n k), {θ | X k i θ < 0})
    ({θ | δ / 2 ≤ kolmogorovSmirnovDist
        (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ} ∪
      ({θ | δ / 2 ≤ |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ|} ∪
       {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
          ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|}))
  have u2 := measureReal_union_le (μ := P)
    {θ | δ / 2 ≤ kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ}
    ({θ | δ / 2 ≤ |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ|} ∪
     {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
        ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|})
  have u3 := measureReal_union_le (μ := P)
    {θ | δ / 2 ≤ |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ|}
    {θ | 1 ≤ |(∑ i : Fin (n k), (X k i θ) ^ 2) / (n k : ℝ) -
       ∫ y : ℝ, y ∂(μ.map fun x : ℝ ↦ x ^ 2)|}
  have hm := measureReal_mono hsub (measure_ne_top P _)
  linarith

private lemma phiFunctional_le_norm {r : ℝ≥0∞} (hr : 1 ≤ r) (f : C(I, ℝ)) :
    phiFunctional r f ≤ ‖f‖ := by
  have hz : phiFunctional r 0 = 0 := phiFunctional_zero_of_eq_zero r (δ := 0) fun _ ↦ rfl
  have h := abs_phiFunctional_sub_le hr f 0
  rw [hz, sub_zero, abs_of_nonneg (phiFunctional_nonneg r f)] at h
  simpa only [sub_zero] using h

private lemma tendsto_measureReal_eq_one_of_goodCompl {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E G : ℕ → Set Ω}
    (hGE : ∀ᶠ k in atTop, G k ⊆ E k)
    (hG : Tendsto (fun k ↦ P.real (G k)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ P.real (E k)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hG)
    tendsto_const_nhds ?_ (Eventually.of_forall fun k ↦
      (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def]))
  filter_upwards [hGE] with k hk
  have h1 : (1 : ℝ) = P.real Set.univ := by simp [measureReal_def]
  have h2 : P.real Set.univ ≤ P.real (E k) + P.real (E k)ᶜ :=
    (measureReal_mono (fun θ _ ↦ em (θ ∈ E k))).trans (measureReal_union_le _ _)
  have h3 : P.real (E k)ᶜ ≤ P.real (G k)ᶜ :=
    measureReal_mono (Set.compl_subset_compl.mpr hk) (measure_ne_top P _)
  linarith

private lemma marginals_indepBootLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsProbabilityMeasure (indepBootLaw n m) ∧
      (indepBootLaw n m).map Prod.fst = uniformOn (Set.univ : Set (Fin n → Fin n)) ∧
      (indepBootLaw n m).map Prod.snd = uniformOn (Set.univ : Set (Fin m → Fin m)) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hUn : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin n))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  have hUm : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin m → Fin m))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  rw [indepBootLaw_def]
  exact ⟨inferInstance, by simp [Measure.map_fst_prod], by simp [Measure.map_snd_prod]⟩

private lemma marginals_matchedPairsBootLaw {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (matchedPairsBootLaw n) ∧
      (matchedPairsBootLaw n).map Prod.fst = uniformOn (Set.univ : Set (Fin n → Fin n)) ∧
      (matchedPairsBootLaw n).map Prod.snd = uniformOn (Set.univ : Set (Fin n → Fin n)) := by
  have : NeZero n := ⟨by omega⟩
  have hUn : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin n))) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
  rw [matchedPairsBootLaw_def]
  have hm : IsProbabilityMeasure
      ((uniformOn (Set.univ : Set (Fin n → Fin n))).map (fun idx ↦ (idx, idx))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨hm, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
  · rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id

private lemma tendsto_resampleRate_self {n : ℕ → ℕ}
    (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k) :
    Tendsto (fun k ↦ resampleRate (n k) (n k)) atTop atTop :=
  (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_top).atTop_mul_const
    (by norm_num : (0 : ℝ) < 1 / 2)).congr fun k ↦ by
      have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn1 k)
      dsimp only [Function.comp_def]
      rw [resampleRate_def]
      exact (eq_div_iff (by positivity)).mpr (by ring)

/-! ### Proposition 1(2): TTT order bootstrap test power consistency (`\label{ptest}`) -/

/-- General power consistency of `bootstrapTttPValue` under `¬ TttOrderDom μ ν` for any sequence
of bootstrap joint laws whose marginals equal `uniformOn Set.univ` (covering both
`indepBootLaw` and `matchedPairsBootLaw`). -/
theorem prop_1_part2_of_bootMarginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hν2 : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P)
    (bootLaw : ∀ k, Measure ((Fin (n k) → Fin (n k)) × (Fin (m k) → Fin (m k))))
    (hboot : ∀ k, IsProbabilityMeasure (bootLaw k) ∧
      (bootLaw k).map Prod.fst = uniformOn (Set.univ : Set (Fin (n k) → Fin (n k))) ∧
      (bootLaw k).map Prod.snd = uniformOn (Set.univ : Set (Fin (m k) → Fin (m k)))) :
    Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (bootLaw k)
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) := by
  have hμint := integrable_id_of_sq hμ2
  have hνint := integrable_id_of_sq hν2
  set Tμ := tttContinuousMap hμ0 hμint hμmono hμpos
  set Tν := tttContinuousMap hν0 hνint hνmono hνpos
  set Δ₀ : ℝ := phiFunctional r (Tν - Tμ)
  have hΔ₀ : 0 < Δ₀ := (not_tttOrderDom_iff_phiFunctional_pos hr fun _ ↦ by simp [Tμ, Tν]).mp hH1
  set ε : ℝ := Δ₀ / 8
  have hε : 0 < ε := by positivity
  set M₂μ : ℝ := (∫ y : ℝ, y ^ 2 ∂μ) + 1
  set M₂ν : ℝ := (∫ y : ℝ, y ^ 2 ∂ν) + 1
  obtain ⟨δμ, hδμ, Nμ, _, Cμ, _, hXcore⟩ :=
    uniformOn_norm_empTttTransform_sub_ge_le hμ0 hμint hμmono hμpos hε M₂μ (by positivity)
  obtain ⟨δν, hδν, Nν, _, Cν, _, hYcore⟩ :=
    uniformOn_norm_empTttTransform_sub_ge_le hν0 hνint hνmono hνpos hε M₂ν (by positivity)
  obtain ⟨hn_top, hm_top⟩ := tendsto_nat_of_resampleRate hrate
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨by have := hn1 k; omega⟩
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm1 k; omega⟩
  let Gμ (k : ℕ) : Set Ω := {θ | (∀ i, 0 ≤ X k i θ) ∧
    kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ < δμ / 2 ∧
    |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ| < δμ / 2 ∧
    (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (X k i θ) ^ 2 ≤ M₂μ}
  let Gν (k : ℕ) : Set Ω := {θ | (∀ j, 0 ≤ Y k j θ) ∧
    kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun j ↦ Y k j θ) : Measure ℝ) ν < δν / 2 ∧
    |(∑ j : Fin (m k), Y k j θ) / (m k : ℝ) - ∫ y : ℝ, y ∂ν| < δν / 2 ∧
    (m k : ℝ)⁻¹ * ∑ j : Fin (m k), (Y k j θ) ^ 2 ≤ M₂ν}
  have hG_tend : Tendsto (fun k ↦ P.real (Gμ k ∩ Gν k)ᶜ) atTop (𝓝 0) := by
    have hμt := eventually_goodSample_complement_tendsto hμ0 hμ2 hn_top hX hXmap hXindep hδμ
    have hνt := eventually_goodSample_complement_tendsto hν0 hν2 hm_top hY hYmap hYindep hδν
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hμt.add hνt) (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
    rw [Set.compl_inter]
    exact measureReal_union_le (μ := P) (Gμ k)ᶜ (Gν k)ᶜ
  refine tendsto_measureReal_eq_one_of_goodCompl ?_ hG_tend
  have hrate_C : Tendsto (fun k ↦ Cμ / (n k : ℝ) + Cν / (m k : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := Cμ)).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)).add
        ((tendsto_const_nhds (x := Cν)).div_atTop (tendsto_natCast_atTop_atTop.comp hm_top))
  filter_upwards [hn_top.eventually_ge_atTop Nμ, hm_top.eventually_ge_atTop Nν,
    hrate_C.eventually (gt_mem_nhds hα)] with k hkNμ hkNν hkα
  intro θ hθ
  rcases hθ with ⟨⟨hx_nn, hx_ks, hx_m, hx_sq⟩, ⟨hy_nn, hy_ks, hy_m, hy_sq⟩⟩
  let x : Fin (n k) → ℝ := fun i ↦ X k i θ
  let y : Fin (m k) → ℝ := fun j ↦ Y k j θ
  obtain ⟨hxT, hx_boot⟩ := hXcore (n k) hkNμ x hx_nn hx_ks hx_m hx_sq
  obtain ⟨hyT, hy_boot⟩ := hYcore (m k) hkNν y hy_nn hy_ks hy_m hy_sq
  have h2ε : 2 * ε = Δ₀ / 4 := by dsimp [ε]; ring
  have hδ_close : ‖empDelta x y - (Tν - Tμ)‖ < Δ₀ / 4 :=
    (norm_empDelta_sub_le x y Tμ Tν).trans_lt (by linarith [h2ε])
  have hstat_lo : 3 * Δ₀ / 4 < phiFunctional r (empDelta x y) := by
    linarith [(abs_lt.mp ((abs_phiFunctional_sub_le hr (empDelta x y) (Tν - Tμ)).trans_lt
      hδ_close)).1]
  have hr_pos : 0 < Real.sqrt (resampleRate (n k) (m k)) := by
    rw [Real.sqrt_pos, resampleRate_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (hn1 k)) (Nat.cast_pos.mpr (hm1 k)))
      (add_pos (Nat.cast_pos.mpr (hn1 k)) (Nat.cast_pos.mpr (hm1 k)))
  have hsub_boot :
      {ω : (Fin (n k) → Fin (n k)) × (Fin (m k) → Fin (m k)) |
        Real.sqrt (resampleRate (n k) (m k)) * phiFunctional r (empDelta x y) <
          Real.sqrt (resampleRate (n k) (m k)) *
            phiFunctional r (empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y)} ⊆
        (Prod.fst ⁻¹' {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖}) ∪
        (Prod.snd ⁻¹' {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖}) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hdiff : ‖empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y‖ < 4 * ε := by
      have heq : empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y =
          ((empTttTransform (y ∘ ω.2) - Tν) - (empTttTransform y - Tν)) -
            ((empTttTransform (x ∘ ω.1) - Tμ) - (empTttTransform x - Tμ)) := by
        ext p; simp [empDelta_apply]; ring
      rw [heq]
      refine (norm_sub_le ((empTttTransform (y ∘ ω.2) - Tν) - (empTttTransform y - Tν))
          ((empTttTransform (x ∘ ω.1) - Tμ) - (empTttTransform x - Tμ))).trans_lt ?_
      linarith [norm_sub_le (empTttTransform (y ∘ ω.2) - Tν) (empTttTransform y - Tν),
        norm_sub_le (empTttTransform (x ∘ ω.1) - Tμ) (empTttTransform x - Tμ),
        hnot.2, hyT, hnot.1, hxT]
    have hphi_lt : phiFunctional r (empDelta (x ∘ ω.1) (y ∘ ω.2) - empDelta x y) <
        phiFunctional r (empDelta x y) := by
      have h1 := (phiFunctional_le_norm hr _).trans_lt hdiff
      have h2 : 4 * ε = Δ₀ / 2 := by dsimp [ε]; ring
      linarith
    exact ((mul_lt_mul_of_pos_left hphi_lt hr_pos).trans hω).false
  obtain ⟨_, hB_fst, hB_snd⟩ := hboot k
  have hm_fst : MeasurableSet {ω₁ : Fin (n k) → Fin (n k) |
      ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖} :=
    (measurable_of_finite fun ω₁ : Fin (n k) → Fin (n k) ↦
      ‖empTttTransform (x ∘ ω₁) - Tμ‖) measurableSet_Ici
  have hm_snd : MeasurableSet {ω₂ : Fin (m k) → Fin (m k) |
      ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖} :=
    (measurable_of_finite fun ω₂ : Fin (m k) → Fin (m k) ↦
      ‖empTttTransform (y ∘ ω₂) - Tν‖) measurableSet_Ici
  have h1 : (bootLaw k).real (Prod.fst ⁻¹' {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖}) =
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real
        {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖} := by
    rw [← map_measureReal_apply measurable_fst hm_fst, hB_fst]
  have h2 : (bootLaw k).real (Prod.snd ⁻¹' {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖}) =
      (uniformOn (Set.univ : Set (Fin (m k) → Fin (m k)))).real
        {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖} := by
    rw [← map_measureReal_apply measurable_snd hm_snd, hB_snd]
  change bootstrapTttPValue r (bootLaw k) x y < α
  rw [bootstrapTttPValue_def]
  exact ((measureReal_mono hsub_boot (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)).trans_lt (by linarith [h1, h2, hx_boot, hy_boot, hkα])

/-- **Proposition 1(2)** (`\label{ptest}`, `manuscript-TTT_-_REV_-_bw.tex:321`): under
`SatisfiesAss1HalfLine`, independent bootstrap resampling (`indepBootLaw`), and
`¬ TttOrderDom μ ν`, the bootstrap TTT test power converges to `1` as `r_{n,m} → ∞`. -/
theorem prop_1_part2_indep_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hν : SatisfiesAss1HalfLine ν g)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (indepBootLaw (n k) (m k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_1_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1HalfLine hμ)
    (strictMonoOn_cdf_of_ass1HalfLine hμ) (cdf_pos_of_pos_of_ass1HalfLine hμ)
    hν.support_nonneg (integrable_sq_of_ass1HalfLine hν)
    (strictMonoOn_cdf_of_ass1HalfLine hν) (cdf_pos_of_pos_of_ass1HalfLine hν)
    hH1 hr hα hrate hn1 hm1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ indepBootLaw (n k) (m k)) fun k ↦ marginals_indepBootLaw (hn1 k) (hm1 k)

/-- **Proposition 1(2)** (`\label{ptest}`, `manuscript-TTT_-_REV_-_bw.tex:321`): under
`SatisfiesAss1Real`, independent bootstrap resampling (`indepBootLaw`), and
`¬ TttOrderDom μ ν`, the bootstrap TTT test power converges to `1` as `r_{n,m} → ∞`. -/
theorem prop_1_part2_indep_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hν : SatisfiesAss1Real ν g)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (indepBootLaw (n k) (m k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_1_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1Real hμ)
    (strictMonoOn_cdf_of_ass1Real hμ) (cdf_pos_of_pos_of_ass1Real hμ)
    hν.support_nonneg (integrable_sq_of_ass1Real hν)
    (strictMonoOn_cdf_of_ass1Real hν) (cdf_pos_of_pos_of_ass1Real hν)
    hH1 hr hα hrate hn1 hm1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ indepBootLaw (n k) (m k)) fun k ↦ marginals_indepBootLaw (hn1 k) (hm1 k)

/-- **Proposition 1(2)** (`\label{ptest}`, `manuscript-TTT_-_REV_-_bw.tex:321`): under
`SatisfiesAss1HalfLine`, matched-pairs bootstrap resampling (`matchedPairsBootLaw`), and
`¬ TttOrderDom μ ν`, the bootstrap TTT test power converges to `1` as `n → ∞`. -/
theorem prop_1_part2_matchedPairs_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hν : SatisfiesAss1HalfLine ν g)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X Y : ∀ k, Fin (n k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (matchedPairsBootLaw (n k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_1_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1HalfLine hμ)
    (strictMonoOn_cdf_of_ass1HalfLine hμ) (cdf_pos_of_pos_of_ass1HalfLine hμ)
    hν.support_nonneg (integrable_sq_of_ass1HalfLine hν)
    (strictMonoOn_cdf_of_ass1HalfLine hν) (cdf_pos_of_pos_of_ass1HalfLine hν)
    hH1 hr hα (tendsto_resampleRate_self hn_top hn1) hn1 hn1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ matchedPairsBootLaw (n k)) fun k ↦ marginals_matchedPairsBootLaw (hn1 k)

/-- **Proposition 1(2)** (`\label{ptest}`, `manuscript-TTT_-_REV_-_bw.tex:321`): under
`SatisfiesAss1Real`, matched-pairs bootstrap resampling (`matchedPairsBootLaw`), and
`¬ TttOrderDom μ ν`, the bootstrap TTT test power converges to `1` as `n → ∞`. -/
theorem prop_1_part2_matchedPairs_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hν : SatisfiesAss1Real ν g)
    (hH1 : ¬ TttOrderDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X Y : ∀ k, Fin (n k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapTttPValue r (matchedPairsBootLaw (n k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_1_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1Real hμ)
    (strictMonoOn_cdf_of_ass1Real hμ) (cdf_pos_of_pos_of_ass1Real hμ)
    hν.support_nonneg (integrable_sq_of_ass1Real hν)
    (strictMonoOn_cdf_of_ass1Real hν) (cdf_pos_of_pos_of_ass1Real hν)
    hH1 hr hα (tendsto_resampleRate_self hn_top hn1) hn1 hn1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ matchedPairsBootLaw (n k)) fun k ↦ marginals_matchedPairsBootLaw (hn1 k)

/-! ### Proposition 2(2): One-sample NBUE bootstrap test power consistency (`\label{NBUE test}`) -/

private theorem prop_2_part2_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hpos : ∀ x > 0, 0 < cdf μ x)
    (hm : 0 < ∫ x : ℝ, x ∂μ) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun k ↦ P.real {θ |
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real {ω |
        Real.sqrt (n k : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
            empScaledTtt (fun i ↦ X k i θ)) <
          Real.sqrt (n k : ℝ) * phiFunctional r (sgn •
            (empScaledTtt (fun i ↦ X k i θ) - empScaledTtt ((fun i ↦ X k i θ) ∘ ω)))} < α})
      atTop (𝓝 1) := by
  have hint := integrable_id_of_sq h2
  set idC : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  set Tμ := tttContinuousMap h0 hint hmono hpos
  set Sμ := scaledTttContinuousMap h0 hint hmono hpos hm
  set Δ₀ : ℝ := phiFunctional r (idC - Sμ)
  have hΔ₀ : 0 < Δ₀ := (not_isNBUE_iff_phiFunctional_pos h0 hint hm hr
    fun _ ↦ by simp [idC, Sμ]).mp hH1
  set ε : ℝ := Δ₀ / 8
  have hε : 0 < ε := by positivity
  set ε₁ : ℝ := scaledTttTol (∫ y : ℝ, y ∂μ) ‖Tμ‖ ε
  have hε₁ : 0 < ε₁ := scaledTttTol_pos hm (norm_nonneg Tμ) hε
  set M₂ : ℝ := (∫ y : ℝ, y ^ 2 ∂μ) + 1
  obtain ⟨δ, hδ, N₀, _, C, _, hcore⟩ :=
    uniformOn_norm_empTttTransform_sub_ge_le h0 hint hmono hpos hε₁ M₂ (by positivity)
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨by have := hn1 k; omega⟩
  have hG_tend := eventually_goodSample_complement_tendsto h0 h2 hn_top hX hmap hindep hδ
  refine tendsto_measureReal_eq_one_of_goodCompl ?_ hG_tend
  have hC_tend : Tendsto (fun k ↦ C / (n k : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)
  filter_upwards [hn_top.eventually_ge_atTop N₀, hC_tend.eventually (gt_mem_nhds hα)] with
    k hkN hkα
  intro θ hθ
  rcases hθ with ⟨hx_nn, hx_ks, hx_m, hx_sq⟩
  let x : Fin (n k) → ℝ := fun i ↦ X k i θ
  obtain ⟨hTx_lt, hx_boot⟩ := hcore (n k) hkN x hx_nn hx_ks hx_m hx_sq
  have hSx_lt : ‖empScaledTtt x - Sμ‖ < ε :=
    norm_empScaledTtt_sub_lt h0 hint hmono hpos hm x hε hTx_lt
  have hstat_lo : 3 * Δ₀ / 4 < phiFunctional r (idC - empScaledTtt x) := by
    have hnorm : ‖(idC - empScaledTtt x) - (idC - Sμ)‖ < Δ₀ / 4 := by
      rw [show (idC - empScaledTtt x) - (idC - Sμ) = Sμ - empScaledTtt x by ext p; simp,
        norm_sub_rev]
      exact hSx_lt.trans (by dsimp [ε]; linarith)
    linarith [(abs_lt.mp ((abs_phiFunctional_sub_le hr (idC - empScaledTtt x) (idC - Sμ)).trans_lt
      hnorm)).1]
  have hr_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn1 k))
  have hsub_boot :
      {ω : Fin (n k) → Fin (n k) |
        Real.sqrt (n k : ℝ) * phiFunctional r (idC - empScaledTtt x) <
          Real.sqrt (n k : ℝ) * phiFunctional r (sgn • (empScaledTtt x - empScaledTtt (x ∘ ω)))} ⊆
        {ω | ε₁ ≤ ‖empTttTransform (x ∘ ω) - Tμ‖} := by
    intro ω hω; by_contra hnot; simp only [Set.mem_ofPred_eq, not_le] at hnot
    have hSω_lt : ‖empScaledTtt (x ∘ ω) - Sμ‖ < ε :=
      norm_empScaledTtt_sub_lt h0 hint hmono hpos hm (x ∘ ω) hε hnot
    have hdiff : ‖sgn • (empScaledTtt x - empScaledTtt (x ∘ ω))‖ < 2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul,
        show empScaledTtt x - empScaledTtt (x ∘ ω) =
          (empScaledTtt x - Sμ) - (empScaledTtt (x ∘ ω) - Sμ) by ext p; simp]
      exact (norm_sub_le (empScaledTtt x - Sμ) (empScaledTtt (x ∘ ω) - Sμ)).trans_lt
        (by linarith [hSx_lt, hSω_lt])
    have hphi_lt : phiFunctional r (sgn • (empScaledTtt x - empScaledTtt (x ∘ ω))) <
        phiFunctional r (idC - empScaledTtt x) := by
      have h1 := (phiFunctional_le_norm hr _).trans_lt hdiff
      have h2 : 2 * ε = Δ₀ / 4 := by dsimp [ε]; ring
      linarith
    exact ((mul_lt_mul_of_pos_left hphi_lt hr_pos).trans hω).false
  exact ((measureReal_mono hsub_boot (measure_ne_top _ _)).trans hx_boot).trans_lt hkα

/-- **Proposition 2(2)** (`\label{NBUE test}`, `manuscript-TTT_-_REV_-_bw.tex:346`): under
`SatisfiesAss1HalfLine` and `¬ IsNBUE μ`, the 1-sample bootstrap NBUE test power converges to `1`
(with `L339` repaired from `r_{n,m}` to `n`). -/
theorem prop_2_part2_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : 0 < α) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapNbuePValue r
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))) (fun i ↦ X k i θ) < α})
      atTop (𝓝 1) := by
  have := hμ.isProb
  have h2 := integrable_sq_of_ass1HalfLine hμ
  have hm := mean_pos_of_cdf_zero hμ.cdf_zero (integrable_id_of_sq h2)
  simpa only [bootstrapNbuePValue_def, one_smul] using
    prop_2_part2_core hμ.support_nonneg h2 (strictMonoOn_cdf_of_ass1HalfLine hμ)
      (cdf_pos_of_pos_of_ass1HalfLine hμ) hm hH1 hr hα hn_top hn1 hX hmap hindep 1 abs_one

/-- **Proposition 2(2)** (`\label{NBUE test}`, `manuscript-TTT_-_REV_-_bw.tex:346`): under
`SatisfiesAss1Real` and `¬ IsNBUE μ`, the 1-sample bootstrap NBUE test power converges to `1`
(with `L339` repaired from `r_{n,m}` to `n`). -/
theorem prop_2_part2_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : 0 < α) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapNbuePValue r
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))) (fun i ↦ X k i θ) < α})
      atTop (𝓝 1) := by
  have := hμ.isProb
  have h2 := integrable_sq_of_ass1Real hμ
  have hm := mean_pos_of_cdf_zero hμ.cdf_zero (integrable_id_of_sq h2)
  simpa only [bootstrapNbuePValue_def, one_smul] using
    prop_2_part2_core hμ.support_nonneg h2 (strictMonoOn_cdf_of_ass1Real hμ)
      (cdf_pos_of_pos_of_ass1Real hμ) hm hH1 hr hα hn_top hn1 hX hmap hindep 1 abs_one

/-- **Proposition 2(2)** (`\label{NBUE test}`, `manuscript-TTT_-_REV_-_bw.tex:346`) with
`S_{F_n^*} - S_{F_n}` bootstrap centering under `SatisfiesAss1HalfLine` and `¬ IsNBUE μ`. -/
theorem prop_2_part2_centered_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : 0 < α) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) :
    Tendsto (fun k ↦ P.real {θ |
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real {ω |
        Real.sqrt (n k : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
            empScaledTtt (fun i ↦ X k i θ)) <
          Real.sqrt (n k : ℝ) * phiFunctional r (empScaledTtt (fun i ↦ X k (ω i) θ) -
            empScaledTtt (fun i ↦ X k i θ))} < α}) atTop (𝓝 1) := by
  have := hμ.isProb
  have h2 := integrable_sq_of_ass1HalfLine hμ
  have hm := mean_pos_of_cdf_zero hμ.cdf_zero (integrable_id_of_sq h2)
  simpa only [neg_one_smul, neg_sub, Function.comp_def] using
    prop_2_part2_core hμ.support_nonneg h2 (strictMonoOn_cdf_of_ass1HalfLine hμ)
      (cdf_pos_of_pos_of_ass1HalfLine hμ) hm hH1 hr hα hn_top hn1 hX hmap hindep (-1)
      (by norm_num)

/-- **Proposition 2(2)** (`\label{NBUE test}`, `manuscript-TTT_-_REV_-_bw.tex:346`) with
`S_{F_n^*} - S_{F_n}` bootstrap centering under `SatisfiesAss1Real` and `¬ IsNBUE μ`. -/
theorem prop_2_part2_centered_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hH1 : ¬ IsNBUE μ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {α : ℝ} (hα : 0 < α) {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} (hX : ∀ k i, Measurable (X k i))
    (hmap : ∀ k i, P.map (X k i) = μ)
    (hindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P) :
    Tendsto (fun k ↦ P.real {θ |
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real {ω |
        Real.sqrt (n k : ℝ) * phiFunctional r (⟨Subtype.val, continuous_subtype_val⟩ -
            empScaledTtt (fun i ↦ X k i θ)) <
          Real.sqrt (n k : ℝ) * phiFunctional r (empScaledTtt (fun i ↦ X k (ω i) θ) -
            empScaledTtt (fun i ↦ X k i θ))} < α}) atTop (𝓝 1) := by
  have := hμ.isProb
  have h2 := integrable_sq_of_ass1Real hμ
  have hm := mean_pos_of_cdf_zero hμ.cdf_zero (integrable_id_of_sq h2)
  simpa only [neg_one_smul, neg_sub, Function.comp_def] using
    prop_2_part2_core hμ.support_nonneg h2 (strictMonoOn_cdf_of_ass1Real hμ)
      (cdf_pos_of_pos_of_ass1Real hμ) hm hH1 hr hα hn_top hn1 hX hmap hindep (-1)
      (by norm_num)

/-! ### Proposition 3(2): Excess wealth order bootstrap test power consistency (`\label{ewtest}`) -/

/-- General power consistency of `bootstrapEwPValue` under `¬ ExcessWealthDom μ ν` for any
sequence of bootstrap joint laws whose marginals equal `uniformOn Set.univ`. -/
theorem prop_3_part2_of_bootMarginals {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio 0) = 0) (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (hμmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Set.Ioo 0 1)) (hμpos : ∀ x > 0, 0 < cdf μ x)
    (hν0 : ν (Set.Iio 0) = 0) (hν2 : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    (hνmono : StrictMonoOn (cdf ν) (cdf ν ⁻¹' Set.Ioo 0 1)) (hνpos : ∀ x > 0, 0 < cdf ν x)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P)
    (bootLaw : ∀ k, Measure ((Fin (n k) → Fin (n k)) × (Fin (m k) → Fin (m k))))
    (hboot : ∀ k, IsProbabilityMeasure (bootLaw k) ∧
      (bootLaw k).map Prod.fst = uniformOn (Set.univ : Set (Fin (n k) → Fin (n k))) ∧
      (bootLaw k).map Prod.snd = uniformOn (Set.univ : Set (Fin (m k) → Fin (m k)))) :
    Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (bootLaw k)
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) := by
  have hμint := integrable_id_of_sq hμ2
  have hνint := integrable_id_of_sq hν2
  set Tμ := tttContinuousMap hμ0 hμint hμmono hμpos
  set Tν := tttContinuousMap hν0 hνint hνmono hνpos
  set Wμ := excessWealthContinuousMap hμ0 hμint hμmono hμpos
  set Wν := excessWealthContinuousMap hν0 hνint hνmono hνpos
  set Δ₀ : ℝ := phiFunctional r (Wν - Wμ)
  have hΔ₀ : 0 < Δ₀ :=
    (not_excessWealthDom_iff_phiFunctional_pos hr fun _ ↦ by simp [Wμ, Wν]).mp hH1
  set ε : ℝ := Δ₀ / 16
  have hε : 0 < ε := by positivity
  set M₂μ : ℝ := (∫ y : ℝ, y ^ 2 ∂μ) + 1
  set M₂ν : ℝ := (∫ y : ℝ, y ^ 2 ∂ν) + 1
  obtain ⟨δμ, hδμ, Nμ, _, Cμ, _, hXcore⟩ :=
    uniformOn_norm_empTttTransform_sub_ge_le hμ0 hμint hμmono hμpos hε M₂μ (by positivity)
  obtain ⟨δν, hδν, Nν, _, Cν, _, hYcore⟩ :=
    uniformOn_norm_empTttTransform_sub_ge_le hν0 hνint hνmono hνpos hε M₂ν (by positivity)
  obtain ⟨hn_top, hm_top⟩ := tendsto_nat_of_resampleRate hrate
  have : ∀ k, NeZero (n k) := fun k ↦ ⟨by have := hn1 k; omega⟩
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm1 k; omega⟩
  let Gμ (k : ℕ) : Set Ω := {θ | (∀ i, 0 ≤ X k i θ) ∧
    kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun i ↦ X k i θ) : Measure ℝ) μ < δμ / 2 ∧
    |(∑ i : Fin (n k), X k i θ) / (n k : ℝ) - ∫ y : ℝ, y ∂μ| < δμ / 2 ∧
    (n k : ℝ)⁻¹ * ∑ i : Fin (n k), (X k i θ) ^ 2 ≤ M₂μ}
  let Gν (k : ℕ) : Set Ω := {θ | (∀ j, 0 ≤ Y k j θ) ∧
    kolmogorovSmirnovDist
      (empiricalMeasureOfFintype (fun j ↦ Y k j θ) : Measure ℝ) ν < δν / 2 ∧
    |(∑ j : Fin (m k), Y k j θ) / (m k : ℝ) - ∫ y : ℝ, y ∂ν| < δν / 2 ∧
    (m k : ℝ)⁻¹ * ∑ j : Fin (m k), (Y k j θ) ^ 2 ≤ M₂ν}
  have hG_tend : Tendsto (fun k ↦ P.real (Gμ k ∩ Gν k)ᶜ) atTop (𝓝 0) := by
    have hμt := eventually_goodSample_complement_tendsto hμ0 hμ2 hn_top hX hXmap hXindep hδμ
    have hνt := eventually_goodSample_complement_tendsto hν0 hν2 hm_top hY hYmap hYindep hδν
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hμt.add hνt) (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
    rw [Set.compl_inter]
    exact measureReal_union_le (μ := P) (Gμ k)ᶜ (Gν k)ᶜ
  refine tendsto_measureReal_eq_one_of_goodCompl ?_ hG_tend
  have hrate_C : Tendsto (fun k ↦ Cμ / (n k : ℝ) + Cν / (m k : ℝ)) atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_apply] using
      ((tendsto_const_nhds (x := Cμ)).div_atTop (tendsto_natCast_atTop_atTop.comp hn_top)).add
        ((tendsto_const_nhds (x := Cν)).div_atTop (tendsto_natCast_atTop_atTop.comp hm_top))
  filter_upwards [hn_top.eventually_ge_atTop Nμ, hm_top.eventually_ge_atTop Nν,
    hrate_C.eventually (gt_mem_nhds hα)] with k hkNμ hkNν hkα
  intro θ hθ
  rcases hθ with ⟨⟨hx_nn, hx_ks, hx_m, hx_sq⟩, ⟨hy_nn, hy_ks, hy_m, hy_sq⟩⟩
  let x : Fin (n k) → ℝ := fun i ↦ X k i θ
  let y : Fin (m k) → ℝ := fun j ↦ Y k j θ
  obtain ⟨hxT, hx_boot⟩ := hXcore (n k) hkNμ x hx_nn hx_ks hx_m hx_sq
  obtain ⟨hyT, hy_boot⟩ := hYcore (m k) hkNν y hy_nn hy_ks hy_m hy_sq
  have hxW : ‖empExcessWealth x - Wμ‖ < 2 * ε :=
    (norm_empExcessWealth_sub_le hμ0 hμint hμmono hμpos x).trans_lt (by linarith)
  have hyW : ‖empExcessWealth y - Wν‖ < 2 * ε :=
    (norm_empExcessWealth_sub_le hν0 hνint hνmono hνpos y).trans_lt (by linarith)
  have h4ε : 4 * ε = Δ₀ / 4 := by dsimp [ε]; ring
  have hδ_close : ‖empEwDelta x y - (Wν - Wμ)‖ < Δ₀ / 4 :=
    (norm_empEwDelta_sub_le x y Wμ Wν).trans_lt (by linarith [h4ε])
  have hstat_lo : 3 * Δ₀ / 4 < phiFunctional r (empEwDelta x y) := by
    linarith [(abs_lt.mp ((abs_phiFunctional_sub_le hr (empEwDelta x y) (Wν - Wμ)).trans_lt
      hδ_close)).1]
  have hr_pos : 0 < Real.sqrt (resampleRate (n k) (m k)) := by
    rw [Real.sqrt_pos, resampleRate_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (hn1 k)) (Nat.cast_pos.mpr (hm1 k)))
      (add_pos (Nat.cast_pos.mpr (hn1 k)) (Nat.cast_pos.mpr (hm1 k)))
  have hsub_boot :
      {ω : (Fin (n k) → Fin (n k)) × (Fin (m k) → Fin (m k)) |
        Real.sqrt (resampleRate (n k) (m k)) * phiFunctional r (empEwDelta x y) <
          Real.sqrt (resampleRate (n k) (m k)) *
            phiFunctional r (empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y)} ⊆
        (Prod.fst ⁻¹' {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖}) ∪
        (Prod.snd ⁻¹' {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖}) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hxω : ‖empExcessWealth (x ∘ ω.1) - Wμ‖ < 2 * ε :=
      (norm_empExcessWealth_sub_le hμ0 hμint hμmono hμpos (x ∘ ω.1)).trans_lt (by linarith [hnot.1])
    have hyω : ‖empExcessWealth (y ∘ ω.2) - Wν‖ < 2 * ε :=
      (norm_empExcessWealth_sub_le hν0 hνint hνmono hνpos (y ∘ ω.2)).trans_lt (by linarith [hnot.2])
    have hdiff : ‖empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y‖ < 8 * ε := by
      have heq : empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y =
          ((empExcessWealth (y ∘ ω.2) - Wν) - (empExcessWealth y - Wν)) -
            ((empExcessWealth (x ∘ ω.1) - Wμ) - (empExcessWealth x - Wμ)) := by
        ext p; simp [empEwDelta_apply]; ring
      rw [heq]
      refine (norm_sub_le ((empExcessWealth (y ∘ ω.2) - Wν) - (empExcessWealth y - Wν))
          ((empExcessWealth (x ∘ ω.1) - Wμ) - (empExcessWealth x - Wμ))).trans_lt ?_
      linarith [norm_sub_le (empExcessWealth (y ∘ ω.2) - Wν) (empExcessWealth y - Wν),
        norm_sub_le (empExcessWealth (x ∘ ω.1) - Wμ) (empExcessWealth x - Wμ),
        hyω, hyW, hxω, hxW]
    have hphi_lt : phiFunctional r (empEwDelta (x ∘ ω.1) (y ∘ ω.2) - empEwDelta x y) <
        phiFunctional r (empEwDelta x y) := by
      have h1 := (phiFunctional_le_norm hr _).trans_lt hdiff
      have h2 : 8 * ε = Δ₀ / 2 := by dsimp [ε]; ring
      linarith
    exact ((mul_lt_mul_of_pos_left hphi_lt hr_pos).trans hω).false
  obtain ⟨_, hB_fst, hB_snd⟩ := hboot k
  have hm_fst : MeasurableSet {ω₁ : Fin (n k) → Fin (n k) |
      ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖} :=
    (measurable_of_finite fun ω₁ : Fin (n k) → Fin (n k) ↦
      ‖empTttTransform (x ∘ ω₁) - Tμ‖) measurableSet_Ici
  have hm_snd : MeasurableSet {ω₂ : Fin (m k) → Fin (m k) |
      ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖} :=
    (measurable_of_finite fun ω₂ : Fin (m k) → Fin (m k) ↦
      ‖empTttTransform (y ∘ ω₂) - Tν‖) measurableSet_Ici
  have h1 : (bootLaw k).real (Prod.fst ⁻¹' {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖}) =
      (uniformOn (Set.univ : Set (Fin (n k) → Fin (n k)))).real
        {ω₁ | ε ≤ ‖empTttTransform (x ∘ ω₁) - Tμ‖} := by
    rw [← map_measureReal_apply measurable_fst hm_fst, hB_fst]
  have h2 : (bootLaw k).real (Prod.snd ⁻¹' {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖}) =
      (uniformOn (Set.univ : Set (Fin (m k) → Fin (m k)))).real
        {ω₂ | ε ≤ ‖empTttTransform (y ∘ ω₂) - Tν‖} := by
    rw [← map_measureReal_apply measurable_snd hm_snd, hB_snd]
  change bootstrapEwPValue r (bootLaw k) x y < α
  rw [bootstrapEwPValue_def]
  exact ((measureReal_mono hsub_boot (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)).trans_lt (by linarith [h1, h2, hx_boot, hy_boot, hkα])

/-- **Proposition 3(2)** (`\label{ewtest}`, `manuscript-TTT_-_REV_-_bw.tex:370`): under
`SatisfiesAss1HalfLine`, independent bootstrap resampling (`indepBootLaw`), and
`¬ ExcessWealthDom μ ν`, the bootstrap excess wealth test power converges to `1`. -/
theorem prop_3_part2_indep_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hν : SatisfiesAss1HalfLine ν g)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (indepBootLaw (n k) (m k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_3_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1HalfLine hμ)
    (strictMonoOn_cdf_of_ass1HalfLine hμ) (cdf_pos_of_pos_of_ass1HalfLine hμ)
    hν.support_nonneg (integrable_sq_of_ass1HalfLine hν)
    (strictMonoOn_cdf_of_ass1HalfLine hν) (cdf_pos_of_pos_of_ass1HalfLine hν)
    hH1 hr hα hrate hn1 hm1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ indepBootLaw (n k) (m k)) fun k ↦ marginals_indepBootLaw (hn1 k) (hm1 k)

/-- **Proposition 3(2)** (`\label{ewtest}`, `manuscript-TTT_-_REV_-_bw.tex:370`): under
`SatisfiesAss1Real`, independent bootstrap resampling (`indepBootLaw`), and
`¬ ExcessWealthDom μ ν`, the bootstrap excess wealth test power converges to `1` as
`r_{n,m} → ∞`. -/
theorem prop_3_part2_indep_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hν : SatisfiesAss1Real ν g)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n m : ℕ → ℕ} (hrate : Tendsto (fun k ↦ resampleRate (n k) (m k)) atTop atTop)
    (hn1 : ∀ k, 1 ≤ n k) (hm1 : ∀ k, 1 ≤ m k)
    {X : ∀ k, Fin (n k) → Ω → ℝ} {Y : ∀ k, Fin (m k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (indepBootLaw (n k) (m k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_3_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1Real hμ)
    (strictMonoOn_cdf_of_ass1Real hμ) (cdf_pos_of_pos_of_ass1Real hμ)
    hν.support_nonneg (integrable_sq_of_ass1Real hν)
    (strictMonoOn_cdf_of_ass1Real hν) (cdf_pos_of_pos_of_ass1Real hν)
    hH1 hr hα hrate hn1 hm1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ indepBootLaw (n k) (m k)) fun k ↦ marginals_indepBootLaw (hn1 k) (hm1 k)

/-- **Proposition 3(2)** (`\label{ewtest}`, `manuscript-TTT_-_REV_-_bw.tex:370`): under
`SatisfiesAss1HalfLine`, matched-pairs bootstrap resampling (`matchedPairsBootLaw`), and
`¬ ExcessWealthDom μ ν`, the bootstrap excess wealth test power converges to `1` as `n → ∞`. -/
theorem prop_3_part2_matchedPairs_ass1HalfLine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) (hν : SatisfiesAss1HalfLine ν g)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X Y : ∀ k, Fin (n k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (matchedPairsBootLaw (n k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_3_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1HalfLine hμ)
    (strictMonoOn_cdf_of_ass1HalfLine hμ) (cdf_pos_of_pos_of_ass1HalfLine hμ)
    hν.support_nonneg (integrable_sq_of_ass1HalfLine hν)
    (strictMonoOn_cdf_of_ass1HalfLine hν) (cdf_pos_of_pos_of_ass1HalfLine hν)
    hH1 hr hα (tendsto_resampleRate_self hn_top hn1) hn1 hn1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ matchedPairsBootLaw (n k)) fun k ↦ marginals_matchedPairsBootLaw (hn1 k)

/-- **Proposition 3(2)** (`\label{ewtest}`, `manuscript-TTT_-_REV_-_bw.tex:370`): under
`SatisfiesAss1Real`, matched-pairs bootstrap resampling (`matchedPairsBootLaw`), and
`¬ ExcessWealthDom μ ν`, the bootstrap excess wealth test power converges to `1` as `n → ∞`. -/
theorem prop_3_part2_matchedPairs_ass1Real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ ν : Measure ℝ} {f g : ℝ → ℝ}
    (hμ : SatisfiesAss1Real μ f) (hν : SatisfiesAss1Real ν g)
    (hH1 : ¬ ExcessWealthDom μ ν) {r : ℝ≥0∞} (hr : 1 ≤ r) {α : ℝ} (hα : 0 < α)
    {n : ℕ → ℕ} (hn_top : Tendsto n atTop atTop) (hn1 : ∀ k, 1 ≤ n k)
    {X Y : ∀ k, Fin (n k) → Ω → ℝ}
    (hX : ∀ k i, Measurable (X k i)) (hXmap : ∀ k i, P.map (X k i) = μ)
    (hXindep : ∀ k, Pairwise fun i j ↦ IndepFun (X k i) (X k j) P)
    (hY : ∀ k j, Measurable (Y k j)) (hYmap : ∀ k j, P.map (Y k j) = ν)
    (hYindep : ∀ k, Pairwise fun i j ↦ IndepFun (Y k i) (Y k j) P) :
    Tendsto (fun k ↦ P.real {θ | bootstrapEwPValue r (matchedPairsBootLaw (n k))
      (fun i ↦ X k i θ) (fun j ↦ Y k j θ) < α}) atTop (𝓝 1) :=
  have := hμ.isProb; have := hν.isProb
  prop_3_part2_of_bootMarginals hμ.support_nonneg (integrable_sq_of_ass1Real hμ)
    (strictMonoOn_cdf_of_ass1Real hμ) (cdf_pos_of_pos_of_ass1Real hμ)
    hν.support_nonneg (integrable_sq_of_ass1Real hν)
    (strictMonoOn_cdf_of_ass1Real hν) (cdf_pos_of_pos_of_ass1Real hν)
    hH1 hr hα (tendsto_resampleRate_self hn_top hn1) hn1 hn1 hX hXmap hXindep hY hYmap hYindep
    (fun k ↦ matchedPairsBootLaw (n k)) fun k ↦ marginals_matchedPairsBootLaw (hn1 k)

end Papers.arxiv_2310_13339
