module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15205.DiscreteQuadraticVariation
public import Papers.arxiv_2305_15205.FbmQuadraticVariation
public import Papers.arxiv_2305_15205.RoughBesselContinuity

/-!
# Estimation of the Hurst Index and Volatility Coefficient

This module formalizes Section 3 of `arXiv:2305.15205v1`:

1. **Measurability of `X^H(t)`**: proves `aestronglyMeasurable_roughBessel` via Riemann-sum
   approximations to Picard iterates of the pre-limit SDEs `X^H_{1/(n+1)}`.
2. **Quadratic variation consistency for `X^H`**:
   combines pathwise continuity and monotonicity of `L^H` with the Minkowski square-root
   inequality for `V^n_{1,2}` and `V^n_{2,2}` and Theorem 3.2 to prove
   `(n / T)^{-1 + 2 H} V^n_{1,2}(X^H) → σ^2 T` and
   `(n / T)^{-1 + 2 H} V^n_{2,2}(X^H) → (4 - 2^{2 H}) σ^2 T` in probability as `n → ∞`.
3. **Weak consistency of `\widehat{H}`** (Theorem 3.4 and Remark 3.5): defines
   `hurstEstimator f T n = Real.log (4 - V^n_{2,2}(f) / V^n_{1,2}(f)) / (2 * Real.log 2)`, proves
   `4 - V^n_{2,2}(X^H) / V^n_{1,2}(X^H) → 2^{2 H}` in probability, and deduces `\widehat{H} → H`
   in probability.
4. **Weak consistency of `\widehat{\sigma}`** (Theorem 3.6): defines
   `volatilityEstimator H f T n = T^{-H} * Real.sqrt (n^{-1 + 2 H} V^n_{1,2}(f))` and proves
   `\widehat{\sigma} → σ` in probability as `n → ∞`.

## Main declarations

* `Papers.arxiv_2305_15205.aestronglyMeasurable_roughBessel`:
  almost-everywhere strong measurability of `ω ↦ roughBessel x0 a sigma B t ω` for `0 ≤ t`.
* `Papers.arxiv_2305_15205.tendstoInMeasure_firstQuadVar_roughBessel`,
  `Papers.arxiv_2305_15205.tendstoInMeasure_secondQuadVar_roughBessel`:
  weak consistency of scaled first and second quadratic variations of `X^H` (Corollary 3.1).
* `Papers.arxiv_2305_15205.hurstEstimator`,
  `Papers.arxiv_2305_15205.tendstoInMeasure_four_sub_quadVar_ratio`,
  `Papers.arxiv_2305_15205.tendstoInMeasure_hurstEstimator`:
  Hurst index estimator `\widehat{H}` and its weak consistency (Theorem 3.4, Remark 3.5).
* `Papers.arxiv_2305_15205.volatilityEstimator`,
  `Papers.arxiv_2305_15205.tendstoInMeasure_volatilityEstimator`:
  volatility estimator `\widehat{\sigma}` and its weak consistency (Theorem 3.6).
* `Papers.arxiv_2305_15205.exists_roughBessel_hurstVolatility_joint_witness`:
  joint non-vacuity witness on `ℝ≥0 → ℝ` at `(H, x₀, a, σ, T) = (3/10, 1, 2, 1, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{cor: quadratic variation of Bessel process}`:
    `tendstoInMeasure_firstQuadVar_roughBessel`, `tendstoInMeasure_secondQuadVar_roughBessel`.
  * `\label{eq: estimator of H}`, Theorem 3.4, Remark 3.5:
    `hurstEstimator`, `tendstoInMeasure_four_sub_quadVar_ratio`, `tendstoInMeasure_hurstEstimator`.
  * `\label{eq: sigma estimator}`, Theorem 3.6:
    `volatilityEstimator`, `tendstoInMeasure_volatilityEstimator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_15205

/-! ### Measurability of `roughBessel` via Picard iterates and Riemann sums -/

private def riemannSum (g : ℝ → ℝ) (s : ℝ) (m : ℕ) : ℝ :=
  (s / ((m + 1 : ℕ) : ℝ)) *
    ∑ j ∈ Finset.range (m + 1), g ((j : ℝ) * s / ((m + 1 : ℕ) : ℝ))

private lemma tendsto_riemannSum_integral {g : ℝ → ℝ} (hg : Continuous g) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ ↦ riemannSum g s m) atTop (𝓝 (∫ r in (0 : ℝ)..s, g r)) := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [riemannSum]
  rw [Metric.tendsto_atTop]
  intro eps heps
  have hunif : UniformContinuousOn g (Icc 0 s) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨delta, hdelta, hmod⟩ := Metric.uniformContinuousOn_iff.mp hunif ((eps / 2) / s)
    (div_pos (half_pos heps) hs_pos)
  obtain ⟨M, hM⟩ := exists_nat_gt (s / delta)
  refine ⟨M, fun m hm ↦ ?_⟩
  let N : ℕ := m + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hstep_lt : s / (N : ℝ) < delta := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : s < (M : ℝ) * delta := (div_lt_iff₀ hdelta).mp hM
    have h2 : (M : ℝ) ≤ N := by exact_mod_cast (hm.trans (Nat.le_succ m))
    nlinarith
  let pt : ℕ → ℝ := fun j ↦ (j : ℝ) * s / (N : ℝ)
  have hpt_mono : ∀ j ≤ N, pt j ≤ pt (j + 1) := fun j _ ↦ by
    dsimp only [pt]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hs_pos.le) hN_pos.le
  have hpt_mem : ∀ j ≤ N, pt j ∈ Icc 0 s := fun j hj ↦ by
    dsimp only [pt]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hN_pos]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hs_pos.le).trans_eq (mul_comm _ _)
  have hsum_int : ∀ k ≤ N,
      (∫ r in (0 : ℝ)..(pt k), g r) = ∑ j ∈ Finset.range k, ∫ r in (pt j)..(pt (j + 1)), g r := by
    intro k hk
    induction k with
    | zero => simp [pt]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  have hpt_N : pt N = s := by
    dsimp only [pt]; exact mul_div_cancel_left₀ s hN_pos.ne'
  have h_riem_eq : riemannSum g s m =
      ∑ j ∈ Finset.range N, ∫ _ in (pt j)..(pt (j + 1)), g (pt j) := by
    dsimp only [riemannSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pt (j + 1) - pt j = s / (N : ℝ) := by
      dsimp only [pt]; push_cast; ring
    rw [hlen, mul_comm]
  have h_int_eq : (∫ r in (0 : ℝ)..s, g r) =
      ∑ j ∈ Finset.range N, ∫ r in (pt j)..(pt (j + 1)), g r := by
    rw [← hpt_N]; exact hsum_int N le_rfl
  rw [Real.dist_eq, h_riem_eq, h_int_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range N,
      ‖(∫ _ in (pt j)..(pt (j + 1)), g (pt j)) - ∫ r in (pt j)..(pt (j + 1)), g r‖ ≤
        ((eps / 2) / s) * (s / (N : ℝ)) := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hle := hpt_mono j hj_lt.le
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _)]
    have h_le_int : ‖∫ r in (pt j)..(pt (j + 1)), (g (pt j) - g r)‖ ≤
        ∫ _ in (pt j)..(pt (j + 1)), ((eps / 2) / s) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hle (.of_forall fun r hr ↦ ?_)
        intervalIntegrable_const
      have hr_mem : r ∈ Icc 0 s :=
        ⟨(hpt_mem j hj_lt.le).1.trans hr.1.le, hr.2.trans (hpt_mem (j + 1) hj_lt).2⟩
      have hdist : dist (pt j) r < delta := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1.le), neg_sub]
        have hlen : pt (j + 1) - pt j = s / (N : ℝ) := by
          dsimp only [pt]; push_cast; ring
        linarith [hr.2]
      exact (hmod (pt j) (hpt_mem j hj_lt.le) r hr_mem hdist).le
    refine h_le_int.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hlen : pt (j + 1) - pt j = s / (N : ℝ) := by
      dsimp only [pt]; push_cast; ring
    rw [hlen]
  calc |∑ j ∈ Finset.range N,
          ((∫ _ in (pt j)..(pt (j + 1)), g (pt j)) - ∫ r in (pt j)..(pt (j + 1)), g r)|
      ≤ ∑ j ∈ Finset.range N,
          ‖(∫ _ in (pt j)..(pt (j + 1)), g (pt j)) - ∫ r in (pt j)..(pt (j + 1)), g r‖ := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range N)
          (fun j ↦ (∫ _ in (pt j)..(pt (j + 1)), g (pt j)) - ∫ r in (pt j)..(pt (j + 1)), g r)
    _ ≤ ∑ _ ∈ Finset.range N, ((eps / 2) / s) * (s / (N : ℝ)) := Finset.sum_le_sum hterm
    _ = (N : ℝ) * (((eps / 2) / s) * (s / (N : ℝ))) := by simp
    _ = eps / 2 := by field_simp [hs_pos.ne', hN_pos.ne']
    _ < eps := half_lt_self heps

private def picardPreLimit {Ω : Type*} (x0 a sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (eps : ℝ) :
    ℕ → ℝ → Ω → ℝ
  | 0, _, _ => x0
  | k + 1, s, ω =>
      x0 + (∫ r in (0 : ℝ)..s, roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) +
        sigma * (B s.toNNReal ω - B 0 ω)

private lemma continuous_roughBesselDrift {a eps : ℝ} (heps : 0 < eps) :
    Continuous (roughBesselDrift a eps) := by
  have h : Continuous (fun x : ℝ ↦ a / (max x 0 + eps)) :=
    continuous_const.div ((continuous_id.max continuous_const).add continuous_const)
      fun x ↦ by linarith [le_max_right x 0]
  exact h.congr fun x ↦ (roughBesselDrift_def a eps x).symm

private lemma continuous_picardPreLimit {Ω : Type*} {x0 a sigma eps : ℝ}
    (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hB : Continuous (fun s : ℝ ↦ B s.toNNReal ω)) (k : ℕ) :
    Continuous (fun s : ℝ ↦ picardPreLimit x0 a sigma B eps k s ω) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hdrift : Continuous (fun r : ℝ ↦
        roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) :=
      (continuous_roughBesselDrift heps).comp ih
    have hint : Continuous (fun s : ℝ ↦
        ∫ r in (0 : ℝ)..s, roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hdrift.intervalIntegrable a b) 0
    exact (continuous_const.add hint).add (continuous_const.mul (hB.sub continuous_const))

private lemma aestronglyMeasurable_picardPreLimit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H x0 a sigma eps : ℝ} (heps : 0 < eps)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    AEStronglyMeasurable (fun ω ↦ picardPreLimit x0 a sigma B eps k s ω) P := by
  induction k generalizing s with
  | zero => exact aestronglyMeasurable_const
  | succ k ih =>
    have hcont_d : Continuous (roughBesselDrift a eps) := continuous_roughBesselDrift heps
    have hriem_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun ω ↦ riemannSum
          (fun r ↦ roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) s m) P := by
      intro m
      dsimp only [riemannSum]
      have hsum_meas : AEStronglyMeasurable
          (fun ω ↦ ∑ j ∈ Finset.range (m + 1),
            roughBesselDrift a eps
              (picardPreLimit x0 a sigma B eps k ((j : ℝ) * s / ((m + 1 : ℕ) : ℝ)) ω)) P :=
        Finset.aestronglyMeasurable_fun_sum (Finset.range (m + 1)) fun j _ ↦
          hcont_d.comp_aestronglyMeasurable (ih (by positivity))
      exact hsum_meas.const_mul _
    have hriem_ae : ∀ᵐ ω ∂P, Tendsto
        (fun m : ℕ ↦ riemannSum
          (fun r ↦ roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) s m)
        atTop (𝓝 (∫ r in (0 : ℝ)..s,
          roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω))) := by
      filter_upwards [hB.ae_continuous] with ω hB_cont
      have hB_cont' : Continuous (fun r : ℝ ↦ B r.toNNReal ω) :=
        hB_cont.comp continuous_real_toNNReal
      exact tendsto_riemannSum_integral
        (hcont_d.comp (continuous_picardPreLimit heps hB_cont' k)) hs
    have hint_meas : AEStronglyMeasurable
        (fun ω ↦ ∫ r in (0 : ℝ)..s,
          roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω)) P :=
      aestronglyMeasurable_of_tendsto_ae atTop hriem_meas hriem_ae
    have hBs : AEStronglyMeasurable (fun ω ↦ B s.toNNReal ω) P :=
      (hB.aemeasurable _).aestronglyMeasurable
    have hB0 : AEStronglyMeasurable (fun ω ↦ B 0 ω) P :=
      (hB.aemeasurable _).aestronglyMeasurable
    exact (aestronglyMeasurable_const.add hint_meas).add ((hBs.sub hB0).const_mul sigma)

private lemma aestronglyMeasurable_roughBesselPreLimit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H x0 a sigma eps t : ℝ} (hH₀ : 0 < H) (ha : 0 ≤ a)
    (heps : 0 < eps) {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun ω ↦ roughBesselPreLimit x0 a sigma B eps t ω) P := by
  let K : ℝ := a / eps ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ picardPreLimit x0 a sigma B eps k t ω)
      atTop (𝓝 (roughBesselPreLimit x0 a sigma B eps t ω)) := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀] with ω hB_cont hB0
    have hB_cont' : Continuous (fun r : ℝ ↦ B r.toNNReal ω) :=
      hB_cont.comp continuous_real_toNNReal
    let X_eps : ℝ → ℝ := fun r ↦ roughBesselPreLimit x0 a sigma B eps r ω
    have hX_cont : Continuous X_eps := continuous_roughBesselPreLimit x0 a sigma B eps hB_cont'
    have hne : (Icc 0 t).Nonempty := ⟨0, ⟨le_rfl, ht⟩⟩
    obtain ⟨s0, hs0, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn hne (continuous_const.sub hX_cont).norm.continuousOn
    let M : ℝ := |x0 - X_eps s0|
    have hM : 0 ≤ M := abs_nonneg _
    have hbound : ∀ k : ℕ, ∀ s ∈ Icc 0 t,
        |picardPreLimit x0 a sigma B eps k s ω - X_eps s| ≤
          M * (K * s) ^ k / (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro s hs
        simpa [picardPreLimit, M] using hmax hs
      | succ k ih =>
        intro s hs
        have hX_eq := roughBesselPreLimit_eq_integral (x0 := x0) (sigma := sigma)
          ha heps hB_cont' hB0 s
        change X_eps s = _ at hX_eq
        have hdiff : picardPreLimit x0 a sigma B eps (k + 1) s ω - X_eps s =
            ∫ r in (0 : ℝ)..s,
              (roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω) -
                roughBesselDrift a eps (X_eps r)) := by
          dsimp only [picardPreLimit]
          rw [hX_eq, hB0, sub_zero]
          have hcont_d : Continuous (roughBesselDrift a eps) := continuous_roughBesselDrift heps
          simp only [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
          exact (intervalIntegral.integral_sub
            ((hcont_d.comp (continuous_picardPreLimit heps hB_cont' k)).intervalIntegrable 0 s)
            ((hcont_d.comp hX_cont).intervalIntegrable 0 s)).symm
        rw [hdiff]
        have hlip := lipschitzWith_roughBesselDrift ha heps
        have hcont_rhs : Continuous (fun r : ℝ ↦ K * (M * (K * r) ^ k / (k.factorial : ℝ))) :=
          continuous_const.mul
            ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _)
        have hint_le : |∫ r in (0 : ℝ)..s,
              (roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω) -
                roughBesselDrift a eps (X_eps r))| ≤
            ∫ r in (0 : ℝ)..s, K * (M * (K * r) ^ k / (k.factorial : ℝ)) := by
          have h0 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
            (.of_forall fun r hr ↦ by
              have hr_mem : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.trans hs.2⟩
              have hlip_r : |roughBesselDrift a eps (picardPreLimit x0 a sigma B eps k r ω) -
                  roughBesselDrift a eps (X_eps r)| ≤
                  K * |picardPreLimit x0 a sigma B eps k r ω - X_eps r| := by
                have hdist := hlip.dist_le_mul (picardPreLimit x0 a sigma B eps k r ω) (X_eps r)
                rw [Real.dist_eq, Real.dist_eq] at hdist
                exact hdist
              rw [Real.norm_eq_abs]
              exact hlip_r.trans (mul_le_mul_of_nonneg_left (ih r hr_mem) hK))
            (hcont_rhs.intervalIntegrable (a := 0) (b := s) (μ := volume))
          simpa only [Real.norm_eq_abs] using h0
        have hftc : (∫ r in (0 : ℝ)..s, K * (M * (K * r) ^ k / (k.factorial : ℝ))) =
            M * (K * s) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          let F : ℝ → ℝ := fun r ↦ M * (K * r) ^ (k + 1) / ((k + 1).factorial : ℝ)
          have hderiv : ∀ r ∈ uIcc 0 s, HasDerivAt F
              (K * (M * (K * r) ^ k / (k.factorial : ℝ))) r := by
            intro r _
            have h1 : HasDerivAt (fun x : ℝ ↦ K * x) K r := by
              simpa using (hasDerivAt_id r).const_mul K
            have h2 : HasDerivAt (fun x : ℝ ↦ (K * x) ^ (k + 1))
                (((k + 1 : ℕ) : ℝ) * (K * r) ^ k * K) r :=
              h1.pow (k + 1)
            have h3 : HasDerivAt F
                (M * (((k + 1 : ℕ) : ℝ) * (K * r) ^ k * K) / ((k + 1).factorial : ℝ)) r :=
              (h2.const_mul M).div_const _
            refine h3.congr_deriv ?_
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
            field_simp [hk1]
          have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_rhs.intervalIntegrable (a := 0) (b := s) (μ := volume))
          rw [heval]
          dsimp only [F]
          simp [zero_pow (Nat.succ_ne_zero k)]
        exact hint_le.trans_eq hftc
    have hlim0 : Tendsto (fun k : ℕ ↦ M * (K * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := M)).mul
        (Real.summable_pow_div_factorial (K * t)).tendsto_atTop_zero
    have ht_mem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    have hsub0 : Tendsto (fun k : ℕ ↦ picardPreLimit x0 a sigma B eps k t ω - X_eps t)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound k t ht_mem) hlim0)
    convert hsub0.add_const (X_eps t) using 1
    · ext k; ring
    · dsimp only [X_eps]; simp
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ aestronglyMeasurable_picardPreLimit heps hB k ht) hlim_ae

/-- Almost-everywhere strong measurability of `ω ↦ roughBessel x0 a sigma B t ω` for `0 ≤ t` when
driven by a fractional Brownian motion `B^H` with `0 < H`. -/
theorem aestronglyMeasurable_roughBessel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H x0 a sigma t : ℝ} (hH₀ : 0 < H) (hx0 : 0 < x0) (ha : 0 < a)
    (hsigma : 0 ≤ sigma) {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P) (ht : 0 ≤ t) :
    AEStronglyMeasurable (fun ω ↦ roughBessel x0 a sigma B t ω) P := by
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ roughBesselPreLimit x0 a sigma B (1 / ((n : ℝ) + 1)) t ω)
      atTop (𝓝 (roughBessel x0 a sigma B t ω)) := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀] with ω hB_cont hB0
    exact tendsto_roughBesselPreLimit_atTop hx0 ha hsigma
      (hB_cont.comp continuous_real_toNNReal) hB0 ht
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ aestronglyMeasurable_roughBesselPreLimit hH₀ ha.le (by positivity) hB ht) hlim_ae

/-! ### Continuous mapping helper for convergence in probability -/

private lemma tendstoInMeasure_comp_continuousAt_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ} {c₁ c₂ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hX_lim : TendstoInMeasure P X atTop (fun _ ↦ c₁))
    (hY_lim : TendstoInMeasure P Y atTop (fun _ ↦ c₂))
    (hφ_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ φ (X n ω, Y n ω)) P)
    (hφ_cont : ContinuousAt φ (c₁, c₂)) :
    TendstoInMeasure P (fun n ω ↦ φ (X n ω, Y n ω)) atTop (fun _ ↦ φ (c₁, c₂)) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff hφ_meas).mpr fun ns hns ↦ ?_
  obtain ⟨ns₁, hns₁, hX_ae⟩ := (hX_lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨ns₂, hns₂, hY_ae⟩ :=
    ((hY_lim.comp hns.tendsto_atTop).comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
  filter_upwards [hX_ae, hY_ae] with ω hXω hYω
  have hpair : Tendsto (fun i : ℕ ↦ (X (ns (ns₁ (ns₂ i))) ω, Y (ns (ns₁ (ns₂ i))) ω))
      atTop (𝓝 (c₁, c₂)) :=
    (hXω.comp hns₂.tendsto_atTop).prodMk_nhds hYω
  exact hφ_cont.tendsto.comp hpair

/-! ### Section 3.1: Quadratic variation consistency & Hurst estimator `\widehat{H}` -/

/-- **Weak consistency of the scaled first-order discrete quadratic variation of `X^H`**
(Corollary 3.1, first limit): for `0 < H < 1/2`, `x₀ > 0`, `a > 0`, `σ > 0`, and `T > 0`,
`(n / T)^{-1 + 2 H} V^n_{1,2}(X^H) → σ^2 T` in probability as `n → ∞`. -/
theorem tendstoInMeasure_firstQuadVar_roughBessel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 < sigma) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
        firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n)
      atTop (fun _ ↦ sigma ^ 2 * T) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hH₁ : H < 1 := by linarith
  have hpt_nn : ∀ n j : ℕ, 0 ≤ uniformPartitionPt T n j := fun n j ↦ by
    rw [uniformPartitionPt_def]; positivity
  let W : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    firstQuadVar (fun t ↦ sigma * B t.toNNReal ω) T n
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    firstQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n
  have hX_meas : ∀ n, AEStronglyMeasurable (fun ω ↦
      firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n) P := fun n ↦ by
    simp only [firstQuadVar_def]
    exact Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
      ((aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))).sub
        (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k))).pow 2
  have hW_meas : ∀ n, AEStronglyMeasurable (W n) P := fun n ↦ (hX_meas n).const_mul _
  have hZ_meas : ∀ n, AEStronglyMeasurable (Z n) P := fun n ↦ by
    dsimp only [Z]; simp only [firstQuadVar_def]
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range n,
        (sigma * B (uniformPartitionPt T n (k + 1)).toNNReal ω -
          sigma * B (uniformPartitionPt T n k).toNNReal ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        (((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma).sub
          ((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma)).pow 2
    exact hsum.const_mul _
  have hL_meas : ∀ n, AEStronglyMeasurable (fun ω ↦
      firstQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n) P := fun n ↦ by
    simp only [firstQuadVar_def]
    have h_pt : ∀ j : ℕ, AEStronglyMeasurable (fun ω ↦
        x0 + a * roughBesselLocalTime x0 a sigma B (uniformPartitionPt T n j) ω) P := fun j ↦ by
      have heq : (fun ω ↦ x0 + a * roughBesselLocalTime x0 a sigma B (uniformPartitionPt T n j) ω) =
          fun ω ↦ roughBessel x0 a sigma B (uniformPartitionPt T n j) ω -
            sigma * B (uniformPartitionPt T n j).toNNReal ω := by
        ext ω
        linarith [roughBessel_eq_add_localTime x0 ha.ne' sigma B (uniformPartitionPt T n j) ω]
      rw [heq]
      exact (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n j)).sub
        ((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma)
    exact Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
      ((h_pt (k + 1)).sub (h_pt k)).pow 2
  have hY_meas : ∀ n, AEStronglyMeasurable (Y n) P := fun n ↦ (hL_meas n).const_mul _
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
      ae_continuousOn_roughBesselLocalTime hB hH₀ hx0 ha hsigma.le] with ω hB_cont hB0 hL_cont
    have hB_cont' : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
      hB_cont.comp continuous_real_toNNReal
    have hpow0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / T) ^ (-1 + 2 * H)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop (show 0 < -(-1 + 2 * H) by linarith)).comp
          (tendsto_natCast_atTop_atTop.atTop_div_const hT)
    have hqv0 : Tendsto (fun n : ℕ ↦
        firstQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n)
        atTop (𝓝 0) := by
      have hcongr : (fun n : ℕ ↦
          firstQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n) =
          fun n ↦ a ^ 2 * firstQuadVar (fun t ↦ roughBesselLocalTime x0 a sigma B t ω) T n := by
        ext n; rw [firstQuadVar_const_add, firstQuadVar_smul]
      rw [hcongr]
      simpa using tendsto_const_nhds.mul
        (tendsto_firstQuadVar_of_monotone_continuous hT.le
          (hL_cont.mono Icc_subset_Ici_self)
          (fun _ hs _ _ hst ↦ roughBesselLocalTime_mono hx0 ha hsigma.le hB_cont' hB0 hs.1 hst))
    simpa [Y] using hpow0.mul hqv0
  have hY_lim : TendstoInMeasure P Y atTop 0 := tendstoInMeasure_of_tendsto_ae hY_meas hY_ae
  have hZ_lim : TendstoInMeasure P Z atTop (fun _ ↦ sigma ^ 2 * T) :=
    tendstoInMeasure_firstQuadVar_fbm hB hH₀ hH₁ hT
  have h_sqrt_diff : ∀ n : ℕ, ∀ ω : Ω,
      |Real.sqrt (W n ω) - Real.sqrt (Z n ω)| ≤ Real.sqrt (Y n ω) := by
    intro n ω
    let f : ℝ → ℝ := fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω
    let g : ℝ → ℝ := fun t ↦ sigma * B t.toNNReal ω
    have hfg : (fun t ↦ roughBessel x0 a sigma B t ω) = f + g := by
      ext t; exact roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω
    have htri1 : Real.sqrt (firstQuadVar (f + g) T n) ≤
        Real.sqrt (firstQuadVar f T n) + Real.sqrt (firstQuadVar g T n) :=
      sqrt_firstQuadVar_add_le f g T n
    have hsub1 : Real.sqrt (firstQuadVar (f + g) T n) - Real.sqrt (firstQuadVar g T n) ≤
        Real.sqrt (firstQuadVar f T n) := by linarith
    have hsub2 : Real.sqrt (firstQuadVar g T n) - Real.sqrt (firstQuadVar (f + g) T n) ≤
        Real.sqrt (firstQuadVar f T n) := by
      have hfun : (fun t ↦ (f + g) t + (-1 : ℝ) * f t) = g := by
        ext t; dsimp only [Pi.add_apply]; ring
      have htri := sqrt_firstQuadVar_add_le (f + g) (fun t ↦ (-1 : ℝ) * f t) T n
      rw [hfun, firstQuadVar_smul (-1 : ℝ) f] at htri
      norm_num at htri
      linarith
    have habs_qv : |Real.sqrt (firstQuadVar (f + g) T n) - Real.sqrt (firstQuadVar g T n)| ≤
        Real.sqrt (firstQuadVar f T n) := abs_le.mpr ⟨by linarith, hsub1⟩
    let c_n : ℝ := ((n : ℝ) / T) ^ (-1 + 2 * H)
    have hc_nn : 0 ≤ c_n := Real.rpow_nonneg (by positivity) _
    dsimp only [W, Z, Y]
    rw [hfg, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left habs_qv (Real.sqrt_nonneg _)
  have h_sqrt_W : TendstoInMeasure P (fun n ω ↦ Real.sqrt (W n ω)) atTop
      (fun _ ↦ Real.sqrt (sigma ^ 2 * T)) := by
    have h_sqrt_Y : TendstoInMeasure P (fun n ω ↦ Real.sqrt (Y n ω)) atTop 0 := by
      refine (exists_seq_tendstoInMeasure_atTop_iff
        (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hY_meas n))).mpr fun ns hns ↦ ?_
      obtain ⟨ns', hns', hY_sub⟩ := (hY_lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hY_sub] with ω hω
      have h0 : Tendsto (fun i ↦ Real.sqrt (Y (ns (ns' i)) ω)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hω
      rwa [Real.sqrt_zero] at h0
    have h_sqrt_Z : TendstoInMeasure P (fun n ω ↦ Real.sqrt (Z n ω)) atTop
        (fun _ ↦ Real.sqrt (sigma ^ 2 * T)) := by
      refine (exists_seq_tendstoInMeasure_atTop_iff
        (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hZ_meas n))).mpr fun ns hns ↦ ?_
      obtain ⟨ns', hns', hZ_sub⟩ := (hZ_lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hZ_sub] with ω hω
      exact (Real.continuous_sqrt.continuousAt.tendsto).comp hω
    refine (exists_seq_tendstoInMeasure_atTop_iff
      (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hW_meas n))).mpr fun ns hns ↦ ?_
    obtain ⟨ns₁, hns₁, hY_sub⟩ := (h_sqrt_Y.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ns₂, hns₂, hZ_sub⟩ :=
      ((h_sqrt_Z.comp hns.tendsto_atTop).comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
    filter_upwards [hY_sub, hZ_sub] with ω hYω hZω
    have hYω' : Tendsto (fun i ↦ Real.sqrt (Y (ns (ns₁ (ns₂ i))) ω)) atTop (𝓝 0) :=
      hYω.comp hns₂.tendsto_atTop
    have hZ_norm : Tendsto (fun i ↦ |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) -
        Real.sqrt (sigma ^ 2 * T)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) -
          Real.sqrt (sigma ^ 2 * T)) atTop (𝓝 0) := by
        convert hZω.sub_const (Real.sqrt (sigma ^ 2 * T)) using 1
        · ext i; dsimp only [Function.comp_apply]
        · simp
      simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
    have h_squeeze : Tendsto (fun i ↦ |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) -
        Real.sqrt (sigma ^ 2 * T)|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
        (by simpa using hYω'.add hZ_norm)
      calc |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt (sigma ^ 2 * T)|
          ≤ |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω)| +
              |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt (sigma ^ 2 * T)| :=
            abs_sub_le _ _ _
        _ ≤ Real.sqrt (Y (ns (ns₁ (ns₂ i))) ω) +
              |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt (sigma ^ 2 * T)| :=
            add_le_add (h_sqrt_diff _ ω) le_rfl
    have h_sub0 : Tendsto (fun i ↦ Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) -
        Real.sqrt (sigma ^ 2 * T)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_squeeze)
    convert h_sub0.add_const (Real.sqrt (sigma ^ 2 * T)) using 1
    · ext i; dsimp only [Function.comp_apply]; ring
    · simp
  have hsq_congr : W = fun n ω ↦ (Real.sqrt (W n ω)) ^ 2 := by
    ext n ω
    have hW_nn : 0 ≤ W n ω :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (firstQuadVar_nonneg _ _ _)
    exact (Real.sq_sqrt hW_nn).symm
  have hsq_lim : Real.sqrt (sigma ^ 2 * T) ^ 2 = sigma ^ 2 * T :=
    Real.sq_sqrt (by positivity)
  change TendstoInMeasure P W atTop _
  rw [hsq_congr]
  have hcomp := tendstoInMeasure_comp_continuousAt_two
    h_sqrt_W h_sqrt_W
    (fun n ↦ (Real.continuous_sqrt.comp_aestronglyMeasurable (hW_meas n)).pow 2)
    (φ := fun p : ℝ × ℝ ↦ p.1 ^ 2) (by fun_prop)
  simpa [hsq_lim] using hcomp

/-- **Weak consistency of the scaled second-order discrete quadratic variation of `X^H`**
(Corollary 3.1, second limit): for `0 < H < 1/2`, `x₀ > 0`, `a > 0`, `σ > 0`, and `T > 0`,
`(n / T)^{-1 + 2 H} V^n_{2,2}(X^H) → (4 - 2^{2 H}) σ^2 T` in probability as `n → ∞`. -/
theorem tendstoInMeasure_secondQuadVar_roughBessel
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 < sigma) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
        secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n)
      atTop (fun _ ↦ (4 - (2 : ℝ) ^ (2 * H)) * sigma ^ 2 * T) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hH₁ : H < 1 := by linarith
  let W : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  let Z : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    secondQuadVar (fun t ↦ sigma * B t.toNNReal ω) T n
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    secondQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n
  have hX_meas : ∀ n, AEStronglyMeasurable (fun ω ↦
      secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n) P := fun n ↦ by
    simp only [secondQuadVar_def]
    have hpt_nn : ∀ j : ℕ, 0 ≤ uniformPartitionPt T n j := fun j ↦ by
      rw [uniformPartitionPt_def]; positivity
    exact Finset.aestronglyMeasurable_fun_sum (Finset.range (n - 1)) fun k _ ↦ by
      have h2 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn (k + 2))
      have h1 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn (k + 1))
      have h0 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn k)
      exact ((h2.sub (h1.const_mul 2)).add h0).pow 2
  have hW_meas : ∀ n, AEStronglyMeasurable (W n) P := fun n ↦ (hX_meas n).const_mul _
  have hZ_meas : ∀ n, AEStronglyMeasurable (Z n) P := fun n ↦ by
    dsimp only [Z]; simp only [secondQuadVar_def]
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range (n - 1),
        (sigma * B (uniformPartitionPt T n (k + 2)).toNNReal ω -
          2 * (sigma * B (uniformPartitionPt T n (k + 1)).toNNReal ω) +
          sigma * B (uniformPartitionPt T n k).toNNReal ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range (n - 1)) fun k _ ↦
        ((((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma).sub
          (((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma).const_mul 2)).add
          ((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma)).pow 2
    exact hsum.const_mul _
  have hL_meas : ∀ n, AEStronglyMeasurable (fun ω ↦
      secondQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n) P := fun n ↦ by
    simp only [secondQuadVar_def]
    have hpt_nn : ∀ j : ℕ, 0 ≤ uniformPartitionPt T n j := fun j ↦ by
      rw [uniformPartitionPt_def]; positivity
    have h_pt : ∀ j : ℕ, AEStronglyMeasurable (fun ω ↦
        x0 + a * roughBesselLocalTime x0 a sigma B (uniformPartitionPt T n j) ω) P := fun j ↦ by
      have heq : (fun ω ↦ x0 + a * roughBesselLocalTime x0 a sigma B (uniformPartitionPt T n j) ω) =
          fun ω ↦ roughBessel x0 a sigma B (uniformPartitionPt T n j) ω -
            sigma * B (uniformPartitionPt T n j).toNNReal ω := by
        ext ω
        linarith [roughBessel_eq_add_localTime x0 ha.ne' sigma B (uniformPartitionPt T n j) ω]
      rw [heq]
      exact (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn j)).sub
        ((hB.aemeasurable _).aestronglyMeasurable.const_mul sigma)
    exact Finset.aestronglyMeasurable_fun_sum (Finset.range (n - 1)) fun k _ ↦
      (((h_pt (k + 2)).sub ((h_pt (k + 1)).const_mul 2)).add (h_pt k)).pow 2
  have hY_meas : ∀ n, AEStronglyMeasurable (Y n) P := fun n ↦ (hL_meas n).const_mul _
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 0) := by
    filter_upwards [hB.ae_continuous, hB.eval_zero_ae_eq_zero hH₀,
      ae_continuousOn_roughBesselLocalTime hB hH₀ hx0 ha hsigma.le] with ω hB_cont hB0 hL_cont
    have hB_cont' : Continuous (fun s : ℝ ↦ B s.toNNReal ω) :=
      hB_cont.comp continuous_real_toNNReal
    have hpow0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / T) ^ (-1 + 2 * H)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop (show 0 < -(-1 + 2 * H) by linarith)).comp
          (tendsto_natCast_atTop_atTop.atTop_div_const hT)
    have hqv0 : Tendsto (fun n : ℕ ↦
        secondQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n)
        atTop (𝓝 0) := by
      have hcongr : (fun n : ℕ ↦
          secondQuadVar (fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω) T n) =
          fun n ↦ a ^ 2 * secondQuadVar (fun t ↦ roughBesselLocalTime x0 a sigma B t ω) T n := by
        ext n; rw [secondQuadVar_const_add, secondQuadVar_smul]
      rw [hcongr]
      simpa using tendsto_const_nhds.mul
        (tendsto_secondQuadVar_of_monotone_continuous hT.le
          (hL_cont.mono Icc_subset_Ici_self)
          (fun _ hs _ _ hst ↦ roughBesselLocalTime_mono hx0 ha hsigma.le hB_cont' hB0 hs.1 hst))
    simpa [Y] using hpow0.mul hqv0
  have hY_lim : TendstoInMeasure P Y atTop 0 := tendstoInMeasure_of_tendsto_ae hY_meas hY_ae
  have hZ_lim : TendstoInMeasure P Z atTop (fun _ ↦ (4 - (2 : ℝ) ^ (2 * H)) * sigma ^ 2 * T) :=
    tendstoInMeasure_secondQuadVar_fbm hB hH₀ hH₁ hT
  have h_sqrt_diff : ∀ n : ℕ, ∀ ω : Ω,
      |Real.sqrt (W n ω) - Real.sqrt (Z n ω)| ≤ Real.sqrt (Y n ω) := by
    intro n ω
    let f : ℝ → ℝ := fun t ↦ x0 + a * roughBesselLocalTime x0 a sigma B t ω
    let g : ℝ → ℝ := fun t ↦ sigma * B t.toNNReal ω
    have hfg : (fun t ↦ roughBessel x0 a sigma B t ω) = f + g := by
      ext t; exact roughBessel_eq_add_localTime x0 ha.ne' sigma B t ω
    have htri1 : Real.sqrt (secondQuadVar (f + g) T n) ≤
        Real.sqrt (secondQuadVar f T n) + Real.sqrt (secondQuadVar g T n) :=
      sqrt_secondQuadVar_add_le f g T n
    have hsub1 : Real.sqrt (secondQuadVar (f + g) T n) - Real.sqrt (secondQuadVar g T n) ≤
        Real.sqrt (secondQuadVar f T n) := by linarith
    have hsub2 : Real.sqrt (secondQuadVar g T n) - Real.sqrt (secondQuadVar (f + g) T n) ≤
        Real.sqrt (secondQuadVar f T n) := by
      have hfun : (fun t ↦ (f + g) t + (-1 : ℝ) * f t) = g := by
        ext t; dsimp only [Pi.add_apply]; ring
      have htri := sqrt_secondQuadVar_add_le (f + g) (fun t ↦ (-1 : ℝ) * f t) T n
      rw [hfun, secondQuadVar_smul (-1 : ℝ) f] at htri
      norm_num at htri
      linarith
    have habs_qv : |Real.sqrt (secondQuadVar (f + g) T n) - Real.sqrt (secondQuadVar g T n)| ≤
        Real.sqrt (secondQuadVar f T n) := abs_le.mpr ⟨by linarith, hsub1⟩
    let c_n : ℝ := ((n : ℝ) / T) ^ (-1 + 2 * H)
    have hc_nn : 0 ≤ c_n := Real.rpow_nonneg (by positivity) _
    dsimp only [W, Z, Y]
    rw [hfg, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left habs_qv (Real.sqrt_nonneg _)
  let C : ℝ := (4 - (2 : ℝ) ^ (2 * H)) * sigma ^ 2 * T
  have h2pow_lt4 : (2 : ℝ) ^ (2 * H) < 4 := by
    calc (2 : ℝ) ^ (2 * H) < (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 4 := by norm_num
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have h_sqrt_W : TendstoInMeasure P (fun n ω ↦ Real.sqrt (W n ω)) atTop (fun _ ↦ Real.sqrt C) := by
    have h_sqrt_Y : TendstoInMeasure P (fun n ω ↦ Real.sqrt (Y n ω)) atTop 0 := by
      refine (exists_seq_tendstoInMeasure_atTop_iff
        (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hY_meas n))).mpr fun ns hns ↦ ?_
      obtain ⟨ns', hns', hY_sub⟩ := (hY_lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hY_sub] with ω hω
      have h0 : Tendsto (fun i ↦ Real.sqrt (Y (ns (ns' i)) ω)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto).comp hω
      rwa [Real.sqrt_zero] at h0
    have h_sqrt_Z : TendstoInMeasure P (fun n ω ↦ Real.sqrt (Z n ω)) atTop
        (fun _ ↦ Real.sqrt C) := by
      refine (exists_seq_tendstoInMeasure_atTop_iff
        (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hZ_meas n))).mpr fun ns hns ↦ ?_
      obtain ⟨ns', hns', hZ_sub⟩ := (hZ_lim.comp hns.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns', hns', ?_⟩
      filter_upwards [hZ_sub] with ω hω
      exact (Real.continuous_sqrt.continuousAt.tendsto).comp hω
    refine (exists_seq_tendstoInMeasure_atTop_iff
      (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable (hW_meas n))).mpr fun ns hns ↦ ?_
    obtain ⟨ns₁, hns₁, hY_sub⟩ := (h_sqrt_Y.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨ns₂, hns₂, hZ_sub⟩ :=
      ((h_sqrt_Z.comp hns.tendsto_atTop).comp hns₁.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, ?_⟩
    filter_upwards [hY_sub, hZ_sub] with ω hYω hZω
    have hYω' : Tendsto (fun i ↦ Real.sqrt (Y (ns (ns₁ (ns₂ i))) ω)) atTop (𝓝 0) :=
      hYω.comp hns₂.tendsto_atTop
    have hZ_norm : Tendsto (fun i ↦ |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun i ↦ Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C)
          atTop (𝓝 0) := by
        convert hZω.sub_const (Real.sqrt C) using 1
        · ext i; dsimp only [Function.comp_apply]
        · simp
      simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
    have h_squeeze : Tendsto (fun i ↦ |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ ?_)
        (by simpa using hYω'.add hZ_norm)
      calc |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C|
          ≤ |Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω)| +
              |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C| := abs_sub_le _ _ _
        _ ≤ Real.sqrt (Y (ns (ns₁ (ns₂ i))) ω) +
              |Real.sqrt (Z (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C| :=
            add_le_add (h_sqrt_diff _ ω) le_rfl
    have h_sub0 : Tendsto (fun i ↦ Real.sqrt (W (ns (ns₁ (ns₂ i))) ω) - Real.sqrt C)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_squeeze)
    convert h_sub0.add_const (Real.sqrt C) using 1
    · ext i; dsimp only [Function.comp_apply]; ring
    · simp
  have hsq_congr : W = fun n ω ↦ (Real.sqrt (W n ω)) ^ 2 := by
    ext n ω
    have hW_nn : 0 ≤ W n ω :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (secondQuadVar_nonneg _ _ _)
    exact (Real.sq_sqrt hW_nn).symm
  change TendstoInMeasure P W atTop _
  rw [hsq_congr]
  have hcomp := tendstoInMeasure_comp_continuousAt_two
    h_sqrt_W h_sqrt_W
    (fun n ↦ (Real.continuous_sqrt.comp_aestronglyMeasurable (hW_meas n)).pow 2)
    (φ := fun p : ℝ × ℝ ↦ p.1 ^ 2) (by fun_prop)
  simpa [Real.sq_sqrt hC_nn, C] using hcomp

/-- Discrete quadratic-variation estimator
`\widehat{H} = \log(4 - V^n_{2,2}(f) / V^n_{1,2}(f)) / (2 \log 2)` of the Hurst index
(`arXiv:2305.15205v1`, equation (3.3)). -/
@[expose] def hurstEstimator (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  Real.log (4 - secondQuadVar f T n / firstQuadVar f T n) / (2 * Real.log 2)

/-- Definitional unfolding of `hurstEstimator`. -/
theorem hurstEstimator_def (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    hurstEstimator f T n =
      Real.log (4 - secondQuadVar f T n / firstQuadVar f T n) / (2 * Real.log 2) := rfl

/-- **Asymptotic positivity of the logarithm argument in `\widehat{H}`** (Remark 3.5):
`4 - V^n_{2,2}(X^H) / V^n_{1,2}(X^H) → 2^{2 H} > 1` in probability as `n → ∞`. -/
theorem tendstoInMeasure_four_sub_quadVar_ratio
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 < sigma) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ 4 -
        secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n /
          firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n)
      atTop (fun _ ↦ (2 : ℝ) ^ (2 * H)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hpt_nn : ∀ n j : ℕ, 0 ≤ uniformPartitionPt T n j := fun n j ↦ by
    rw [uniformPartitionPt_def]; positivity
  let A : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  let Q : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  have hA_meas : ∀ n, AEStronglyMeasurable (A n) P := fun n ↦ by
    dsimp only [A]; simp only [firstQuadVar_def]
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range n,
        (roughBessel x0 a sigma B (uniformPartitionPt T n (k + 1)) ω -
          roughBessel x0 a sigma B (uniformPartitionPt T n k) ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        ((aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))).sub
          (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k))).pow 2
    exact hsum.const_mul _
  have hQ_meas : ∀ n, AEStronglyMeasurable (Q n) P := fun n ↦ by
    dsimp only [Q]; simp only [secondQuadVar_def]
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range (n - 1),
        (roughBessel x0 a sigma B (uniformPartitionPt T n (k + 2)) ω -
          2 * roughBessel x0 a sigma B (uniformPartitionPt T n (k + 1)) ω +
          roughBessel x0 a sigma B (uniformPartitionPt T n k) ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range (n - 1)) fun k _ ↦ by
        have h2 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 2))
        have h1 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))
        have h0 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k)
        exact ((h2.sub (h1.const_mul 2)).add h0).pow 2
    exact hsum.const_mul _
  have h_congr : ∀ᶠ n : ℕ in atTop,
      (fun ω ↦ 4 - secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n /
        firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n) =ᵐ[P]
      (fun ω ↦ 4 - Q n ω / A n ω) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ Eventually.of_forall fun ω ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hscale : (((n : ℝ) / T) ^ (-1 + 2 * H)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    dsimp only [A, Q]
    rw [mul_div_mul_left _ _ hscale]
  let c₁ : ℝ := sigma ^ 2 * T
  let c₂ : ℝ := (4 - (2 : ℝ) ^ (2 * H)) * sigma ^ 2 * T
  have hc₁_ne : c₁ ≠ 0 := by dsimp only [c₁]; positivity
  have h_ratio := tendstoInMeasure_comp_continuousAt_two
    (tendstoInMeasure_firstQuadVar_roughBessel hB hH₀ hH_half hx0 ha hsigma hT)
    (tendstoInMeasure_secondQuadVar_roughBessel hB hH₀ hH_half hx0 ha hsigma hT)
    (fun n ↦ (aestronglyMeasurable_const (b := (4 : ℝ))).sub
      ((hQ_meas n).aemeasurable.div (hA_meas n).aemeasurable).aestronglyMeasurable)
    (φ := fun p : ℝ × ℝ ↦ 4 - p.2 / p.1)
    (continuousAt_const.sub (continuousAt_snd.div continuousAt_fst hc₁_ne))
  have hval : 4 - c₂ / c₁ = (2 : ℝ) ^ (2 * H) := by
    dsimp only [c₁, c₂]; field_simp [hc₁_ne]; ring
  rw [hval] at h_ratio
  exact h_ratio.congr' (h_congr.mono fun _ h ↦ h.symm) EventuallyEq.rfl

/-- **Weak consistency of `\widehat{H}`** (Theorem 3.4): for `0 < H < 1/2`, `x₀ > 0`, `a > 0`,
`σ > 0`, and `T > 0`, `\widehat{H} → H` in probability as `n → ∞`. -/
theorem tendstoInMeasure_hurstEstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 < sigma) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦ hurstEstimator (fun t ↦ roughBessel x0 a sigma B t ω) T n)
      atTop (fun _ ↦ H) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hpt_nn : ∀ n j : ℕ, 0 ≤ uniformPartitionPt T n j := fun n j ↦ by
    rw [uniformPartitionPt_def]; positivity
  let R : ℕ → Ω → ℝ := fun n ω ↦ 4 -
    secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n /
      firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  have hR_meas : ∀ n, AEStronglyMeasurable (R n) P := fun n ↦ by
    have hV1 : AEStronglyMeasurable (fun ω ↦
        firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n) P := by
      simp only [firstQuadVar_def]
      exact Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        ((aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))).sub
          (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k))).pow 2
    have hV2 : AEStronglyMeasurable (fun ω ↦
        secondQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n) P := by
      simp only [secondQuadVar_def]
      exact Finset.aestronglyMeasurable_fun_sum (Finset.range (n - 1)) fun k _ ↦ by
        have h2 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 2))
        have h1 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))
        have h0 := aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k)
        exact ((h2.sub (h1.const_mul 2)).add h0).pow 2
    exact (aestronglyMeasurable_const (b := (4 : ℝ))).sub
      (hV2.aemeasurable.div hV1.aemeasurable).aestronglyMeasurable
  have hR_lim := tendstoInMeasure_four_sub_quadVar_ratio hB hH₀ hH_half hx0 ha hsigma hT
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos zero_lt_two _
  have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) ((2 : ℝ) ^ (2 * H), (2 : ℝ) ^ (2 * H)) :=
    continuous_fst.continuousAt
  have hlog : ContinuousAt Real.log ((2 : ℝ) ^ (2 * H)) := Real.continuousAt_log h2pow_pos.ne'
  have hlog1 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log p.1)
      ((2 : ℝ) ^ (2 * H), (2 : ℝ) ^ (2 * H)) :=
    ContinuousAt.comp (g := Real.log) (f := Prod.fst) hlog hfst
  have hlog_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.log p.1 / (2 * Real.log 2))
      ((2 : ℝ) ^ (2 * H), (2 : ℝ) ^ (2 * H)) :=
    hlog1.div_const _
  have hcomp := tendstoInMeasure_comp_continuousAt_two hR_lim hR_lim
    (fun n ↦
      ((Real.measurable_log.comp_aemeasurable (hR_meas n).aemeasurable).div_const
        (2 * Real.log 2)).aestronglyMeasurable)
    (φ := fun p : ℝ × ℝ ↦ Real.log p.1 / (2 * Real.log 2))
    hlog_cont
  have hlog_eq : Real.log ((2 : ℝ) ^ (2 * H)) / (2 * Real.log 2) = H := by
    rw [Real.log_rpow zero_lt_two]
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)
    field_simp [hlog2]
  simpa [hurstEstimator, R, hlog_eq] using hcomp

/-! ### Section 3.2: Volatility estimator `\widehat{\sigma}` -/

/-- Discrete quadratic-variation estimator
`\widehat{\sigma} = T^{-H} \sqrt{n^{-1 + 2 H} V^n_{1,2}(f)}` of the volatility parameter
(`arXiv:2305.15205v1`, equation (3.5)). -/
@[expose] def volatilityEstimator (H : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  T ^ (-H) * Real.sqrt ((n : ℝ) ^ (-1 + 2 * H) * firstQuadVar f T n)

/-- Definitional unfolding of `volatilityEstimator`. -/
theorem volatilityEstimator_def (H : ℝ) (f : ℝ → ℝ) (T : ℝ) (n : ℕ) :
    volatilityEstimator H f T n =
      T ^ (-H) * Real.sqrt ((n : ℝ) ^ (-1 + 2 * H) * firstQuadVar f T n) := rfl

/-- **Weak consistency of `\widehat{\sigma}`** (Theorem 3.6): when `H ∈ (0, 1/2)` is known and
`x₀ > 0`, `a > 0`, `σ > 0`, `T > 0`, `\widehat{\sigma} → σ` in probability as `n → ∞`. -/
theorem tendstoInMeasure_volatilityEstimator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H x0 a sigma T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH_half : H < 1 / 2)
    (hx0 : 0 < x0) (ha : 0 < a) (hsigma : 0 < sigma) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω : Ω ↦
        volatilityEstimator H (fun t ↦ roughBessel x0 a sigma B t ω) T n)
      atTop (fun _ ↦ sigma) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hpt_nn : ∀ n j : ℕ, 0 ≤ uniformPartitionPt T n j := fun n j ↦ by
    rw [uniformPartitionPt_def]; positivity
  let W : ℕ → Ω → ℝ := fun n ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
    firstQuadVar (fun t ↦ roughBessel x0 a sigma B t ω) T n
  have hW_meas : ∀ n, AEStronglyMeasurable (W n) P := fun n ↦ by
    dsimp only [W]; simp only [firstQuadVar_def]
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ k ∈ Finset.range n,
        (roughBessel x0 a sigma B (uniformPartitionPt T n (k + 1)) ω -
          roughBessel x0 a sigma B (uniformPartitionPt T n k) ω) ^ 2) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦
        ((aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n (k + 1))).sub
          (aestronglyMeasurable_roughBessel hH₀ hx0 ha hsigma.le hB (hpt_nn n k))).pow 2
    exact hsum.const_mul _
  have hW_lim := tendstoInMeasure_firstQuadVar_roughBessel hB hH₀ hH_half hx0 ha hsigma hT
  have h_congr : (fun n : ℕ ↦ fun ω ↦
      volatilityEstimator H (fun t ↦ roughBessel x0 a sigma B t ω) T n) =
      fun n ω ↦ T ^ (-H) * Real.sqrt (T ^ (-1 + 2 * H) * W n ω) := by
    ext n ω
    dsimp only [volatilityEstimator, W]
    congr 2
    rw [← mul_assoc, ← Real.mul_rpow hT.le (by positivity), mul_div_cancel₀ _ hT.ne']
  rw [h_congr]
  have hcomp := tendstoInMeasure_comp_continuousAt_two hW_lim hW_lim
    (fun n ↦ (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hW_meas n).const_mul _)).const_mul _)
    (φ := fun p : ℝ × ℝ ↦ T ^ (-H) * Real.sqrt (T ^ (-1 + 2 * H) * p.1))
    (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul continuousAt_fst)))
  have hval : T ^ (-H) * Real.sqrt (T ^ (-1 + 2 * H) * (sigma ^ 2 * T)) = sigma := by
    have hpow1 : T ^ (-1 + 2 * H) * (sigma ^ 2 * T) = (sigma * T ^ H) ^ 2 := by
      have hT1 : T ^ (-1 + 2 * H) * T = (T ^ H) ^ 2 := by
        calc T ^ (-1 + 2 * H) * T = T ^ (-1 + 2 * H) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = T ^ (-1 + 2 * H + 1) := (Real.rpow_add hT (-1 + 2 * H) 1).symm
          _ = T ^ (H * 2) := by congr 1; ring
          _ = (T ^ H) ^ 2 := by rw [Real.rpow_mul hT.le, Real.rpow_two]
      calc T ^ (-1 + 2 * H) * (sigma ^ 2 * T) = sigma ^ 2 * (T ^ (-1 + 2 * H) * T) := by ring
        _ = sigma ^ 2 * (T ^ H) ^ 2 := by rw [hT1]
        _ = (sigma * T ^ H) ^ 2 := by ring
    rw [hpow1, Real.sqrt_sq (by positivity), mul_comm sigma, ← mul_assoc,
      ← Real.rpow_add hT (-H) H, neg_add_cancel, Real.rpow_zero, one_mul]
  simpa [hval] using hcomp

/-- Joint non-vacuity witness for all Section 3 consistency theorems on the canonical path space
`ℝ≥0 → ℝ` at the baseline simulation parameters `(H, x₀, a, σ, T) = (3/10, 1, 2, 1, 1)`. -/
theorem exists_roughBessel_hurstVolatility_joint_witness :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (3 / 10 : ℝ) B P ∧
      TendstoInMeasure P
        (fun n : ℕ ↦ fun ω ↦ ((n : ℝ) / 1) ^ (-1 + 2 * (3 / 10 : ℝ)) *
          firstQuadVar (fun t ↦ roughBessel 1 2 1 B t ω) 1 n)
        atTop (fun _ ↦ (1 : ℝ) ^ 2 * 1) ∧
      TendstoInMeasure P
        (fun n : ℕ ↦ fun ω ↦ ((n : ℝ) / 1) ^ (-1 + 2 * (3 / 10 : ℝ)) *
          secondQuadVar (fun t ↦ roughBessel 1 2 1 B t ω) 1 n)
        atTop (fun _ ↦ (4 - (2 : ℝ) ^ (2 * (3 / 10 : ℝ))) * (1 : ℝ) ^ 2 * 1) ∧
      TendstoInMeasure P
        (fun n : ℕ ↦ fun ω ↦ 4 -
          secondQuadVar (fun t ↦ roughBessel 1 2 1 B t ω) 1 n /
            firstQuadVar (fun t ↦ roughBessel 1 2 1 B t ω) 1 n)
        atTop (fun _ ↦ (2 : ℝ) ^ (2 * (3 / 10 : ℝ))) ∧
      TendstoInMeasure P
        (fun n : ℕ ↦ fun ω ↦ hurstEstimator (fun t ↦ roughBessel 1 2 1 B t ω) 1 n)
        atTop (fun _ ↦ (3 / 10 : ℝ)) ∧
      TendstoInMeasure P
        (fun n : ℕ ↦ fun ω ↦
          volatilityEstimator (3 / 10 : ℝ) (fun t ↦ roughBessel 1 2 1 B t ω) 1 n)
        atTop (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨P, hP, B, hB, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 3 / 10) (by norm_num) (by norm_num)
  refine ⟨P, hP, B, hB,
    tendstoInMeasure_firstQuadVar_roughBessel hB (by norm_num) (by norm_num)
      one_pos two_pos one_pos one_pos,
    tendstoInMeasure_secondQuadVar_roughBessel hB (by norm_num) (by norm_num)
      one_pos two_pos one_pos one_pos,
    tendstoInMeasure_four_sub_quadVar_ratio hB (by norm_num) (by norm_num)
      one_pos two_pos one_pos one_pos,
    tendstoInMeasure_hurstEstimator hB (by norm_num) (by norm_num)
      one_pos two_pos one_pos one_pos,
    tendstoInMeasure_volatilityEstimator hB (by norm_num) (by norm_num)
      one_pos two_pos one_pos one_pos⟩

end Papers.arxiv_2305_15205
