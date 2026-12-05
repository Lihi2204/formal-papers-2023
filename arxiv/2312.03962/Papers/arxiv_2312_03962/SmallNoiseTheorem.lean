module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.SmallNoiseTruncation

/-!
# Small-Noise Asymptotic Expansion and Comparison with `[DNR]`

Completes the order-`σ⁴` small-noise (`μ > 0`) asymptotic expansion of `hopfLyapunov`, the
quantitative comparison with DeVille–Namachchivaya–Rapti when `2 b² ≠ a²`, and the Remark
`\ref{rem norm}` denominator-sign counterexample (`arXiv:2312.03962`, Sections 2.1, 3.3, and 9).

## Main declarations
- `Papers.«arxiv-2312.03962».exists_K_abs_hopfLyapunov_add_le_mul_pow_four`,
  `Papers.«arxiv-2312.03962».exists_K_abs_hopfLyapunov_add_le_mul_pow_four_abs`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_nhdsGT_zero`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_zero_b_nhdsGT_zero`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_sigma_sq_nhdsGT_zero`.
- `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_dnr_ge`,
  `Papers.«arxiv-2312.03962».delrNormTypo_mul_integral_cartesianUnnorm_ne_one`.

## Source correspondence
- Section 2.1 (`Remark \ref{rem norm}`, line 228) ↔
  `Papers.«arxiv-2312.03962».delrNormTypo_mul_integral_cartesianUnnorm_ne_one`.
- Section 3.3 (`\label{sec neg}`), Theorem `\ref{thm sigma0}`, `[DNR]` remark, and Section 9
  (`\ref{sec sigma0 proof}`) ↔
  `Papers.«arxiv-2312.03962».exists_K_abs_hopfLyapunov_add_le_mul_pow_four`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_sigma_sq_nhdsGT_zero`,
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_dnr_ge`.

## Formalization notes
- `StocHopf_Bax.tex` line 228 (`Remark \ref{rem norm}`): writes `e^{-\alpha^2/(2 a \sigma^2)}` in
  the denominator in place of `e^{+\alpha^2/(2 a \sigma^2)}`; disproved by
  `Papers.«arxiv-2312.03962».delrNormTypo_mul_integral_cartesianUnnorm_ne_one`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2312_03962

private lemma x_mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have heq : Real.exp (x - 1) = Real.exp x * Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  rw [heq, sub_add_cancel] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-x))
  have hid : Real.exp x * Real.exp (-1) * Real.exp (-x) = Real.exp (-1) := by
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

private lemma sq_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 4 * Real.exp (-2) := by
  have h := x_mul_exp_neg_le (x / 2)
  have hsq : 0 ≤ (x / 2) * Real.exp (-(x / 2)) := mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hp : ((x / 2) * Real.exp (-(x / 2))) ^ 2 ≤ (Real.exp (-1)) ^ 2 := pow_le_pow_left₀ hsq h 2
  have hlhs : ((x / 2) * Real.exp (-(x / 2))) ^ 2 = (x ^ 2 * Real.exp (-x)) / 4 := by
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hrhs : (Real.exp (-1)) ^ 2 = Real.exp (-2) := by
    rw [← Real.exp_nat_mul]; ring_nf
  linarith

private lemma exp_neg_div_sq_le_pow_two {c₂ σ : ℝ} (hc₂ : 0 < c₂) (hσ : 0 < σ) :
    Real.exp (-c₂ / σ ^ 2) ≤ (1 / (c₂ * Real.exp 1)) * σ ^ 2 := by
  have hx := x_mul_exp_neg_le (c₂ / σ ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ σ ^ 2 / c₂)
  rw [show (σ ^ 2 / c₂) * ((c₂ / σ ^ 2) * Real.exp (-(c₂ / σ ^ 2))) = Real.exp (-c₂ / σ ^ 2) by
      field_simp [hc₂.ne', hσ.ne'],
    Real.exp_neg 1] at hmul
  exact hmul.trans_eq (by ring)

private lemma exp_neg_div_sq_le_pow_four {c₂ σ : ℝ} (hc₂ : 0 < c₂) (hσ : 0 < σ) :
    Real.exp (-c₂ / σ ^ 2) ≤ (4 / (c₂ ^ 2 * Real.exp 2)) * σ ^ 4 := by
  have hx := sq_mul_exp_neg_le (show 0 ≤ c₂ / σ ^ 2 by positivity)
  have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ σ ^ 4 / c₂ ^ 2)
  have hlhs : (σ ^ 4 / c₂ ^ 2) * ((c₂ / σ ^ 2) ^ 2 * Real.exp (-(c₂ / σ ^ 2))) =
      Real.exp (-c₂ / σ ^ 2) := by
    field_simp [hc₂.ne', hσ.ne']
  rw [hlhs, Real.exp_neg 2] at hmul
  exact hmul.trans_eq (by ring)

/-! ### Part 2: Order-`σ⁴` small-noise asymptotic expansion (`Theorem \ref{thm sigma0}`) -/

/-- Order-`σ⁴` small-noise asymptotic expansion for `hopfLyapunov` when `μ > 0`:
there exists `K > 0` such that `|hopfLyapunov μ a b σ + (a² + b²) σ² / (2 μ a)| ≤ K σ⁴`
uniformly for `0 ≤ b ≤ k` and `0 < σ ≤ σ₀`. -/
theorem exists_K_abs_hopfLyapunov_add_le_mul_pow_four {μ a σ₀ k : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hσ₀ : 0 < σ₀) (hk : 0 < k) :
    ∃ K > 0, ∀ b σ : ℝ, 0 ≤ b → b ≤ k → 0 < σ → σ ≤ σ₀ →
      |hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a)| ≤ K * σ ^ 4 := by
  let r₀ : ℝ := Real.sqrt (μ / a)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (div_pos hμ ha)
  let s₁ : ℝ := r₀ / 2
  let r₁ : ℝ := s₁ / 2
  let s₂ : ℝ := 2 * r₀
  let r₂ : ℝ := s₂ + 1
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_lt : r₁ < s₁ := half_lt_self (half_pos hr₀_pos)
  have hs₁_pos : 0 < s₁ := half_pos hr₀_pos
  have hs₁_lt : s₁ < r₀ := half_lt_self hr₀_pos
  have hs₂_gt : r₀ < s₂ := lt_two_mul_self hr₀_pos
  have hs₂_lt : s₂ < r₂ := lt_add_one s₂
  have hr₂_pos : 0 < r₂ := by positivity
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, δ_exp, hδ_exp_pos, hdecay_exp⟩ :=
    exists_exp_decay_setIntegral_compl_M0 hμ ha hk hs₁_pos hs₁_lt hs₂_gt hσ₀
  let δ : ℝ := min δ_exp (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ_exp_pos (by norm_num)
  have hδ_lt_pi2 : δ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  let δ₁ : ℝ := δ / 2
  let δ₂ : ℝ := 3 * δ / 4
  let ε : ℝ := δ / 3
  have hε_pos : 0 < ε := by positivity
  have hε_lt₁ : ε < δ₁ := by dsimp only [ε, δ₁]; linarith
  have hδ₁_lt₂ : δ₁ < δ₂ := by dsimp only [δ₁, δ₂]; linarith
  have hδ₂_lt : δ₂ < δ := by dsimp only [δ₂]; linarith
  obtain ⟨K_ad, hK_ad_pos, hK_ad⟩ :=
    exists_uniform_bound_hopfSmallNoiseAdjoint (μ := μ) (a := a) (r₁ := r₁) (ε := ε) k r₂
      hμ ha hr₁_pos hε_pos
  obtain ⟨M_h, hMh_nn, hMh⟩ := exists_thmRadialBump_deriv_bound hr₁_lt hs₂_lt
  obtain ⟨M_j, hMj_nn, hMj⟩ := exists_thmAngularBump₀_deriv_bound δ₁ δ₂
  let B_F : ℝ := (3 * M_h + 1) * (3 * M_j + 1) * K_ad
  let C_L0 : ℝ := (μ * r₂ + a * r₂ ^ 3) * B_F + 2 * r₂ ^ 2 * (a + k) * B_F
  let C_L2 : ℝ := (1 / (2 * r₁)) * B_F + (1 / 2) * B_F + (1 / (2 * r₁ ^ 2)) * B_F
  let C_Q : ℝ := μ + Real.sqrt (a ^ 2 + k ^ 2) + 2 * a
  let K₁ : ℝ := C_L0 + C_Q
  let K₂ : ℝ := C_L0 + C_L2 + (a ^ 2 + k ^ 2) / (2 * μ * a)
  let K₃ : ℝ := C_L2 + 1
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁, C_L0, C_Q, B_F]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp only [K₂, C_L0, C_L2, B_F]; positivity
  let K : ℝ := K₃ + c₁ * (4 * K₁ / (c₂ ^ 2 * Real.exp 2) + K₂ / (c₂ * Real.exp 1))
  have hK_pos : 0 < K := by dsimp only [K, K₃, C_L2, K₁, C_L0, C_Q, K₂, B_F]; positivity
  refine ⟨K, hK_pos, fun b σ hb0 hbk hσ hσσ₀ ↦ ?_⟩
  let ψ₀ : AddCircle Real.pi := hopfUnstablePsi a b
  let χ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦
    thmRadialBump r₁ s₁ s₂ r₂ p.1.1 * thmAngularBump δ₁ δ₂ (p.2 - ψ₀)
  let F₀ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ χ p * hopfSmallNoiseF1 a b p
  let F₂ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ χ p * hopfSmallNoiseF2 μ a b p
  let M₀ : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    {p | s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ δ ≤ dist p.2 ψ₀}
  have hF_smooth : IsHopfSmooth 2 F₀ ∧ IsHopfSmooth 2 F₂ :=
    ⟨isHopfSmooth_thmCutoff_mul (half_pos hδ_pos) hδ₁_lt₂ (hδ₂_lt.trans hδ_lt_pi2) _
        (contDiffOn_hopfLift_hopfSmallNoiseF1 ha b),
      isHopfSmooth_thmCutoff_mul (half_pos hδ_pos) hδ₁_lt₂ (hδ₂_lt.trans hδ_lt_pi2) _
        (contDiffOn_hopfLift_hopfSmallNoiseF2 b hμ ha)⟩
  have hF_supp : HasCompactSupport F₀ ∧ HasCompactSupport F₂ :=
    ⟨hasCompactSupport_thmCutoff_mul hr₁_pos hr₁_lt hs₂_lt ψ₀ _,
      hasCompactSupport_thmCutoff_mul hr₁_pos hr₁_lt hs₂_lt ψ₀ _⟩
  have hM₀_eq : ∀ p ∈ M₀,
      hopfGen0 μ a b F₀ p = hopfQ μ a b p ∧
      hopfGen0 μ a b F₂ p + hopfGen2 F₀ p = (a ^ 2 + b ^ 2) / (2 * μ * a) := fun p hp ↦
    thmCutoff_eq_on_M0 hμ ha hr₁_lt hs₂_lt (half_pos hδ_pos) hδ₁_lt₂ hδ₂_lt hδ_lt_pi2 hp
  have hK123 : ∀ p : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
      |hopfGen0 μ a b F₀ p - hopfQ μ a b p| ≤ K₁ * (1 + p.1.1 ^ 2) ∧
      |hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)| ≤ K₂ ∧
      |hopfGen2 F₂ p| ≤ K₃ := fun p ↦
    hopfGen_K123_bounds hμ ha hk hb0 hbk hr₁_pos hr₁_lt hs₂_lt hr₂_pos (half_pos hδ_pos) hδ₁_lt₂
      (hδ₂_lt.trans hδ_lt_pi2) hε_pos hε_lt₁ hMh_nn hMj_nn hK_ad_pos (hK_ad b hb0 hbk) hMh hMj p
  let ν := hopfInvariantMeasure μ a b σ
  have hν_inv := isHopfInvariantProbMeasure_hopfInvariantMeasure (μ := μ) (b := b) hσ (Or.inl ha)
  have _ : IsProbabilityMeasure ν := hν_inv.isProbabilityMeasure
  let Φ : Set.Ioi (0 : ℝ) × AddCircle Real.pi → ℝ := fun p ↦ F₀ p + σ ^ 2 * F₂ p
  have hΦ_smooth : IsHopfSmooth 2 Φ := hF_smooth.1.add (hF_smooth.2.smul (σ ^ 2))
  have hΦ_supp : HasCompactSupport Φ := by
    have hsmul : HasCompactSupport ((σ ^ 2) • F₂) := hF_supp.2.smul_left
    exact hF_supp.1.add hsmul
  have hLΦ_zero : (∫ p, hopfGenerator μ a b σ Φ p ∂ν) = 0 :=
    hν_inv.integral_hopfGenerator_eq_zero hΦ_smooth hΦ_supp
  obtain ⟨hcL0_0, hsL0_0⟩ := continuous_and_hasCompactSupport_hopfGen0 (μ := μ) (a := a) (b := b)
    hF_smooth.1 hF_supp.1
  obtain ⟨hcL0_2, hsL0_2⟩ := continuous_and_hasCompactSupport_hopfGen0 (μ := μ) (a := a) (b := b)
    hF_smooth.2 hF_supp.2
  obtain ⟨hcL2_0, hsL2_0⟩ := continuous_and_hasCompactSupport_hopfGen2 hF_smooth.1 hF_supp.1
  obtain ⟨hcL2_2, hsL2_2⟩ := continuous_and_hasCompactSupport_hopfGen2 hF_smooth.2 hF_supp.2
  have hiL0_0 : Integrable (hopfGen0 μ a b F₀) ν := hcL0_0.integrable_of_hasCompactSupport hsL0_0
  have hiL0_2 : Integrable (hopfGen0 μ a b F₂) ν := hcL0_2.integrable_of_hasCompactSupport hsL0_2
  have hiL2_0 : Integrable (hopfGen2 F₀) ν := hcL2_0.integrable_of_hasCompactSupport hsL2_0
  have hiL2_2 : Integrable (hopfGen2 F₂) ν := hcL2_2.integrable_of_hasCompactSupport hsL2_2
  have hiQ : Integrable (hopfQ μ a b) ν := integrable_hopfQ_of_map_fst_eq_radialMeasure μ b hσ
    (Or.inl ha) (map_fst_hopfInvariantMeasure hσ (Or.inl ha))
  have hLΦ_eq : (hopfGenerator μ a b σ Φ) = fun p ↦
      hopfGen0 μ a b F₀ p + σ ^ 2 * (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p) +
        σ ^ 4 * hopfGen2 F₂ p :=
    funext fun p ↦ hopfGenerator_add_const_mul hF_smooth.1 hF_smooth.2 p
  have hLΦ_split : 0 =
      (∫ p, hopfQ μ a b p ∂ν) + σ ^ 2 * ((a ^ 2 + b ^ 2) / (2 * μ * a)) +
      (∫ p, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν) +
      σ ^ 2 * (∫ p, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν) +
      σ ^ 4 * (∫ p, hopfGen2 F₂ p ∂ν) := by
    have hi1 : Integrable (fun p ↦ hopfGen0 μ a b F₀ p - hopfQ μ a b p) ν := hiL0_0.sub hiQ
    have hi2 : Integrable (fun p ↦
        hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ν :=
      (hiL0_2.add hiL2_0).sub (integrable_const _)
    have hsplit1 : (∫ p, hopfGen0 μ a b F₀ p ∂ν) =
        (∫ p, hopfQ μ a b p ∂ν) + ∫ p, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν := by
      rw [← integral_add hiQ hi1]
      exact integral_congr_ae (.of_forall fun p ↦ by ring)
    have hsplit2 : (∫ p, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p) ∂ν) =
        (a ^ 2 + b ^ 2) / (2 * μ * a) +
        ∫ p, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν := by
      have hc : (∫ _ : Set.Ioi (0 : ℝ) × AddCircle Real.pi,
          (a ^ 2 + b ^ 2) / (2 * μ * a) ∂ν) = (a ^ 2 + b ^ 2) / (2 * μ * a) := by
        rw [integral_const, probReal_univ, one_smul]
      have hadd := integral_add (integrable_const ((a ^ 2 + b ^ 2) / (2 * μ * a))) hi2
      rw [hc] at hadd
      exact (integral_congr_ae (.of_forall fun p ↦ by ring)).trans hadd
    have h1 := integral_add (hiL0_0.fun_add ((hiL0_2.fun_add hiL2_0).const_mul (σ ^ 2)))
      (hiL2_2.const_mul (σ ^ 4))
    have h2 := integral_add hiL0_0 ((hiL0_2.fun_add hiL2_0).const_mul (σ ^ 2))
    have h3 : (∫ p, σ ^ 2 * (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p) ∂ν) =
        σ ^ 2 * ∫ p, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p) ∂ν := integral_const_mul _ _
    have h4 : (∫ p, σ ^ 4 * hopfGen2 F₂ p ∂ν) = σ ^ 4 * ∫ p, hopfGen2 F₂ p ∂ν :=
      integral_const_mul _ _
    simp_rw [hLΦ_eq] at hLΦ_zero
    rw [h1, h2, h3, h4, hsplit1, hsplit2] at hLΦ_zero
    linarith
  have hr_cont : Continuous (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hM₀_meas : MeasurableSet M₀ :=
    ((isClosed_le continuous_const hr_cont).inter
      ((isClosed_le hr_cont continuous_const).inter
        (isClosed_le continuous_const (continuous_snd.dist continuous_const)))).measurableSet
  have hrem1_eq : (∫ p, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν) =
      ∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν := by
    rw [← integral_indicator hM₀_meas.compl]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ M₀
    · rw [Set.indicator_of_notMem (not_not_intro hp)]
      dsimp only
      rw [(hM₀_eq p hp).1, sub_self]
    · rw [Set.indicator_of_mem hp]
  have hrem2_eq :
      (∫ p, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν) =
      ∫ p in M₀ᶜ, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν := by
    rw [← integral_indicator hM₀_meas.compl]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ M₀
    · rw [Set.indicator_of_notMem (not_not_intro hp)]
      dsimp only
      rw [(hM₀_eq p hp).2, sub_self]
    · rw [Set.indicator_of_mem hp]
  have _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have h1sq_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (radialMeasure μ a σ) :=
    (integrable_const 1).add (integrable_sq_radialMeasure μ ha hσ)
  have h1sq_int : Integrable (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦ 1 + p.1.1 ^ 2) ν := by
    have hm : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (Measure.map Prod.fst ν) := by
      rw [map_fst_hopfInvariantMeasure hσ (Or.inl ha)]; exact h1sq_rad
    exact (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp hm
  let M_exp : Set (Set.Ioi (0 : ℝ) × AddCircle Real.pi) :=
    {p | s₁ ≤ p.1.1 ∧ p.1.1 ≤ s₂ ∧ δ_exp ≤ dist p.2 ψ₀}
  have hM_sub : M₀ᶜ ⊆ M_expᶜ :=
    fun p hp hmem ↦ hp ⟨hmem.1, hmem.2.1, (min_le_left _ _).trans hmem.2.2⟩
  have hdecay_M0 : (∫ p in M₀ᶜ, (1 + p.1.1 ^ 2) ∂ν) ≤ c₁ * Real.exp (-c₂ / σ ^ 2) := by
    have hmono : (∫ p in M₀ᶜ, (1 + p.1.1 ^ 2) ∂ν) ≤ ∫ p in M_expᶜ, (1 + p.1.1 ^ 2) ∂ν :=
      setIntegral_mono_set h1sq_int.integrableOn
        (ae_of_all _ fun p ↦ show 0 ≤ 1 + p.1.1 ^ 2 by positivity)
        (Eventually.of_forall hM_sub)
    exact hmono.trans (hdecay_exp b σ hb0 hbk hσ hσσ₀)
  have hone_le_exp : (∫ p in M₀ᶜ, (1 : ℝ) ∂ν) ≤ c₁ * Real.exp (-c₂ / σ ^ 2) := by
    have hle : (∫ p in M₀ᶜ, (1 : ℝ) ∂ν) ≤ ∫ p in M₀ᶜ, (1 + p.1.1 ^ 2) ∂ν :=
      setIntegral_mono_on (integrable_const _).integrableOn h1sq_int.integrableOn
        hM₀_meas.compl fun p _ ↦ by linarith [sq_nonneg p.1.1]
    exact hle.trans hdecay_M0
  have hbd_rem1 : |∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν| ≤
      K₁ * c₁ * Real.exp (-c₂ / σ ^ 2) := by
    calc |∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν|
      _ ≤ ∫ p in M₀ᶜ, |hopfGen0 μ a b F₀ p - hopfQ μ a b p| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p in M₀ᶜ, K₁ * (1 + p.1.1 ^ 2) ∂ν :=
          setIntegral_mono_on ((hiL0_0.sub hiQ).abs.integrableOn)
            ((h1sq_int.const_mul K₁).integrableOn) hM₀_meas.compl fun p _ ↦ (hK123 p).1
      _ = K₁ * ∫ p in M₀ᶜ, (1 + p.1.1 ^ 2) ∂ν := integral_const_mul _ _
      _ ≤ K₁ * (c₁ * Real.exp (-c₂ / σ ^ 2)) := mul_le_mul_of_nonneg_left hdecay_M0 hK₁_nn
      _ = K₁ * c₁ * Real.exp (-c₂ / σ ^ 2) := by ring
  have hbd_rem2 :
      |∫ p in M₀ᶜ, (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν| ≤
      K₂ * c₁ * Real.exp (-c₂ / σ ^ 2) := by
    calc |∫ p in M₀ᶜ,
          (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν|
      _ ≤ ∫ p in M₀ᶜ,
          |hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p in M₀ᶜ, K₂ * (1 : ℝ) ∂ν :=
          setIntegral_mono_on (((hiL0_2.add hiL2_0).sub (integrable_const _)).abs.integrableOn)
            ((integrable_const _).integrableOn) hM₀_meas.compl fun p _ ↦ by
            simpa only [mul_one] using (hK123 p).2.1
      _ = K₂ * ∫ p in M₀ᶜ, (1 : ℝ) ∂ν := integral_const_mul _ _
      _ ≤ K₂ * (c₁ * Real.exp (-c₂ / σ ^ 2)) := mul_le_mul_of_nonneg_left hone_le_exp hK₂_nn
      _ = K₂ * c₁ * Real.exp (-c₂ / σ ^ 2) := by ring
  have hbd_rem3 : |∫ p, hopfGen2 F₂ p ∂ν| ≤ K₃ := by
    calc |∫ p, hopfGen2 F₂ p ∂ν|
      _ ≤ ∫ p, |hopfGen2 F₂ p| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Set.Ioi (0 : ℝ) × AddCircle Real.pi, K₃ ∂ν :=
          integral_mono hiL2_2.abs (integrable_const K₃) fun p ↦ (hK123 p).2.2
      _ = K₃ := by rw [integral_const, probReal_univ, one_smul]
  have hid_lam : hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a) =
      -(∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν) -
      σ ^ 2 * (∫ p in M₀ᶜ,
        (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν) -
      σ ^ 4 * (∫ p, hopfGen2 F₂ p ∂ν) := by
    rw [hopfLyapunov_def, ← hrem1_eq, ← hrem2_eq]
    linarith [show σ ^ 2 * ((a ^ 2 + b ^ 2) / (2 * μ * a)) =
      (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a) by ring]
  have hexp4 := exp_neg_div_sq_le_pow_four hc₂_pos hσ
  have hexp2 := exp_neg_div_sq_le_pow_two hc₂_pos hσ
  calc |hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a)|
    _ ≤ |-(∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν) -
          σ ^ 2 * (∫ p in M₀ᶜ,
            (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν)| +
          |σ ^ 4 * (∫ p, hopfGen2 F₂ p ∂ν)| := by rw [hid_lam]; exact abs_sub _ _
    _ ≤ (|∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν| +
          σ ^ 2 * |∫ p in M₀ᶜ,
            (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν|) +
          σ ^ 4 * |∫ p, hopfGen2 F₂ p ∂ν| := by
        have h1 : |-(∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν) -
            σ ^ 2 * (∫ p in M₀ᶜ,
              (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν)| ≤
            |∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν| +
              σ ^ 2 * |∫ p in M₀ᶜ,
                (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν| := by
          calc _ ≤ |-(∫ p in M₀ᶜ, (hopfGen0 μ a b F₀ p - hopfQ μ a b p) ∂ν)| +
                |σ ^ 2 * (∫ p in M₀ᶜ,
                  (hopfGen0 μ a b F₂ p + hopfGen2 F₀ p - (a ^ 2 + b ^ 2) / (2 * μ * a)) ∂ν)| :=
              abs_sub _ _
            _ = _ := by
                rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg σ)]
        have h2 : |σ ^ 4 * (∫ p, hopfGen2 F₂ p ∂ν)| = σ ^ 4 * |∫ p, hopfGen2 F₂ p ∂ν| := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hσ.le 4)]
        linarith
    _ ≤ K₁ * c₁ * Real.exp (-c₂ / σ ^ 2) + σ ^ 2 * (K₂ * c₁ * Real.exp (-c₂ / σ ^ 2)) +
          σ ^ 4 * K₃ := by
        exact add_le_add (add_le_add hbd_rem1 (mul_le_mul_of_nonneg_left hbd_rem2 (sq_nonneg σ)))
          (mul_le_mul_of_nonneg_left hbd_rem3 (pow_nonneg hσ.le 4))
    _ ≤ K₁ * c₁ * ((4 / (c₂ ^ 2 * Real.exp 2)) * σ ^ 4) +
          σ ^ 2 * (K₂ * c₁ * ((1 / (c₂ * Real.exp 1)) * σ ^ 2)) + σ ^ 4 * K₃ := by
        have ht1 := mul_le_mul_of_nonneg_left hexp4 (mul_nonneg hK₁_nn hc₁_pos.le)
        have ht2 := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hK₂_nn hc₁_pos.le)) (sq_nonneg σ)
        linarith
    _ = K * σ ^ 4 := by dsimp only [K]; ring

/-- Reflection-symmetric order-`σ⁴` small-noise asymptotic expansion for `hopfLyapunov`
when `μ > 0`: uniform across `|b| ≤ k` and `0 < σ ≤ σ₀`. -/
theorem exists_K_abs_hopfLyapunov_add_le_mul_pow_four_abs {μ a σ₀ k : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hσ₀ : 0 < σ₀) (hk : 0 < k) :
    ∃ K > 0, ∀ b σ : ℝ, |b| ≤ k → 0 < σ → σ ≤ σ₀ →
      |hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a)| ≤ K * σ ^ 4 := by
  obtain ⟨K, hK_pos, hK⟩ := exists_K_abs_hopfLyapunov_add_le_mul_pow_four hμ ha hσ₀ hk
  refine ⟨K, hK_pos, fun b σ hb hσ hσσ₀ ↦ ?_⟩
  rcases le_total 0 b with hb_nn | hb_np
  · exact hK b σ hb_nn ((abs_of_nonneg hb_nn).symm ▸ hb) hσ hσσ₀
  · rw [← hopfLyapunov_neg_b hσ (Or.inl ha), show b ^ 2 = (-b) ^ 2 by ring]
    exact hK (-b) σ (neg_nonneg.mpr hb_np) ((abs_of_nonpos hb_np).symm ▸ hb) hσ hσσ₀

/-- Small-noise ratio limit `hopfLyapunov μ a b σ / σ² → -(a² + b²) / (2 μ a)` as `σ → 0⁺` for
`0 < μ` and `0 < a`. -/
theorem tendsto_hopfLyapunov_div_sigma_sq_nhdsGT_zero {μ a : ℝ} (b : ℝ)
    (hμ : 0 < μ) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ hopfLyapunov μ a b σ / σ ^ 2) (𝓝[>] 0)
      (𝓝 (-((a ^ 2 + b ^ 2) / (2 * μ * a)))) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_K_abs_hopfLyapunov_add_le_mul_pow_four_abs
    hμ ha zero_lt_one (lt_max_of_lt_right zero_lt_one : 0 < max |b| 1)
  have hb_le : |b| ≤ max |b| 1 := le_max_left _ _
  have hbound : Tendsto (fun σ : ℝ ↦ K * σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun σ : ℝ ↦ K * σ ^ 2) (𝓝 0) (𝓝 (K * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using
      h0.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hbound ε hε
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun σ (hσ : 0 < σ) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hσ] at hdist
  have hσ1 : σ ≤ 1 := (lt_of_lt_of_le hdist (min_le_right _ _)).le
  have hσδ : dist σ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hK_bd := hK b σ hb_le hσ hσ1
  have hpow : K * σ ^ 2 < ε := by
    have h := hδ hσ hσδ
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  rw [Real.dist_eq, show hopfLyapunov μ a b σ / σ ^ 2 - -((a ^ 2 + b ^ 2) / (2 * μ * a)) =
      (hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a)) / σ ^ 2 by
      field_simp [hσ.ne', hμ.ne', ha.ne']; ring,
    abs_div, abs_of_pos (sq_pos_of_pos hσ), div_lt_iff₀ (sq_pos_of_pos hσ)]
  calc |hopfLyapunov μ a b σ + (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a)|
    _ ≤ K * σ ^ 4 := hK_bd
    _ = (K * σ ^ 2) * σ ^ 2 := by ring
    _ < ε * σ ^ 2 := mul_lt_mul_of_pos_right hpow (sq_pos_of_pos hσ)

/-- Small-noise limit `hopfLyapunov μ a b σ → 0` as `σ → 0⁺` for `0 < μ`, `0 < a`, and arbitrary
`b : ℝ`. -/
theorem tendsto_hopfLyapunov_nhdsGT_zero {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ hopfLyapunov μ a b σ) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      h0.mono_left nhdsWithin_le_nhds
  have hprod := (tendsto_hopfLyapunov_div_sigma_sq_nhdsGT_zero b hμ ha).mul hsq
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact div_mul_cancel₀ _ (sq_pos_of_pos hσ).ne'

/-- Small-noise limit at zero shear `hopfLyapunov μ a 0 σ → 0` as `σ → 0⁺` (`0 < μ`, `0 < a`). -/
theorem tendsto_hopfLyapunov_zero_b_nhdsGT_zero {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    Tendsto (fun σ : ℝ ↦ hopfLyapunov μ a 0 σ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_hopfLyapunov_nhdsGT_zero 0 hμ ha

/-! ### Part 3: `[DNR]` comparison remark and Remark `\ref{rem norm}` erratum counterexample -/

/-- Comparison with DeVille–Namachchivaya–Rapti (`[DNR, Prop 4.1(2)]`): when `0 < μ` and `0 < a`,
the true `O(σ²)` coefficient `-(a² + b²) / (2 μ a)` equals `-3 a / (4 μ)` if and only if
`2 b² = a²`; whenever `2 b² ≠ a²`, `hopfLyapunov μ a b σ` separates from `-3 a σ² / (4 μ)` at
exact order `σ²`. -/
theorem exists_sigma0_abs_hopfLyapunov_sub_dnr_ge {μ a : ℝ} (b : ℝ) (hμ : 0 < μ) (ha : 0 < a)
    (hneq : 2 * b ^ 2 ≠ a ^ 2) :
    ∃ c > 0, ∃ σ₀ > 0, ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
      c * σ ^ 2 ≤ |hopfLyapunov μ a b σ - (-(3 * a * σ ^ 2 / (4 * μ)))| := by
  let Δ : ℝ := (a ^ 2 - 2 * b ^ 2) / (4 * μ * a)
  have hΔ_ne : Δ ≠ 0 := by
    dsimp only [Δ]; exact div_ne_zero (sub_ne_zero.mpr hneq.symm) (by positivity)
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr hΔ_ne
  have hlim : Tendsto (fun σ : ℝ ↦ (hopfLyapunov μ a b σ + 3 * a * σ ^ 2 / (4 * μ)) / σ ^ 2)
      (𝓝[>] 0) (𝓝 Δ) := by
    have h1 := (tendsto_hopfLyapunov_div_sigma_sq_nhdsGT_zero b hμ ha).add_const (3 * a / (4 * μ))
    have heq : -((a ^ 2 + b ^ 2) / (2 * μ * a)) + 3 * a / (4 * μ) = Δ := by
      dsimp only [Δ]; field_simp [hμ.ne', ha.ne']; ring
    rw [heq] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    field_simp [hσ.ne']
  have hev := (hlim.abs).eventually (lt_mem_nhds (half_lt_self hΔ_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨|Δ| / 2, half_pos hΔ_pos, δ / 2, half_pos hδ_pos, fun σ hσ hσσ₀ ↦ ?_⟩
  have hmem : σ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hσ.le]; linarith, hσ⟩
  have hgt : |Δ| / 2 < |(hopfLyapunov μ a b σ + 3 * a * σ ^ 2 / (4 * μ)) / σ ^ 2| := hδ hmem
  rw [abs_div (hopfLyapunov μ a b σ + 3 * a * σ ^ 2 / (4 * μ)) (σ ^ 2),
    abs_of_pos (sq_pos_of_pos hσ), lt_div_iff₀ (sq_pos_of_pos hσ)] at hgt
  rw [sub_neg_eq_add]
  exact hgt.le

/-- Denominator-sign non-normalization counterexample: writing
`e^{-α²/(2 a σ²)}` instead of `e^{+α²/(2 a σ²)}` in the denominator of `K_{a, α, σ}` gives a
prefactor whose product with `∫ cartesianUnnorm a α σ` equals `e^{α²/(a σ²)} ≠ 1` whenever
`α ≠ 0` (and in particular `e ≠ 1` at `a = α = σ = 1`). -/
theorem delrNormTypo_mul_integral_cartesianUnnorm_ne_one {a α σ : ℝ}
    (ha : 0 < a) (hα : α ≠ 0) (hσ : 0 < σ) :
    let delrTypoNormFactor : ℝ :=
      Real.sqrt (2 * a) /
        (σ * Real.pi ^ ((3 : ℝ) / 2) * Real.exp (-(α ^ 2 / (2 * a * σ ^ 2))) *
          TauCeti.Real.erfc (-α / Real.sqrt (2 * a * σ ^ 2)))
    delrTypoNormFactor * (∫ p : ℝ × ℝ, cartesianUnnorm a α σ p) =
      Real.exp (α ^ 2 / (a * σ ^ 2)) ∧
    delrTypoNormFactor * (∫ p : ℝ × ℝ, cartesianUnnorm a α σ p) ≠ 1 := by
  intro delrTypoNormFactor
  have htrue := cartesianNormFactor_mul_integral_cartesianUnnorm α ha hσ
  have h2a_ne : Real.sqrt (2 * a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi_ne : Real.pi ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hexp_neg_ne : Real.exp (-(α ^ 2 / (2 * a * σ ^ 2))) ≠ 0 := (Real.exp_pos _).ne'
  have hratio : delrTypoNormFactor =
      cartesianNormFactor a α σ * Real.exp (α ^ 2 / (a * σ ^ 2)) := by
    have hexp_eq : Real.exp (α ^ 2 / (2 * a * σ ^ 2)) =
        Real.exp (α ^ 2 / (a * σ ^ 2)) * Real.exp (-(α ^ 2 / (2 * a * σ ^ 2))) := by
      rw [← Real.exp_add]; congr 1; field_simp [ha.ne', hσ.ne']; ring
    rw [cartesianNormFactor_def, hexp_eq]
    dsimp only [delrTypoNormFactor]
    rw [neg_div]
    have herfc_ne' : TauCeti.Real.erfc (-(α / Real.sqrt (2 * a * σ ^ 2))) ≠ 0 := by
      rw [← neg_div]; exact (TauCeti.Real.erfc_pos _).ne'
    field_simp [h2a_ne, hσ.ne', hpi_ne, hexp_neg_ne, herfc_ne']
  have heq : delrTypoNormFactor * (∫ p : ℝ × ℝ, cartesianUnnorm a α σ p) =
      Real.exp (α ^ 2 / (a * σ ^ 2)) := by
    rw [hratio, mul_assoc, mul_comm (Real.exp (α ^ 2 / (a * σ ^ 2))), ← mul_assoc, htrue, one_mul]
  refine ⟨heq, ?_⟩
  rw [heq, ne_eq, Real.exp_eq_one_iff]
  exact div_ne_zero (sq_pos_of_ne_zero hα).ne' (by positivity)

end Papers.arxiv_2312_03962

end
