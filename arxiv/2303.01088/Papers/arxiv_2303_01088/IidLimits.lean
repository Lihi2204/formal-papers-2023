module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01088.Defs
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# I.I.D. Gaussian Order Statistics Limits and Shared Window Helpers

Formalizes Lemma 3.2 (joint and marginal Gumbel limits for the first crossing point and last exit
time of i.i.d. Gaussian order statistics), finite-window non-exceedance events, equicorrelated
Gaussian array/sequence constructions, and shared analytical/probabilistic helpers for Ning and
Tan, *"The asymptotic relation between the first crossing point and the last exit time of Gaussian
order statistics sequences"* (`arXiv:2303.01088v1`). All results use standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Shared Analytical and Probabilistic Helpers -/

/-- A finite product of numbers in `[0, 1]` is at most `1`. -/
theorem prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_le_prod₀ h0 h1).trans_eq Finset.prod_const_one

private theorem neg_log_one_sub_ge {p : ℝ} (hp : p < 1) : p ≤ -Real.log (1 - p) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h2 := Real.log_le_log (sub_pos.mpr hp) h1
  rw [Real.log_exp] at h2; linarith

private theorem neg_log_one_sub_le {p : ℝ} (hp : p < 1) : -Real.log (1 - p) ≤ p / (1 - p) := by
  have h1 : 0 < 1 - p := sub_pos.mpr hp
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1); rw [Real.log_inv] at h2
  have : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [h1.ne']; ring
  linarith

/-- Expresses `∏ i ∈ s, (1 - p i)` as `exp (-∑ i ∈ s, (-log (1 - p i)))` when `p i < 1`. -/
theorem prod_one_sub_eq_exp_neg_sum {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i < 1) :
    ∏ i ∈ s, (1 - p i) = Real.exp (-∑ i ∈ s, (-Real.log (1 - p i))) := by
  rw [show -∑ i ∈ s, (-Real.log (1 - p i)) = ∑ i ∈ s, Real.log (1 - p i) by
    simp [Finset.sum_neg_distrib], Real.exp_sum]
  exact Finset.prod_congr rfl fun i hi ↦ (Real.exp_log (sub_pos.mpr (hp i hi))).symm

/-- Poisson-type limit for products `∏ i ∈ S β, (1 - p β i)` with uniformly negligible factors
and convergent sum `∑ i ∈ S β, p β i → L`. -/
theorem tendsto_finset_prod_one_sub {α ι : Type*} {l : Filter α}
    {S : α → Finset ι} {p : α → ι → ℝ} {ε : α → ℝ} {L : ℝ} (hε0 : Tendsto ε l (𝓝 0))
    (hp_bdd : ∀ᶠ β in l, ∀ i ∈ S β, 0 ≤ p β i ∧ p β i ≤ ε β)
    (hsum : Tendsto (fun β ↦ ∑ i ∈ S β, p β i) l (𝓝 L)) :
    Tendsto (fun β ↦ ∏ i ∈ S β, (1 - p β i)) l (𝓝 (Real.exp (-L))) := by
  have hε1 := hε0.eventually (Iio_mem_nhds zero_lt_one)
  have hlog : Tendsto (fun β ↦ ∑ i ∈ S β, (-Real.log (1 - p β i))) l (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum
      (by simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).inv₀ (by norm_num)).mul hsum)
      (by filter_upwards [hp_bdd, hε1] with β hpb hε
          exact Finset.sum_le_sum fun i hi ↦ neg_log_one_sub_ge ((hpb i hi).2.trans_lt hε))
      (by filter_upwards [hp_bdd, hε1] with β hpb hε
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦
            (neg_log_one_sub_le ((hpb i hi).2.trans_lt hε)).trans ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (sub_pos.mpr hε) (by linarith [(hpb i hi).2])) (hpb i hi).1)
  refine ((Real.continuous_exp.tendsto (-L)).comp hlog.neg).congr' ?_
  filter_upwards [hp_bdd, hε1] with β hpb hε
  exact (prod_one_sub_eq_exp_neg_sum (S β) fun i hi ↦ (hpb i hi).2.trans_lt hε).symm

/-- A product `∏ i ∈ S β, (1 - p β i)` with `p β i ≤ 1` and diverging sum converges to `0`. -/
theorem tendsto_finset_prod_one_sub_zero {α ι : Type*} {l : Filter α}
    {S : α → Finset ι} {p : α → ι → ℝ} (hp_bdd : ∀ᶠ β in l, ∀ i ∈ S β, p β i ≤ 1)
    (hsum : Tendsto (fun β ↦ ∑ i ∈ S β, p β i) l atTop) :
    Tendsto (fun β ↦ ∏ i ∈ S β, (1 - p β i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum))
    (hp_bdd.mono fun _ h ↦ Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (h i hi))
    (hp_bdd.mono fun β hpb ↦ by
      simp only [Function.comp_def]; rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hpb i hi)) fun i _ ↦ by
        linarith [Real.add_one_le_exp (-p β i)])

/-- If `(1 - ε) * g ≤ f ≤ (1 + ε) * g` eventually for every `ε > 0` and `g → L ≥ 0`, then
`f → L`. -/
theorem tendsto_sum_of_ratio_sandwiched {α : Type*} {l : Filter α} {f g : α → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hg : Tendsto g l (𝓝 L))
    (hsand : ∀ ε : ℝ, 0 < ε → ∀ᶠ β in l, (1 - ε) * g β ≤ f β ∧ f β ≤ (1 + ε) * g β) :
    Tendsto f l (𝓝 L) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  set ε : ℝ := δ / (2 * (L + 1)); have hε : 0 < ε := by positivity
  filter_upwards [hsand ε hε,
    hg.eventually (Metric.ball_mem_nhds L (show 0 < min (δ / 4) 1 by positivity))] with β hfg hgb
  rw [Real.dist_eq] at hgb ⊢
  have h1 := abs_sub_abs_le_abs_sub (g β) L; rw [abs_of_nonneg hL] at h1
  have hg_abs : |g β| ≤ L + 1 := by linarith [hgb.trans_le (min_le_right _ _)]
  have hdiff : |f β - g β| ≤ ε * |g β| := abs_le.mpr
    ⟨by nlinarith [hfg.1, neg_le_abs (g β), le_abs_self (g β)],
     by nlinarith [hfg.2, neg_le_abs (g β), le_abs_self (g β)]⟩
  have hεg : ε * |g β| ≤ δ / 2 := (mul_le_mul_of_nonneg_left hg_abs hε.le).trans_eq
    (by dsimp only [ε]; field_simp [show (L + 1 : ℝ) ≠ 0 by linarith])
  have htri : |f β - L| ≤ |f β - g β| + |g β - L| := by
    simpa [sub_add_sub_cancel] using abs_add_le (f β - g β) (g β - L)
  linarith [hgb.trans_le (min_le_left _ _)]

private theorem tendsto_log_inv_nhdsGT : Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

/-- Eventually as `β → 0⁺`, `log β⁻¹ = |log β|`. -/
theorem eventually_log_inv_eq_abs_log :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), Real.log β⁻¹ = |Real.log β| := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
  rw [Real.log_inv, abs_of_neg (Real.log_neg hβ.1 hβ.2)]

/-- For `γ > 0`, `normRho γ β` eventually lies in `[0, 1/2)`. -/
theorem normRho_bdd_half {γ : ℝ} (hγ : 0 < γ) :
    ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ normRho γ β ∧ normRho γ β < c :=
  ⟨1 / 2, by norm_num, by
    filter_upwards [eventually_log_inv_eq_abs_log,
      tendsto_log_inv_nhdsGT.eventually_gt_atTop (2 * γ)] with β hL hL2
    rw [normRho_apply, ← hL]
    exact ⟨div_nonneg hγ.le (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩⟩

/-- `normRho γ β * |log β| → γ` as `β → 0⁺`. -/
theorem tendsto_normRho_mul_abs_log (γ : ℝ) :
    Tendsto (fun β ↦ normRho γ β * |Real.log β|) (𝓝[>] 0) (𝓝 γ) :=
  tendsto_const_nhds.congr' (by
    filter_upwards [eventually_log_inv_eq_abs_log, tendsto_log_inv_nhdsGT.eventually_gt_atTop 0]
      with β hL hL0
    rw [normRho_apply, div_mul_cancel₀ _ (by linarith)])

private theorem mills_rpow_eq {r : ℕ} {t : ℝ} (ht : 0 < t) :
    ((Real.sqrt (2 * Real.pi) * t)⁻¹) ^ r = (2 * Real.pi) ^ (-(r : ℝ) / 2) * t ^ (-(r : ℝ)) := by
  rw [mul_inv, mul_pow, Real.sqrt_eq_rpow, inv_pow, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
    ← Real.rpow_neg ht.le]; congr 1; congr 1; ring

/-- Prefactor asymptotic along any step function `h β → 0⁺`. -/
theorem tendsto_normA_prefactor {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) {h : ℝ → ℝ}
    (hh : Tendsto h (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun β ↦ (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2) * (r : ℝ)⁻¹ * (h β)⁻¹ *
      (normA d r (h β)) ^ (-((r : ℝ) + 1)) * Real.exp (-(r : ℝ) / 2 * (normA d r (h β)) ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  have h0 := (tendsto_normUWeak_prefactor hr₁ hrd 0).comp hh
  simp only [neg_zero, Real.exp_zero] at h0
  refine h0.congr' ((tendsto_nhdsWithin_iff.mp hh).2.mono fun β (hhp : 0 < h β) ↦ ?_)
  simp only [Function.comp_def, show h β * normUWeak d r (h β) 0 = normA d r (h β) by
    rw [normUWeak_apply, zero_div, add_zero, mul_comm, inv_mul_cancel_right₀ hhp.ne']]

/-- Summability of discrete Gaussian tail weights `(a + k * h)^(-p) * exp(-c * (a + k * h)^2)`. -/
theorem summable_pow_exp_step {h c p a : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hp : 0 ≤ p) (ha : 0 < a) :
    Summable (fun k : ℕ ↦ (a + (k : ℝ) * h) ^ (-p) * Real.exp (-c * (a + (k : ℝ) * h) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ mul_le_mul ?_ ?_
    (Real.exp_nonneg _) (Real.rpow_nonneg ha.le _)) (Summable.mul_left (a ^ (-p))
    (summable_geometric_of_lt_one (r := Real.exp (-(c * h ^ 2))) (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))))
  · rw [Real.rpow_neg (by positivity), Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha p)
      (Real.rpow_le_rpow ha.le (le_add_of_nonneg_right (by positivity)) hp)
  · rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k; · simp
      nlinarith [show (1 : ℝ) ≤ (k + 1 : ℕ) by exact_mod_cast Nat.succ_pos k]
    have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ c * h ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left
      (show ((k : ℝ) * h) ^ 2 ≤ (a + (k : ℝ) * h) ^ 2 by
        nlinarith [mul_nonneg (Nat.cast_nonneg k) hh.le]) hc.le
    nlinarith

/-- Summability of exceedance probabilities along linear boundaries for `orderStatSeq`. -/
theorem summable_orderStatSeq_tail {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β : ℝ} (hβ : 0 < β) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (s : ℕ → ℤ) :
    Summable fun k : ℕ ↦
      P.real {ω | β * ((k₀ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd X (s k) ω} := by
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    ((summable_pow_exp_step hβ (c := 1 / 2) (p := 0) (a := β * (k₀ : ℝ)) (by norm_num) le_rfl
      (mul_pos hβ (Nat.cast_pos.mpr (by omega)))).mul_left (Nat.choose d r : ℝ))
  have harg : β * ((k₀ + k : ℕ) : ℝ) = β * (k₀ : ℝ) + (k : ℝ) * β := by push_cast; ring
  have hq := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := β * (k₀ : ℝ) + (k : ℝ) * β)
    (by positivity)
  rw [show -((β * (k₀ : ℝ) + (k : ℝ) * β) ^ 2) / 2 =
    -(1 / 2) * (β * (k₀ : ℝ) + (k : ℝ) * β) ^ 2 by ring] at hq
  refine (measureReal_orderStatSeq_gt_le_choose_mul hX hr₁ hrd (s k) _).trans
    (mul_le_mul_of_nonneg_left (((pow_le_pow_of_le_one (gaussianQ_nonneg _)
      (gaussianQ_lt_one _).le hr₁).trans_eq (pow_one _)).trans ?_) (Nat.cast_nonneg _))
  rw [harg, neg_zero, Real.rpow_zero, one_mul]
  linarith [hq, Real.exp_nonneg (-(1 / 2) * (β * (k₀ : ℝ) + (k : ℝ) * β) ^ 2)]

/-- Exact asymptotic for truncated discrete Gaussian tail sums with variable step `h β → 0⁺`:
if `t₀ β → +∞`, `h β * t₀ β → 0`, and `N β * h β ≥ δ > 0` eventually, then the truncated sum
over `Finset.range (N β)` divided by `(2 * c * h β)⁻¹ * (t₀ β)^(-(p + 1)) * exp(-c * (t₀ β)^2)`
converges to `1`. -/
theorem tendsto_range_sum_pow_exp_div {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    {h t₀ : ℝ → ℝ} {N : ℝ → ℕ} (hh_nhds : Tendsto h (𝓝[>] 0) (𝓝[>] 0))
    (ht₀ : Tendsto t₀ (𝓝[>] 0) atTop)
    (hht₀ : Tendsto (fun β : ℝ ↦ h β * t₀ β) (𝓝[>] 0) (𝓝 0))
    (hN : ∃ δ > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ), δ ≤ (N β : ℝ) * h β) :
    Tendsto (fun β : ℝ ↦
        (∑ k ∈ Finset.range (N β),
            (t₀ β + (k : ℝ) * h β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * h β) ^ 2)) /
          ((2 * c * h β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
  rcases hN with ⟨δ, hδ, hδN⟩
  have hh_pos : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < h β := (tendsto_nhdsWithin_iff.mp hh_nhds).2
  have hh_zero : Tendsto h (𝓝[>] 0) (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hh_nhds
  let lo : ℝ → ℝ := fun β ↦ (1 - Real.exp (-c * (δ * t₀ β + δ ^ 2 / 4))) /
    ((1 + δ / t₀ β) ^ (p + 1) * (1 + h β / (2 * t₀ β)))
  have hlo_lim : Tendsto lo (𝓝[>] 0) (𝓝 1) := by
    have hnum : Tendsto (fun β ↦ 1 - Real.exp (-c * (δ * t₀ β + δ ^ 2 / 4))) (𝓝[>] 0) (𝓝 1) := by
      have hpos : Tendsto (fun β ↦ c * (δ * t₀ β + δ ^ 2 / 4)) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop hc
          ((Tendsto.const_mul_atTop hδ ht₀).atTop_add tendsto_const_nhds)
      have hneg : Tendsto (fun β ↦ -c * (δ * t₀ β + δ ^ 2 / 4)) (𝓝[>] 0) atBot :=
        (tendsto_neg_atTop_atBot.comp hpos).congr fun β ↦ by simp only [Function.comp_def]; ring
      simpa only [Function.comp_def, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hneg)
    have hden1 : Tendsto (fun β ↦ (1 + δ / t₀ β) ^ (p + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hb : Tendsto (fun β ↦ 1 + δ / t₀ β) (𝓝[>] 0) (𝓝 1) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := δ)).div_atTop ht₀)
      simpa only [Real.one_rpow] using hb.rpow_const (p := p + 1) (Or.inl one_ne_zero)
    have hden2 : Tendsto (fun β ↦ 1 + h β / (2 * t₀ β)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hh_zero.div_atTop (Tendsto.const_mul_atTop two_pos ht₀))
    have hden : Tendsto (fun β ↦ (1 + δ / t₀ β) ^ (p + 1) * (1 + h β / (2 * t₀ β)))
        (𝓝[>] 0) (𝓝 1) := by simpa only [one_mul] using hden1.mul hden2
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have hhi_lim : Tendsto (fun β : ℝ ↦ 1 + 2 * c * (h β * t₀ β)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := 2 * c)).mul hht₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hh_pos, ht₀.eventually_gt_atTop 0, hδN,
      hh_zero.eventually (Iio_mem_nhds (half_pos hδ))] with β (hh : 0 < h β) ht hδβ hh_half
    have hden_pos : 0 < (2 * c * h β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    set M : ℕ := ⌊δ / h β⌋₊
    have hMN : M ≤ N β := Nat.floor_le_of_le ((div_le_iff₀ hh).mpr hδβ)
    have hMh_le : (M : ℝ) * h β ≤ δ :=
      (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hδ.le hh.le)) hh.le).trans_eq
        (div_mul_cancel₀ δ hh.ne')
    have hMh_ge : δ / 2 ≤ (M : ℝ) * h β := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (δ / h β)) hh
      rw [div_mul_cancel₀ δ hh.ne', add_mul, one_mul] at h1
      linarith [Set.mem_Iio.mp hh_half]
    let x : ℕ → ℝ := fun k ↦ t₀ β + (k : ℝ) * h β
    let Cfac : ℝ := 2 * c * h β * (t₀ β + δ) ^ (p + 1) * (1 + h β / (2 * t₀ β))
    have hstep : ∀ k ∈ Finset.range M,
        Real.exp (-c * (x k) ^ 2) - Real.exp (-c * (x (k + 1)) ^ 2) ≤
          Cfac * ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) := fun k hk ↦ by
      have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
      have hx_ge : t₀ β ≤ x k := le_add_of_nonneg_right (by positivity)
      have hx_pos : 0 < x k := ht.trans_le hx_ge
      have hx_le : x k ≤ t₀ β + δ := by
        dsimp only [x]; linarith [mul_le_mul_of_nonneg_right hkM hh.le]
      let u : ℝ := c * (2 * x k * h β + (h β) ^ 2)
      have hexp_diff : Real.exp (-c * (x k) ^ 2) - Real.exp (-c * (x (k + 1)) ^ 2) =
          Real.exp (-c * (x k) ^ 2) * (1 - Real.exp (-u)) := by
        have hsq : -c * (x (k + 1)) ^ 2 = -c * (x k) ^ 2 + (-u) := by
          dsimp only [x, u]; push_cast; ring
        rw [hsq, Real.exp_add]; ring
      have h1sub : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hu_eq : u = 2 * c * h β * x k * (1 + h β / (2 * x k)) := by
        dsimp only [u]; field_simp [hx_pos.ne']
      have hrat : 1 + h β / (2 * x k) ≤ 1 + h β / (2 * t₀ β) := by
        gcongr
      have hx_pow : x k = (x k) ^ (p + 1) * (x k) ^ (-p) := by
        rw [← Real.rpow_add hx_pos, show p + 1 + -p = (1 : ℝ) by ring, Real.rpow_one]
      have hx_pow_le : (x k) ^ (p + 1) ≤ (t₀ β + δ) ^ (p + 1) :=
        Real.rpow_le_rpow hx_pos.le hx_le (by linarith)
      have hu_le : u ≤ Cfac * (x k) ^ (-p) := by
        calc u = 2 * c * h β * ((x k) ^ (p + 1) * (x k) ^ (-p)) * (1 + h β / (2 * x k)) := by
              rw [hu_eq, ← hx_pow]
          _ ≤ 2 * c * h β * ((t₀ β + δ) ^ (p + 1) * (x k) ^ (-p)) * (1 + h β / (2 * t₀ β)) := by
              gcongr
          _ = Cfac * (x k) ^ (-p) := by dsimp only [Cfac]; ring
      rw [hexp_diff]
      calc Real.exp (-c * (x k) ^ 2) * (1 - Real.exp (-u))
          ≤ Real.exp (-c * (x k) ^ 2) * u := mul_le_mul_of_nonneg_left h1sub (Real.exp_nonneg _)
        _ ≤ Real.exp (-c * (x k) ^ 2) * (Cfac * (x k) ^ (-p)) :=
            mul_le_mul_of_nonneg_left hu_le (Real.exp_nonneg _)
        _ = Cfac * ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) := by ring
    have htele := Finset.sum_range_sub' (fun k ↦ Real.exp (-c * (x k) ^ 2)) M
    have hsum_M : Real.exp (-c * (t₀ β) ^ 2) - Real.exp (-c * (t₀ β + δ / 2) ^ 2) ≤
        Cfac * ∑ k ∈ Finset.range (N β), ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) := by
      have hx0 : x 0 = t₀ β := by simp [x]
      have hxM : t₀ β + δ / 2 ≤ x M := by dsimp only [x]; linarith
      have hexpM : Real.exp (-c * (x M) ^ 2) ≤ Real.exp (-c * (t₀ β + δ / 2) ^ 2) := by
        have hsq : (t₀ β + δ / 2) ^ 2 ≤ (x M) ^ 2 := by nlinarith
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hM_le_N : ∑ k ∈ Finset.range M, ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) ≤
          ∑ k ∈ Finset.range (N β), ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ by
          dsimp only [x]; positivity
      calc Real.exp (-c * (t₀ β) ^ 2) - Real.exp (-c * (t₀ β + δ / 2) ^ 2)
          ≤ Real.exp (-c * (x 0) ^ 2) - Real.exp (-c * (x M) ^ 2) := by rw [hx0]; linarith
        _ = ∑ k ∈ Finset.range M, (Real.exp (-c * (x k) ^ 2) - Real.exp (-c * (x (k + 1)) ^ 2)) :=
            htele.symm
        _ ≤ ∑ k ∈ Finset.range M, Cfac * ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) :=
            Finset.sum_le_sum hstep
        _ = Cfac * ∑ k ∈ Finset.range M, ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Cfac * ∑ k ∈ Finset.range (N β), ((x k) ^ (-p) * Real.exp (-c * (x k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hM_le_N (by dsimp only [Cfac]; positivity)
    have hCfac_pos : 0 < Cfac := by dsimp only [Cfac]; positivity
    have hdiv := (div_le_iff₀' hCfac_pos).mpr hsum_M
    refine le_trans ?_ hdiv
    have hexp_fac : (1 - Real.exp (-c * (δ * t₀ β + δ ^ 2 / 4))) * Real.exp (-c * (t₀ β) ^ 2) =
        Real.exp (-c * (t₀ β) ^ 2) - Real.exp (-c * (t₀ β + δ / 2) ^ 2) := by
      rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
    have hpow_fac : (1 + δ / t₀ β) ^ (p + 1) = (t₀ β + δ) ^ (p + 1) * (t₀ β) ^ (-(p + 1)) := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht.le]
      congr 1; field_simp [ht.ne']
    have hne1 : (t₀ β + δ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hne2 : (t₀ β) ^ (-(p + 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hne3 : (1 + h β / (2 * t₀ β)) ≠ 0 := by positivity
    dsimp only [lo, Cfac]
    rw [hpow_fac, div_mul_eq_mul_div, show (1 - Real.exp (-c * (δ * t₀ β + δ ^ 2 / 4))) *
        ((2 * c * h β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2)) =
        (2 * c * h β)⁻¹ * (t₀ β) ^ (-(p + 1)) *
          ((1 - Real.exp (-c * (δ * t₀ β + δ ^ 2 / 4))) * Real.exp (-c * (t₀ β) ^ 2)) by ring,
      hexp_fac]
    apply le_of_eq; field_simp [hc.ne', hh.ne', hne1, hne2, hne3]
  · filter_upwards [hh_pos, ht₀.eventually_gt_atTop 0] with β (hh : 0 < h β) ht
    have hden_pos : 0 < (2 * c * h β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2) := by
      positivity
    rw [div_le_iff₀ hden_pos]
    have hle_tsum : ∑ k ∈ Finset.range (N β),
          (t₀ β + (k : ℝ) * h β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * h β) ^ 2) ≤
        ∑' k : ℕ, (t₀ β + (k : ℝ) * h β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * h β) ^ 2) :=
      (summable_pow_exp_step hh hc hp ht).sum_le_tsum (Finset.range (N β)) fun _ _ ↦ by positivity
    have hup := tsum_pow_exp_neg_sq_le (u := t₀ β / h β) hh hc hp (div_pos ht hh)
    have hrew : (fun k : ℕ ↦ ((t₀ β / h β + (k : ℝ)) * h β) ^ (-p) *
          Real.exp (-c * ((t₀ β / h β + (k : ℝ)) * h β) ^ 2)) =
        fun k : ℕ ↦ (t₀ β + (k : ℝ) * h β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * h β) ^ 2) := by
      ext k; rw [add_mul, div_mul_cancel₀ _ hh.ne']
    rw [hrew, div_mul_cancel₀ _ hh.ne'] at hup
    refine (hle_tsum.trans hup).trans_eq ?_
    have hpow : (t₀ β) ^ (-p) = (t₀ β) ^ (-(p + 1)) * t₀ β := by
      rw [← Real.rpow_add_one ht.ne']; congr 1; ring
    rw [hpow]; field_simp [hc.ne', hh.ne', ht.ne']; ring

/-- Disintegration of `P.real {(f ω, g ω) ∈ S}` for independent `f` and `g`. -/
theorem probReal_preimage_prod_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} {g : Ω → β} (hf : Measurable f)
    (hg : Measurable g) (hfg : IndepFun f g P) {S : Set (α × β)} (hS : MeasurableSet S) :
    P.real {ω | (f ω, g ω) ∈ S} = ∫ z, P.real {ω | (f ω, z) ∈ S} ∂(P.map g) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg
  have hslice : ∀ z : β, (P.map f) ((fun x ↦ (x, z)) ⁻¹' S) = P {ω | (f ω, z) ∈ S} := fun z ↦
    Measure.map_apply hf (hS.preimage (measurable_id.prodMk measurable_const))
  have hP : P {ω | (f ω, g ω) ∈ S} = ∫⁻ z, P {ω | (f ω, z) ∈ S} ∂(P.map g) := by
    change P ((fun ω ↦ (f ω, g ω)) ⁻¹' S) = _
    rw [← Measure.map_apply (hf.prodMk hg) hS, hmap, Measure.prod_apply_symm hS]
    exact lintegral_congr hslice
  have hmeas : Measurable (fun z : β ↦ P {ω | (f ω, z) ∈ S}) := by
    simpa only [hslice] using measurable_measure_prodMk_right (μ := P.map f) hS
  rw [measureReal_def, hP, ← integral_toReal hmeas.aemeasurable
    (Eventually.of_forall fun _ ↦ measure_lt_top P _)]; rfl

/-- Countable subadditivity for real-valued probability `P.real`. -/
theorem probReal_iUnion_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω} (hs : Summable fun k ↦ P.real (A k)) :
    P.real (⋃ k, A k) ≤ ∑' k, P.real (A k) := by
  have hsum : (∑' k, P (A k)) = ENNReal.ofReal (∑' k, P.real (A k)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P (A k))).symm
  rw [measureReal_def]
  exact (ENNReal.toReal_mono (by rw [hsum]; exact ENNReal.ofReal_ne_top)
    (measure_iUnion_le A)).trans_eq
    (by rw [hsum, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)])

/-! ### 2. Lemma 3.2: Joint and Marginal Limits for I.I.D. Order Statistics -/

private theorem orderStatSeq_gt_prob_pos {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) (i : ℤ) (t : ℝ) :
    0 < P.real {ω | t < orderStatSeq hr₁ hrd X i ω} := by
  rw [measureReal_orderStatSeq_gt_eq hX hr₁ hrd i t]
  exact Finset.sum_pos (fun k hk ↦ mul_pos (mul_pos
    (Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hk).2)) (pow_pos (gaussianQ_pos t) k))
    (pow_pos (sub_pos.mpr (gaussianQ_lt_one t)) (d - k))) ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hrd⟩⟩

private theorem orderStatSeq_gt_prob_lt_one {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) (i : ℤ) (t : ℝ) :
    P.real {ω | t < orderStatSeq hr₁ hrd X i ω} < 1 := by
  rw [measureReal_orderStatSeq_gt_eq hX hr₁ hrd i t]
  let f : ℕ → ℝ := fun k ↦ (Nat.choose d k : ℝ) * (gaussianQ t) ^ k * (1 - gaussianQ t) ^ (d - k)
  have hbinom : ∑ k ∈ Finset.range (d + 1), f k = 1 := by
    have := add_pow (gaussianQ t) (1 - gaussianQ t) d; simp only [add_sub_cancel, one_pow] at this
    exact (Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring).trans this.symm
  have hle : ∑ k ∈ Finset.Icc r d, f k ≤ ∑ k ∈ (Finset.range (d + 1)).erase 0, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_erase.mpr
      ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
       Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)⟩) fun k _ _ ↦ by
      dsimp only [f]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (gaussianQ_nonneg t) k))
        (pow_nonneg (sub_nonneg.mpr (gaussianQ_lt_one t).le) (d - k))
  have hsplit := Finset.add_sum_erase (Finset.range (d + 1)) f
    (Finset.mem_range.mpr (Nat.succ_pos d))
  have h0_pos : 0 < f 0 := by simpa [f] using pow_pos (sub_pos.mpr (gaussianQ_lt_one t)) d
  linarith

private theorem firstCrossing_ge_eq_iInter {Ω : Type*} {β u : ℝ} (hu : 0 < u) (Y : ℤ → Ω → ℝ) :
    {ω | -(u : EReal) ≤ firstCrossing β Y ω} =
      ⋂ k : ℕ, {ω | Y (-((⌊u⌋₊ + 1 + k : ℕ) : ℤ)) ω ≤ β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ)} := by
  ext ω; simp only [Set.mem_ofPred_eq, firstCrossing_ge_iff, Set.mem_iInter]
  refine ⟨fun h k ↦ ?_, fun h i hi ↦ ?_⟩
  · have h1 := h (-((⌊u⌋₊ + 1 + k : ℕ) : ℤ)) (by push_cast; linarith [Nat.lt_floor_add_one u])
    rwa [show -β * ((-((⌊u⌋₊ + 1 + k : ℕ) : ℤ) : ℤ) : ℝ) = β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ) by
      push_cast; ring] at h1
  · have hi_neg : i < 0 := by exact_mod_cast lt_of_lt_of_le hi (neg_nonpos.mpr hu.le)
    have hi_eq : -(i.natAbs : ℤ) = i := by omega
    have hcast : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
    have h1 := h (i.natAbs - (⌊u⌋₊ + 1))
    rw [Nat.add_sub_of_le (Nat.succ_le_of_lt ((Nat.floor_lt hu.le).mpr (by linarith))), hi_eq] at h1
    rwa [show β * (i.natAbs : ℝ) = -β * (i : ℝ) by rw [← hcast]; ring] at h1

private theorem lastExit_le_eq_iInter {Ω : Type*} {β u : ℝ} (hu : 0 < u) (Y : ℤ → Ω → ℝ) :
    {ω | lastExit β Y ω ≤ (u : EReal)} =
      ⋂ k : ℕ, {ω | Y ((⌊u⌋₊ + 1 + k : ℕ) : ℤ) ω ≤ β * ((⌊u⌋₊ + 1 + k : ℕ) : ℝ)} := by
  ext ω; simp only [Set.mem_ofPred_eq, lastExit_le_iff, Set.mem_iInter]
  exact ⟨fun h k ↦ h (⌊u⌋₊ + 1 + k) (by push_cast; linarith [Nat.lt_floor_add_one u]),
    fun h i hi ↦ by
      have h1 := h (i - (⌊u⌋₊ + 1))
      rwa [Nat.add_sub_of_le (Nat.succ_le_of_lt ((Nat.floor_lt hu.le).mpr hi))] at h1⟩

private theorem tendsto_beta_mul_normUWeak {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun β : ℝ ↦ β * normUWeak d r β x) (𝓝[>] 0) atTop :=
  ((tendsto_normA_atTop hr₁ hrd).atTop_add ((tendsto_const_nhds (x := x)).div_atTop
    (Tendsto.const_mul_atTop (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr₁))
      (tendsto_normA_atTop hr₁ hrd)))).congr' (by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [normUWeak_apply]; field_simp [hβ.ne'])

private theorem iid_finset_orderStatSeq_prod {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) (I : Finset ℤ) (t : ℤ → ℝ) :
    P.real (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i}) =
      ∏ i ∈ I, (1 - P.real {ω | t i < orderStatSeq hr₁ hrd ξ 0 ω}) := by
  have : IsProbabilityMeasure P := hξ.isProb
  have hind := hξ.iIndepFun_of_iid (fun n hn ↦ by simp [Nat.ne_of_gt (by omega : 0 < n)]) I
  have heq : (⋂ i ∈ I, {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i}) =
      ⋂ idx : I, {ω | orderStatSeq hr₁ hrd ξ idx.1 ω ≤ t idx.1} := by ext ω; simp
  have hP := hind.meas_iInter (s := fun idx : I ↦ {ω | orderStatSeq hr₁ hrd ξ idx.1 ω ≤ t idx.1})
    fun idx ↦ ⟨{v : Fin d → ℝ | TauCeti.orderStatistic ⟨d - r, by omega⟩ v ≤ t idx.1},
      measurableSet_le (TauCeti.measurable_orderStatistic _) measurable_const,
      by ext ω; simp [orderStatSeq_def]⟩
  rw [heq, measureReal_def, hP, ENNReal.toReal_prod, Finset.prod_coe_sort (s := I)
    (f := fun i ↦ (P {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i}).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change P.real {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i} = _
  rw [show {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i} = {ω | t i < orderStatSeq hr₁ hrd ξ i ω}ᶜ by
      ext ω; simp, probReal_compl_eq_one_sub (measurableSet_lt measurable_const
      (measurable_orderStatSeq hr₁ hrd (hξ.measurable i))),
    measureReal_orderStatSeq_gt_eq hξ hr₁ hrd i, measureReal_orderStatSeq_gt_eq hξ hr₁ hrd 0]

private theorem tendsto_probReal_iInter_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Set Ω} {S : Set Ω}
    (hFm : ∀ N, MeasurableSet (F N)) (hFa : Antitone F) (hFi : (⋂ N, F N) = S) :
    Tendsto (fun N ↦ P.real (F N)) atTop (𝓝 (P.real S)) := by
  have h1 := tendsto_measure_iInter_atTop (μ := P) (fun N ↦ (hFm N).nullMeasurableSet)
    hFa ⟨0, measure_ne_top P _⟩
  rw [hFi] at h1
  simpa only [Function.comp_def, measureReal_def] using
    (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp h1

private theorem iid_tail_prob_eq_exp_neg_tsum {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
    (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0))
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {β : ℝ} (hβ : 0 < β) (s : ℕ → ℤ) (hs : Function.Injective s)
    (k₀ : ℕ) (hk₀ : 1 ≤ k₀) :
    P.real (⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((k₀ + k : ℕ) : ℝ)}) =
      Real.exp (-∑' k : ℕ, -Real.log
        (1 - P.real {ω | β * ((k₀ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω})) := by
  have : IsProbabilityMeasure P := hξ.isProb
  let F : ℕ → Set Ω := fun N ↦
    ⋂ k ∈ Finset.range N, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((k₀ + k : ℕ) : ℝ)}
  have hP_lim := tendsto_probReal_iInter_antitone (P := P) (F := F)
    (S := ⋂ k : ℕ, {ω | orderStatSeq hr₁ hrd ξ (s k) ω ≤ β * ((k₀ + k : ℕ) : ℝ)})
    (fun N ↦ Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_le (measurable_orderStatSeq hr₁ hrd (hξ.measurable (s k))) measurable_const)
    (fun _ _ hmn ↦ Set.biInter_mono (Finset.range_mono hmn) fun _ _ ↦ Set.Subset.rfl)
    (by ext ω; simp only [Set.mem_iInter, F, Finset.mem_range]
        exact ⟨fun h k ↦ h (k + 1) k (Nat.lt_succ_self k), fun h _ k _ ↦ h k⟩)
  let p : ℕ → ℝ := fun k ↦ P.real {ω | β * ((k₀ + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω}
  have hp_lt1 : ∀ k, p k < 1 := fun k ↦ orderStatSeq_gt_prob_lt_one hξ hr₁ hrd 0 _
  have hFN_eq : ∀ N : ℕ,
      P.real (F N) = Real.exp (-∑ k ∈ Finset.range N, (-Real.log (1 - p k))) := by
    intro N; classical
    let t : ℤ → ℝ := fun z ↦ if h : ∃ k, s k = z then β * ((k₀ + h.choose : ℕ) : ℝ) else 0
    have hts : ∀ k, t (s k) = β * ((k₀ + k : ℕ) : ℝ) := fun k ↦ by
      dsimp only [t]; split_ifs with hex
      · rw [hs hex.choose_spec]
      · exact absurd ⟨k, rfl⟩ hex
    have hF_img : F N = ⋂ i ∈ (Finset.range N).image s, {ω | orderStatSeq hr₁ hrd ξ i ω ≤ t i} := by
      ext ω; simp only [F, Set.mem_iInter, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h _ ⟨k, hk, hsk⟩ ↦ by subst hsk; rw [hts k]; exact h k hk,
        fun h k hk ↦ by have := h (s k) ⟨k, hk, rfl⟩; rwa [hts k] at this⟩
    rw [hF_img, iid_finset_orderStatSeq_prod hξ hr₁ hrd, Finset.prod_image (fun _ _ _ _ h ↦ hs h),
      Finset.prod_congr rfl fun k _ ↦ by rw [hts k],
      prod_one_sub_eq_exp_neg_sum _ fun k _ ↦ hp_lt1 k]
  have hp_summ : Summable p := summable_orderStatSeq_tail hξ hr₁ hrd hβ hk₀ (fun _ ↦ 0)
  have hlog_summ : Summable (fun k : ℕ ↦ -Real.log (1 - p k)) := by
    obtain ⟨K, hK⟩ := (hp_summ.tendsto_atTop_zero.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists_forall_of_atTop
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le
      (fun k ↦ measureReal_nonneg.trans (neg_log_one_sub_ge (hp_lt1 (k + K)))) (fun k ↦ ?_)
      ((hp_summ.comp_injective (add_left_injective K)).mul_left 2)
    have hlt : p (k + K) < 1 / 2 := hK (k + K) (Nat.le_add_left K k)
    have hp0 : 0 ≤ p (k + K) := measureReal_nonneg
    exact (neg_log_one_sub_le (hp_lt1 _)).trans
      ((div_le_iff₀ (by linarith)).mpr (by dsimp only [Function.comp_def]; nlinarith))
  exact tendsto_nhds_unique hP_lim
    (((Real.continuous_exp.tendsto _).comp hlog_summ.hasSum.tendsto_sum_nat.neg).congr
      fun N ↦ (hFN_eq N).symm)

section Lemma32

variable {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ} {ξ : ℤ → Fin d → Ω → ℝ} {P : Measure Ω}
  (hξ : IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0)) (hr₁ : 1 ≤ r) (hrd : r ≤ d)

include hξ hr₁ hrd

private theorem tendsto_iid_tail_sum (x : ℝ) :
    Tendsto (fun β : ℝ ↦ ∑' k : ℕ, -Real.log (1 - P.real {ω |
      β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω}))
      (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hβu := tendsto_beta_mul_normUWeak hr₁ hrd x
  have hβ2u : Tendsto (fun β : ℝ ↦ β * (β * normUWeak d r β x)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun β ↦ β * normA d r β + β * (x / ((r : ℝ) * normA d r β)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_beta_mul_normA_zero hr₁ hrd).add
        (hid.mul ((tendsto_const_nhds (x := x)).div_atTop
          (Tendsto.const_mul_atTop hr_pos (tendsto_normA_atTop hr₁ hrd))))
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    rw [normUWeak_apply]; field_simp [hβ.ne']
  let t₀ : ℝ → ℝ := fun β ↦ β * ((⌊normUWeak d r β x⌋₊ + 1 : ℕ) : ℝ)
  have ht₀_diff : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      β * normUWeak d r β x < t₀ β ∧ t₀ β ≤ β * normUWeak d r β x + β := by
    filter_upwards [self_mem_nhdsWithin, hβu.eventually_gt_atTop 0] with β (hβ : 0 < β) hβu_pos
    have hfl := Nat.floor_le ((mul_pos_iff_of_pos_left hβ).mp hβu_pos).le
    exact ⟨mul_lt_mul_of_pos_left (by push_cast; exact Nat.lt_floor_add_one _) hβ,
      by dsimp only [t₀]; push_cast; nlinarith⟩
  have ht₀_top : Tendsto t₀ (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' (𝓝[>] 0) (ht₀_diff.mono fun _ h ↦ h.1.le) hβu
  have hβt₀ : Tendsto (fun β : ℝ ↦ β * t₀ β) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using hβ2u.add (hid.mul hid))
      (by filter_upwards [self_mem_nhdsWithin, ht₀_top.eventually_gt_atTop 0] with β (hβ : 0 < β) ht
          exact mul_nonneg hβ.le ht.le)
      (by filter_upwards [self_mem_nhdsWithin, ht₀_diff] with β (hβ : 0 < β) h; nlinarith [h.2])
  let C : ℝ := (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2)
  let g : ℝ → ℕ → ℝ := fun β k ↦
    C * ((t₀ β + (k : ℝ) * β) ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * (t₀ β + (k : ℝ) * β) ^ 2))
  have hg_lim : Tendsto (fun β : ℝ ↦ ∑' k : ℕ, g β k) (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
    have hpow_ratio : Tendsto (fun β : ℝ ↦
        (t₀ β / (β * normUWeak d r β x)) ^ (-((r : ℝ) + 1))) (𝓝[>] 0) (𝓝 1) := by
      have hrat : Tendsto (fun β : ℝ ↦ t₀ β / (β * normUWeak d r β x)) (𝓝[>] 0) (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [add_zero] using
            (tendsto_const_nhds (x := (1 : ℝ))).add (hid.div_atTop hβu))
          (by filter_upwards [ht₀_diff, hβu.eventually_gt_atTop 0] with β h hp
              exact (one_le_div hp).mpr h.1.le)
          (by filter_upwards [ht₀_diff, hβu.eventually_gt_atTop 0] with β h hp
              rw [div_le_iff₀ hp, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']; exact h.2)
      simpa only [Real.one_rpow] using hrat.rpow_const (p := -((r : ℝ) + 1)) (Or.inl one_ne_zero)
    have hexp_ratio : Tendsto (fun β : ℝ ↦
        Real.exp (-((r : ℝ) / 2) * ((t₀ β) ^ 2 - (β * normUWeak d r β x) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
      have hsq : Tendsto (fun β : ℝ ↦ (t₀ β) ^ 2 - (β * normUWeak d r β x) ^ 2) (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [mul_zero, add_zero] using
            ((tendsto_const_nhds (x := (2 : ℝ))).mul hβ2u).add (hid.mul hid))
          (by filter_upwards [ht₀_diff, hβu.eventually_gt_atTop 0] with β h hp; nlinarith [h.1, hp])
          (by filter_upwards [ht₀_diff, hβu.eventually_gt_atTop 0, self_mem_nhdsWithin]
                with β h hp (hβ : 0 < β); nlinarith [h.1, h.2, hp, hβ])
      have harg : Tendsto (fun β : ℝ ↦ -((r : ℝ) / 2) * ((t₀ β) ^ 2 - (β * normUWeak d r β x) ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_const_nhds (x := -((r : ℝ) / 2))).mul hsq
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg
    have hprod := (((tendsto_tsum_pow_exp_neg_sq_div (p := (r : ℝ)) (c := (r : ℝ) / 2)
      (Nat.cast_nonneg r) (by positivity) ht₀_top hβt₀).mul
      (tendsto_normUWeak_prefactor hr₁ hrd x)).mul hpow_ratio).mul hexp_ratio
    simp only [one_mul, mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht₀_top.eventually_gt_atTop 0,
      hβu.eventually_gt_atTop 0] with β (hβ : 0 < β) ht hp
    rw [show ∑' k : ℕ, g β k = C * ∑' k : ℕ, (t₀ β + (k : ℝ) * β) ^ (-(r : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * (t₀ β + (k : ℝ) * β) ^ 2) from tsum_mul_left,
      Real.div_rpow ht.le hp.le _,
      show (2 * ((r : ℝ) / 2) * β)⁻¹ = (r : ℝ)⁻¹ * β⁻¹ by field_simp [hr_pos.ne', hβ.ne']]
    have hexp_mul : Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2) *
        Real.exp (-((r : ℝ) / 2) * ((t₀ β) ^ 2 - (β * normUWeak d r β x) ^ 2)) =
        Real.exp (-((r : ℝ) / 2) * (t₀ β) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [C]
    rw [show ∀ a b c e f : ℝ, a * (b * c) * e * f = a * (b * (c * f)) * e by intros; ring, hexp_mul]
    field_simp [hr_pos.ne', hβ.ne', (Real.rpow_pos_of_pos hp _).ne',
      (Real.rpow_pos_of_pos ht _).ne', (Real.exp_pos _).ne']
    exact tsum_congr fun _ ↦ by ring_nf
  have hsingle : Tendsto (fun t : ℝ ↦
      (-Real.log (1 - P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω})) /
        (C * (t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2)))) atTop (𝓝 1) := by
    have hprob0 : Tendsto (fun t : ℝ ↦ P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [zero_pow (by omega : r ≠ 0), mul_zero] using
          tendsto_const_nhds.mul (tendsto_gaussianQ_atTop.pow r))
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun t ↦ measureReal_orderStatSeq_gt_le_choose_mul hξ hr₁ hrd 0 t)
    have hlog_div : Tendsto (fun t : ℝ ↦
        (-Real.log (1 - P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω})) /
          P.real {ω | t < orderStatSeq hr₁ hrd ξ 0 ω}) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [sub_zero, inv_one] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hprob0).inv₀ (by norm_num))
        (Eventually.of_forall fun t ↦ (one_le_div (orderStatSeq_gt_prob_pos hξ hr₁ hrd 0 t)).mpr
          (neg_log_one_sub_ge (orderStatSeq_gt_prob_lt_one hξ hr₁ hrd 0 t)))
        (Eventually.of_forall fun t ↦ by
          rw [div_le_iff₀ (orderStatSeq_gt_prob_pos hξ hr₁ hrd 0 t), inv_mul_eq_div]
          exact neg_log_one_sub_le (orderStatSeq_gt_prob_lt_one hξ hr₁ hrd 0 t))
    have hprod := (hlog_div.mul (tendsto_measureReal_orderStatSeq_gt_div hξ hr₁ hrd 0)).mul
      (tendsto_gaussianQ_div_mills_asymp.pow r)
    simp only [one_pow, mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_pow, mul_pow, mills_rpow_eq ht, ← Real.exp_nat_mul]; dsimp only [C]
    rw [show (r : ℝ) * (-(t ^ 2) / 2) = -((r : ℝ) / 2) * t ^ 2 by ring]
    field_simp [(orderStatSeq_gt_prob_pos hξ hr₁ hrd 0 t).ne', hch_pos.ne',
      pow_ne_zero r (gaussianQ_ne_zero t)]
    rw [mul_div_cancel_left₀ _ (orderStatSeq_gt_prob_pos hξ hr₁ hrd 0 t).ne']
  refine tendsto_sum_of_ratio_sandwiched (Real.exp_nonneg _) hg_lim fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsingle ε hε
  filter_upwards [self_mem_nhdsWithin, ht₀_top.eventually_ge_atTop (max M 1)]
    with β (hβ : 0 < β) hMt
  have ht0_pos : 0 < t₀ β := zero_lt_one.trans_le ((le_max_right M 1).trans hMt)
  have hpoint : ∀ k : ℕ, (1 - ε) * g β k ≤ -Real.log (1 - P.real {ω |
        β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω}) ∧
      -Real.log (1 - P.real {ω |
        β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω}) ≤
        (1 + ε) * g β k := fun k ↦ by
    set tk : ℝ := t₀ β + (k : ℝ) * β
    rw [show β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) = tk by
      dsimp only [tk, t₀]; push_cast; ring]
    have hgk_pos : 0 < g β k := by dsimp only [g, C]; positivity
    have hdist := hM tk (by linarith [le_max_left M 1,
      le_add_of_nonneg_right (a := t₀ β) (show 0 ≤ (k : ℝ) * β by positivity)])
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨((lt_div_iff₀ hgk_pos).mp (by dsimp only [g]; linarith [hdist.1])).le,
      ((div_lt_iff₀ hgk_pos).mp (by dsimp only [g]; linarith [hdist.2])).le⟩
  have hg_summ : Summable (g β) :=
    (summable_pow_exp_step hβ (by positivity) (Nat.cast_nonneg r) ht0_pos).mul_left C
  have hf_summ : Summable (fun k : ℕ ↦ -Real.log (1 - P.real {ω |
      β * ((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℝ) < orderStatSeq hr₁ hrd ξ 0 ω})) :=
    Summable.of_nonneg_of_le (fun k ↦ measureReal_nonneg.trans
        (neg_log_one_sub_ge (orderStatSeq_gt_prob_lt_one hξ hr₁ hrd 0 _)))
      (fun k ↦ (hpoint k).2) (hg_summ.mul_left (1 + ε))
  exact ⟨by rw [← tsum_mul_left]
            exact (hg_summ.mul_left _).tsum_le_tsum (fun k ↦ (hpoint k).1) hf_summ,
    by rw [← tsum_mul_left]
       exact hf_summ.tsum_le_tsum (fun k ↦ (hpoint k).2) (hg_summ.mul_left _)⟩

/-- Marginal Gumbel limit for the first crossing point of i.i.d. Gaussian order statistics. -/
theorem lemma_3_2_marginal_firstCrossing (x : ℝ) :
    Tendsto (fun β : ℝ ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
        firstCrossing β (orderStatSeq hr₁ hrd ξ) ω})
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-x)))) := by
  refine ((Real.continuous_exp.tendsto _).comp (tendsto_iid_tail_sum hξ hr₁ hrd x).neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_beta_mul_normUWeak hr₁ hrd x).eventually_gt_atTop 0]
    with β (hβ : 0 < β) hβu
  rw [firstCrossing_ge_eq_iInter ((mul_pos_iff_of_pos_left hβ).mp hβu)]
  exact (iid_tail_prob_eq_exp_neg_tsum hξ hr₁ hrd hβ
    (fun k ↦ -((⌊normUWeak d r β x⌋₊ + 1 + k : ℕ) : ℤ))
    (fun _ _ h ↦ by have := Int.ofNat.inj (neg_injective h); omega) _ (Nat.succ_pos _)).symm

/-- Marginal Gumbel limit for the last exit time of i.i.d. Gaussian order statistics. -/
theorem lemma_3_2_marginal_lastExit (y : ℝ) :
    Tendsto (fun β : ℝ ↦
        P.real {ω | lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (normUWeak d r β y : EReal)})
      (𝓝[>] 0) (𝓝 (Real.exp (-Real.exp (-y)))) := by
  refine ((Real.continuous_exp.tendsto _).comp (tendsto_iid_tail_sum hξ hr₁ hrd y).neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_beta_mul_normUWeak hr₁ hrd y).eventually_gt_atTop 0]
    with β (hβ : 0 < β) hβu
  rw [lastExit_le_eq_iInter ((mul_pos_iff_of_pos_left hβ).mp hβu)]
  exact (iid_tail_prob_eq_exp_neg_tsum hξ hr₁ hrd hβ
    (fun k ↦ ((⌊normUWeak d r β y⌋₊ + 1 + k : ℕ) : ℤ))
    (fun _ _ h ↦ by have := Int.ofNat.inj h; omega) _ (Nat.succ_pos _)).symm

/-- Joint asymptotic independence and Gumbel limit for the first crossing point and last exit
time of i.i.d. Gaussian order statistics. -/
theorem lemma_3_2 (x y : ℝ) :
    Tendsto (fun β : ℝ ↦ P.real {ω | -(normUWeak d r β x : EReal) ≤
          firstCrossing β (orderStatSeq hr₁ hrd ξ) ω ∧
        lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (normUWeak d r β y : EReal)})
      (𝓝[>] 0) (𝓝 (Real.exp (-(Real.exp (-x) + Real.exp (-y))))) := by
  have : IsProbabilityMeasure P := hξ.isProb
  have hprod := (lemma_3_2_marginal_firstCrossing hξ hr₁ hrd x).mul
    (lemma_3_2_marginal_lastExit hξ hr₁ hrd y)
  rw [show Real.exp (-Real.exp (-x)) * Real.exp (-Real.exp (-y)) =
      Real.exp (-(Real.exp (-x) + Real.exp (-y))) by rw [← Real.exp_add]; congr 1; ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (tendsto_beta_mul_normUWeak hr₁ hrd x).eventually_gt_atTop 0,
    (tendsto_beta_mul_normUWeak hr₁ hrd y).eventually_gt_atTop 0] with β (hβ : 0 < β) hux huy
  let kx := ⌊normUWeak d r β x⌋₊ + 1; let ky := ⌊normUWeak d r β y⌋₊ + 1
  let Ix : ℕ → Finset ℤ := fun N ↦ (Finset.range N).image fun k ↦ -((kx + k : ℕ) : ℤ)
  let Iy : ℕ → Finset ℤ := fun N ↦ (Finset.range N).image fun k ↦ ((ky + k : ℕ) : ℤ)
  let E : ℤ → Set Ω := fun i ↦ {ω | orderStatSeq hr₁ hrd ξ i ω ≤ β * (i.natAbs : ℝ)}
  let A : ℕ → Set Ω := fun N ↦ ⋂ i ∈ Ix N, E i; let B : ℕ → Set Ω := fun N ↦ ⋂ i ∈ Iy N, E i
  have hA_inf : (⋂ N : ℕ, A N) =
      {ω | -(normUWeak d r β x : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd ξ) ω} := by
    rw [firstCrossing_ge_eq_iInter ((mul_pos_iff_of_pos_left hβ).mp hux)]; ext ω
    simp only [Set.mem_iInter, A, Ix, Finset.mem_image, Finset.mem_range, E, Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ by
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
          h (k + 1) (-((kx + k : ℕ) : ℤ)) ⟨k, Nat.lt_succ_self k, rfl⟩,
      fun h _ _ ⟨k, _, hEq⟩ ↦ by
        subst hEq; simpa only [Int.natAbs_neg, Int.natAbs_natCast] using h k⟩
  have hB_inf : (⋂ N : ℕ, B N) =
      {ω | lastExit β (orderStatSeq hr₁ hrd ξ) ω ≤ (normUWeak d r β y : EReal)} := by
    rw [lastExit_le_eq_iInter ((mul_pos_iff_of_pos_left hβ).mp huy)]; ext ω
    simp only [Set.mem_iInter, B, Iy, Finset.mem_image, Finset.mem_range, E, Set.mem_ofPred_eq]
    exact ⟨fun h k ↦ by
        simpa only [Int.natAbs_natCast] using
          h (k + 1) ((ky + k : ℕ) : ℤ) ⟨k, Nat.lt_succ_self k, rfl⟩,
      fun h _ _ ⟨k, _, hEq⟩ ↦ by subst hEq; simpa only [Int.natAbs_natCast] using h k⟩
  have hfac : ∀ N : ℕ, P.real (A N ∩ B N) = P.real (A N) * P.real (B N) := fun N ↦ by
    have hdisj : Disjoint (Ix N) (Iy N) := Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, hEq⟩; omega
    have hAB : A N ∩ B N = ⋂ i ∈ Ix N ∪ Iy N, E i := by
      ext ω; simp only [Set.mem_inter_iff, A, B, Set.mem_iInter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (h2 i),
        fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩
    rw [hAB, iid_finset_orderStatSeq_prod hξ hr₁ hrd, Finset.prod_union hdisj,
      ← iid_finset_orderStatSeq_prod hξ hr₁ hrd, ← iid_finset_orderStatSeq_prod hξ hr₁ hrd]
  have hmE : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_le (measurable_orderStatSeq hr₁ hrd (hξ.measurable i)) measurable_const
  have hAa : Antitone A := fun _ _ h ↦
    Set.biInter_mono (Finset.image_subset_image (Finset.range_mono h)) fun _ _ ↦ Set.Subset.rfl
  have hBa : Antitone B := fun _ _ h ↦
    Set.biInter_mono (Finset.image_subset_image (Finset.range_mono h)) fun _ _ ↦ Set.Subset.rfl
  exact tendsto_nhds_unique
    ((tendsto_probReal_iInter_antitone (fun _ ↦ Finset.measurableSet_biInter _ fun i _ ↦ hmE i)
        hAa hA_inf).mul
      (tendsto_probReal_iInter_antitone (fun _ ↦ Finset.measurableSet_biInter _ fun i _ ↦ hmE i)
        hBa hB_inf))
    ((tendsto_probReal_iInter_antitone
      (fun _ ↦ (Finset.measurableSet_biInter _ fun i _ ↦ hmE i).inter
        (Finset.measurableSet_biInter _ fun i _ ↦ hmE i))
      (fun _ _ h ↦ Set.inter_subset_inter (hAa h) (hBa h))
      (by rw [Set.iInter_inter_distrib, hA_inf, hB_inf]; rfl)).congr hfac)

end Lemma32

/-! ### 3. Finite-Window Block Events and Equicorrelated Gaussian Constructions -/

/-- Finite-window negative-time non-exceedance event `{ω | ∀ i ∈ (-u - β⁻¹, -u], Y i ω ≤ -β i}`. -/
def negWindowEvent {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : Set Ω :=
  {ω | ∀ i : ℤ, -u - β⁻¹ < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ)}

/-- Definitional unfolding of `negWindowEvent`. -/
theorem negWindowEvent_def {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : negWindowEvent β u Y =
    {ω | ∀ i : ℤ, -u - β⁻¹ < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ)} := by rfl

/-- Membership characterization of `negWindowEvent`. -/
@[simp] theorem mem_negWindowEvent_iff {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    ω ∈ negWindowEvent β u Y ↔
      ∀ i : ℤ, -u - β⁻¹ < (i : ℝ) → (i : ℝ) ≤ -u → Y i ω ≤ -β * (i : ℝ) := by rfl

/-- Measurability of `negWindowEvent`. -/
theorem measurableSet_negWindowEvent {Ω : Type*} [MeasurableSpace Ω] (β u : ℝ)
    {Y : ℤ → Ω → ℝ} (hY : ∀ i : ℤ, Measurable (Y i)) : MeasurableSet (negWindowEvent β u Y) := by
  rw [show negWindowEvent β u Y = ⋂ i : ℤ, ⋂ (_ : -u - β⁻¹ < (i : ℝ)), ⋂ (_ : (i : ℝ) ≤ -u),
    {ω | Y i ω ≤ -β * (i : ℝ)} by ext ω; simp [mem_negWindowEvent_iff]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hY i) measurable_const

/-- Finite-window positive-time non-exceedance event `{ω | ∀ k ∈ [u, u + β⁻¹), Y k ω ≤ β k}`. -/
def posWindowEvent {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : Set Ω :=
  {ω | ∀ k : ℤ, u ≤ (k : ℝ) → (k : ℝ) < u + β⁻¹ → Y k ω ≤ β * (k : ℝ)}

/-- Definitional unfolding of `posWindowEvent`. -/
theorem posWindowEvent_def {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) : posWindowEvent β u Y =
    {ω | ∀ k : ℤ, u ≤ (k : ℝ) → (k : ℝ) < u + β⁻¹ → Y k ω ≤ β * (k : ℝ)} := by rfl

/-- Membership characterization of `posWindowEvent`. -/
@[simp] theorem mem_posWindowEvent_iff {Ω : Type*} (β u : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    ω ∈ posWindowEvent β u Y ↔
      ∀ k : ℤ, u ≤ (k : ℝ) → (k : ℝ) < u + β⁻¹ → Y k ω ≤ β * (k : ℝ) := by rfl

/-- Measurability of `posWindowEvent`. -/
theorem measurableSet_posWindowEvent {Ω : Type*} [MeasurableSpace Ω] (β u : ℝ)
    {Y : ℤ → Ω → ℝ} (hY : ∀ k : ℤ, Measurable (Y k)) : MeasurableSet (posWindowEvent β u Y) := by
  rw [show posWindowEvent β u Y = ⋂ k : ℤ, ⋂ (_ : u ≤ (k : ℝ)), ⋂ (_ : (k : ℝ) < u + β⁻¹),
    {ω | Y k ω ≤ β * (k : ℝ)} by ext ω; simp [mem_posWindowEvent_iff]]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hY k) measurable_const

/-- Equicorrelated Gaussian array `Y_{i, j} = √(1 - ρ) * ξ_{i, j} + √ρ * U_j`. -/
noncomputable def equiCorrArray {Ω : Type*} {d : ℕ} (ρ_val : ℝ) (ξ : ℤ → Fin d → Ω → ℝ)
    (U : Fin d → Ω → ℝ) (i : ℤ) (j : Fin d) (ω : Ω) : ℝ :=
  Real.sqrt (1 - ρ_val) * ξ i j ω + Real.sqrt ρ_val * U j ω

/-- Definitional unfolding of `equiCorrArray`. -/
theorem equiCorrArray_def {Ω : Type*} {d : ℕ} (ρ_val : ℝ) (ξ : ℤ → Fin d → Ω → ℝ)
    (U : Fin d → Ω → ℝ) : equiCorrArray ρ_val ξ U =
      fun i j ω ↦ Real.sqrt (1 - ρ_val) * ξ i j ω + Real.sqrt ρ_val * U j ω := by rfl

/-- Applied form of `equiCorrArray`. -/
@[simp] theorem equiCorrArray_apply {Ω : Type*} {d : ℕ} (ρ_val : ℝ) (ξ : ℤ → Fin d → Ω → ℝ)
    (U : Fin d → Ω → ℝ) (i : ℤ) (j : Fin d) (ω : Ω) : equiCorrArray ρ_val ξ U i j ω =
      Real.sqrt (1 - ρ_val) * ξ i j ω + Real.sqrt ρ_val * U j ω := by rfl

/-- Equicorrelated Gaussian sequence `Y_i = √(1 - ρ) * ξ_i + √ρ * U`. -/
noncomputable def equiCorrSeq {Ω : Type*} (ρ_val : ℝ) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ) (i : ℤ)
    (ω : Ω) : ℝ := Real.sqrt (1 - ρ_val) * ξ i ω + Real.sqrt ρ_val * U ω

/-- Definitional unfolding of `equiCorrSeq`. -/
theorem equiCorrSeq_def {Ω : Type*} (ρ_val : ℝ) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ) :
    equiCorrSeq ρ_val ξ U = fun i ω ↦ Real.sqrt (1 - ρ_val) * ξ i ω + Real.sqrt ρ_val * U ω := by
  rfl

/-- Applied form of `equiCorrSeq`. -/
@[simp] theorem equiCorrSeq_apply {Ω : Type*} (ρ_val : ℝ) (ξ : ℤ → Ω → ℝ) (U : Ω → ℝ)
    (i : ℤ) (ω : Ω) :
    equiCorrSeq ρ_val ξ U i ω = Real.sqrt (1 - ρ_val) * ξ i ω + Real.sqrt ρ_val * U ω := by rfl

/-- Existence of a jointly Gaussian probability space carrying an i.i.d. standard Gaussian array
`ξ : ℤ → Fin d → Ω → ℝ` and an independent i.i.d. standard Gaussian vector `U : Fin d → Ω → ℝ`. -/
theorem exists_iid_gaussian_array_with_common (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : ℤ → Fin d → Ω → ℝ) (U : Fin d → Ω → ℝ),
      IsIndepCopyGaussianArray ξ P (fun n ↦ if n = 0 then 1 else 0) ∧
      (∀ j : Fin d, Measurable (U j)) ∧
      IsGaussianProcess (Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U) P ∧
      (∀ j : Fin d, ∫ ω, U j ω ∂P = 0) ∧
      (∀ j k : Fin d, cov[U j, U k; P] = if j = k then 1 else 0) ∧
      (∀ (i : ℤ) (l k : Fin d), cov[ξ i l, U k; P] = 0) := by
  let K : ((ℤ × Fin d) ⊕ Fin d) → ((ℤ × Fin d) ⊕ Fin d) → ℝ := fun a b ↦ if a = b then 1 else 0
  have hK : IsCovarianceKernel K := by
    rw [isCovarianceKernel_iff]; intro I
    have hM : (Matrix.of fun a b : I ↦ K a.1 b.1) = (1 : Matrix I I ℝ) := by
      ext a b; simp only [Matrix.of_apply, Matrix.one_apply, K]
      by_cases h : a = b
      · subst h; simp
      · simp [h, show a.1 ≠ b.1 from fun h1 ↦ h (Subtype.ext h1)]
    rw [hM]; exact Matrix.PosSemidef.one
  let P := gaussianProcessLaw 0 K hK
  let ξ : ℤ → Fin d → (((ℤ × Fin d) ⊕ Fin d) → ℝ) → ℝ := fun i j ω ↦ ω (Sum.inl (i, j))
  let U : Fin d → (((ℤ × Fin d) ⊕ Fin d) → ℝ) → ℝ := fun j ω ↦ ω (Sum.inr j)
  have hproc := isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hsum_eq : Sum.elim (fun p : ℤ × Fin d ↦ ξ p.1 p.2) U = fun p ω ↦ ω p := by
    ext p ω; cases p <;> rfl
  refine ⟨_, inferInstance, P, ξ, U,
    { isProb := inferInstance, measurable := fun i j ↦ measurable_pi_apply (Sum.inl (i, j)),
      isGaussianProcess := hproc.comp_right Sum.inl,
      mean_zero := fun i j ↦ by rw [integral_eval_gaussianProcessLaw 0 K hK]; rfl,
      cov_eq := fun i j l k ↦ by
        rw [covariance_eval_gaussianProcessLaw 0 K hK]
        simp only [K, Sum.inl.injEq, Prod.mk.injEq, Int.natAbs_eq_zero, sub_eq_zero]
        by_cases hlk : l = k <;> simp [hlk]
      corr_zero := by simp },
    fun j ↦ measurable_pi_apply (Sum.inr j), by rwa [hsum_eq],
    fun j ↦ by rw [integral_eval_gaussianProcessLaw 0 K hK]; rfl,
    fun j k ↦ by rw [covariance_eval_gaussianProcessLaw 0 K hK]; simp [K],
    fun i l k ↦ by rw [covariance_eval_gaussianProcessLaw 0 K hK]; simp [K]⟩

/-! ### 4. Finite-Window Gaussian Product Asymptotics and Index Sets -/

/-- Scaled step `β / √(1 - ρ β)` tends to `0⁺` when `0 ≤ ρ β < c < 1` eventually. -/
theorem tendsto_scaled_step {ρ : ℝ → ℝ}
    (hρ : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c) :
    Tendsto (fun β : ℝ ↦ β / Real.sqrt (1 - ρ β)) (𝓝[>] 0) (𝓝[>] 0) := by
  rcases hρ with ⟨c, hc1, hρc⟩
  have hhi : Tendsto (fun β : ℝ ↦ β / Real.sqrt (1 - c)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun β : ℝ ↦ β) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_div] using hid.div_const (Real.sqrt (1 - c))
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hhi (by filter_upwards [self_mem_nhdsWithin, hρc] with β (hβ : 0 < β) _; positivity)
      (by filter_upwards [self_mem_nhdsWithin, hρc] with β (hβ : 0 < β) h
          exact div_le_div_of_nonneg_left hβ.le (Real.sqrt_pos.mpr (sub_pos.mpr hc1))
            (Real.sqrt_le_sqrt (by linarith [h.2]))),
    by filter_upwards [self_mem_nhdsWithin, hρc] with β (hβ : 0 < β) h
       exact Set.mem_Ioi.mpr (div_pos hβ (Real.sqrt_pos.mpr (by linarith [h.2])))⟩

/-- The strong-dependence boundary `(normB d r β (ρ β) + √(ρ β) * a) * β⁻¹` is eventually
strictly positive as `β → 0⁺`. -/
theorem tendsto_strong_u_pos {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ρ : ℝ → ℝ} (hρ : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c) (a : ℝ) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < (normB d r β (ρ β) + Real.sqrt (ρ β) * a) * β⁻¹ := by
  rcases hρ with ⟨c, hc1, hρc⟩
  let M : ℝ := Real.sqrt (max c 0 / (1 - c))
  filter_upwards [self_mem_nhdsWithin, hρc,
    ((tendsto_normA_atTop hr₁ hrd).comp (tendsto_scaled_step ⟨c, hc1, hρc⟩)).eventually_gt_atTop
      (M * |a| + 1)] with β (hβ : 0 < β) hρβ hAp
  have h1m : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
  have hs_le : Real.sqrt (ρ β / (1 - ρ β)) ≤ M := Real.sqrt_le_sqrt (div_le_div₀ (le_max_right c 0)
    (hρβ.2.le.trans (le_max_left c 0)) (sub_pos.mpr hc1) (by linarith [hρβ.2]))
  refine mul_pos ?_ (inv_pos.mpr hβ)
  have hs_eq : Real.sqrt (ρ β) = Real.sqrt (1 - ρ β) * Real.sqrt (ρ β / (1 - ρ β)) := by
    rw [Real.sqrt_div hρβ.1 (1 - ρ β)]; exact (mul_div_cancel₀ _ h1m.ne').symm
  rw [normB_apply, hs_eq, mul_assoc, ← mul_add]; refine mul_pos h1m ?_
  have hab := neg_le_abs (Real.sqrt (ρ β / (1 - ρ β)) * a)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hab
  dsimp only [Function.comp_def] at hAp
  linarith [mul_le_mul_of_nonneg_right hs_le (abs_nonneg a)]

private theorem uniform_prod_gaussianQ_mills {r : ℕ} (B : ℝ) (hB : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (t : ℝ) (δ : Fin r → ℝ), T ≤ t → (∀ j, |δ j| ≤ B) →
      (∑ j : Fin r, δ j = 0) →
      (1 - ε) * ((2 * Real.pi) ^ (-(r : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ j : Fin r, (δ j) ^ 2) *
          (t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2))) ≤
        ∏ j : Fin r, gaussianQ (t + δ j) ∧
      ∏ j : Fin r, gaussianQ (t + δ j) ≤
        (1 + ε) * ((2 * Real.pi) ^ (-(r : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ j : Fin r, (δ j) ^ 2) *
          (t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2))) := by
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.continuousAt_iff.mp ((continuous_pow r).continuousAt (x := (1 : ℝ))) ε hε
  let η' : ℝ := min (η / 2) (1 / 2)
  have hη'_pos : 0 < η' := by positivity
  have hη'_le : η' ≤ 1 / 2 := min_le_right _ _
  have hη'_lt : η' < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  obtain ⟨T₁, hT₁⟩ :=
    Metric.tendsto_atTop.mp tendsto_gaussianQ_div_mills_asymp (η' / 3) (by positivity)
  refine ⟨max (max T₁ 1) (B * (3 / η' + 2) + 1) + B + 1,
    by linarith [le_max_right T₁ 1, le_max_left (max T₁ 1) (B * (3 / η' + 2) + 1)],
    fun t δ ht hδ hsum0 ↦ ?_⟩
  have hL1 := le_max_left (max T₁ 1) (B * (3 / η' + 2) + 1)
  have hL2 := le_max_right (max T₁ 1) (B * (3 / η' + 2) + 1)
  have ht_pos : 0 < t := by linarith [le_max_right T₁ 1]
  have hB_le : B ≤ (η' / 3) * (t - B) := by
    have h3 : (η' / 3) * (B * (3 / η')) = B := by field_simp [hη'_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (show B * (3 / η') ≤ t - B by linarith)
      (show 0 ≤ η' / 3 by positivity)]
  have hfac : ∀ j : Fin r,
      (1 - η') * ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2)) ≤
        gaussianQ (t + δ j) ∧
      gaussianQ (t + δ j) ≤
        (1 + η') * ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2)) := fun j ↦ by
    have hδj := abs_le.mp (hδ j)
    have htδ_pos : 0 < t + δ j := by linarith [le_max_right T₁ 1]
    have hdist := hT₁ (t + δ j) (by linarith [le_max_left T₁ 1])
    rw [Real.dist_eq, abs_lt] at hdist
    have hm_pos : 0 < (Real.sqrt (2 * Real.pi) * (t + δ j))⁻¹ *
        Real.exp (-((t + δ j) ^ 2) / 2) := by positivity
    have hinv_eq : (Real.sqrt (2 * Real.pi) * (t + δ j))⁻¹ =
        (t / (t + δ j)) * (Real.sqrt (2 * Real.pi) * t)⁻¹ := by
      have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      field_simp [ht_pos.ne', htδ_pos.ne', hsp.ne']
    have hrat_lo : 1 - η' / 3 ≤ t / (t + δ j) := (le_div_iff₀ htδ_pos).mpr (by nlinarith)
    have hrat_hi : t / (t + δ j) ≤ 1 + η' / 3 := (div_le_iff₀ htδ_pos).mpr (by nlinarith)
    have hq_lo : (1 - η' / 3) * ((Real.sqrt (2 * Real.pi) * (t + δ j))⁻¹ *
        Real.exp (-((t + δ j) ^ 2) / 2)) ≤ gaussianQ (t + δ j) :=
      ((lt_div_iff₀ hm_pos).mp (by linarith [hdist.1])).le
    have hq_hi : gaussianQ (t + δ j) ≤ (1 + η' / 3) * ((Real.sqrt (2 * Real.pi) * (t + δ j))⁻¹ *
        Real.exp (-((t + δ j) ^ 2) / 2)) :=
      ((div_lt_iff₀ hm_pos).mp (by linarith [hdist.2])).le
    refine ⟨le_trans ?_ hq_lo, le_trans hq_hi ?_⟩ <;> rw [hinv_eq]
    · rw [show (1 - η' / 3) * (t / (t + δ j) * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-((t + δ j) ^ 2) / 2)) = ((1 - η' / 3) * (t / (t + δ j))) *
            ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2)) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · rw [show (1 + η' / 3) * (t / (t + δ j) * (Real.sqrt (2 * Real.pi) * t)⁻¹ *
          Real.exp (-((t + δ j) ^ 2) / 2)) = ((1 + η' / 3) * (t / (t + δ j))) *
            ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2)) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hprod_model : ∏ j : Fin r,
      ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2)) =
      (2 * Real.pi) ^ (-(r : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ j : Fin r, (δ j) ^ 2) *
        (t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hsum_sq : ∑ j : Fin r, -((t + δ j) ^ 2) / 2 =
        -(1 / 2) * ∑ j : Fin r, (δ j) ^ 2 + -((r : ℝ) / 2) * t ^ 2 := by
      rw [Finset.sum_congr rfl fun j _ ↦ show -((t + δ j) ^ 2) / 2 =
            -(t ^ 2 / 2) + (-t) * δ j + (-(1 / 2)) * (δ j) ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hsum0, mul_zero,
        add_zero]; ring
    rw [hsum_sq, Real.exp_add, mills_rpow_eq ht_pos]; ring
  have hlo_pow : 1 - ε ≤ (1 - η') ^ r := by
    have hd := hη_ball (x := 1 - η') (by rw [Real.dist_eq]; simp [abs_of_pos hη'_pos, hη'_lt])
    rw [Real.dist_eq, one_pow, abs_lt] at hd; linarith [hd.1]
  have hhi_pow : (1 + η') ^ r ≤ 1 + ε := by
    have hd := hη_ball (x := 1 + η') (by rw [Real.dist_eq]; simp [abs_of_pos hη'_pos, hη'_lt])
    rw [Real.dist_eq, one_pow, abs_lt] at hd; linarith [hd.2]
  have h1η'_nn : 0 ≤ 1 - η' := by linarith
  have hpm : ∀ c : ℝ, c ^ r * ((2 * Real.pi) ^ (-(r : ℝ) / 2) *
      Real.exp (-(1 / 2) * ∑ j : Fin r, (δ j) ^ 2) *
      (t ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * t ^ 2))) =
      ∏ j : Fin r, (c * ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-((t + δ j) ^ 2) / 2))) :=
    fun c ↦ by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hprod_model]
  exact ⟨(mul_le_mul_of_nonneg_right hlo_pow (by positivity)).trans
      ((hpm (1 - η')).trans_le (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun j _ ↦ (hfac j).1)),
    ((Finset.prod_le_prod₀ (fun _ _ ↦ gaussianQ_nonneg _) fun j _ ↦ (hfac j).2).trans_eq
      (hpm (1 + η')).symm).trans (mul_le_mul_of_nonneg_right hhi_pow (by positivity))⟩

/-- Exact ratio asymptotic for finite-window sums of products of Gaussian tail probabilities
shifted by `√(ρ β) * w j` and scaled by `√(1 - ρ β)`. -/
theorem tendsto_window_prod_gaussianQ_div {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {ρ : ℝ → ℝ} (hρ : ∃ c < 1, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ ρ β ∧ ρ β < c)
    (a : ℝ) (w : Fin r → ℝ) :
    let h : ℝ → ℝ := fun β ↦ β / Real.sqrt (1 - ρ β)
    let u : ℝ → ℝ := fun β ↦ (normB d r β (ρ β) + Real.sqrt (ρ β) * a) * β⁻¹
    let wbar : ℝ := (r : ℝ)⁻¹ * ∑ j : Fin r, w j
    let E : ℝ → ℝ := fun β ↦ (Nat.choose d r : ℝ)⁻¹ *
      Real.exp (-(r : ℝ) * normA d r (h β) * Real.sqrt (ρ β / (1 - ρ β)) * (a - wbar) -
        (1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (a - w j) ^ 2)
    Tendsto (fun β : ℝ ↦
        (∑ m ∈ Finset.range (⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊),
          ∏ j : Fin r, gaussianQ
            ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β))) / E β)
      (𝓝[>] 0) (𝓝 1) := by
  intro h u wbar E; rcases hρ with ⟨c, hc1, hρc⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have hh_nhds : Tendsto h (𝓝[>] 0) (𝓝[>] 0) := tendsto_scaled_step ⟨c, hc1, hρc⟩
  have hh_zero : Tendsto h (𝓝[>] 0) (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hh_nhds
  have hA_top : Tendsto (fun β ↦ normA d r (h β)) (𝓝[>] 0) atTop :=
    (tendsto_normA_atTop hr₁ hrd).comp hh_nhds
  have hhA_zero : Tendsto (fun β ↦ h β * normA d r (h β)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_beta_mul_normA_zero hr₁ hrd).comp hh_nhds
  let s : ℝ → ℝ := fun β ↦ Real.sqrt (ρ β / (1 - ρ β))
  let M : ℝ := Real.sqrt (max c 0 / (1 - c))
  have hs_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ s β ∧ s β ≤ M := hρc.mono fun _ hρβ ↦
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (div_le_div₀ (le_max_right c 0)
      (hρβ.2.le.trans (le_max_left c 0)) (sub_pos.mpr hc1) (by linarith [hρβ.2]))⟩
  have hu_pos := tendsto_strong_u_pos hr₁ hrd ⟨c, hc1, hρc⟩ a
  let δ₀ : ℝ → ℝ := fun β ↦ ((⌈u β⌉₊ : ℝ) - u β) * h β
  let t₀ : ℝ → ℝ := fun β ↦ δ₀ β + normA d r (h β) + s β * (a - wbar)
  have hδ₀_bdd : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 ≤ δ₀ β ∧ δ₀ β < h β := by
    filter_upwards [hu_pos, (tendsto_nhdsWithin_iff.mp hh_nhds).2] with β hu (hh : 0 < h β)
    exact ⟨mul_nonneg (sub_nonneg.mpr (Nat.le_ceil _)) hh.le,
      by nlinarith [Nat.ceil_lt_add_one hu.le]⟩
  have hδ₀_zero : Tendsto δ₀ (𝓝[>] 0) (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hh_zero (hδ₀_bdd.mono fun _ h ↦ h.1) (hδ₀_bdd.mono fun _ h ↦ h.2.le)
  have ht₀_diff : ∀ᶠ β in 𝓝[>] (0 : ℝ), |t₀ β - normA d r (h β)| ≤ h β + M * |a - wbar| := by
    filter_upwards [hδ₀_bdd, hs_bdd] with β hδ hsb
    rw [show t₀ β - normA d r (h β) = δ₀ β + s β * (a - wbar) by dsimp only [t₀]; ring]
    have h1 := abs_add_le (δ₀ β) (s β * (a - wbar))
    rw [abs_of_nonneg hδ.1, abs_mul, abs_of_nonneg hsb.1] at h1
    nlinarith [hδ.2, hsb.2, abs_nonneg (a - wbar)]
  have ht₀_top : Tendsto t₀ (𝓝[>] 0) atTop := tendsto_atTop_mono' (𝓝[>] 0) (by
      filter_upwards [ht₀_diff, hh_zero.eventually (Iio_mem_nhds zero_lt_one)] with β hd hh1
      linarith [(abs_le.mp hd).1])
    (hA_top.atTop_add (tendsto_const_nhds (x := -(1 + M * |a - wbar|))))
  have hht₀_zero : Tendsto (fun β ↦ h β * t₀ β) (𝓝[>] 0) (𝓝 0) := by
    have hrem : Tendsto (fun β ↦ h β * (h β + M * |a - wbar|)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_add, zero_mul] using
        hh_zero.mul (hh_zero.add (tendsto_const_nhds (x := M * |a - wbar|)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hhA_zero.sub hrem)
      (by simpa only [add_zero] using hhA_zero.add hrem)
      (by filter_upwards [ht₀_diff, (tendsto_nhdsWithin_iff.mp hh_nhds).2] with β hd (hh : 0 < h β)
          nlinarith [(abs_le.mp hd).1])
      (by filter_upwards [ht₀_diff, (tendsto_nhdsWithin_iff.mp hh_nhds).2] with β hd (hh : 0 < h β)
          nlinarith [(abs_le.mp hd).2])
  have hN_ge : ∃ δ > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ), δ ≤ ((⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊ : ℕ) : ℝ) * h β := by
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num), hu_pos, hρc]
      with β hβ hu hρβ
    have h1 : β⁻¹ - 1 ≤ ((⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.ceil_mono (by linarith [inv_pos.mpr hβ.1]))]
      linarith [Nat.le_ceil (u β + β⁻¹), Nat.ceil_lt_add_one hu.le]
    have hh_ge : β ≤ h β := (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith [hρβ.2]))).mpr
      (by nlinarith [hβ.1, Real.sqrt_le_one.mpr (show 1 - ρ β ≤ 1 by linarith [hρβ.1])])
    have h2 : (β⁻¹ - 1) * β = 1 - β := by field_simp [hβ.1.ne']
    have hinv_gt : 1 < β⁻¹ := (one_lt_inv₀ hβ.1).mpr (by linarith [hβ.2])
    linarith [mul_le_mul h1 hh_ge hβ.1.le (by linarith), hβ.2]
  have hsum0_w : ∑ j : Fin r, (wbar - w j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [wbar]; field_simp [hr_pos.ne']; ring
  let K : ℝ → ℝ := fun β ↦ (2 * Real.pi) ^ (-(r : ℝ) / 2) *
    Real.exp (-(1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (wbar - w j) ^ 2)
  let S_mod : ℝ → ℝ := fun β ↦ K β * ∑ m ∈ Finset.range (⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊),
    (t₀ β + (m : ℝ) * h β) ^ (-(r : ℝ)) * Real.exp (-((r : ℝ) / 2) * (t₀ β + (m : ℝ) * h β) ^ 2)
  have hmod_lim : Tendsto (fun β ↦ S_mod β / E β) (𝓝[>] 0) (𝓝 1) := by
    have hsum_div := tendsto_range_sum_pow_exp_div (p := (r : ℝ)) (c := (r : ℝ) / 2)
      (Nat.cast_nonneg r) (by positivity) hh_nhds ht₀_top hht₀_zero hN_ge
    have hpref := tendsto_normA_prefactor hr₁ hrd hh_nhds
    have hpow_lim :
        Tendsto (fun β ↦ (t₀ β / normA d r (h β)) ^ (-((r : ℝ) + 1))) (𝓝[>] 0) (𝓝 1) := by
      have hdiv0 := (hh_zero.add (tendsto_const_nhds (x := M * |a - wbar|))).div_atTop hA_top
      have ht₀_rat : Tendsto (fun β ↦ t₀ β / normA d r (h β)) (𝓝[>] 0) (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0)
          (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0)
          (by filter_upwards [ht₀_diff, hA_top.eventually_gt_atTop 0] with β hd hAp
              rw [le_div_iff₀ hAp, sub_mul, one_mul, div_mul_cancel₀ _ hAp.ne']
              linarith [(abs_le.mp hd).1])
          (by filter_upwards [ht₀_diff, hA_top.eventually_gt_atTop 0] with β hd hAp
              rw [div_le_iff₀ hAp, add_mul, one_mul, div_mul_cancel₀ _ hAp.ne']
              linarith [(abs_le.mp hd).2])
      simpa only [Real.one_rpow] using ht₀_rat.rpow_const (p := -((r : ℝ) + 1)) (Or.inl one_ne_zero)
    have hexp_rem : Tendsto (fun β ↦ Real.exp (-((r : ℝ) * (normA d r (h β) + s β * (a - wbar)) *
        δ₀ β + ((r : ℝ) / 2) * (δ₀ β) ^ 2))) (𝓝[>] 0) (𝓝 1) := by
      have hMnn : 0 ≤ M * |a - wbar| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      have hrem1 : Tendsto (fun β ↦ (normA d r (h β) + s β * (a - wbar)) * δ₀ β) (𝓝[>] 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa only [zero_mul, neg_zero] using
            (hh_zero.mul (tendsto_const_nhds (x := M * |a - wbar|))).neg)
          (by simpa only [zero_mul, add_zero] using
            hhA_zero.add (hh_zero.mul (tendsto_const_nhds (x := M * |a - wbar|))))
          (by filter_upwards [hδ₀_bdd, hs_bdd, hA_top.eventually_gt_atTop 0] with β hδ hsb hAp
              have h1 := neg_le_abs (s β * (a - wbar))
              rw [abs_mul, abs_of_nonneg hsb.1] at h1
              have h2 : -(M * |a - wbar|) ≤ s β * (a - wbar) := by
                nlinarith [hsb.2, abs_nonneg (a - wbar)]
              nlinarith [hδ.1, hδ.2, hMnn])
          (by filter_upwards [hδ₀_bdd, hs_bdd, hA_top.eventually_gt_atTop 0] with β hδ hsb hAp
              have h1 := le_abs_self (s β * (a - wbar))
              rw [abs_mul, abs_of_nonneg hsb.1] at h1
              have h2 : s β * (a - wbar) ≤ M * |a - wbar| := by
                nlinarith [hsb.2, abs_nonneg (a - wbar)]
              nlinarith [hδ.1, hδ.2, hMnn])
      have hsq0 : Tendsto (fun β ↦ (δ₀ β) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hδ₀_zero.pow 2
      have harg0 : Tendsto (fun β ↦ -((r : ℝ) * ((normA d r (h β) + s β * (a - wbar)) * δ₀ β) +
          ((r : ℝ) / 2) * (δ₀ β) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero, add_zero, neg_zero] using
          (((tendsto_const_nhds (x := (r : ℝ))).mul hrem1).add
            ((tendsto_const_nhds (x := (r : ℝ) / 2)).mul hsq0)).neg
      simpa only [Function.comp_def, mul_assoc, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp harg0
    have hprod := ((hsum_div.mul hpref).mul hpow_lim).mul hexp_rem
    simp only [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [(tendsto_nhdsWithin_iff.mp hh_nhds).2, ht₀_top.eventually_gt_atTop 0,
      hA_top.eventually_gt_atTop 0, hρc] with β (hh : 0 < h β) ht hAp hρβ
    have hssq : (s β) ^ 2 = ρ β / (1 - ρ β) := Real.sq_sqrt (div_nonneg hρβ.1 (by linarith [hρβ.2]))
    have hvar_id : (r : ℝ) * (a - wbar) ^ 2 + ∑ j : Fin r, (wbar - w j) ^ 2 =
        ∑ j : Fin r, (a - w j) ^ 2 := by
      rw [Finset.sum_congr rfl fun j _ ↦ show (a - w j) ^ 2 =
            (a - wbar) ^ 2 + 2 * (a - wbar) * (wbar - w j) + (wbar - w j) ^ 2 by ring,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum0_w, mul_zero, add_zero]
    have hnee2 : Real.exp (-(r : ℝ) * normA d r (h β) * Real.sqrt (ρ β / (1 - ρ β)) * (a - wbar) -
        (1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (a - w j) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    have hkey : Real.exp (-(r : ℝ) / 2 * (normA d r (h β)) ^ 2) *
        Real.exp (-((r : ℝ) * (normA d r (h β) + Real.sqrt (ρ β / (1 - ρ β)) * (a - wbar)) *
          δ₀ β + ((r : ℝ) / 2) * (δ₀ β) ^ 2)) =
        Real.exp (-((r : ℝ) / 2) * (t₀ β) ^ 2) *
        Real.exp (-(1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (wbar - w j) ^ 2) /
        Real.exp (-(r : ℝ) * normA d r (h β) * Real.sqrt (ρ β / (1 - ρ β)) * (a - wbar) -
          (1 / 2) * (ρ β / (1 - ρ β)) * ∑ j : Fin r, (a - w j) ^ 2) :=
      eq_div_of_mul_eq hnee2 (by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1
        dsimp only [t₀, s] at hssq ⊢
        rw [← hvar_id]; linear_combination ((r : ℝ) / 2) * (a - wbar) ^ 2 * hssq)
    have hneA : (normA d r (h β)) ^ (-((r : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos hAp _).ne'
    have hnet : (t₀ β) ^ (-((r : ℝ) + 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hnee1 : Real.exp (-((r : ℝ) / 2) * (t₀ β) ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    dsimp only [S_mod, K, E, s]
    rw [Real.div_rpow ht.le hAp.le _,
      show (2 * ((r : ℝ) / 2) * h β)⁻¹ = (r : ℝ)⁻¹ * (h β)⁻¹ by field_simp [hr_pos.ne', hh.ne'],
      show ∀ x y z e f : ℝ, x * (y * z) * e * f = x * (y * (z * f)) * e by intros; ring, hkey]
    field_simp [hr_pos.ne', hh.ne', hneA, hnet, hnee1, hnee2, hch_pos.ne']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  refine tendsto_sum_of_ratio_sandwiched zero_le_one hmod_lim fun ε hε ↦ ?_
  let B : ℝ := M * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
    fun j : Fin r ↦ |wbar - w j|)
  have hB_nn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _)
    (le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin r ↦ |wbar - w j|)
      (Finset.mem_univ ⟨0, by omega⟩)))
  obtain ⟨T, _, hT⟩ := uniform_prod_gaussianQ_mills B hB_nn hε
  filter_upwards [self_mem_nhdsWithin, hρc, hs_bdd, ht₀_top.eventually_ge_atTop T]
    with β (hβ : 0 < β) hρβ hsb htT
  have h1m : 0 < Real.sqrt (1 - ρ β) := Real.sqrt_pos.mpr (by linarith [hρβ.2])
  have hh_pos : 0 < h β := div_pos hβ h1m
  have hs_eq : s β = Real.sqrt (ρ β) / Real.sqrt (1 - ρ β) := Real.sqrt_div hρβ.1 (1 - ρ β)
  have hssq : (s β) ^ 2 = ρ β / (1 - ρ β) := Real.sq_sqrt (div_nonneg hρβ.1 (by linarith [hρβ.2]))
  have hE_pos : 0 < E β := by dsimp only [E]; positivity
  have hterm : ∀ m ∈ Finset.range (⌈u β + β⁻¹⌉₊ - ⌈u β⌉₊),
      (1 - ε) * (K β * ((t₀ β + (m : ℝ) * h β) ^ (-(r : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * (t₀ β + (m : ℝ) * h β) ^ 2))) ≤
        ∏ j : Fin r, gaussianQ
          ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β)) ∧
      ∏ j : Fin r, gaussianQ
          ((β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β)) ≤
        (1 + ε) * (K β * ((t₀ β + (m : ℝ) * h β) ^ (-(r : ℝ)) *
          Real.exp (-((r : ℝ) / 2) * (t₀ β + (m : ℝ) * h β) ^ 2))) := fun m _ ↦ by
    have hshift : ∀ j : Fin r,
        (β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β) =
          (t₀ β + (m : ℝ) * h β) + s β * (wbar - w j) := fun j ↦ by
      have hu_h : u β * h β = normA d r (h β) + s β * a := by
        dsimp only [u, h]; rw [normB_apply, hs_eq]; field_simp [hβ.ne', h1m.ne']
      have h1 : (β * ((⌈u β⌉₊ + m : ℕ) : ℝ) - Real.sqrt (ρ β) * w j) / Real.sqrt (1 - ρ β) =
          ((⌈u β⌉₊ : ℝ) + (m : ℝ)) * h β - s β * w j := by
        dsimp only [h]; rw [hs_eq]; push_cast; field_simp [h1m.ne']
      dsimp only [t₀, δ₀]; rw [h1]; linarith
    have hmill := hT (t₀ β + (m : ℝ) * h β) (fun j ↦ s β * (wbar - w j))
      (htT.trans (le_add_of_nonneg_right (by positivity)))
      (fun j ↦ by rw [abs_mul, abs_of_nonneg hsb.1]
                  exact mul_le_mul hsb.2 (Finset.le_sup' (fun k : Fin r ↦ |wbar - w k|)
                    (Finset.mem_univ j)) (abs_nonneg _) (Real.sqrt_nonneg _))
      (by rw [← Finset.mul_sum, hsum0_w, mul_zero])
    rw [Finset.prod_congr rfl fun j _ ↦ by rw [hshift j]]; dsimp only [K]
    rwa [show ∑ j : Fin r, (s β * (wbar - w j)) ^ 2 =
        (ρ β / (1 - ρ β)) * ∑ j : Fin r, (wbar - w j) ^ 2 by
          simp_rw [mul_pow, ← Finset.mul_sum, hssq], ← mul_assoc (-(1 / 2))] at hmill
  exact ⟨by rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hE_pos.le
            dsimp only [S_mod]; rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_le_sum fun m hm ↦ by rw [mul_assoc]; exact (hterm m hm).1,
         by rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hE_pos.le
            dsimp only [S_mod]; rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_le_sum fun m hm ↦ by rw [mul_assoc]; exact (hterm m hm).2⟩

/-- Explicit disjoint finite index-set representation of `negWindowEvent`, `posWindowEvent`, and
their intersection for positive `β`, `ux`, `uy`. -/
theorem window_finsets_spec {Ω : Type*} {β ux uy : ℝ} (hβ : 0 < β) (hux : 0 < ux)
    (huy : 0 < uy) (Y : ℤ → Ω → ℝ) :
    let fn : ℕ → ℤ := fun m ↦ -((⌈ux⌉₊ + m : ℕ) : ℤ)
    let fp : ℕ → ℤ := fun m ↦ ((⌈uy⌉₊ + m : ℕ) : ℤ)
    let In : Finset ℤ := (Finset.range (⌈ux + β⁻¹⌉₊ - ⌈ux⌉₊)).image fn
    let Ip : Finset ℤ := (Finset.range (⌈uy + β⁻¹⌉₊ - ⌈uy⌉₊)).image fp
    Function.Injective fn ∧ Function.Injective fp ∧ Disjoint In Ip ∧
    negWindowEvent β ux Y = ⋂ i ∈ In, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} ∧
    posWindowEvent β uy Y = ⋂ i ∈ Ip, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} ∧
    negWindowEvent β ux Y ∩ posWindowEvent β uy Y =
      ⋂ i ∈ In ∪ Ip, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} := by
  intro fn fp In Ip
  have hfn : Function.Injective fn := fun _ _ h ↦ by have := Int.ofNat.inj (neg_injective h); omega
  have hfp : Function.Injective fp := fun _ _ h ↦ by have := Int.ofNat.inj h; omega
  have hdisj : Disjoint In Ip := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
    have := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hux).ne'
    have := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr huy).ne'
    dsimp only [fn, fp] at hEq; omega
  have hneg : negWindowEvent β ux Y = ⋂ i ∈ In, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω
    simp only [mem_negWindowEvent_iff, Set.mem_iInter, In, Finset.mem_image, Finset.mem_range,
      Set.mem_ofPred_eq]
    have hle : ⌈ux⌉₊ ≤ ⌈ux + β⁻¹⌉₊ := Nat.ceil_mono (by linarith [inv_pos.mpr hβ])
    refine ⟨fun h _ ⟨m, hm, hEq⟩ ↦ ?_, fun h i h1 h2 ↦ ?_⟩
    · subst hEq
      have hlt : ((⌈ux⌉₊ + m : ℕ) : ℝ) < ux + β⁻¹ := Nat.lt_ceil.mp (by omega)
      have hge : ux ≤ ((⌈ux⌉₊ + m : ℕ) : ℝ) :=
        (Nat.le_ceil ux).trans (by exact_mod_cast Nat.le_add_right ⌈ux⌉₊ m)
      have hc : ((fn m : ℤ) : ℝ) = -((⌈ux⌉₊ + m : ℕ) : ℝ) := by simp [fn]
      have hres := h (fn m) (by rw [hc]; linarith) (by rw [hc]; linarith)
      rw [hc, show -β * -((⌈ux⌉₊ + m : ℕ) : ℝ) = β * ((⌈ux⌉₊ + m : ℕ) : ℝ) by ring] at hres
      simpa only [fn, Int.natAbs_neg, Int.natAbs_natCast] using hres
    · have hi_neg : i < 0 := by exact_mod_cast lt_of_le_of_lt h2 (neg_lt_zero.mpr hux)
      have hi_eq : -(i.natAbs : ℤ) = i := by omega
      have hcast : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
      have hge : ⌈ux⌉₊ ≤ i.natAbs := Nat.ceil_le.mpr (by linarith)
      have hlt : i.natAbs < ⌈ux + β⁻¹⌉₊ := Nat.lt_ceil.mpr (by linarith)
      have hres := h i ⟨i.natAbs - ⌈ux⌉₊, by omega,
        by dsimp only [fn]; rw [Nat.add_sub_of_le hge, hi_eq]⟩
      rwa [show β * (i.natAbs : ℝ) = -β * (i : ℝ) by rw [← hcast]; ring] at hres
  have hpos : posWindowEvent β uy Y = ⋂ i ∈ Ip, {ω | Y i ω ≤ β * (i.natAbs : ℝ)} := by
    ext ω
    simp only [mem_posWindowEvent_iff, Set.mem_iInter, Ip, Finset.mem_image, Finset.mem_range,
      Set.mem_ofPred_eq]
    have hle : ⌈uy⌉₊ ≤ ⌈uy + β⁻¹⌉₊ := Nat.ceil_mono (by linarith [inv_pos.mpr hβ])
    refine ⟨fun h _ ⟨m, hm, hEq⟩ ↦ ?_, fun h k h1 h2 ↦ ?_⟩
    · subst hEq
      have hlt : ((⌈uy⌉₊ + m : ℕ) : ℝ) < uy + β⁻¹ := Nat.lt_ceil.mp (by omega)
      have hge : uy ≤ ((⌈uy⌉₊ + m : ℕ) : ℝ) :=
        (Nat.le_ceil uy).trans (by exact_mod_cast Nat.le_add_right ⌈uy⌉₊ m)
      simpa only [fp, Int.cast_natCast, Int.natAbs_natCast] using
        h (fp m) (by simpa only [fp, Int.cast_natCast] using hge)
          (by simpa only [fp, Int.cast_natCast] using hlt)
    · have hk_nn : 0 ≤ k := by exact_mod_cast (huy.trans_le h1).le
      have hk_eq : (k.natAbs : ℤ) = k := by omega
      have hcast : ((k.natAbs : ℕ) : ℝ) = (k : ℝ) := by rw [← Int.cast_natCast, hk_eq]
      have hge : ⌈uy⌉₊ ≤ k.natAbs := Nat.ceil_le.mpr (by linarith)
      have hlt : k.natAbs < ⌈uy + β⁻¹⌉₊ := Nat.lt_ceil.mpr (by linarith)
      have hres := h k ⟨k.natAbs - ⌈uy⌉₊, by omega,
        by dsimp only [fp]; rw [Nat.add_sub_of_le hge, hk_eq]⟩
      rwa [hcast] at hres
  refine ⟨hfn, hfp, hdisj, hneg, hpos, ?_⟩
  rw [hneg, hpos]; ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ i hi ↦ hi.elim (h1 i) (h2 i),
    fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩⟩

end

end Papers.arxiv_2303_01088
